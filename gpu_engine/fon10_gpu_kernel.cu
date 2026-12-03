// AD2/AD2.1/fon10_gpu_kernel.cu — RTX 3090 sm_86 Warp-Cooperative 1024-bit Fonollosa DFS Kernel
// ===============================================================================================
// Architecture:
//   - 1 CUDA warp (32 threads) per canonical prefix record (PrefixRec, 1440 bytes).
//   - 8 warps per block (256 threads/block).
//   - Each warp owns a 1024-bit reachability DP stack in registers + L1-speed shared memory:
//       * Register-resident 32-thread warp-shuffle cyclic rotate (`rot_warp`, ~10 cycles for
//         a full 1024-bit bitset shift, ZERO global/local memory spill!).
//       * Shared memory `smem_R[8][10][32]` (10.24 KB/block) + `smem_forb[8][32]` (1.02 KB/block)
//         so ALL 32 LANES test 32 candidate residues IN PARALLEL at every internal depth
//         (`__ballot_sync` + `__ffs`) AND at the leaf loop (`depth == n - 1`)!
//   - Exact uint64_t node counters + exact hit recording + explicit overflow trap!
// ===============================================================================================

typedef unsigned int uint32_t;
typedef unsigned short uint16_t;
typedef unsigned long long uint64_t;

struct PrefixRec {
    uint16_t a[10];
    uint16_t sum;
    uint16_t upper_lim;
    uint16_t depth;
    uint16_t a2;
    uint32_t pad;
    uint32_t forb[32];
    uint32_t R[10][32];
};

static constexpr int WARPS_PER_BLK = 8;
static constexpr int MAX_DEPTH_STACK = 6; // supports split_depth down to n-6 (e.g. split_depth=4..9 for n=10)

__device__ __forceinline__ uint32_t shl_warp(uint32_t w, int sh, int lane) {
    int ws = sh >> 5;
    int bs = sh & 31;
    int src_hi = lane - ws;
    int src_lo = src_hi - 1;
    uint32_t hi = __shfl_sync(0xffffffffu, w, src_hi & 31);
    uint32_t lo = __shfl_sync(0xffffffffu, w, src_lo & 31);
    if (src_hi < 0) hi = 0u;
    if (src_lo < 0) lo = 0u;
    return (bs == 0) ? hi : ((hi << bs) | (lo >> (32 - bs)));
}

__device__ __forceinline__ uint32_t shr_warp(uint32_t w, int sh, int lane) {
    int ws = sh >> 5;
    int bs = sh & 31;
    int src_lo = lane + ws;
    int src_hi = src_lo + 1;
    uint32_t lo = __shfl_sync(0xffffffffu, w, src_lo & 31);
    uint32_t hi = __shfl_sync(0xffffffffu, w, src_hi & 31);
    if (src_lo >= 32) lo = 0u;
    if (src_hi >= 32) hi = 0u;
    return (bs == 0) ? lo : ((lo >> bs) | (hi << (32 - bs)));
}

__device__ __forceinline__ uint32_t rot_warp(uint32_t w, int v, int N, uint32_t valid_mask, int lane) {
    uint32_t a = shl_warp(w, v, lane);
    uint32_t b = shr_warp(w, N - v, lane);
    return (a | b) & valid_mask;
}

__device__ __forceinline__ bool test_smem_bit(const uint32_t* arr, int pos) {
    return (arr[pos >> 5] >> (pos & 31)) & 1u;
}

__device__ __forceinline__ bool zero_b2_smem(
    const uint32_t smem_R[10][32],
    int sum,
    int x,
    int m,
    int N
) {
    // R[k] (for k = 1..10) is stored in smem_R[k - 1]. R[0] = {0} (bit 0 only!).
    // t = 0: (sum + x) % N in R[m + 1] (stored at index m)
    int r0 = sum + x;
    if (r0 >= N) r0 -= N;
    if (test_smem_bit(smem_R[m], r0)) return false;

    // t = 2 .. m: (sum - (t - 1) * x) mod N in R[m + 1 - t] (stored at index m - t)
    int cur = sum;
    for (int t = 2; t <= m; ++t) {
        cur -= x;
        if (cur < 0) cur += N;
        if (test_smem_bit(smem_R[m - t], cur)) return false;
    }
    // t = m + 1: (sum - m * x) mod N in R[0] = {0}
    cur -= x;
    if (cur < 0) cur += N;
    if (cur == 0) return false;
    return true;
}

extern "C" __global__ void fon_warp_dfs_kernel(
    const PrefixRec* __restrict__ prefixes,
    const uint64_t num_prefixes,
    const int n,
    const int N,
    uint64_t* __restrict__ total_nodes_out,
    uint64_t* __restrict__ total_hits_out,
    uint32_t* __restrict__ overflow_flag_out,
    int* __restrict__ hits_buf,       // [max_hits * 10]
    const uint32_t max_hits
) {
    __shared__ uint32_t smem_R[WARPS_PER_BLK][10][32];
    __shared__ uint32_t smem_forb[WARPS_PER_BLK][32];

    const int lane = threadIdx.x & 31;
    const int warp_in_blk = threadIdx.x >> 5;
    const uint64_t global_warp = (uint64_t)blockIdx.x * WARPS_PER_BLK + warp_in_blk;
    const uint64_t total_warps = (uint64_t)gridDim.x * WARPS_PER_BLK;

    // Valid bitmask for this lane (bits < N)
    uint32_t valid_mask = 0u;
    int bit_base = lane << 5;
    if (bit_base + 32 <= N) {
        valid_mask = 0xffffffffu;
    } else if (bit_base < N) {
        valid_mask = (1u << (N - bit_base)) - 1u;
    }
    const uint32_t r0_word = (lane == 0) ? 1u : 0u;

    uint64_t local_nodes = 0ULL;
    uint64_t local_hits = 0ULL;

    // Grid-stride loop over prefixes so arbitrary batch sizes load-balance cleanly!
    for (uint64_t pid = global_warp; pid < num_prefixes; pid += total_warps) {
        const PrefixRec* p = &prefixes[pid];
        int split_d = (int)p->depth;
        int upper_lim = (int)p->upper_lim;
        int base_a[10];
        for (int i = 0; i < split_d; ++i) base_a[i] = (int)p->a[i];

        smem_forb[warp_in_blk][lane] = p->forb[lane];

        // Stack of R[0..n-1] (representing R[1..n]) for depths [split_d .. n-2] in registers!
        uint32_t stack_R[MAX_DEPTH_STACK][10];
        int stack_x[MAX_DEPTH_STACK];
        int stack_sum[MAX_DEPTH_STACK];
        int stack_next_cand[MAX_DEPTH_STACK];

        for (int k = 0; k < n; ++k) {
            uint32_t w = p->R[k][lane] & valid_mask;
            stack_R[0][k] = w;
            smem_R[warp_in_blk][k][lane] = w;
        }
        __syncwarp();

        stack_sum[0] = (int)p->sum;
        stack_next_cand[0] = base_a[split_d - 1] + 1;
        int sp = 0; // current level offset: actual depth = split_d + sp

        while (sp >= 0) {
            int depth = split_d + sp;
            int hi = upper_lim;
            int lim_rem = N - (n - depth);
            if (lim_rem < hi) hi = lim_rem;

            if (depth == n - 1) {
                // LEAF LOOP: ALL 32 LANES test 32 candidates in parallel!
                int start_x = stack_next_cand[sp];
                int cur_sum = stack_sum[sp];
                for (int base_x = start_x; base_x <= hi; base_x += 32) {
                    int x = base_x + lane;
                    bool in_rng = (x <= hi);
                    bool not_forb = in_rng && !test_smem_bit(smem_forb[warp_in_blk], x);
                    uint32_t tested_mask = __ballot_sync(0xffffffffu, not_forb);
                    if (lane == 0) local_nodes += (uint64_t)__popc(tested_mask);
                    bool ok = not_forb && zero_b2_smem(smem_R[warp_in_blk], cur_sum, x, n - 1, N);
                    if (ok) {
                        uint64_t slot = atomicAdd(total_hits_out, 1ULL);
                        local_hits += 1ULL;
                        if (slot < (uint64_t)max_hits) {
                            int* dst = &hits_buf[slot * 10];
                            for (int i = 0; i < split_d; ++i) dst[i] = base_a[i];
                            for (int i = 0; i < sp; ++i) dst[split_d + i] = stack_x[i];
                            dst[n - 1] = x;
                        } else {
                            atomicOr(overflow_flag_out, 1u);
                        }
                    }
                }
                // Backtrack!
                --sp;
                if (sp >= 0) {
                    for (int k = 0; k < n; ++k) smem_R[warp_in_blk][k][lane] = stack_R[sp][k];
                    __syncwarp();
                }
                continue;
            }

            // INTERNAL DEPTH (depth < n - 1): 32-lane parallel scan for NEXT valid x!
            int found_x = -1;
            int cur_sum = stack_sum[sp];
            int scan_x = stack_next_cand[sp];
            while (scan_x <= hi) {
                int x = scan_x + lane;
                bool in_rng = (x <= hi);
                bool not_forb = in_rng && !test_smem_bit(smem_forb[warp_in_blk], x);
                bool ok = not_forb && zero_b2_smem(smem_R[warp_in_blk], cur_sum, x, depth, N);
                uint32_t ok_mask = __ballot_sync(0xffffffffu, ok);
                if (ok_mask != 0u) {
                    int first_lane = __ffs(ok_mask) - 1;
                    found_x = scan_x + first_lane;
                    // Count only tested non-forb candidates up to and including first_lane!
                    uint32_t prefix_mask = (first_lane == 31) ? 0xffffffffu : ((1u << (first_lane + 1)) - 1u);
                    uint32_t tested_mask = __ballot_sync(0xffffffffu, not_forb) & prefix_mask;
                    if (lane == 0) local_nodes += (uint64_t)__popc(tested_mask);
                    break;
                } else {
                    uint32_t tested_mask = __ballot_sync(0xffffffffu, not_forb);
                    if (lane == 0) local_nodes += (uint64_t)__popc(tested_mask);
                    scan_x += 32;
                }
            }

            if (found_x < 0) {
                // Exhausted this depth -> backtrack!
                --sp;
                if (sp >= 0) {
                    for (int k = 0; k < n; ++k) smem_R[warp_in_blk][k][lane] = stack_R[sp][k];
                    __syncwarp();
                }
            } else {
                // Advance next candidate for when we backtrack to sp
                stack_next_cand[sp] = found_x + 1;
                stack_x[sp] = found_x;

                // Push child at sp + 1: compute DP insert of found_x in warp registers!
                int nsp = sp + 1;
                uint32_t prev_w = r0_word;
                for (int k = 0; k < n; ++k) {
                    uint32_t cur_w = stack_R[sp][k];
                    uint32_t shifted = rot_warp(prev_w, found_x, N, valid_mask, lane);
                    uint32_t new_w = cur_w | shifted;
                    stack_R[nsp][k] = new_w;
                    smem_R[warp_in_blk][k][lane] = new_w;
                    prev_w = new_w;
                }
                __syncwarp();

                int nsum = cur_sum + found_x;
                if (nsum >= N) nsum -= N;
                stack_sum[nsp] = nsum;
                stack_next_cand[nsp] = found_x + 1;
                sp = nsp;
            }
        }
    }

    if (lane == 0 && local_nodes > 0ULL) {
        atomicAdd(total_nodes_out, local_nodes);
    }
}
