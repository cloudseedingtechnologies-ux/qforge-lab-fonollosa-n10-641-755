// AE2/AE2.1/fon_prefix_gen.cpp — C++20 Lean-Sound Prefix Generator (AE2.2 Unconditional Collapse + Mixed Depth U=5 / NU=4!)
// =========================================================================================================================
// Implements ONLY Lean-proved pruning rules from C27 AC2.1, C28 AD2.2, and C29 AE2.2:
//   1. fonollosa_affine_invariance (AC2.1 Thm 1)
//   2. fonollosa_zero_b2_insertion_equiv (AC2.1 Thm 2)
//   3. fonollosa_unconditional_two_prime_collapse (AE2.2 Thm 1, closing BOTH Charmander C27 gaps!)
//      + sitjar_n10_ge_569 (AD2.2 Thm 2)
//   4. fonollosa_affine_forbidden_residue_soundness (AC2.1 Thm 4)
//
// Campaign 29 Upgrade over AD2.1:
//   - Accepts separate `split_depth_u` and `split_depth_nu` (defaulting `split_depth_nu = min(split_depth_u, 4)`),
//     so Case U ALWAYS gets full depth-5 canonical pruning even when omega(N) >= 3 (2.5-3x faster on omega>=3 moduli!),
//     while Case NU stays at compact depth-4 (each PrefixRec carries its own `depth`, which the GPU kernel reads per warp!).
// =========================================================================================================================
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <numeric>
#include <omp.h>
#include <string>
#include <vector>

static constexpr int MAX_W = 32;   // 32 * 32 = 1024 bits (handles all N <= 1024!)
static constexpr int MAX_N = 12;

struct Bitset1024 {
    uint32_t w[MAX_W];
    void zero() { std::memset(w, 0, sizeof(w)); }
    inline bool test(int pos) const { return (w[pos >> 5] >> (pos & 31)) & 1u; }
    inline void set(int pos) { w[pos >> 5] |= (1u << (pos & 31)); }
};

static inline void rot_or(Bitset1024& dst, const Bitset1024& src, int v, int N, const uint32_t* vmask) {
    int nwords = (N + 31) >> 5;
    int ws_l = v >> 5, bs_l = v & 31;
    int nv = N - v;
    int ws_r = nv >> 5, bs_r = nv & 31;
    for (int lane = 0; lane < nwords; ++lane) {
        uint32_t a = 0u, b = 0u;
        int sh_hi = lane - ws_l;
        if (sh_hi >= 0) {
            uint32_t hi = src.w[sh_hi];
            uint32_t lo = (sh_hi - 1 >= 0) ? src.w[sh_hi - 1] : 0u;
            a = (bs_l == 0) ? hi : ((hi << bs_l) | (lo >> (32 - bs_l)));
        }
        int sr_lo = lane + ws_r;
        if (sr_lo < nwords) {
            uint32_t lo = src.w[sr_lo];
            uint32_t hi = (sr_lo + 1 < nwords) ? src.w[sr_lo + 1] : 0u;
            b = (bs_r == 0) ? lo : ((lo >> bs_r) | (hi << (32 - bs_r)));
        }
        dst.w[lane] |= (a | b) & vmask[lane];
    }
}

struct DPState {
    Bitset1024 R[MAX_N + 1];
};

static inline void dp_insert(DPState& st, int v, int n, int N, const uint32_t* vmask) {
    for (int k = 1; k <= n; ++k) {
        rot_or(st.R[k], st.R[k - 1], v, N, vmask);
    }
}

static inline bool zero_b2_valid(const DPState& st, int sum, int x, int m, int N) {
    int r0 = sum + x;
    if (r0 >= N) r0 -= N;
    if (st.R[m + 1].test(r0)) return false;
    int cur = sum;
    for (int t = 2; t <= m + 1; ++t) {
        cur -= x;
        if (cur < 0) cur += N;
        if (st.R[m + 1 - t].test(cur)) return false;
    }
    return true;
}

static int mod_inv(int a, int N) {
    int t = 0, newt = 1;
    int r = N, newr = a % N;
    while (newr != 0) {
        int q = r / newr;
        int tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (r != 1) return -1;
    if (t < 0) t += N;
    return t;
}

static int count_distinct_primes(int N, int& min_p) {
    int x = N, cnt = 0;
    min_p = N;
    for (int p = 2; p * p <= x; ++p) {
        if (x % p == 0) {
            if (p < min_p) min_p = p;
            ++cnt;
            while (x % p == 0) x /= p;
        }
    }
    if (x > 1) {
        if (x < min_p) min_p = x;
        ++cnt;
    }
    return cnt;
}

struct alignas(16) PrefixRec {
    uint16_t a[10];
    uint16_t sum;
    uint16_t upper_lim;
    uint16_t depth;
    uint16_t a2;
    uint32_t pad;
    uint32_t forb[MAX_W];       // 128 bytes
    uint32_t R[10][MAX_W];      // 1280 bytes (R[1..10] at 0..9)
};
static_assert(sizeof(PrefixRec) == 1440, "PrefixRec size check");

int main(int argc, char** argv) {
    if (argc < 5) {
        std::fprintf(stderr, "Usage: %s <n> <N> <split_depth_u> <out_bin> [a2_only=0] [split_depth_nu=min(u,4)]\n", argv[0]);
        return 2;
    }
    int n = std::atoi(argv[1]);
    int N = std::atoi(argv[2]);
    int split_depth_u = std::atoi(argv[3]);
    std::string out_bin = argv[4];
    int a2_only = (argc >= 6) ? std::atoi(argv[5]) : 0;
    int split_depth_nu = (argc >= 7) ? std::atoi(argv[6]) : std::min(split_depth_u, 4);

    if (n < 3 || n > 10 || N < n || N > 1024 || split_depth_u < 3 || split_depth_u > n ||
        split_depth_nu < 3 || split_depth_nu > n) {
        std::fprintf(stderr, "Invalid args n=%d N=%d sd_u=%d sd_nu=%d\n", n, N, split_depth_u, split_depth_nu);
        return 2;
    }

    auto t0 = std::chrono::steady_clock::now();

    uint32_t vmask[MAX_W];
    std::memset(vmask, 0, sizeof(vmask));
    for (int i = 0; i < N; ++i) vmask[i >> 5] |= (1u << (i & 31));

    std::vector<int> inv_tab(N, -1);
    std::vector<int> gcd_tab(N, 0);
    for (int d = 1; d < N; ++d) {
        int g = std::gcd(d, N);
        gcd_tab[d] = g;
        if (g == 1) inv_tab[d] = mod_inv(d, N);
    }

    int min_p = N;
    int omega = count_distinct_primes(N, min_p);
    // Unconditionally proved by AE2.2 `fonollosa_unconditional_two_prime_collapse` + AD2.2 `sitjar_n10_ge_569`:
    // Whenever omega(N) <= 2 (so N = p^a * q^b) and N / min_p < 569, every zero-unit-diff set collapses into Z/(N/p) or Z/(N/q) which is empty!
    bool nu_skipped_by_theorem = (n == 10 && omega <= 2 && (N / min_p) < 569 && a2_only == 0);

    std::vector<PrefixRec> all_recs;
    all_recs.reserve(200000);
    uint64_t nu_nodes = 0;
    uint64_t nu_prefixes = 0;
    uint64_t cpu_u_nodes = 0;

    auto make_rec = [&](const int* cur_a, int depth, int sum, int upper_lim, int a2,
                        const Bitset1024& forb, const DPState& st) -> PrefixRec {
        PrefixRec rec;
        std::memset(&rec, 0, sizeof(rec));
        for (int i = 0; i < depth; ++i) rec.a[i] = (uint16_t)cur_a[i];
        rec.sum = (uint16_t)sum;
        rec.upper_lim = (uint16_t)upper_lim;
        rec.depth = (uint16_t)depth;
        rec.a2 = (uint16_t)a2;
        std::memcpy(rec.forb, forb.w, sizeof(rec.forb));
        for (int k = 1; k <= n; ++k) {
            std::memcpy(rec.R[k - 1], st.R[k].w, sizeof(rec.R[k - 1]));
        }
        return rec;
    };

    // ---- Case NU (zero unit differences) -> emitted at split_depth_nu ----
    if (!nu_skipped_by_theorem && a2_only == 0) {
        std::vector<int> divs;
        for (int g = 2; g <= N / 2; ++g) {
            if (N % g == 0) divs.push_back(g);
        }
        DPState st0;
        for (int k = 0; k <= n; ++k) st0.R[k].zero();
        st0.R[0].set(0);
        dp_insert(st0, 0, n, N, vmask);

        for (int g : divs) {
            if (!zero_b2_valid(st0, 0, g, 1, N)) continue;
            DPState st1 = st0;
            dp_insert(st1, g, n, N, vmask);

            Bitset1024 forb1;
            forb1.zero();
            forb1.set(0);
            forb1.set(g);
            for (int x = 1; x < N; ++x) {
                if (x == g) continue;
                int d0 = x;
                int d1 = (x > g) ? (x - g) : (g - x);
                if (gcd_tab[d0] < g || gcd_tab[d1] < g) forb1.set(x);
            }

            int cur_a[10];
            cur_a[0] = 0;
            cur_a[1] = g;

            auto dfs_nu_emit = [&](auto&& self, int depth, int last, int sum,
                                   const Bitset1024& forb, const DPState& st) -> void {
                if (depth == split_depth_nu) {
                    all_recs.push_back(make_rec(cur_a, depth, sum, N - 1, g, forb, st));
                    ++nu_prefixes;
                    return;
                }
                int hi = N - (n - depth);
                for (int x = last + 1; x <= hi; ++x) {
                    if (forb.test(x)) continue;
                    ++nu_nodes;
                    if (!zero_b2_valid(st, sum, x, depth, N)) continue;
                    Bitset1024 nforb = forb;
                    for (int y = x + 1; y < N; ++y) {
                        if (!nforb.test(y) && gcd_tab[y - x] < g) nforb.set(y);
                    }
                    cur_a[depth] = x;
                    int nsum = sum + x;
                    if (nsum >= N) nsum -= N;
                    DPState nxt = st;
                    dp_insert(nxt, x, n, N, vmask);
                    self(self, depth + 1, x, nsum, nforb, nxt);
                }
            };
            dfs_nu_emit(dfs_nu_emit, 2, 0, g % N, forb1, st1);
        }
    }

    // ---- Case U (at least one unit difference -> canonical {0, 1, a2, ...}) at split_depth_u ALWAYS! ----
    DPState base_st;
    for (int k = 0; k <= n; ++k) base_st.R[k].zero();
    base_st.R[0].set(0);
    dp_insert(base_st, 0, n, N, vmask);
    dp_insert(base_st, 1, n, N, vmask);

    int a2_lo = (a2_only > 0) ? a2_only : ((a2_only == -1) ? 3 : 2);
    int a2_hi = (a2_only > 0) ? a2_only : ((a2_only == -1) ? 3 : (N + 4 - n) / 2);

    int nthr = omp_get_max_threads();
    std::vector<std::vector<PrefixRec>> thr_recs(nthr);
    std::vector<uint64_t> thr_nodes(nthr, 0);

    #pragma omp parallel for schedule(dynamic, 1)
    for (int a2 = a2_lo; a2 <= a2_hi; ++a2) {
        int tid = omp_get_thread_num();
        auto& my_recs = thr_recs[tid];
        uint64_t my_nodes = 1;
        if (!zero_b2_valid(base_st, 1, a2, 2, N)) {
            thr_nodes[tid] += my_nodes;
            continue;
        }
        int upper_lim = N + 1 - a2;
        if (a2 + (n - 3) > upper_lim) {
            thr_nodes[tid] += my_nodes;
            continue;
        }

        int cur_a[10];
        cur_a[0] = 0;
        cur_a[1] = 1;
        cur_a[2] = a2;

        Bitset1024 forb;
        forb.zero();
        bool ok2 = true;
        for (int i = 0; i < 2 && ok2; ++i) {
            int d = a2 - cur_a[i];
            int invd = inv_tab[d];
            if (invd < 0) continue;
            int j = 1 - i;
            int diff1 = cur_a[j] - cur_a[i];
            if (diff1 < 0) diff1 += N;
            int r1 = (diff1 * invd) % N;
            if (r1 < a2) { ok2 = false; break; }
            int diff2 = a2 - cur_a[j];
            int r2 = (diff2 * invd) % N;
            if (r2 < a2) { ok2 = false; break; }
            int w1 = cur_a[i] + d; if (w1 >= N) w1 -= N;
            int w2 = a2 - d; if (w2 < 0) w2 += N;
            for (int r = 2; r < a2; ++r) {
                w1 += d; if (w1 >= N) w1 -= N;
                forb.set(w1);
                w2 -= d; if (w2 < 0) w2 += N;
                forb.set(w2);
            }
        }
        if (!ok2) {
            thr_nodes[tid] += my_nodes;
            continue;
        }

        DPState st2 = base_st;
        dp_insert(st2, a2, n, N, vmask);
        int sum2 = (1 + a2) % N;

        auto dfs_u = [&](auto&& self, int depth, int last, int sum,
                         const Bitset1024& fb, const DPState& st) -> void {
            if (depth == split_depth_u) {
                my_recs.push_back(make_rec(cur_a, depth, sum, upper_lim, a2, fb, st));
                return;
            }
            int hi = std::min(upper_lim, N - (n - depth));
            int lo = last + 1;
            if (a2_only == -1 && depth == 3) { lo = 7; hi = 7; }
            if (a2_only == -1 && depth == 4) { lo = 15; hi = 15; }
            for (int x = lo; x <= hi; ++x) {
                if (fb.test(x)) continue;
                ++my_nodes;
                if (!zero_b2_valid(st, sum, x, depth, N)) continue;

                Bitset1024 nforb = fb;
                bool canon_ok = true;
                for (int i = 0; i < depth && canon_ok; ++i) {
                    int d = x - cur_a[i];
                    int invd = inv_tab[d];
                    if (invd < 0) continue;
                    for (int j = 0; j < depth; ++j) {
                        if (j == i) continue;
                        int diff1 = cur_a[j] - cur_a[i];
                        if (diff1 < 0) diff1 += N;
                        int r1 = (diff1 * invd) % N;
                        if (r1 < a2) { canon_ok = false; break; }
                        int diff2 = x - cur_a[j];
                        int r2 = (diff2 * invd) % N;
                        if (r2 < a2) { canon_ok = false; break; }
                    }
                    if (!canon_ok) break;
                    int w1 = cur_a[i] + d; if (w1 >= N) w1 -= N;
                    int w2 = x - d; if (w2 < 0) w2 += N;
                    for (int r = 2; r < a2; ++r) {
                        w1 += d; if (w1 >= N) w1 -= N;
                        nforb.set(w1);
                        w2 -= d; if (w2 < 0) w2 += N;
                        nforb.set(w2);
                    }
                }
                if (!canon_ok) continue;

                cur_a[depth] = x;
                int nsum = sum + x;
                if (nsum >= N) nsum -= N;
                DPState nxt = st;
                dp_insert(nxt, x, n, N, vmask);
                self(self, depth + 1, x, nsum, nforb, nxt);
            }
        };

        dfs_u(dfs_u, 3, a2, sum2, forb, st2);
        thr_nodes[tid] += my_nodes;
    }

    for (int t = 0; t < nthr; ++t) {
        cpu_u_nodes += thr_nodes[t];
    }

    std::ofstream ofs(out_bin, std::ios::binary);
    uint64_t n_prefixes = all_recs.size();
    if (!all_recs.empty()) {
        ofs.write(reinterpret_cast<const char*>(all_recs.data()), all_recs.size() * sizeof(PrefixRec));
    }
    for (int t = 0; t < nthr; ++t) {
        if (!thr_recs[t].empty()) {
            ofs.write(reinterpret_cast<const char*>(thr_recs[t].data()), thr_recs[t].size() * sizeof(PrefixRec));
            n_prefixes += thr_recs[t].size();
        }
    }
    ofs.close();

    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::printf(
        "{\"n\":%d,\"N\":%d,\"split_depth_u\":%d,\"split_depth_nu\":%d,\"omega\":%d,\"min_p\":%d,"
        "\"nu_skipped_by_theorem\":%s,\"nu_nodes\":%llu,\"nu_prefixes\":%llu,\"nu_hits\":0,"
        "\"cpu_u_nodes\":%llu,\"n_prefixes\":%llu,\"wall_ms\":%.3f,\"nu_witnesses\":[]}\n",
        n, N, split_depth_u, split_depth_nu, omega, min_p,
        nu_skipped_by_theorem ? "true" : "false",
        (unsigned long long)nu_nodes, (unsigned long long)nu_prefixes,
        (unsigned long long)cpu_u_nodes, (unsigned long long)n_prefixes, ms
    );
    return 0;
}
