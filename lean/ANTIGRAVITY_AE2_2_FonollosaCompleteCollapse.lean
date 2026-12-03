/-
  ANTIGRAVITY_AE2_2_FonollosaCompleteCollapse.lean — Campaign 29 Milestone AE2.2 (Tier 1)
  =======================================================================================
  First-principles, zero-`sorry`, standard-axiom Lean 4.36.0 closure of BOTH mathematical
  gaps identified by Charmander in `REVIEW_SUMMARY_C27.md` for `AC2.1`:
    1. Theorem A (`fonollosa_arbitrary_coset_descent`):
       Combines translation invariance + zero-coset descent into ONE unconditional theorem:
       if `A : Finset (ZMod N)` satisfies `ValidFonSet N n A` and lies in ANY single `p`-coset
       (`∀ a ∈ A, ∀ b ∈ A, (p : ZMod N) ∣ (a - b)`) for `0 < p` and `p ∣ N`, then there exists
       `B : Finset (ZMod (N / p))` with `ValidFonSet (N / p) n B`.
    2. Theorem B (`fonollosa_unconditional_two_prime_collapse`):
       Proves directly from `N = p ^ a * q ^ b` (`p, q` prime), `1 ≤ n`, `ValidFonSet N n A`,
       and `∀ x ∈ A, ∀ y ∈ A, ¬ IsUnit (x - y)` (NO extra divisibility-graph hypothesis!) that
       every non-unit difference is divisible by `p` or `q`, and therefore `A` collapses to a
       valid `n`-set in `ZMod (N / p)` (with `p ∣ N`) OR `ZMod (N / q)` (with `q ∣ N`).

  Scope note: proves mathematical soundness of these reduction rules on the literal `ValidFonSet`
  definition; does not formalize the C++/CUDA search binary itself.
-/
import Mathlib

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AntigravityAE22Collapse

/-- Literal Fonollosa validity condition on `ZMod N`. -/
def ValidFonSet (N n : ℕ) (A : Finset (ZMod N)) : Prop :=
  A.card = n ∧
  ∀ M : Multiset (ZMod N),
    (∀ x ∈ M, x ∈ A) → M.card = n → M.sum = A.sum id → M = A.val

private lemma multiset_sum_translate {N : ℕ} (t : ZMod N) (M : Multiset (ZMod N)) :
    (M.map (fun x => x + t)).sum = M.sum + M.card • t := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, succ_nsmul]
    ring

private lemma finset_image_val {α β : Type*} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (A : Finset α) :
    (A.image f).val = A.val.map f := by
  have hnd : (A.val.map f).Nodup := A.nodup.map hf
  simp [Finset.image, hnd.dedup]

theorem validFonSet_translate {N n : ℕ} {A : Finset (ZMod N)}
    (t : ZMod N) (hA : ValidFonSet N n A) :
    ValidFonSet N n (A.image (fun x => x + t)) := by
  set f : ZMod N → ZMod N := fun x => x + t
  set g : ZMod N → ZMod N := fun y => y - t
  have hf : Function.Injective f := fun x y h => add_right_cancel h
  have hgf : ∀ x, g (f x) = x := fun x => by simp [f, g]
  have hfg : ∀ y, f (g y) = y := fun y => by simp [f, g]
  rcases hA with ⟨hcard, huniq⟩
  refine ⟨by rw [Finset.card_image_of_injective A hf, hcard], ?_⟩
  intro M hMsupp hMcard hMsum
  set M0 : Multiset (ZMod N) := M.map g
  have hM0_map : M0.map f = M := by simp [M0, Multiset.map_map, hfg]
  have hM0_supp : ∀ x ∈ M0, x ∈ A := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨y, hyM, rfl⟩
    rcases Finset.mem_image.mp (hMsupp y hyM) with ⟨a, haA, rfl⟩
    simpa [hgf] using haA
  have hM0_card : M0.card = n := by simpa [M0] using hMcard
  have hAimg_sum : (A.image f).sum id = A.sum id + n • t := by
    have hval : (A.image f).sum id = ((A.image f).val).sum := by simp only [Finset.sum, Multiset.map_id]
    rw [hval, finset_image_val f hf A, multiset_sum_translate t A.val]
    have hAval : A.val.sum = A.sum id := by simp only [Finset.sum, Multiset.map_id]
    have hAcard : A.val.card = n := hcard
    rw [hAval, hAcard]
  have hM0_sum_eq : M0.sum + n • t = A.sum id + n • t := by
    calc M0.sum + n • t
        = M0.sum + M0.card • t := by rw [hM0_card]
      _ = (M0.map f).sum := (multiset_sum_translate t M0).symm
      _ = M.sum := by rw [hM0_map]
      _ = (A.image f).sum id := hMsum
      _ = A.sum id + n • t := hAimg_sum
  have hM0_sum : M0.sum = A.sum id := add_right_cancel hM0_sum_eq
  have hM0_eq : M0 = A.val := huniq M0 hM0_supp hM0_card hM0_sum
  calc M = M0.map f := hM0_map.symm
    _ = A.val.map f := by rw [hM0_eq]
    _ = (A.image f).val := (finset_image_val f hf A).symm

/-- Natural additive lift `ZMod M → ZMod (p * M)` sending `y ↦ (p * y.val : ZMod (p * M))`. -/
def mulPLift (p M : ℕ) (y : ZMod M) : ZMod (p * M) :=
  ((p * y.val : ℕ) : ZMod (p * M))

private lemma mulPLift_add {p M : ℕ} [NeZero M] (y z : ZMod M) :
    mulPLift p M (y + z) = mulPLift p M y + mulPLift p M z := by
  unfold mulPLift
  rw [ZMod.val_add]
  have hdiv : p * ((y.val + z.val) % M) ≡ p * (y.val + z.val) [MOD p * M] := by
    rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  rw [(ZMod.natCast_eq_natCast_iff _ _ (p * M)).mpr hdiv]
  push_cast
  ring

private lemma mulPLift_zero (p M : ℕ) : mulPLift p M 0 = 0 := by
  simp [mulPLift]

private lemma mulPLift_inj {p M : ℕ} (hp : 0 < p) [NeZero M] :
    Function.Injective (mulPLift p M) := by
  intro y z h
  unfold mulPLift at h
  have hmod : p * y.val ≡ p * z.val [MOD p * M] :=
    (ZMod.natCast_eq_natCast_iff _ _ (p * M)).mp h
  have h1 : p * (y.val % M) = p * (z.val % M) := by
    simpa [Nat.ModEq, Nat.mul_mod_mul_left] using hmod
  have hmodM : y.val % M = z.val % M := Nat.eq_of_mul_eq_mul_left hp h1
  have hval : y.val = z.val := by
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt y), Nat.mod_eq_of_lt (ZMod.val_lt z)] at hmodM
  exact ZMod.val_injective M hval

private lemma mulPLift_multiset_sum {p M : ℕ} [NeZero M] (Q : Multiset (ZMod M)) :
    (Q.map (mulPLift p M)).sum = mulPLift p M Q.sum := by
  induction Q using Multiset.induction_on with
  | empty => simp [mulPLift_zero]
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mulPLift_add]

private lemma mulPLift_surj_on_p_multiples {p M : ℕ} (hp : 0 < p) [NeZero M]
    (z : ZMod (p * M)) (hz : (p : ZMod (p * M)) ∣ z) :
    ∃ y : ZMod M, mulPLift p M y = z := by
  haveI : NeZero (p * M) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt hp) (NeZero.ne M)⟩
  rcases hz with ⟨u, rfl⟩
  refine ⟨(u.val : ZMod M), ?_⟩
  unfold mulPLift
  rw [ZMod.val_natCast]
  have hmod : p * (u.val % M) ≡ p * u.val [MOD p * M] := by
    rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  rw [(ZMod.natCast_eq_natCast_iff _ _ (p * M)).mpr hmod]
  push_cast
  rw [ZMod.natCast_zmod_val]

private lemma zero_coset_descent {p M n : ℕ} (hp : 0 < p) [NeZero M]
    (A : Finset (ZMod (p * M))) (hA : ValidFonSet (p * M) n A)
    (hdiv : ∀ z ∈ A, (p : ZMod (p * M)) ∣ z) :
    ∃ B : Finset (ZMod M), ValidFonSet M n B := by
  have hinj : Function.Injective (mulPLift p M) := mulPLift_inj hp
  classical
  let pre : ZMod (p * M) → ZMod M := fun z =>
    if h : (p : ZMod (p * M)) ∣ z then Classical.choose (mulPLift_surj_on_p_multiples hp z h) else 0
  have hpre : ∀ z ∈ A, mulPLift p M (pre z) = z := by
    intro z hz
    have hdz := hdiv z hz
    simp only [pre, dif_pos hdz]
    exact Classical.choose_spec (mulPLift_surj_on_p_multiples hp z hdz)
  let B : Finset (ZMod M) := A.image pre
  have hBimg : B.image (mulPLift p M) = A := by
    ext z
    simp only [B, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨w, hwA, rfl⟩, rfl⟩
      rw [hpre w hwA]
      exact hwA
    · intro hz
      exact ⟨pre z, ⟨z, hz, rfl⟩, hpre z hz⟩
  rw [← hBimg] at hA
  refine ⟨B, ?_⟩
  rcases hA with ⟨hcard, huniq⟩
  refine ⟨by rwa [Finset.card_image_of_injective B hinj] at hcard, ?_⟩
  intro Q hQsupp hQcard hQsum
  set M_lift := Q.map (mulPLift p M)
  have hMsupp : ∀ z ∈ M_lift, z ∈ B.image (mulPLift p M) := by
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hyQ, rfl⟩
    exact Finset.mem_image_of_mem _ (hQsupp y hyQ)
  have hMcard : M_lift.card = n := by simpa [M_lift] using hQcard
  have hBimg_sum : (B.image (mulPLift p M)).sum id = mulPLift p M (B.sum id) := by
    have h1 : (B.image (mulPLift p M)).sum id = ((B.image (mulPLift p M)).val).sum := by
      simp only [Finset.sum, Multiset.map_id]
    have h2 : B.sum id = B.val.sum := by simp only [Finset.sum, Multiset.map_id]
    rw [h1, finset_image_val _ hinj B, mulPLift_multiset_sum, h2]
  have hMsum : M_lift.sum = (B.image (mulPLift p M)).sum id := by
    rw [hBimg_sum]
    simpa [M_lift, hQsum] using mulPLift_multiset_sum (p := p) Q
  have hEq : M_lift = (B.image (mulPLift p M)).val := huniq M_lift hMsupp hMcard hMsum
  rw [finset_image_val _ hinj B] at hEq
  exact Multiset.map_injective hinj hEq

/--
  **THEOREM A (`fonollosa_arbitrary_coset_descent`):**
  Unconditional Arbitrary-Coset Descent (closes Charmander's C27 gap #2):
  If `N > 0`, `p > 0`, `p ∣ N`, and `A : Finset (ZMod N)` is a valid Fonollosa `n`-set
  lying inside ANY single `p`-coset (`∀ a ∈ A, ∀ b ∈ A, (p : ZMod N) ∣ (a - b)`),
  then there exists a valid Fonollosa `n`-set `B : Finset (ZMod (N / p))`.
-/
theorem fonollosa_arbitrary_coset_descent {N n p : ℕ}
    (hN : 0 < N) (hp : 0 < p) (hpN : p ∣ N)
    (A : Finset (ZMod N)) (hA : ValidFonSet N n A)
    (hcoset : ∀ a ∈ A, ∀ b ∈ A, (p : ZMod N) ∣ (a - b)) :
    ∃ B : Finset (ZMod (N / p)), ValidFonSet (N / p) n B := by
  rcases hpN with ⟨M, rfl⟩
  rw [Nat.mul_div_cancel_left M hp]
  by_cases hn : n = 0
  · subst hn
    refine ⟨∅, by simp, ?_⟩
    intro M' _ hMcard _
    exact Multiset.card_eq_zero.mp hMcard
  · have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
    rcases hAne with ⟨a0, ha0⟩
    set A' : Finset (ZMod (p * M)) := A.image (fun x => x + (-a0))
    have hA' : ValidFonSet (p * M) n A' := validFonSet_translate (-a0) hA
    have hdivA' : ∀ z ∈ A', (p : ZMod (p * M)) ∣ z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, haA, rfl⟩
      simpa [sub_eq_add_neg] using hcoset a haA a0 ha0
    have hMpos : 0 < M := Nat.pos_of_mul_pos_left hN
    have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
    exact zero_coset_descent hp A' hA' hdivA'

/-- Pure number-theoretic bridge: in `ZMod (p ^ a * q ^ b)` (`p, q` prime), every non-unit
    is divisible by `p` (with `a ≥ 1`) OR divisible by `q` (with `b ≥ 1`). -/
lemma zmod_nonunit_two_prime_dvd {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (z : ZMod (p ^ a * q ^ b)) (hnu : ¬ IsUnit z) :
    (0 < a ∧ (p : ZMod (p ^ a * q ^ b)) ∣ z) ∨ (0 < b ∧ (q : ZMod (p ^ a * q ^ b)) ∣ z) := by
  have hNpos : 0 < p ^ a * q ^ b := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have : NeZero (p ^ a * q ^ b) := ⟨Nat.ne_of_gt hNpos⟩
  have hncop : ¬ Nat.Coprime z.val (p ^ a * q ^ b) := by
    intro hcop
    have hu : IsUnit (z.val : ZMod (p ^ a * q ^ b)) := (ZMod.isUnit_iff_coprime z.val (p ^ a * q ^ b)).mpr hcop
    rw [ZMod.natCast_zmod_val] at hu
    exact hnu hu
  have hgcd_ne : Nat.gcd z.val (p ^ a * q ^ b) ≠ 1 := hncop
  rcases Nat.exists_prime_and_dvd hgcd_ne with ⟨r, hr_prime, hr_gcd⟩
  have hr_z : r ∣ z.val := dvd_trans hr_gcd (Nat.gcd_dvd_left z.val (p ^ a * q ^ b))
  have hr_N : r ∣ p ^ a * q ^ b := dvd_trans hr_gcd (Nat.gcd_dvd_right z.val (p ^ a * q ^ b))
  rcases hr_prime.dvd_mul.mp hr_N with hr_pa | hr_qb
  · have ha_pos : 0 < a := by
      by_contra ha0
      have ha_eq : a = 0 := by omega
      subst ha_eq
      simp only [pow_zero] at hr_pa
      exact hr_prime.not_dvd_one hr_pa
    have hr_p : r ∣ p := hr_prime.dvd_of_dvd_pow hr_pa
    have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp hr_p
    subst hr_eq
    left
    refine ⟨ha_pos, ?_⟩
    rcases hr_z with ⟨k, hk⟩
    refine ⟨(k : ZMod (r ^ a * q ^ b)), ?_⟩
    have hcast := congrArg (fun m : ℕ => (m : ZMod (r ^ a * q ^ b))) hk
    simpa [ZMod.natCast_zmod_val, Nat.cast_mul] using hcast
  · have hb_pos : 0 < b := by
      by_contra hb0
      have hb_eq : b = 0 := by omega
      subst hb_eq
      simp only [pow_zero] at hr_qb
      exact hr_prime.not_dvd_one hr_qb
    have hr_q : r ∣ q := hr_prime.dvd_of_dvd_pow hr_qb
    have hr_eq : r = q := (Nat.prime_dvd_prime_iff_eq hr_prime hq).mp hr_q
    subst hr_eq
    right
    refine ⟨hb_pos, ?_⟩
    rcases hr_z with ⟨k, hk⟩
    refine ⟨(k : ZMod (p ^ a * r ^ b)), ?_⟩
    have hcast := congrArg (fun m : ℕ => (m : ZMod (p ^ a * r ^ b))) hk
    simpa [ZMod.natCast_zmod_val, Nat.cast_mul] using hcast

/-- Pure divisibility-graph dichotomy (two-color complete graph on additive differences). -/
private lemma two_div_graph_dichotomy {N p q : ℕ} (A : Finset (ZMod N))
    (hpair : ∀ x ∈ A, ∀ y ∈ A, ((p : ZMod N) ∣ (x - y)) ∨ ((q : ZMod N) ∣ (x - y))) :
    (∀ x ∈ A, ∀ y ∈ A, (p : ZMod N) ∣ (x - y)) ∨
    (∀ x ∈ A, ∀ y ∈ A, (q : ZMod N) ∣ (x - y)) := by
  by_contra hNot
  push Not at hNot
  rcases hNot with ⟨⟨x1, hx1, x2, hx2, hnp12⟩, ⟨y1, hy1, y2, hy2, hnq12⟩⟩
  have hq12 : (q : ZMod N) ∣ (x1 - x2) := (hpair x1 hx1 x2 hx2).resolve_left hnp12
  have hex_z : ∃ z ∈ A, ¬ ((q : ZMod N) ∣ (z - x1)) := by
    by_cases h1 : (q : ZMod N) ∣ (y1 - x1)
    · refine ⟨y2, hy2, fun h2 => hnq12 ?_⟩
      have hdiff : y1 - y2 = (y1 - x1) - (y2 - x1) := by ring
      rw [hdiff]; exact dvd_sub h1 h2
    · exact ⟨y1, hy1, h1⟩
  rcases hex_z with ⟨z, hz, hnq_zx1⟩
  have hnq_zx2 : ¬ ((q : ZMod N) ∣ (z - x2)) := fun hzx2 => hnq_zx1 (by
    have hdiff : z - x1 = (z - x2) - (x1 - x2) := by ring
    rw [hdiff]; exact dvd_sub hzx2 hq12)
  have hp_zx1 : (p : ZMod N) ∣ (z - x1) := (hpair z hz x1 hx1).resolve_right hnq_zx1
  have hp_zx2 : (p : ZMod N) ∣ (z - x2) := (hpair z hz x2 hx2).resolve_right hnq_zx2
  apply hnp12
  have hdiff : x1 - x2 = (z - x2) - (z - x1) := by ring
  rw [hdiff]; exact dvd_sub hp_zx2 hp_zx1

/--
  **THEOREM B (`fonollosa_unconditional_two_prime_collapse`):**
  Unconditional Two-Prime Collapse directly from `N = p ^ a * q ^ b` (closes Charmander's C27 gap #1!):
  NO extra divisibility-graph hypothesis is assumed! Given primes `p, q`, `N = p ^ a * q ^ b`,
  `1 ≤ n`, `ValidFonSet N n A`, and `∀ x ∈ A, ∀ y ∈ A, ¬ IsUnit (x - y)`,
  `A` unconditionally collapses to a valid Fonollosa `n`-set in `ZMod (N / p)` (with `p ∣ N`)
  OR in `ZMod (N / q)` (with `q ∣ N`).
-/
theorem fonollosa_unconditional_two_prime_collapse {p q a b n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hn : 1 ≤ n)
    (A : Finset (ZMod (p ^ a * q ^ b)))
    (hA : ValidFonSet (p ^ a * q ^ b) n A)
    (hNoUnit : ∀ x ∈ A, ∀ y ∈ A, ¬ IsUnit (x - y)) :
    (p ∣ p ^ a * q ^ b ∧ ∃ B : Finset (ZMod ((p ^ a * q ^ b) / p)), ValidFonSet ((p ^ a * q ^ b) / p) n B) ∨
    (q ∣ p ^ a * q ^ b ∧ ∃ B : Finset (ZMod ((p ^ a * q ^ b) / q)), ValidFonSet ((p ^ a * q ^ b) / q) n B) := by
  have hNpos : 0 < p ^ a * q ^ b := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have hab : 0 < a ∨ 0 < b := by
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
    rcases hAne with ⟨x0, hx0⟩
    have h0 := zmod_nonunit_two_prime_dvd hp hq (x0 - x0) (hNoUnit x0 hx0 x0 hx0)
    rcases h0 with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact Or.inl ha
    · exact Or.inr hb
  by_cases ha : a = 0
  · have hb : 0 < b := hab.resolve_left (by omega)
    have hqN : q ∣ p ^ a * q ^ b := dvd_mul_of_dvd_right (dvd_pow_self q (Nat.ne_of_gt hb)) (p ^ a)
    have hq_all : ∀ x ∈ A, ∀ y ∈ A, (q : ZMod (p ^ a * q ^ b)) ∣ (x - y) := by
      intro x hx y hy
      rcases zmod_nonunit_two_prime_dvd hp hq (x - y) (hNoUnit x hx y hy) with ⟨ha', _⟩ | ⟨_, hqd⟩
      · omega
      · exact hqd
    exact Or.inr ⟨hqN, fonollosa_arbitrary_coset_descent hNpos hq.pos hqN A hA hq_all⟩
  · by_cases hb : b = 0
    · have ha_pos : 0 < a := by omega
      have hpN : p ∣ p ^ a * q ^ b := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.ne_of_gt ha_pos)) (q ^ b)
      have hp_all : ∀ x ∈ A, ∀ y ∈ A, (p : ZMod (p ^ a * q ^ b)) ∣ (x - y) := by
        intro x hx y hy
        rcases zmod_nonunit_two_prime_dvd hp hq (x - y) (hNoUnit x hx y hy) with ⟨_, hpd⟩ | ⟨hb', _⟩
        · exact hpd
        · omega
      exact Or.inl ⟨hpN, fonollosa_arbitrary_coset_descent hNpos hp.pos hpN A hA hp_all⟩
    · have ha_pos : 0 < a := by omega
      have hb_pos : 0 < b := by omega
      have hpN : p ∣ p ^ a * q ^ b := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.ne_of_gt ha_pos)) (q ^ b)
      have hqN : q ∣ p ^ a * q ^ b := dvd_mul_of_dvd_right (dvd_pow_self q (Nat.ne_of_gt hb_pos)) (p ^ a)
      have hpair : ∀ x ∈ A, ∀ y ∈ A, ((p : ZMod (p ^ a * q ^ b)) ∣ (x - y)) ∨ ((q : ZMod (p ^ a * q ^ b)) ∣ (x - y)) := by
        intro x hx y hy
        rcases zmod_nonunit_two_prime_dvd hp hq (x - y) (hNoUnit x hx y hy) with ⟨_, hpd⟩ | ⟨_, hqd⟩
        · exact Or.inl hpd
        · exact Or.inr hqd
      rcases two_div_graph_dichotomy A hpair with hp_all | hq_all
      · exact Or.inl ⟨hpN, fonollosa_arbitrary_coset_descent hNpos hp.pos hpN A hA hp_all⟩
      · exact Or.inr ⟨hqN, fonollosa_arbitrary_coset_descent hNpos hq.pos hqN A hA hq_all⟩

end AntigravityAE22Collapse

#print axioms AntigravityAE22Collapse.fonollosa_arbitrary_coset_descent
#print axioms AntigravityAE22Collapse.zmod_nonunit_two_prime_dvd
#print axioms AntigravityAE22Collapse.fonollosa_unconditional_two_prime_collapse
