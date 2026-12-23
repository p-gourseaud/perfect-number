module

public import Strategy.Proofs.RadicalRegimeEightThirteenths
public import Strategy.Proofs.ZelinskyAndRoberts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Core Engines for Sub-`8/13` & Ochem–Rao Amplified Radical Bounds (`RadicalRegimeOchemCore`)

Shared foundational lemmas (zero `sorry`, zero `axiom`, zero `native_decide`) powering the
sub-`73/122` outer branches, the `K^A`-preserving inner branches (`C1(r ∤ h)` and `C2`), and
the Ochem–Rao constant amplifications:

1. **Free-`K` Linear-`Ω` Bridge (`bigOmega_linear_imp_K_lower`)**:
   From `2 * omega n + c ≤ bigOmega n` and `P.α = 1`, proves `3 ^ ((c + 1) / 2) ≤ P.m / radical P.m`,
   yielding `3 ^ 26 ≤ K` under Ochem–Rao (2014a, *Math. Comp.*) and `3 ^ 28 ≤ K` under the
   updated Ochem–Rao bound.
2. **Exact `K^A`-Preserving Conversion (`rad_pow_of_p_m_ineq`, `upgrade_rad_pow_with_K`)**:
   Turns `C₀ * P.p ^ (A - B) < D₀ * P.m ^ (2 * B - A)` directly into
   `C₀ * K ^ A * (radical n) ^ A < D₀ * n ^ B` without losing a single power of `K`, and
   amplifies with lower bounds `N₀ ≤ n` and `K₀ ≤ K`.
3. **Universal Square-Part Divisor-Sum Bound (`sigma_div_sq_lt_p_of_sq_dvd_h`)**:
   For any `d ∣ P.m` with `d < P.m` and `s₁ * d ^ 2 ≤ P.s * P.v ^ 2`, proves
   `s₁ * σ 1 (d ^ 2) < P.p` in pure `ℕ`-arithmetic.
4. **General Prime-Power Modular Bridge (`modular_bridge_pow_dvd_h`, Lemma `Aa`)**:
   For `1 ≤ a ≤ 2 * f`, `q ^ 2 + q + 1 = k * p`, `σ(r ^ (2 * f)) = A * q`, and `r ^ a ∣ p + 1`,
   proves the all-positive `ℕ` divisibility
   `r ^ a ∣ A ^ 2 * (k + 1) + A * σ 1 (r ^ (a - 1)) + (σ 1 (r ^ (a - 1))) ^ 2`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Reusable `OddPerfectParams` & `K = m / rad(m)` Helpers -/

theorem m_pos_oc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

theorem n_ge_10_pow_17_oc {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (Nat.lt_of_not_ge hlt) hodd hperf

theorem odd_of_dvd_odd_oc {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

theorem odd_of_mem_m_primeFactors_oc {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_oc hodd hqdvd

theorem alpha_one_basic_eqs_oc {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m; change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]; dsimp only [OddPerfectParams.index]; ring
  exact ⟨hn1, hp1, hm2, hσm⟩

theorem K_mul_rad_eq_p_mul_m_oc {n : ℕ} (P : OddPerfectParams n) :
    (P.m / radical P.m) * radical n = P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hK_eq : (P.m / radical P.m) * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  calc (P.m / radical P.m) * radical n = P.p * ((P.m / radical P.m) * radical P.m) := by
        rw [hrad_eq]; ring
    _ = P.p * P.m := by rw [hK_eq]

theorem K_sq_mul_rad_sq_eq_oc {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    15 ≤ P.m / radical P.m ∧ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 = P.p * n := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_oc P hα1).1
  have hK_rad : (P.m / radical P.m) * radical n = P.p * P.m := K_mul_rad_eq_p_mul_m_oc P
  have hK_eq : (P.m / radical P.m) * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have h15_K : 15 ≤ P.m / radical P.m := by
    have h15m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    conv_rhs at h15m => rw [← hK_eq]
    exact Nat.le_of_mul_le_mul_right h15m hrad_m_pos
  have hsq : (P.m / radical P.m) ^ 2 * (radical n) ^ 2 = P.p * n := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    calc P.p * ((P.m / radical P.m) ^ 2 * (radical n) ^ 2)
        = P.p * ((P.m / radical P.m) * radical n) ^ 2 := by ring
      _ = P.p * (P.p * P.m) ^ 2 := by rw [hK_rad]
      _ = P.p * (P.p * (P.p * P.m ^ 2)) := by ring
      _ = P.p * (P.p * n) := by rw [← hn1]
  exact ⟨h15_K, hsq⟩

/-! ### Block 2 — Free-`K` Lower Bound from Linear `Ω(n) ≥ 2 * ω(n) + c` -/

private theorem three_pow_length_le_prod_of_odd {L : List ℕ}
    (hge3 : ∀ x ∈ L, 3 ≤ x) : 3 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    have ha : 3 ≤ a := hge3 a (by simp)
    have ht : 3 ^ t.length ≤ t.prod := ih fun x hx ↦ hge3 x (by simp [hx])
    exact Nat.mul_le_mul ha ht

/-- **[Free-`K` Linear-`Ω` Bridge]**:
For any odd perfect `n` with `P.α = 1`, if `2 * omega n + c ≤ bigOmega n`, then
`3 ^ ((c + 1) / 2) ≤ P.m / radical P.m`. -/
theorem bigOmega_linear_imp_K_lower
    {n c : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hΩ : 2 * omega n + c ≤ bigOmega n) :
    3 ^ ((c + 1) / 2) ≤ P.m / radical P.m := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hK_mul : K * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm0).1
  have hK_ne0 : K ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hK_mul; exact hm0 hK_mul.symm
  have hK_dvd_n : K ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hK_mul.symm⟩ (by decide)) _
  have hK_odd : Odd K := odd_of_dvd_odd_oc hodd hK_dvd_n
  have hid : bigOmega n = 1 + 2 * omega n - 2 + 2 * bigOmega K := by
    have h := (odd_perfect_bigOmega_identity n hodd hperf P).1
    rwa [hα1] at h
  have hω_ge1 : 1 ≤ omega n := by
    have := (omega_and_radical_eq_of_params n P).2.2.1; omega
  have hΩK_ge : (c + 1) / 2 ≤ bigOmega K := by omega
  have hge3 : ∀ x ∈ K.primeFactorsList, 3 ≤ x := fun x hx ↦ by
    have hx_p : x.Prime := Nat.prime_of_mem_primeFactorsList hx
    have hx_dvd : x ∣ K := Nat.dvd_of_mem_primeFactorsList hx
    have hx_odd : Odd x := odd_of_dvd_odd_oc hK_odd hx_dvd
    have := hx_p.two_le
    have := Nat.odd_iff.mp hx_odd
    omega
  calc 3 ^ ((c + 1) / 2)
      ≤ 3 ^ K.primeFactorsList.length := Nat.pow_le_pow_right (by decide) hΩK_ge
    _ ≤ K.primeFactorsList.prod := three_pow_length_le_prod_of_odd hge3
    _ = K := Nat.prod_primeFactorsList hK_ne0

theorem ochem_rao_2014_imp_K_ge_three_pow_26
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hOR14 : OchemRao2014OmegaLinearStmt) :
    3 ^ 26 ≤ P.m / radical P.m :=
  bigOmega_linear_imp_K_lower hodd hperf P hα1 (hOR14 n hodd hperf)

theorem ochem_rao_updated_imp_K_ge_three_pow_28
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hORUpd : OchemRaoUpdatedLowerBoundStmt) :
    3 ^ 28 ≤ P.m / radical P.m :=
  bigOmega_linear_imp_K_lower hodd hperf P hα1 (hORUpd n hodd hperf).2.2

/-! ### Block 3 — `K^A`-Preserving Conversion & Amplification Lemmas -/

/-- **[Exact `K^A`-Free Conversion]**:
For `P.α = 1`, `B ≤ A ≤ 2 * B`, any pure `(p, m)` inequality
`C₀ * P.p ^ (A - B) < D₀ * P.m ^ (2 * B - A)` immediately yields
`C₀ * (P.m / radical P.m) ^ A * (radical n) ^ A < D₀ * n ^ B`,
preserving ALL `A` powers of `K = P.m / radical P.m` untouched. -/
theorem rad_pow_of_p_m_ineq
    {n A B C₀ D₀ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hBA : B ≤ A) (hA2B : A ≤ 2 * B)
    (hineq : C₀ * P.p ^ (A - B) < D₀ * P.m ^ (2 * B - A)) :
    C₀ * (P.m / radical P.m) ^ A * (radical n) ^ A < D₀ * n ^ B := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_oc P hα1).1
  have hK_rad : (P.m / radical P.m) * radical n = P.p * P.m := K_mul_rad_eq_p_mul_m_oc P
  have hpm_pos : 0 < P.p ^ B * P.m ^ A :=
    Nat.mul_pos (pow_pos P.hp_prime.pos B) (pow_pos (m_pos_oc P) A)
  have hmul := Nat.mul_lt_mul_of_pos_right hineq hpm_pos
  have hL : C₀ * P.p ^ (A - B) * (P.p ^ B * P.m ^ A) =
      C₀ * (P.m / radical P.m) ^ A * (radical n) ^ A := by
    calc C₀ * P.p ^ (A - B) * (P.p ^ B * P.m ^ A)
        = C₀ * ((P.p ^ (A - B) * P.p ^ B) * P.m ^ A) := by ring
      _ = C₀ * (P.p ^ A * P.m ^ A) := by rw [← pow_add, Nat.sub_add_cancel hBA]
      _ = C₀ * (P.p * P.m) ^ A := by rw [← mul_pow]
      _ = C₀ * ((P.m / radical P.m) * radical n) ^ A := by rw [← hK_rad]
      _ = C₀ * (P.m / radical P.m) ^ A * (radical n) ^ A := by rw [mul_pow]; ring
  have hR : D₀ * P.m ^ (2 * B - A) * (P.p ^ B * P.m ^ A) = D₀ * n ^ B := by
    calc D₀ * P.m ^ (2 * B - A) * (P.p ^ B * P.m ^ A)
        = D₀ * (P.p ^ B * (P.m ^ (2 * B - A) * P.m ^ A)) := by ring
      _ = D₀ * (P.p ^ B * P.m ^ (2 * B)) := by rw [← pow_add, Nat.sub_add_cancel hA2B]
      _ = D₀ * (P.p ^ B * (P.m ^ 2) ^ B) := by rw [← pow_mul]
      _ = D₀ * (P.p * P.m ^ 2) ^ B := by rw [← mul_pow]
      _ = D₀ * n ^ B := by rw [← hn1]
  rwa [hL, hR] at hmul

/-- Generic `K`- and `n`-amplification:
from `C_raw * K ^ k_pow * rad(n) ^ b < D_raw * n ^ a`, `N₀ ≤ n`, and `K₀ ≤ K`,
produce `C * rad(n) ^ t < n ^ s`. -/
theorem upgrade_rad_pow_with_K
    {n K a b s t k_pow C_raw D_raw C N₀ K₀ : ℕ}
    (hn : N₀ ≤ n) (hn_pos : 0 < n) (hK : K₀ ≤ K)
    (hraw : C_raw * K ^ k_pow * (radical n) ^ b < D_raw * n ^ a)
    (hD_pos : 0 < D_raw) (hgap : a * t ≤ b * s)
    (hconst : C ^ b * D_raw ^ t ≤ (C_raw * K₀ ^ k_pow) ^ t * N₀ ^ (b * s - a * t))
    (ht_pos : 0 < t := by decide) :
    C * (radical n) ^ t < n ^ s := by
  have hK_pow : C_raw * K₀ ^ k_pow ≤ C_raw * K ^ k_pow :=
    Nat.mul_le_mul_left C_raw (Nat.pow_le_pow_left hK k_pow)
  have hraw' : (C_raw * K₀ ^ k_pow) * (radical n) ^ b < D_raw * n ^ a :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hK_pow) hraw
  have hpow := Nat.pow_lt_pow_left hraw' ht_pos.ne'
  have hN_pow : N₀ ^ (b * s - a * t) ≤ n ^ (b * s - a * t) := Nat.pow_le_pow_left hn _
  have hsplit : b * s - a * t + a * t = b * s := Nat.sub_add_cancel hgap
  have hmul : D_raw ^ t * (C * (radical n) ^ t) ^ b < D_raw ^ t * (n ^ s) ^ b := by
    calc D_raw ^ t * (C * (radical n) ^ t) ^ b
        = (C ^ b * D_raw ^ t) * (radical n) ^ (t * b) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ ((C_raw * K₀ ^ k_pow) ^ t * N₀ ^ (b * s - a * t)) * (radical n) ^ (t * b) :=
          Nat.mul_le_mul_right _ hconst
      _ ≤ ((C_raw * K₀ ^ k_pow) ^ t * n ^ (b * s - a * t)) * (radical n) ^ (t * b) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN_pow)
      _ = n ^ (b * s - a * t) * ((C_raw * K₀ ^ k_pow) * (radical n) ^ b) ^ t := by
          rw [mul_pow (C_raw * K₀ ^ k_pow), ← pow_mul, mul_comm b t]; ring
      _ < n ^ (b * s - a * t) * (D_raw * n ^ a) ^ t :=
          Nat.mul_lt_mul_of_pos_left hpow (pow_pos hn_pos _)
      _ = D_raw ^ t * (n ^ (b * s - a * t) * n ^ (a * t)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ = D_raw ^ t * n ^ (b * s) := by rw [← pow_add, hsplit]
      _ = D_raw ^ t * (n ^ s) ^ b := by rw [← pow_mul, mul_comm s b]
  have _ : 0 < D_raw ^ t := pow_pos hD_pos t
  exact lt_of_pow_lt_pow_left₀ b (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul)

theorem upgrade_rad_pow_of_lower_oc
    {n a b s t C_raw D_raw C N₀ : ℕ}
    (hn : N₀ ≤ n) (hn_pos : 0 < n)
    (hraw : C_raw * (radical n) ^ b < D_raw * n ^ a)
    (hD_pos : 0 < D_raw) (hgap : a * t ≤ b * s)
    (hconst : C ^ b * D_raw ^ t ≤ C_raw ^ t * N₀ ^ (b * s - a * t))
    (ht_pos : 0 < t := by decide) :
    C * (radical n) ^ t < n ^ s := by
  have hraw' : C_raw * 1 ^ 0 * (radical n) ^ b < D_raw * n ^ a := by
    simpa only [pow_zero, mul_one] using hraw
  exact upgrade_rad_pow_with_K (K := 1) (K₀ := 1) (k_pow := 0) hn hn_pos le_rfl hraw' hD_pos hgap
    (by simpa only [pow_zero, mul_one] using hconst) ht_pos

/-! ### Block 4 — Universal Square-Part Divisor-Sum Bound (`s₁ * σ(d²) < p`) -/

/-- Strict monotonicity of the abundancy index `σ(a)/a < σ(b)/b` for any strict divisor
`a ∣ b` with `0 < a < b`. -/
theorem mul_sigma_lt_of_strict_dvd {a b : ℕ} (ha_pos : 0 < a) (hab : a ∣ b) (hlt : a < b) :
    b * σ 1 a < a * σ 1 b := by
  obtain ⟨c, rfl⟩ := hab
  have hc_gt1 : 1 < c := by
    by_contra hle
    have hc1 : c ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl
    · simp at hlt
    · simp at hlt
  have h_inj : ∀ x ∈ a.divisors, c * x ∈ (a * c).divisors := fun x hx ↦ by
    rw [Nat.mem_divisors] at hx ⊢
    exact ⟨by rw [mul_comm c x]; exact mul_dvd_mul hx.1 dvd_rfl,
      mul_ne_zero ha_pos.ne' (by omega)⟩
  have h1_mem : 1 ∈ (a * c).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, mul_ne_zero ha_pos.ne' (by omega)⟩
  have h1_not_img : 1 ∉ a.divisors.image (c * ·) := by
    rw [Finset.mem_image]
    rintro ⟨x, _, hcx⟩
    have hx_ge1 : 1 ≤ x := by
      by_contra hx0
      have : x = 0 := by omega
      rw [this, mul_zero] at hcx; omega
    have : 2 ≤ c * x := by nlinarith
    omega
  have hsub : insert 1 (a.divisors.image (c * ·)) ⊆ (a * c).divisors := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy_img
    · exact h1_mem
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy_img
      exact h_inj x hx
  have hsum_img : ∑ y ∈ a.divisors.image (c * ·), y = c * σ 1 a := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) hxy),
      ← Finset.mul_sum, sigma_one_apply]
  have hσ_gt : c * σ 1 a < σ 1 (a * c) := by
    have hle : ∑ y ∈ insert 1 (a.divisors.image (c * ·)), y ≤ ∑ y ∈ (a * c).divisors, y :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert h1_not_img, hsum_img, ← sigma_one_apply] at hle
    omega
  calc a * c * σ 1 a = a * (c * σ 1 a) := by ring
    _ < a * σ 1 (a * c) := Nat.mul_lt_mul_of_pos_left hσ_gt ha_pos

/-- **[Universal Square-Part Divisor-Sum Bound]**:
For any odd perfect `n` with `P.α = 1`, any `d ∣ P.m` with `0 < d < P.m`, and any `s₁` such that
`s₁ * d ^ 2 ≤ P.s * P.v ^ 2` (for instance `s₁ * d ^ 2 ∣ h = (p + 1) / 2`), we have
`s₁ * σ 1 (d ^ 2) < P.p`. -/
theorem sigma_div_sq_lt_p_of_sq_dvd_h
    {n d s₁ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hd_pos : 0 < d) (hd_dvd : d ∣ P.m) (hd_lt : d < P.m)
    (hs1_le : s₁ * d ^ 2 ≤ P.s * P.v ^ 2) :
    s₁ * σ 1 (d ^ 2) < P.p := by
  obtain ⟨_, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hm_pos : 0 < P.m := m_pos_oc P
  have hd2_dvd : d ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd hd_dvd 2
  have hd2_lt : d ^ 2 < P.m ^ 2 := Nat.pow_lt_pow_left hd_lt (by decide)
  have hstrict : P.m ^ 2 * σ 1 (d ^ 2) < d ^ 2 * σ 1 (P.m ^ 2) :=
    mul_sigma_lt_of_strict_dvd (pow_pos hd_pos 2) hd2_dvd hd2_lt
  have hσm_p1 : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by
    calc (P.p + 1) * σ 1 (P.m ^ 2) = 2 * (P.s * P.v ^ 2) * (P.p * P.index) := by rw [hp1, hσm_eq]
      _ = 2 * P.p * ((P.s * P.v ^ 2) * P.index) := by ring
      _ = 2 * P.p * P.m ^ 2 := by rw [← hm2_eq]
  rcases Nat.eq_zero_or_pos s₁ with rfl | hs1_pos
  · simpa using P.hp_prime.pos
  · have hpos_fac : 0 < (P.p + 1) * P.m ^ 2 :=
      Nat.mul_pos (Nat.succ_pos P.p) (pow_pos hm_pos 2)
    have hmul : (P.p + 1) * P.m ^ 2 * (s₁ * σ 1 (d ^ 2)) < (P.p + 1) * P.m ^ 2 * P.p := by
      calc (P.p + 1) * P.m ^ 2 * (s₁ * σ 1 (d ^ 2))
          = s₁ * (P.p + 1) * (P.m ^ 2 * σ 1 (d ^ 2)) := by ring
        _ < s₁ * (P.p + 1) * (d ^ 2 * σ 1 (P.m ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left hstrict (Nat.mul_pos hs1_pos (Nat.succ_pos P.p))
        _ = (s₁ * d ^ 2) * ((P.p + 1) * σ 1 (P.m ^ 2)) := by ring
        _ = (s₁ * d ^ 2) * (2 * P.p * P.m ^ 2) := by rw [hσm_p1]
        _ ≤ (P.s * P.v ^ 2) * (2 * P.p * P.m ^ 2) :=
            Nat.mul_le_mul_right _ hs1_le
        _ = (2 * (P.s * P.v ^ 2)) * P.p * P.m ^ 2 := by ring
        _ = (P.p + 1) * P.m ^ 2 * P.p := by rw [← hp1]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Block 5 — General Prime-Power Modular Bridge (Lemma `Aa`, All-Positive `ℕ`) -/

/-- Exact splitting of `σ(r ^ (2 * f))` modulo `r ^ a` for `1 ≤ a ≤ 2 * f`:
`σ 1 (r ^ (2 * f)) = σ 1 (r ^ (a - 1)) + r ^ a * R` for an explicit natural number `R`. -/
theorem sigma_prime_pow_split_mod_pow {r f a : ℕ} (hr : r.Prime) (ha1 : 1 ≤ a) (ha2f : a ≤ 2 * f) :
    ∃ R : ℕ, σ 1 (r ^ (2 * f)) = σ 1 (r ^ (a - 1)) + r ^ a * R := by
  rw [sigma_one_prime_pow hr, sigma_one_prime_pow hr]
  have ha_le : a ≤ 2 * f + 1 := by omega
  have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha1
  rw [hsub]
  have hsplit : ∑ i ∈ Finset.range (2 * f + 1), r ^ i =
      (∑ i ∈ Finset.range a, r ^ i) + ∑ i ∈ Finset.range (2 * f + 1 - a), r ^ (a + i) := by
    have h := Finset.sum_range_add (fun i ↦ r ^ i) a (2 * f + 1 - a)
    rwa [Nat.add_sub_cancel' ha_le] at h
  rw [hsplit]
  refine ⟨∑ i ∈ Finset.range (2 * f + 1 - a), r ^ i, ?_⟩
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]

/-- **[Lemma `Aa` — Prime-Power Modular Bridge (`r ^ a ∣ p + 1`)]**:
If `r` is prime, `1 ≤ a ≤ 2 * f`, `q ^ 2 + q + 1 = k * p`, `σ(r ^ (2 * f)) = A * q`,
and `r ^ a ∣ p + 1`, then with `S := σ 1 (r ^ (a - 1))` we have the all-positive `ℕ` divisibility
`r ^ a ∣ A ^ 2 * (k + 1) + A * S + S ^ 2`. -/
theorem modular_bridge_pow_dvd_h
    {p q r f a k A : ℕ} (hr : r.Prime) (ha1 : 1 ≤ a) (ha2f : a ≤ 2 * f)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ (2 * f)) = A * q)
    (hra_p1 : r ^ a ∣ p + 1) :
    r ^ a ∣ A ^ 2 * (k + 1) + A * σ 1 (r ^ (a - 1)) + (σ 1 (r ^ (a - 1))) ^ 2 := by
  obtain ⟨R, hR⟩ := sigma_prime_pow_split_mod_pow hr ha1 ha2f
  set S : ℕ := σ 1 (r ^ (a - 1))
  have hAq : A * q = S + r ^ a * R := by rw [← hA, hR]
  have hid : A ^ 2 * k * (p + 1) =
      r ^ a * (R * (2 * S + r ^ a * R + A)) + (A ^ 2 * (k + 1) + A * S + S ^ 2) := by
    have h1 : A ^ 2 * (k * p) = A ^ 2 * (q ^ 2 + q + 1) := congrArg (A ^ 2 * ·) hk.symm
    have h2 : A ^ 2 * (q ^ 2 + q + 1) = (A * q) ^ 2 + A * (A * q) + A ^ 2 := by ring
    rw [h2, hAq] at h1
    calc A ^ 2 * k * (p + 1) = A ^ 2 * (k * p) + A ^ 2 * k := by ring
      _ = ((S + r ^ a * R) ^ 2 + A * (S + r ^ a * R) + A ^ 2) + A ^ 2 * k := by rw [h1]
      _ = r ^ a * (R * (2 * S + r ^ a * R + A)) + (A ^ 2 * (k + 1) + A * S + S ^ 2) := by ring
  have hL : r ^ a ∣ A ^ 2 * k * (p + 1) := dvd_mul_of_dvd_right hra_p1 _
  have hD : r ^ a ∣ r ^ a * (R * (2 * S + r ^ a * R + A)) := dvd_mul_right _ _
  exact (Nat.dvd_add_right hD).mp (hid ▸ hL)

/-- Specialization of Lemma `Aa` to `a = 2, f = 1` (`t ^ 2 ∣ p + 1`, `t ^ 2 + t + 1 = B * q`):
`t ^ 2 ∣ B ^ 2 * (k + 1) + B + 1 + t * (B + 2)`. -/
theorem modular_bridge_sq_f1_dvd
    {p q t k B : ℕ} (ht : t.Prime)
    (hk : q ^ 2 + q + 1 = k * p) (hB : t ^ 2 + t + 1 = B * q)
    (ht2_p1 : t ^ 2 ∣ p + 1) :
    t ^ 2 ∣ B ^ 2 * (k + 1) + B + 1 + t * (B + 2) := by
  have hσ2 : σ 1 (t ^ (2 * 1)) = B * q := by
    rw [mul_one, sigma_one_prime_pow ht]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    linarith
  have hσ1 : σ 1 (t ^ (2 - 1)) = t + 1 := by
    rw [show 2 - 1 = 1 by decide, sigma_one_prime_pow ht]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hraw := modular_bridge_pow_dvd_h ht (a := 2) (f := 1) (by decide) (by decide) hk hσ2 ht2_p1
  rw [hσ1] at hraw
  have hid : B ^ 2 * (k + 1) + B * (t + 1) + (t + 1) ^ 2 =
      t ^ 2 + (B ^ 2 * (k + 1) + B + 1 + t * (B + 2)) := by ring
  rw [hid] at hraw
  exact (Nat.dvd_add_right (dvd_refl (t ^ 2))).mp hraw

/-! ### Block 6 — Lemma `Aa` All-Positive Bound, Lemma `A2` (`t^2 ∤ h`), and Lemma `D` (`C2` Square Reciprocity) -/

/-- **[Lemma `Aa` — Unified All-Positive Bound (`1 ≤ a ≤ 2 * f + 1`)]**:
From `(r - 1) * σ(r ^ (2 * f)) = r ^ (2 * f + 1) - 1`, `q ^ 2 + q + 1 = k * p`, and `r ^ a ∣ p + 1`,
proves `r ^ a * k * p * q ^ 2 < (k + 1) * (q ^ 2 + q + 1) * r ^ (4 * f + 2)` (so `p ≪ r ^ (4 * f + 2 - a)`),
with zero `a`-case split. -/
theorem modular_bridge_pow_dvd_h_bound
    {p q r f a k A : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (_ha1 : 1 ≤ a) (ha2f : a ≤ 2 * f + 1)
    (hq_pos : 0 < q) (hk_pos : 0 < k) (hA_pos : 0 < A)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ (2 * f)) = A * q)
    (hra_p1 : r ^ a ∣ p + 1) :
    r ^ a * k * p * q ^ 2 < (k + 1) * (q ^ 2 + q + 1) * r ^ (4 * f + 2) := by
  have hgeom : 1 + (r - 1) * (A * q) = r ^ (2 * f + 1) := by
    rw [← hA]; exact one_add_pred_mul_sigma_one_prime_pow hr (2 * f)
  set X : ℕ := (r - 1) * A
  set R : ℕ := r ^ (2 * f + 1)
  have hX2 : 2 ≤ X := by
    have hr2 : 2 ≤ r - 1 := by omega
    calc 2 = 2 * 1 := by decide
      _ ≤ (r - 1) * A := Nat.mul_le_mul hr2 hA_pos
  have hXq_eq : X * q + 1 = R := by
    change (r - 1) * A * q + 1 = R
    rw [add_comm, mul_assoc]
    exact hgeom
  have hR2 : 2 ≤ R := by
    have : 2 * 1 ≤ X * q := Nat.mul_le_mul hX2 hq_pos
    omega
  have hid : X ^ 2 * k * (p + 1) =
      R * (R + X - 2) + (X ^ 2 * k + (X - 1) ^ 2 + X) := by
    have h1 : X ^ 2 * (k * p) = (X * q) ^ 2 + X * (X * q) + X ^ 2 := by
      rw [← hk]; ring
    have h1z : (X : ℤ) ^ 2 * (k : ℤ) * ((p : ℤ) + 1) =
        ((X : ℤ) * (q : ℤ)) ^ 2 + (X : ℤ) * ((X : ℤ) * (q : ℤ)) + (X : ℤ) ^ 2 * ((k : ℤ) + 1) := by
      have : (X : ℤ) ^ 2 * ((k : ℤ) * (p : ℤ)) =
          ((X : ℤ) * (q : ℤ)) ^ 2 + (X : ℤ) * ((X : ℤ) * (q : ℤ)) + (X : ℤ) ^ 2 := by
        exact_mod_cast h1
      linarith
    have hXq_z : (X : ℤ) * (q : ℤ) = (R : ℤ) - 1 := by
      have : (X : ℤ) * (q : ℤ) + 1 = (R : ℤ) := by exact_mod_cast hXq_eq
      linarith
    zify [show 2 ≤ R + X by omega, show 1 ≤ X by omega]
    rw [h1z, hXq_z]; ring
  have hra_R : r ^ a ∣ R := pow_dvd_pow r ha2f
  have hra_rem : r ^ a ∣ X ^ 2 * k + (X - 1) ^ 2 + X := by
    have hL : r ^ a ∣ X ^ 2 * k * (p + 1) := dvd_mul_of_dvd_right hra_p1 _
    have hT : r ^ a ∣ R * (R + X - 2) := dvd_mul_of_dvd_left hra_R _
    exact (Nat.dvd_add_right hT).mp (hid ▸ hL)
  have hrem_pos : 0 < X ^ 2 * k + (X - 1) ^ 2 + X := by omega
  have hra_le : r ^ a ≤ X ^ 2 * k + (X - 1) ^ 2 + X := Nat.le_of_dvd hrem_pos hra_rem
  have hrem_lt : X ^ 2 * k + (X - 1) ^ 2 + X < X ^ 2 * (k + 1) := by
    have hsub : (X - 1) ^ 2 + X < X ^ 2 := by
      zify [show 1 ≤ X by omega]; nlinarith
    nlinarith
  have hra_lt : r ^ a < X ^ 2 * (k + 1) := lt_of_le_of_lt hra_le hrem_lt
  have hXq_lt : X * q < R := by omega
  have hXq2_lt : X ^ 2 * q ^ 2 < r ^ (4 * f + 2) := by
    calc X ^ 2 * q ^ 2 = (X * q) ^ 2 := by ring
      _ < R ^ 2 := Nat.pow_lt_pow_left hXq_lt (by decide)
      _ = r ^ (4 * f + 2) := by
        change (r ^ (2 * f + 1)) ^ 2 = r ^ (4 * f + 2)
        rw [← pow_mul, show (2 * f + 1) * 2 = 4 * f + 2 by ring]
  have hp_pos : 0 < p := by
    by_contra hp0
    have : p = 0 := by omega
    rw [this, mul_zero] at hk; nlinarith
  have hkpq_pos : 0 < k * p * q ^ 2 := Nat.mul_pos (Nat.mul_pos hk_pos hp_pos) (pow_pos hq_pos 2)
  calc r ^ a * k * p * q ^ 2 = r ^ a * (k * p * q ^ 2) := by ring
    _ < (X ^ 2 * (k + 1)) * (k * p * q ^ 2) := Nat.mul_lt_mul_of_pos_right hra_lt hkpq_pos
    _ = (k + 1) * (k * p) * (X ^ 2 * q ^ 2) := by ring
    _ = (k + 1) * (q ^ 2 + q + 1) * (X ^ 2 * q ^ 2) := by rw [← hk]
    _ ≤ (k + 1) * (q ^ 2 + q + 1) * r ^ (4 * f + 2) :=
        Nat.mul_le_mul_left _ (le_of_lt hXq2_lt)

/-- **[Lemma `A2` — Total Annihilation of `t ^ 2 ∣ h` (ZERO Exceptions, ALL `q % 3 = 1`)]**:
For primes `p ≡ 1 [MOD 4]`, `q ≡ 1 [MOD 3]`, and `t ≥ 5` satisfying `q ^ 2 + q + 1 = k * p`
and `t ^ 2 + t + 1 = B * q`, we can NEVER have `2 * t ^ 2 ∣ p + 1`. -/
theorem lemma_A2_sq_not_dvd_h
    {p q t k B : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq3 : q % 3 = 1)
    (ht : t.Prime) (ht5 : 5 ≤ t)
    (hk : q ^ 2 + q + 1 = k * p) (hB : t ^ 2 + t + 1 = B * q)
    (ht2_h : 2 * t ^ 2 ∣ p + 1) : False := by
  obtain ⟨lam, hlam_eq⟩ := ht2_h
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hq7 : 7 ≤ q := by
    have := hq.two_le
    have : q ≠ 4 := fun h ↦ by rw [h] at hq; norm_num at hq
    omega
  have hp_mod3 : p % 3 = 1 := by
    have hp_ne3 : p ≠ 3 := by omega
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have h3not : ¬ (3 ∣ p) := fun h ↦ hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      omega
    rcases hmod with h1 | h2
    · exact h1
    · exfalso
      exact not_dvd_phi3_of_prime_mod_three_eq_two_v4 hp h2 q ⟨k, by linarith⟩
  have ht_odd : Odd t := by
    rcases Nat.even_or_odd t with hev | hod
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp (even_iff_two_dvd.mp hev)
      omega
    · exact hod
  have ht_mod3 : t % 3 = 1 ∨ t % 3 = 2 := by
    have ht_ne3 : t ≠ 3 := by omega
    have h3not : ¬ (3 ∣ t) := fun h ↦ ht_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h).symm
    omega
  have hlam_odd : Odd lam := by
    obtain ⟨u, rfl⟩ := ht_odd
    rcases Nat.even_or_odd lam with ⟨r, rfl⟩ | hod
    · exfalso
      have h1 : (p + 1) % 4 = 2 := by omega
      have h2 : 2 * (2 * u + 1) ^ 2 * (r + r) = 4 * ((2 * u + 1) ^ 2 * r) := by ring
      rw [hlam_eq, h2] at h1
      omega
    · exact hod
  have hlam_mod3 : lam % 3 = 1 := by
    have h1 : (p + 1) % 3 = 2 := by omega
    have ht2_m3 : t ^ 2 % 3 = 1 := by
      rcases ht_mod3 with h | h <;> (rw [sq, Nat.mul_mod, h])
    have h2 : (2 * t ^ 2 * lam) % 3 = (2 * lam) % 3 := by
      rw [Nat.mul_mod, Nat.mul_mod 2, ht2_m3]; norm_num
    rw [hlam_eq, h2] at h1
    omega
  have hlam_cases : lam = 1 ∨ 7 ≤ lam := by
    obtain ⟨r, hr⟩ := hlam_odd
    omega
  have h3_dvd_k : 3 ∣ k := by
    have h3q : 3 ∣ q ^ 2 + q + 1 := by
      have : (q ^ 2 + q + 1) % 3 = 0 := by
        rw [Nat.add_mod, Nat.add_mod (q ^ 2), sq, Nat.mul_mod, hq3]
      exact Nat.dvd_of_mod_eq_zero this
    rw [hk] at h3q
    rcases Nat.prime_three.dvd_mul.mp h3q with h3k | h3p
    · exact h3k
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p; omega
  have hk_odd : Odd k := by
    have hq_odd : Odd q := by
      rcases Nat.even_or_odd q with hev | hod
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (even_iff_two_dvd.mp hev); omega
      · exact hod
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨u, rfl⟩ := hq_odd; exact ⟨2 * u ^ 2 + 3 * u + 1, by ring⟩
    exact odd_of_dvd_odd_oc hquad_odd ⟨p, by rw [hk]⟩
  have hk_cases : k = 3 ∨ 9 ≤ k := by
    obtain ⟨u, hu⟩ := h3_dvd_k
    obtain ⟨v, hv⟩ := hk_odd
    have hk_pos : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, zero_mul] at hk; nlinarith
    omega
  have ht2_p1 : t ^ 2 ∣ p + 1 := dvd_trans (dvd_mul_left (t ^ 2) 2) ⟨lam, hlam_eq⟩
  have hdiv : t ^ 2 ∣ B ^ 2 * (k + 1) + B + 1 + t * (B + 2) :=
    modular_bridge_sq_f1_dvd ht hk hB ht2_p1
  set N₂ : ℕ := B ^ 2 * (k + 1) + B * (t + 1) + (2 * t + 1)
  have hN₂_eq : N₂ = B ^ 2 * (k + 1) + B + 1 + t * (B + 2) := by dsimp only [N₂]; ring
  have ht2_le_N₂ : t ^ 2 ≤ N₂ := Nat.le_of_dvd (by dsimp only [N₂]; omega) (hN₂_eq ▸ hdiv)
  rcases hlam_cases with rfl | hlam7
  · -- Case `lam = 1`: `p + 1 = 2 * t^2`
    have hp_eq : p + 1 = 2 * t ^ 2 := by rw [hlam_eq, mul_one]
    rcases hk_cases with rfl | hk9
    · -- Subcase `lam = 1, k = 3`: `6 * t^2 = q^2 + q + 4` => `q ∣ 3 * t + 5`, contradiction!
      have h6t2 : 6 * t ^ 2 = q ^ 2 + q + 4 := by omega
      have hq_dvd_6t : q ∣ 6 * t + 10 := by
        have hid : 6 * (t ^ 2 + t + 1) = q * (q + 1) + (6 * t + 10) := by linarith
        exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp (hid ▸ dvd_mul_of_dvd_right ⟨B, by linarith⟩ 6)
      have hq_odd : Odd q := by
        rcases Nat.even_or_odd q with hev | hod
        · exfalso
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (even_iff_two_dvd.mp hev); omega
        · exact hod
      have hq_dvd_3t5 : q ∣ 3 * t + 5 := by
        have h2 : 6 * t + 10 = 2 * (3 * t + 5) := by ring
        rw [h2] at hq_dvd_6t
        exact hq_odd.coprime_two_right.dvd_of_dvd_mul_left hq_dvd_6t
      obtain ⟨c, hc⟩ := hq_dvd_3t5
      have hc_pos : 1 ≤ c := by
        by_contra h0; have hc0 : c = 0 := by omega
        rw [hc0, mul_zero] at hc; omega
      rcases Nat.eq_or_lt_of_le hc_pos with rfl | hc2
      · -- `q = 3 * t + 5` => `6 * t^2 = 9*t^2 + 33*t + 34`, impossible!
        have : q = 3 * t + 5 := by linarith
        rw [this] at h6t2; nlinarith
      · -- `2 * q ≤ 3 * t + 5` => `24*t^2 = 4*q^2 + 4*q + 16 ≤ 9*t^2 + 36*t + 51`, impossible for `t ≥ 5`!
        have h2q_le : 2 * q ≤ 3 * t + 5 := by nlinarith
        have h4q2 : 4 * q ^ 2 ≤ (3 * t + 5) ^ 2 := by nlinarith
        nlinarith
    · -- Subcase `lam = 1, 9 ≤ k`: `4 * t < q`, finite check on `t ≤ 22`, then `1000 * N₂ < 1000 * t^2`!
      have h4t_lt_q : 4 * t < q := by
        by_contra hle
        have hq_le : q ≤ 4 * t := by omega
        have h1 : q ^ 2 + q + 1 ≤ 16 * t ^ 2 + 4 * t + 1 := by nlinarith
        have h2 : 9 * (2 * t ^ 2 - 1) ≤ q ^ 2 + q + 1 := by
          have : 9 * p ≤ k * p := Nat.mul_le_mul_right p hk9
          omega
        nlinarith
      by_cases ht23 : 23 ≤ t
      · have hq93 : 93 ≤ q := by omega
        have h529_t : 529 * (t ^ 2 + t + 1) ≤ 553 * t ^ 2 := by nlinarith
        have h8649_q : 8649 * (q ^ 2 + q + 1) ≤ 8743 * q ^ 2 := by nlinarith
        have h529_p : 1057 * t ^ 2 ≤ 529 * p := by nlinarith
        have hk1 : 9 * (k + 1) ≤ 10 * k := by omega
        have hterm1 : 1000 * (B ^ 2 * (k + 1)) ≤ 615 * t ^ 2 := by
          have hA : 9 * 529 * 8649 * 1057 * t ^ 2 * (B ^ 2 * (k + 1)) ≤
              10 * 553 ^ 2 * 8743 * t ^ 4 := by
            have hkp : 8649 * 1057 * t ^ 2 * (k * B ^ 2) ≤ 529 * 8743 * (t ^ 2 + t + 1) ^ 2 := by
              calc 8649 * 1057 * t ^ 2 * (k * B ^ 2)
                  = 8649 * (1057 * t ^ 2) * k * B ^ 2 := by ring
                _ ≤ 8649 * (529 * p) * k * B ^ 2 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8649 h529_p))
                _ = 529 * (8649 * (k * p)) * B ^ 2 := by ring
                _ = 529 * (8649 * (q ^ 2 + q + 1)) * B ^ 2 := by rw [← hk]
                _ ≤ 529 * (8743 * q ^ 2) * B ^ 2 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 529 h8649_q)
                _ = 529 * 8743 * (B * q) ^ 2 := by ring
                _ = 529 * 8743 * (t ^ 2 + t + 1) ^ 2 := by rw [← hB]
            calc 9 * 529 * 8649 * 1057 * t ^ 2 * (B ^ 2 * (k + 1))
                = 529 * (9 * (k + 1)) * (8649 * 1057 * t ^ 2 * B ^ 2) := by ring
              _ ≤ 529 * (10 * k) * (8649 * 1057 * t ^ 2 * B ^ 2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 529 hk1)
              _ = 10 * 529 * (8649 * 1057 * t ^ 2 * (k * B ^ 2)) := by ring
              _ ≤ 10 * 529 * (529 * 8743 * (t ^ 2 + t + 1) ^ 2) := Nat.mul_le_mul_left _ hkp
              _ = 10 * 8743 * (529 * (t ^ 2 + t + 1)) ^ 2 := by ring
              _ ≤ 10 * 8743 * (553 * t ^ 2) ^ 2 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h529_t 2)
              _ = 10 * 553 ^ 2 * 8743 * t ^ 4 := by ring
          have hcoef : 1000 * (10 * 553 ^ 2 * 8743) ≤ 615 * (9 * 529 * 8649 * 1057) := by norm_num
          have hmul : (9 * 529 * 8649 * 1057 * t ^ 2) * (1000 * (B ^ 2 * (k + 1))) ≤
              (9 * 529 * 8649 * 1057 * t ^ 2) * (615 * t ^ 2) := by
            calc (9 * 529 * 8649 * 1057 * t ^ 2) * (1000 * (B ^ 2 * (k + 1)))
                = 1000 * (9 * 529 * 8649 * 1057 * t ^ 2 * (B ^ 2 * (k + 1))) := by ring
              _ ≤ 1000 * (10 * 553 ^ 2 * 8743 * t ^ 4) := Nat.mul_le_mul_left 1000 hA
              _ = (1000 * (10 * 553 ^ 2 * 8743)) * t ^ 4 := by ring
              _ ≤ (615 * (9 * 529 * 8649 * 1057)) * t ^ 4 := Nat.mul_le_mul_right _ hcoef
              _ = (9 * 529 * 8649 * 1057 * t ^ 2) * (615 * t ^ 2) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        have hterm2 : 1000 * (B * (t + 1)) < 273 * t ^ 2 := by
          have hB_lt : 4 * 529 * B < 553 * t := by
            have h1 : 4 * 529 * t * B < 529 * (t ^ 2 + t + 1) := by
              calc 4 * 529 * t * B = 529 * (B * (4 * t)) := by ring
                _ < 529 * (B * q) := by
                    have hB_pos : 0 < B := by
                      by_contra h0; have hB0 : B = 0 := by omega
                      rw [hB0, zero_mul] at hB; nlinarith
                    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h4t_lt_q hB_pos) (by decide)
                _ = 529 * (t ^ 2 + t + 1) := by rw [← hB]
            have h2 : t * (4 * 529 * B) < t * (553 * t) := by
              calc t * (4 * 529 * B) = 4 * 529 * t * B := by ring
                _ < 529 * (t ^ 2 + t + 1) := h1
                _ ≤ 553 * t ^ 2 := h529_t
                _ = t * (553 * t) := by ring
            exact Nat.lt_of_mul_lt_mul_left h2
          have ht1 : 23 * (t + 1) ≤ 24 * t := by omega
          have hmul : (4 * 529 * 23) * (1000 * (B * (t + 1))) < (4 * 529 * 23) * (273 * t ^ 2) := by
            have h1 : (4 * 529 * B) * (23 * (t + 1)) < (553 * t) * (24 * t) :=
              Nat.mul_lt_mul_of_lt_of_le' hB_lt ht1 (by positivity)
            have hcoef : 1000 * (553 * 24) ≤ 273 * (4 * 529 * 23) := by norm_num
            calc (4 * 529 * 23) * (1000 * (B * (t + 1)))
                = 1000 * ((4 * 529 * B) * (23 * (t + 1))) := by ring
              _ < 1000 * ((553 * t) * (24 * t)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
              _ = (1000 * (553 * 24)) * t ^ 2 := by ring
              _ ≤ (273 * (4 * 529 * 23)) * t ^ 2 := Nat.mul_le_mul_right _ hcoef
              _ = (4 * 529 * 23) * (273 * t ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hterm3 : 1000 * (2 * t + 1) ≤ 89 * t ^ 2 := by nlinarith only [ht23]
        have hN₂_lt : 1000 * N₂ < 1000 * t ^ 2 := by dsimp only [N₂]; omega
        omega
      · -- Finite primes `t ∈ {5, 7, 11, 13, 17, 19}`
        have ht_cases : t = 5 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 17 ∨ t = 19 := by
          obtain ⟨u, hu⟩ := ht_odd
          omega
        rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · have : p = 49 := by omega
          rw [this] at hp; norm_num at hp
        · have hq_dvd : q ∣ 3 * 19 := ⟨B, by linarith⟩
          rcases hq.dvd_mul.mp hq_dvd with hq3' | hq19'
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3'; omega
          · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp hq19'; omega
        · have hq_dvd : q ∣ 7 * 19 := ⟨B, by linarith⟩
          rcases hq.dvd_mul.mp hq_dvd with hq7' | hq19'
          · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp hq7'; omega
          · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp hq19'; omega
        · have hp337 : p = 337 := by omega
          have hq_dvd : q ∣ 3 * 61 := ⟨B, by linarith⟩
          rcases hq.dvd_mul.mp hq_dvd with hq3' | hq61'
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3'; omega
          · have hq61 : q = 61 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61)).mp hq61'
            rw [hp337, hq61] at hk; omega
        · have hp577 : p = 577 := by omega
          have hq307 : q = 307 :=
            (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 307)).mp ⟨B, by linarith⟩
          rw [hp577, hq307] at hk; omega
        · have : p = 721 := by omega
          rw [this] at hp; norm_num at hp
  · -- Case `7 ≤ lam` (ALL `5 ≤ t`): `6 * t < q`, `31 ≤ q`, `100 * N₂ < 85 * t^2 < 100 * t^2`!
    have hp_ge : 14 * t ^ 2 ≤ p + 1 := by
      calc 14 * t ^ 2 = 2 * t ^ 2 * 7 := by ring
        _ ≤ 2 * t ^ 2 * lam := Nat.mul_le_mul_left _ hlam7
        _ = p + 1 := hlam_eq.symm
    have hk3 : 3 ≤ k := by omega
    have h6t_lt_q : 6 * t < q := by
      by_contra hle
      have hq_le : q ≤ 6 * t := by omega
      have h1 : q ^ 2 + q + 1 ≤ 36 * t ^ 2 + 6 * t + 1 := by nlinarith only [hq_le]
      have h2 : 42 * t ^ 2 ≤ q ^ 2 + q + 4 := by
        have h3p : 3 * p ≤ k * p := Nat.mul_le_mul_right p hk3
        omega
      nlinarith only [h1, h2, ht5]
    have hq31 : 31 ≤ q := by omega
    have h25_t : 25 * (t ^ 2 + t + 1) ≤ 31 * t ^ 2 := by nlinarith only [ht5]
    have h961_q : 961 * (q ^ 2 + q + 1) ≤ 993 * q ^ 2 := by nlinarith only [hq31]
    have h25_p : 349 * t ^ 2 ≤ 25 * p := by nlinarith only [hp_ge, ht5]
    have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
    have hterm1 : 100 * (B ^ 2 * (k + 1)) ≤ 16 * t ^ 2 := by
      have hA : 3 * 25 * 961 * 349 * t ^ 2 * (B ^ 2 * (k + 1)) ≤
          4 * 31 ^ 2 * 993 * t ^ 4 := by
        have hkp : 961 * 349 * t ^ 2 * (k * B ^ 2) ≤ 25 * 993 * (t ^ 2 + t + 1) ^ 2 := by
          calc 961 * 349 * t ^ 2 * (k * B ^ 2)
              = 961 * (349 * t ^ 2) * k * B ^ 2 := by ring
            _ ≤ 961 * (25 * p) * k * B ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 961 h25_p))
            _ = 25 * (961 * (k * p)) * B ^ 2 := by ring
            _ = 25 * (961 * (q ^ 2 + q + 1)) * B ^ 2 := by rw [← hk]
            _ ≤ 25 * (993 * q ^ 2) * B ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 h961_q)
            _ = 25 * 993 * (B * q) ^ 2 := by ring
            _ = 25 * 993 * (t ^ 2 + t + 1) ^ 2 := by rw [← hB]
        calc 3 * 25 * 961 * 349 * t ^ 2 * (B ^ 2 * (k + 1))
            = 25 * (3 * (k + 1)) * (961 * 349 * t ^ 2 * B ^ 2) := by ring
          _ ≤ 25 * (4 * k) * (961 * 349 * t ^ 2 * B ^ 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 hk1)
          _ = 4 * 25 * (961 * 349 * t ^ 2 * (k * B ^ 2)) := by ring
          _ ≤ 4 * 25 * (25 * 993 * (t ^ 2 + t + 1) ^ 2) := Nat.mul_le_mul_left _ hkp
          _ = 4 * 993 * (25 * (t ^ 2 + t + 1)) ^ 2 := by ring
          _ ≤ 4 * 993 * (31 * t ^ 2) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h25_t 2)
          _ = 4 * 31 ^ 2 * 993 * t ^ 4 := by ring
      have hcoef : 100 * (4 * 31 ^ 2 * 993) ≤ 16 * (3 * 25 * 961 * 349) := by norm_num
      have hmul : (3 * 25 * 961 * 349 * t ^ 2) * (100 * (B ^ 2 * (k + 1))) ≤
          (3 * 25 * 961 * 349 * t ^ 2) * (16 * t ^ 2) := by
        calc (3 * 25 * 961 * 349 * t ^ 2) * (100 * (B ^ 2 * (k + 1)))
            = 100 * (3 * 25 * 961 * 349 * t ^ 2 * (B ^ 2 * (k + 1))) := by ring
          _ ≤ 100 * (4 * 31 ^ 2 * 993 * t ^ 4) := Nat.mul_le_mul_left 100 hA
          _ = (100 * (4 * 31 ^ 2 * 993)) * t ^ 4 := by ring
          _ ≤ (16 * (3 * 25 * 961 * 349)) * t ^ 4 := Nat.mul_le_mul_right _ hcoef
          _ = (3 * 25 * 961 * 349 * t ^ 2) * (16 * t ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hterm2 : 100 * (B * (t + 1)) < 25 * t ^ 2 := by
      have hB_lt : 150 * B < 31 * t := by
        have h1 : 150 * t * B < 25 * (t ^ 2 + t + 1) := by
          calc 150 * t * B = 25 * (B * (6 * t)) := by ring
            _ < 25 * (B * q) := by
                have hB_pos : 0 < B := by
                  by_contra h0; have hB0 : B = 0 := by omega
                  rw [hB0, zero_mul] at hB; nlinarith
                exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h6t_lt_q hB_pos) (by decide)
            _ = 25 * (t ^ 2 + t + 1) := by rw [← hB]
        have h2 : t * (150 * B) < t * (31 * t) := by
          calc t * (150 * B) = 150 * t * B := by ring
            _ < 25 * (t ^ 2 + t + 1) := h1
            _ ≤ 31 * t ^ 2 := h25_t
            _ = t * (31 * t) := by ring
        exact Nat.lt_of_mul_lt_mul_left h2
      have ht1 : 5 * (t + 1) ≤ 6 * t := by omega
      have hmul : (150 * 5) * (100 * (B * (t + 1))) < (150 * 5) * (25 * t ^ 2) := by
        have h1 : (150 * B) * (5 * (t + 1)) < (31 * t) * (6 * t) :=
          Nat.mul_lt_mul_of_lt_of_le' hB_lt ht1 (by positivity)
        have hcoef : 100 * (31 * 6) ≤ 25 * (150 * 5) := by norm_num
        calc (150 * 5) * (100 * (B * (t + 1)))
            = 100 * ((150 * B) * (5 * (t + 1))) := by ring
          _ < 100 * ((31 * t) * (6 * t)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ = (100 * (31 * 6)) * t ^ 2 := by ring
          _ ≤ (25 * (150 * 5)) * t ^ 2 := Nat.mul_le_mul_right _ hcoef
          _ = (150 * 5) * (25 * t ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hterm3 : 100 * (2 * t + 1) ≤ 44 * t ^ 2 := by nlinarith only [ht5]
    have hN₂_lt : 100 * N₂ < 100 * t ^ 2 := by dsimp only [N₂]; omega
    omega

/-- Specialization of Lemma `Aa` (`modular_bridge_pow_dvd_h`) to `a = 2, f ≥ 1`:
`r ^ 2 ∣ A ^ 2 * (k + 1) + A * (r + 1) + (2 * r + 1)`. -/
theorem modular_bridge_a2_dvd
    {p q r f k A : ℕ} (hr : r.Prime) (hf1 : 1 ≤ f)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ (2 * f)) = A * q)
    (hr2_p1 : r ^ 2 ∣ p + 1) :
    r ^ 2 ∣ A ^ 2 * (k + 1) + A * (r + 1) + (2 * r + 1) := by
  have hraw := modular_bridge_pow_dvd_h hr (a := 2) (f := f) (by decide) (by omega) hk hA hr2_p1
  have hσ1 : σ 1 (r ^ (2 - 1)) = r + 1 := by
    rw [show 2 - 1 = 1 by decide, sigma_one_prime_pow hr]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  rw [hσ1] at hraw
  have hid : A ^ 2 * (k + 1) + A * (r + 1) + (r + 1) ^ 2 =
      r ^ 2 + (A ^ 2 * (k + 1) + A * (r + 1) + (2 * r + 1)) := by ring
  rw [hid] at hraw
  exact (Nat.dvd_add_right (dvd_refl (r ^ 2))).mp hraw

/-- **[Lemma `Aa` — Corollary `a = 1`, `r ≥ 5`]**:
`r ∣ p + 1`, `q^2 + q + 1 = k * p` (`k ≥ 3`, `q ≥ 19`), `σ(r^(2*f)) = A * q` (`r ≥ 5`, `f ≥ 1`)
implies `2 * p < 7 * r ^ (4 * f - 1)`. -/
theorem modular_bridge_a1_r5
    {p q r f k A : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (hf1 : 1 ≤ f)
    (hq19 : 19 ≤ q) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ (2 * f)) = A * q)
    (hr_p1 : r ∣ p + 1) :
    2 * p < 7 * r ^ (4 * f - 1) := by
  have hdiv : r ∣ A ^ 2 * (k + 1) + A + 1 := modular_bridge_dvd_of_dvd_h hr hk hA hr_p1
  have hA_pos : 1 ≤ A := by
    by_contra h0; have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hA
    have : 0 < σ 1 (r ^ (2 * f)) := by
      rw [sigma_one_prime_pow hr]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    omega
  have hr_le : r ≤ 2 * A ^ 2 * k := by
    have hle : r ≤ A ^ 2 * (k + 1) + A + 1 := Nat.le_of_dvd (by positivity) hdiv
    nlinarith
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr (2 * f)
  have h4Aq : 4 * (A * q) < 5 * r ^ (2 * f) := by
    have hpred : (r - 1) * (A * q) < r * r ^ (2 * f) := by rw [hA, pow_succ'] at hgeom; omega
    have hcr : 4 * r ≤ 5 * (r - 1) := by omega
    have hmul : (r - 1) * (4 * (A * q)) < (r - 1) * (5 * r ^ (2 * f)) := by
      calc (r - 1) * (4 * (A * q)) = 4 * ((r - 1) * (A * q)) := by ring
        _ < 4 * (r * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (4 * r) * r ^ (2 * f) := by ring
        _ ≤ (5 * (r - 1)) * r ^ (2 * f) := Nat.mul_le_mul_right _ hcr
        _ = (r - 1) * (5 * r ^ (2 * f)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h361_q : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith
  have hpow_split : r * r ^ (4 * f - 1) = r ^ (4 * f) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hmul : (16 * 361 * q ^ 2 * r) * (2 * p) < (16 * 361 * q ^ 2 * r) * (7 * r ^ (4 * f - 1)) := by
    have h1 : (4 * (A * q)) ^ 2 < (5 * r ^ (2 * f)) ^ 2 := Nat.pow_lt_pow_left h4Aq (by decide)
    have h2 : (4 * (A * q)) ^ 2 * (361 * (k * p)) < (5 * r ^ (2 * f)) ^ 2 * (381 * q ^ 2) :=
      Nat.mul_lt_mul_of_lt_of_le' h1 h361_q (by rw [← hk]; positivity)
    have hr4f : (r ^ (2 * f)) ^ 2 = r ^ (4 * f) := by rw [← pow_mul, show 2 * f * 2 = 4 * f by ring]
    calc (16 * 361 * q ^ 2 * r) * (2 * p)
        = 16 * 361 * q ^ 2 * (2 * p) * r := by ring
      _ ≤ 16 * 361 * q ^ 2 * (2 * p) * (2 * A ^ 2 * k) := Nat.mul_le_mul_left _ hr_le
      _ = 4 * ((4 * (A * q)) ^ 2 * (361 * (k * p))) := by ring
      _ < 4 * ((5 * r ^ (2 * f)) ^ 2 * (381 * q ^ 2)) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
      _ = 38100 * q ^ 2 * (r ^ (2 * f)) ^ 2 := by ring
      _ = 38100 * q ^ 2 * r ^ (4 * f) := by rw [hr4f]
      _ < 40432 * q ^ 2 * r ^ (4 * f) := by
          have : 0 < q ^ 2 * r ^ (4 * f) := by positivity
          nlinarith
      _ = (16 * 361 * q ^ 2) * (7 * (r * r ^ (4 * f - 1))) := by rw [hpow_split]; ring
      _ = (16 * 361 * q ^ 2 * r) * (7 * r ^ (4 * f - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Lemma `Aa` — Corollary `a = 2, f = 2`, `r ≥ 13`]**:
Under `r ^ 2 ∣ p + 1`, `q^2 + q + 1 = k * p` (`k ≥ 3`, `q ≥ 19`, `361 * p ≤ 127 * q^2`),
and `σ(r^4) = A * q` (`r ≥ 13`), we have `4 * p < 15 * r ^ 6`. -/
theorem modular_bridge_a2_f2_bound
    {p q r k A : ℕ} (hr : r.Prime) (hr13 : 13 ≤ r) (hq19 : 19 ≤ q) (hk3 : 3 ≤ k)
    (h361p : 361 * p ≤ 127 * q ^ 2)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ 4) = A * q)
    (hr2_p1 : r ^ 2 ∣ p + 1) :
    4 * p < 15 * r ^ 6 := by
  have hdiv := modular_bridge_a2_dvd hr (f := 2) (by decide) hk hA hr2_p1
  have hr2_le : r ^ 2 ≤ A ^ 2 * (k + 1) + A * (r + 1) + (2 * r + 1) :=
    Nat.le_of_dvd (by positivity) hdiv
  have h2r1 : 169 * (2 * r + 1) ≤ 27 * r ^ 2 := by nlinarith
  have h142 : 142 * r ^ 2 ≤ 169 * A ^ 2 * (k + 1) + 169 * A * (r + 1) := by nlinarith
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr 4
  have h12Aq : 12 * (A * q) < 13 * r ^ 4 := by
    have hpred : (r - 1) * (A * q) < r * r ^ 4 := by rw [hA, pow_succ'] at hgeom; omega
    have hcr : 12 * r ≤ 13 * (r - 1) := by omega
    have hmul : (r - 1) * (12 * (A * q)) < (r - 1) * (13 * r ^ 4) := by
      calc (r - 1) * (12 * (A * q)) = 12 * ((r - 1) * (A * q)) := by ring
        _ < 12 * (r * r ^ 4) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (12 * r) * r ^ 4 := by ring
        _ ≤ (13 * (r - 1)) * r ^ 4 := Nat.mul_le_mul_right _ hcr
        _ = (r - 1) * (13 * r ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  by_cases hcase : 169 * A * (r + 1) ≤ 62 * r ^ 2
  · have h80 : 80 * r ^ 2 ≤ 169 * A ^ 2 * (k + 1) := by omega
    have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
    have h240 : 240 * r ^ 2 ≤ 676 * A ^ 2 * k := by nlinarith
    have h361_q : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith
    have h1 : (12 * (A * q)) ^ 2 < (13 * r ^ 4) ^ 2 := Nat.pow_lt_pow_left h12Aq (by decide)
    have h2 : (12 * (A * q)) ^ 2 * (361 * (k * p)) < (13 * r ^ 4) ^ 2 * (381 * q ^ 2) :=
      Nat.mul_lt_mul_of_lt_of_le' h1 h361_q (by rw [← hk]; positivity)
    have hmul : (240 * 144 * 361 * q ^ 2 * r ^ 2) * (4 * p) <
        (240 * 144 * 361 * q ^ 2 * r ^ 2) * (15 * r ^ 6) := by
      calc (240 * 144 * 361 * q ^ 2 * r ^ 2) * (4 * p)
          = 4 * 144 * 361 * q ^ 2 * p * (240 * r ^ 2) := by ring
        _ ≤ 4 * 144 * 361 * q ^ 2 * p * (676 * A ^ 2 * k) := Nat.mul_le_mul_left _ h240
        _ = 4 * 676 * ((12 * (A * q)) ^ 2 * (361 * (k * p))) := by ring
        _ < 4 * 676 * ((13 * r ^ 4) ^ 2 * (381 * q ^ 2)) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
        _ = (4 * 676 * 169 * 381) * (q ^ 2 * r ^ 8) := by ring
        _ < (15 * 240 * 144 * 361) * (q ^ 2 * r ^ 8) := by
            have : 0 < q ^ 2 * r ^ 8 := by positivity
            nlinarith
        _ = (240 * 144 * 361 * q ^ 2 * r ^ 2) * (15 * r ^ 6) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have h62 : 62 * r ^ 2 < 169 * A * (r + 1) := by omega
    have hr14 : 13 * (r + 1) ≤ 14 * r := by omega
    have h31r : 31 * r < 91 * A := by
      have h1 : 62 * 13 * r ^ 2 < 169 * 14 * A * r := by
        calc 62 * 13 * r ^ 2 = 13 * (62 * r ^ 2) := by ring
          _ < 13 * (169 * A * (r + 1)) := Nat.mul_lt_mul_of_pos_left h62 (by decide)
          _ = 169 * A * (13 * (r + 1)) := by ring
          _ ≤ 169 * A * (14 * r) := Nat.mul_le_mul_left _ hr14
          _ = 169 * 14 * A * r := by ring
      have h2 : (26 * r) * (31 * r) < (26 * r) * (91 * A) := by
        calc (26 * r) * (31 * r) = 62 * 13 * r ^ 2 := by ring
          _ < 169 * 14 * A * r := h1
          _ = (26 * r) * (91 * A) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2
    have h372q : 372 * q < 1183 * r ^ 3 := by
      have h1 : 372 * r * q < 1183 * r ^ 4 := by
        calc 372 * r * q = 12 * q * (31 * r) := by ring
          _ < 12 * q * (91 * A) := Nat.mul_lt_mul_of_pos_left h31r (by positivity)
          _ = 91 * (12 * (A * q)) := by ring
          _ < 91 * (13 * r ^ 4) := Nat.mul_lt_mul_of_pos_left h12Aq (by decide)
          _ = 1183 * r ^ 4 := by ring
      have h2 : r * (372 * q) < r * (1183 * r ^ 3) := by
        calc r * (372 * q) = 372 * r * q := by ring
          _ < 1183 * r ^ 4 := h1
          _ = r * (1183 * r ^ 3) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2
    have hq2 : (372 * q) ^ 2 < (1183 * r ^ 3) ^ 2 := Nat.pow_lt_pow_left h372q (by decide)
    have hmul : (372 ^ 2 * 361) * (4 * p) < (372 ^ 2 * 361) * (15 * r ^ 6) := by
      calc (372 ^ 2 * 361) * (4 * p) = 4 * 372 ^ 2 * (361 * p) := by ring
        _ ≤ 4 * 372 ^ 2 * (127 * q ^ 2) := Nat.mul_le_mul_left _ h361p
        _ = 4 * 127 * (372 * q) ^ 2 := by ring
        _ < 4 * 127 * (1183 * r ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
        _ = (4 * 127 * 1183 ^ 2) * r ^ 6 := by ring
        _ < (15 * 372 ^ 2 * 361) * r ^ 6 := by
            have : 0 < r ^ 6 := by positivity
            nlinarith
        _ = (372 ^ 2 * 361) * (15 * r ^ 6) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **[Lemma `Aa` — Corollary `a = 4, f = 2`]**:
Under `r ^ 4 ∣ p + 1`, `q^2 + q + 1 = k * p` (`k ≥ 3`, `q ≥ 19`), and `σ(r^4) = A * q`
(`r ≥ 3`), we have `361 * p < 508 * r ^ 6` (and hence `2 * p < 3 * r ^ 6`). -/
theorem modular_bridge_a4_f2_bound
    {p q r k A : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hq19 : 19 ≤ q) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (hA : σ 1 (r ^ 4) = A * q)
    (hr4_p1 : r ^ 4 ∣ p + 1) :
    361 * p < 508 * r ^ 6 := by
  have hA_pos : 0 < A := by
    by_contra h0; have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hA
    have : 0 < σ 1 (r ^ 4) := by
      rw [sigma_one_prime_pow hr]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    omega
  have hraw := modular_bridge_pow_dvd_h_bound hr hr3 (f := 2) (a := 4)
    (by decide) (by decide) (by omega) (by omega) hA_pos hk hA hr4_p1
  have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
  have h361q : 361 * (q ^ 2 + q + 1) ≤ 381 * q ^ 2 := by nlinarith
  have hmul : (3 * k * q ^ 2 * r ^ 4) * (361 * p) < (3 * k * q ^ 2 * r ^ 4) * (508 * r ^ 6) := by
    calc (3 * k * q ^ 2 * r ^ 4) * (361 * p)
        = 3 * 361 * (r ^ 4 * k * p * q ^ 2) := by ring
      _ < 3 * 361 * ((k + 1) * (q ^ 2 + q + 1) * r ^ (4 * 2 + 2)) :=
          Nat.mul_lt_mul_of_pos_left hraw (by decide)
      _ = (3 * (k + 1)) * (361 * (q ^ 2 + q + 1)) * r ^ 10 := by ring
      _ ≤ (4 * k) * (381 * q ^ 2) * r ^ 10 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hk1 h361q)
      _ = (3 * k * q ^ 2 * r ^ 4) * (508 * r ^ 6) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

end Strategy.Proofs
