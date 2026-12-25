module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.LinearForms2Log.Pell7AndDrisApplications
public import Strategy.Proofs.LockBAlphaFiveCardThreeAndFourTight
public import Strategy.Proofs.LockBProductMiracleAndVoletA
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.LockCEoThreeFourTight

/-!
# Lock B (`α = 5`) — Complete 0-`Poly` Annihilation & Structural Collapse (`Front 3A`)

Full formalization in Lean 4 (`v4.37.0`, standard Lean axioms only, no global typeclass
instances [`IMP-06`], anti-`IMP-12`):

1. **Block 1 — Universal Pure-`ℕ` `K_m ∣ W` & Sharpened Radical-Squarefree Euler-*abc***:
   - `eulerVsq P := P.v * Nat.gcd P.s P.v * (P.v / radical P.v)`
   - `radical_quotient_m_dvd_u_gcd_Kv`: `(P.m / radical P.m) ∣ P.u * gcd(P.s, P.v) * (P.v / rad P.v)`
   - `euler_eq_v_sq_upper_of_effective_abc`: `((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1) < K (1 / N) ^ N * (P.p : ℝ) ^ (N + P.α + 2)`
2. **Block 2 — Complete 0-`Poly` Annihilation of `P.p % 3 = 2` (ALL `α ≥ 5` & `ResLockBAlpha5`)**:
   - `lock_b_all_alpha_mod3_eq2_closed_of_effective_abc`: `(P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79`
   - `resLockBAlpha5_mod3_eq2_all_closed_of_effective_abc`
3. **Block 3 — Complete 0-`Poly` Annihilation of ALL Surplus Preimages (`3 ≤ r_q`) in `ResLockBAlpha5`**:
   - `resLockBAlpha5_surplus_preimage_closed_of_effective_abc`: `(P.p : ℝ) ^ 85 < K (1 / 96) ^ 289 ∧ (n : ℝ) < K (1 / 96) ^ 51`
4. **Block 4 — Pure-`ℕ` Unconditional No-Go `e_q = 1 ⇒ q ∤ P.v` & General `q²`-Reciprocity Jump**
5. **Block 5 — Complete 0-`Poly` Structural Collapse of `|S_p| ∈ {4, 5}` & Master Theorem**
6. **Block 6 — Anti-Spoof Filter & Sharpness Witnesses**
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Private Helpers (`_lba5z`) -/

private theorem m_pos_lba5z {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem one_lt_K_96_lba5z (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    1 < K (1 / 96) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
  norm_num at h7
  linarith

private theorem two_lt_K_96_lba5z (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    2 < K (1 / 96) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
  norm_num at h7
  linarith

private theorem sigma_pp_pos_lba5z {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem pow_lt_sigma_pp_lba5z {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_pp_lt_two_mul_pow_lba5z {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq2 : 2 ≤ q := hq.two_le
  have hq_le : q ≤ 2 * (q - 1) := by omega
  have hmul : (q - 1) * σ 1 (q ^ k) < (q - 1) * (2 * q ^ k) := by
    calc (q - 1) * σ 1 (q ^ k)
        < q ^ (k + 1) := by omega
      _ = q * q ^ k := by rw [pow_succ']
      _ ≤ 2 * (q - 1) * q ^ k := Nat.mul_le_mul_right _ hq_le
      _ = (q - 1) * (2 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem u_lt_two_v_of_m_lt_lba5z {n : ℕ} (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) : P.u < 2 * P.v := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
    rw [← P.hsigma_p]
    exact pow_lt_sigma_pp_lba5z P.hp_prime hα1
  have hmul : (P.s * P.v) * P.u < (P.s * P.v) * (2 * P.v) := by
    calc (P.s * P.v) * P.u = P.s * P.u * P.v := by ring
      _ = P.m := rfl
      _ < P.p ^ P.α := hm_lt
      _ < 2 * P.s * P.v ^ 2 := hp_lt
      _ = (P.s * P.v) * (2 * P.v) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sqfree_s_fac_le_one_lba5z {n : ℕ} (P : OddPerfectParams n) (q : ℕ) :
    P.s.factorization q ≤ 1 := by
  by_cases hqp : q.Prime
  · by_contra hgt
    have hsq : q ^ 2 ∣ P.s := (hqp.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
    exact hqp.not_isUnit (P.hs_squarefree q (by simpa only [sq] using hsq))
  · rw [Nat.factorization_eq_zero_of_not_prime P.s hqp]; omega

private theorem fac_m_eq_sum_lba5z {n : ℕ} (P : OddPerfectParams n) (q : ℕ) :
    P.m.factorization q = P.s.factorization q + P.u.factorization q + P.v.factorization q := by
  dsimp only [OddPerfectParams.m]
  rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
    Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]

private theorem finsupp_finset_sum_apply_lba5z {α : Type*} (s : Finset α) (f : α → ℕ →₀ ℕ) (q : ℕ) :
    (∑ r ∈ s, f r) q = ∑ r ∈ s, f r q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, FunLike.coe_zero, Pi.zero_apply]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem fac_radical_eq_lba5z (x q : ℕ) :
    (radical x).factorization q = if q ∈ x.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod (fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero),
    finsupp_finset_sum_apply_lba5z]
  have hcongr :
      ∑ r ∈ x.primeFactors, r.factorization q = ∑ r ∈ x.primeFactors, (if q = r then 1 else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
  rw [hcongr, Finset.sum_ite_eq]

private theorem fac_div_radical_eq_pred_lba5z {x : ℕ} (hx : x ≠ 0) (q : ℕ) :
    (x / radical x).factorization q = x.factorization q - 1 := by
  have hrad := radical_dvd_self hx
  have hmul : radical x * (x / radical x) = x := Nat.mul_div_cancel' hrad.1
  have hq_ne : x / radical x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hx hmul.symm
  have hsum : (radical x).factorization q + (x / radical x).factorization q = x.factorization q := by
    rw [← add_apply, ← Nat.factorization_mul hrad.2.ne' hq_ne, hmul]
  rw [fac_radical_eq_lba5z] at hsum
  by_cases hmem : q ∈ x.primeFactors
  · simp only [hmem, ↓reduceIte] at hsum
    omega
  · simp only [hmem, ↓reduceIte, zero_add] at hsum
    have hx0 : x.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hmem
    omega

private theorem prod_pow_dvd_of_prime_pow_dvd_lba5z {M : ℕ} (T : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) :
    (∏ q ∈ T, q ^ f q) ∣ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ f a) (∏ q ∈ s, q ^ f q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq_pr : q.Prime := hpr q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun h ↦ ha (h ▸ hq)
      exact ((Nat.coprime_primes ha_pr hq_pr).mpr hne).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))

private theorem not_dvd_phi3_of_mod_three_eq_two_lba5z {p q : ℕ} (hp : p.Prime)
    (hp32 : p % 3 = 2) : ¬ (p ∣ q ^ 2 + q + 1) := by
  intro hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp.two_le; omega)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  have hq3_ge : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
  have h3q : p ∣ q ^ 3 - 1 := by
    have hid : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by zify [hq3_ge, hq1]; ring
    rw [hid]; exact dvd_mul_of_dvd_right hdvd _
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hq_div
    have h1 : p ∣ q * (q + 1) := dvd_mul_of_dvd_left hq_div _
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa only [sq, mul_add, mul_one] using hdvd)
    exact absurd (Nat.le_of_dvd (by decide) h2) (by have := hp.two_le; omega)
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).symm
  have hflt : q ^ (p - 1) ≡ 1 [MOD p] := by
    simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop
  have hq3 : q ^ 3 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hq3_ge).mpr h3q).symm
  have hp_split : p - 1 = 3 * ((p - 1) / 3) + 1 := by have := hp.two_le; omega
  have hq_mod1 : q ≡ 1 [MOD p] := by
    have hpow : q ^ (p - 1) ≡ q [MOD p] := by
      rw [hp_split, pow_add, pow_mul, pow_one]
      have h1 : (q ^ 3) ^ ((p - 1) / 3) ≡ 1 [MOD p] := by
        simpa only [one_pow] using hq3.pow ((p - 1) / 3)
      simpa only [one_mul] using h1.mul_right q
    exact hpow.symm.trans hflt
  have hphi : q ^ 2 + q + 1 ≡ 3 [MOD p] := by
    have hsq : q ^ 2 ≡ 1 [MOD p] := by simpa only [one_pow] using hq_mod1.pow 2
    exact (hsq.add hq_mod1).add_right 1
  have h3_mod : 3 % p = 0 := by
    have h0 : (q ^ 2 + q + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.ModEq] at hphi; omega
  have hp_dvd3 : p ∣ 3 := Nat.dvd_of_mod_eq_zero h3_mod
  have hp_eq3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp_dvd3
  omega

private theorem three_pow_sub_three_gt_cube_of_ge_13_lba5z {p : ℕ} (hp13 : 13 ≤ p) :
    p ^ 3 < 3 ^ (p - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp13
  clear hp13
  induction k with
  | zero => decide
  | succ k ih =>
    have hsub : 13 + (k + 1) - 3 = (13 + k - 3) + 1 := by omega
    rw [hsub, pow_succ]
    have hstep : (13 + (k + 1)) ^ 3 ≤ (13 + k) ^ 3 * 3 := by
      have hx : 13 ≤ 13 + k := by omega
      have h2 : 13 * (13 + k) ≤ (13 + k) ^ 2 := by nlinarith
      have h3 : 13 * (13 + k) ^ 2 ≤ (13 + k) ^ 3 := by nlinarith
      nlinarith
    exact lt_of_le_of_lt hstep (Nat.mul_lt_mul_of_pos_right ih (by decide))

private theorem odd_of_dvd_odd_lba5z {a b : ℕ} (hb : Odd b) (hdvd : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hdvd))
  · exact hod

private theorem n_lt_p_pow_3α_lba5z {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) :
    (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
  have hnat : n < P.p ^ (3 * P.α) := by
    calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
            (pow_pos P.hp_prime.pos P.α)
      _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  exact_mod_cast hnat

/-! ### Block 1 — Universal Pure-`ℕ` `K_m ∣ W` & Sharpened Radical-Squarefree Euler-*abc* -/

/-- Squarefree-radical Euler quotient `V_sq(P) := P.v * gcd(P.s, P.v) * (P.v / radical P.v)`
(equivalently `(P.s * P.v ^ 2) / radical (P.s * P.v ^ 2)`). -/
@[expose] def eulerVsq {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.v * Nat.gcd P.s P.v * (P.v / radical P.v)

private theorem eulerVsq_pos_lba5z {n : ℕ} (P : OddPerfectParams n) : 0 < eulerVsq P := by
  unfold eulerVsq
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkv_pos : 0 < P.v / radical P.v :=
    Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
  exact Nat.mul_pos (Nat.mul_pos P.hv_pos (Nat.gcd_pos_of_pos_left P.v P.hs_pos)) hkv_pos

private theorem W_lt_two_eulerVsq_lba5z {n : ℕ} (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) :
    P.u * Nat.gcd P.s P.v * (P.v / radical P.v) < 2 * eulerVsq P := by
  have hu_lt := u_lt_two_v_of_m_lt_lba5z P hm_lt
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkv_pos : 0 < P.v / radical P.v :=
    Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
  have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  unfold eulerVsq
  calc P.u * Nat.gcd P.s P.v * (P.v / radical P.v)
      < (2 * P.v) * Nat.gcd P.s P.v * (P.v / radical P.v) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hu_lt hg_pos) hkv_pos
    _ = 2 * (P.v * Nat.gcd P.s P.v * (P.v / radical P.v)) := by ring

/-- **Universal Pure-`ℕ` Divisibility (`K_m ∣ W = P.u * gcd(P.s, P.v) * (P.v / radical P.v)`)**:
holds for EVERY `OddPerfectParams n` (all `α ≥ 1`); in Lock B (`P.m < P.p ^ P.α`), gives
`2 * (P.m / radical P.m) < 4 * eulerVsq P`. -/
theorem radical_quotient_m_dvd_u_gcd_Kv {n : ℕ} (P : OddPerfectParams n) :
    (P.m / radical P.m) ∣ P.u * Nat.gcd P.s P.v * (P.v / radical P.v) ∧
    (P.m < P.p ^ P.α → 2 * (P.m / radical P.m) < 4 * eulerVsq P) := by
  have hm_pos : 0 < P.m := m_pos_lba5z P
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have hkv_pos : 0 < P.v / radical P.v :=
    Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
  have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hW_pos : 0 < P.u * Nat.gcd P.s P.v * (P.v / radical P.v) :=
    Nat.mul_pos (Nat.mul_pos P.hu_pos hg_pos) hkv_pos
  have hdvd : (P.m / radical P.m) ∣ P.u * Nat.gcd P.s P.v * (P.v / radical P.v) := by
    rw [← Nat.factorization_le_iff_dvd hkm_pos.ne' hW_pos.ne']
    intro q
    rw [fac_div_radical_eq_pred_lba5z hm_pos.ne' q, fac_m_eq_sum_lba5z P q,
      Nat.factorization_mul (Nat.mul_pos P.hu_pos hg_pos).ne' hkv_pos.ne', add_apply,
      Nat.factorization_mul P.hu_pos.ne' hg_pos.ne', add_apply,
      Nat.factorization_gcd P.hs_pos.ne' P.hv_pos.ne', Finsupp.inf_apply,
      fac_div_radical_eq_pred_lba5z P.hv_pos.ne' q]
    have hs1 : P.s.factorization q ≤ 1 := sqfree_s_fac_le_one_lba5z P q
    omega
  refine ⟨hdvd, fun hm_lt ↦ ?_⟩
  have hkm_le_W : P.m / radical P.m ≤ P.u * Nat.gcd P.s P.v * (P.v / radical P.v) :=
    Nat.le_of_dvd hW_pos hdvd
  have hW_lt := W_lt_two_eulerVsq_lba5z P hm_lt
  omega

/-- **Sharpened Radical-Squarefree Euler-*abc* (All `α ≥ 1`, All `N ≥ 1`)**:
`((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2)`. -/
theorem euler_eq_v_sq_upper_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (N : ℕ) (hN : 1 ≤ N) :
    ((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1) <
      K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  set g : ℕ := Nat.gcd P.s P.v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hg_dvd_s : g ∣ P.s := Nat.gcd_dvd_left P.s P.v
  have hg_dvd_v : g ∣ P.v := Nat.gcd_dvd_right P.s P.v
  set s' : ℕ := P.s / g
  have hgs' : g * s' = P.s := Nat.mul_div_cancel' hg_dvd_s
  have hs'_pos : 0 < s' := by
    rcases Nat.eq_zero_or_pos s' with h0 | hpos
    · rw [h0, mul_zero] at hgs'; exact absurd hgs'.symm P.hs_pos.ne'
    · exact hpos
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  set rv : ℕ := radical P.v
  set kv : ℕ := P.v / rv
  have hrv_kv : rv * kv = P.v := Nat.mul_div_cancel' hrad_v.1
  have hrv_pos : 0 < rv := hrad_v.2
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) (one_div_pos.mpr hN_pos)
  have habc := hbound 1 ((P.p - 1) * (2 * P.s * P.v ^ 2)) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1))
  have h4_dvd_p1 : 4 ∣ P.p - 1 := by have := P.hp4; omega
  set q4 : ℕ := (P.p - 1) / 4
  have hq4_eq : 4 * q4 = P.p - 1 := Nat.mul_div_cancel' h4_dvd_p1
  have hq4_pos : 0 < q4 := by omega
  have hMpos : 0 < 2 * q4 * s' * rv * P.p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq4_pos) hs'_pos) hrv_pos)
      P.hp_prime.pos
  have hR_le_M : R ≤ 2 * q4 * s' * rv * P.p := by
    refine radical_le_of_primeFactors_dvd hMpos fun r hr_mem ↦ ?_
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_d : r ∣ ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr_mem
    have hdvd_rv_of_v : r ∣ P.v → r ∣ rv := fun hrv_d ↦
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, hrv_d, P.hv_pos.ne'⟩)
    rcases hr.dvd_mul.mp hr_d with hrb | hrp
    · rcases hr.dvd_mul.mp hrb with hrp1 | hr2sv
      · rw [← hq4_eq] at hrp1
        rcases hr.dvd_mul.mp hrp1 with hr4 | hrq4
        · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
          exact dvd_trans hr2 ⟨q4 * s' * rv * P.p, by ring⟩
        · exact dvd_trans hrq4 ⟨2 * s' * rv * P.p, by ring⟩
      · rcases hr.dvd_mul.mp hr2sv with hr2s | hrv2
        · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_trans hr2 ⟨q4 * s' * rv * P.p, by ring⟩
          · rw [← hgs'] at hrs
            rcases hr.dvd_mul.mp hrs with hrg | hrs'
            · exact dvd_trans (hdvd_rv_of_v (dvd_trans hrg hg_dvd_v)) ⟨2 * q4 * s' * P.p, by ring⟩
            · exact dvd_trans hrs' ⟨2 * q4 * rv * P.p, by ring⟩
        · exact dvd_trans (hdvd_rv_of_v (hr.dvd_of_dvd_pow hrv2)) ⟨2 * q4 * s' * P.p, by ring⟩
    · exact dvd_trans (hr.dvd_of_dvd_pow hrp) ⟨2 * q4 * s' * rv, by ring⟩
  have hR_lt : (4 * eulerVsq P) * R < P.p ^ (P.α + 2) := by
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
    calc (4 * eulerVsq P) * R
        ≤ (4 * (P.v * g * kv)) * (2 * q4 * s' * rv * P.p) := Nat.mul_le_mul_left _ hR_le_M
      _ = (4 * q4) * (2 * (g * s') * (P.v * (rv * kv))) * P.p := by ring
      _ = (P.p - 1) * (2 * P.s * P.v ^ 2) * P.p := by rw [hq4_eq, hgs', hrv_kv, sq]
      _ < P.p ^ (P.α + 1) * P.p := Nat.mul_lt_mul_of_pos_right hsub P.hp_prime.pos
      _ = P.p ^ (P.α + 2) := by rw [← pow_succ]
  have habcN : (P.p : ℝ) ^ (N * (P.α + 1)) < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
    have h1 : (P.p : ℝ) ^ (P.α + 1) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : N ≠ 0)
    have hRpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg R)]
      have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hN_pos.ne']
      rw [hexp, Real.rpow_natCast]
    rw [← pow_mul, mul_comm (P.α + 1) N, mul_pow, hRpow] at hpow
    exact hpow
  have h4V_rpos : (0 : ℝ) < ((4 * eulerVsq P : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) (eulerVsq_pos_lba5z P))
  have h4VR : (((4 * eulerVsq P : ℕ) : ℝ) * (R : ℝ)) ^ (N + 1) <
      ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast hR_lt) (by positivity) (Nat.succ_ne_zero N)
  have hcomb : ((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1)) <
      K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) := by
    calc ((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1))
        < ((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
          mul_lt_mul_of_pos_left habcN (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (((4 * eulerVsq P : ℕ) : ℝ) * (R : ℝ)) ^ (N + 1) := by
          rw [mul_pow]; ring
      _ < K (1 / (N : ℝ)) ^ N * ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
          mul_lt_mul_of_pos_left h4VR (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) := by rw [← pow_mul]
  have hsplit : K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) =
      (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2)) * (P.p : ℝ) ^ (N * (P.α + 1)) := by
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [hsplit] at hcomb
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

/-! ### Block 2 — Complete 0-`Poly` Annihilation of `P.p % 3 = 2` (ALL `α ≥ 5` & `ResLockBAlpha5`) -/

private theorem p_pow_alpha_lt_vsq4_imp_bounds_lba5z
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (hpow : P.p ^ P.α < (4 * eulerVsq P) ^ 4) :
    (P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79 := by
  have hv97 := euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide)
  have hpow_r : (P.p : ℝ) ^ P.α < ((4 * eulerVsq P : ℕ) : ℝ) ^ 4 := by exact_mod_cast hpow
  have hcomb : (P.p : ℝ) ^ (97 * P.α) <
      K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := by
    calc (P.p : ℝ) ^ (97 * P.α) = ((P.p : ℝ) ^ P.α) ^ 97 := by rw [← pow_mul, mul_comm]
      _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ 97 :=
          pow_lt_pow_left₀ hpow_r (by positivity) (by decide)
      _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (96 + P.α + 2)) ^ 4 :=
          pow_lt_pow_left₀ hv97 (by positivity) (by decide)
      _ = K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  have hsplit : (P.p : ℝ) ^ (97 * P.α) =
      (P.p : ℝ) ^ (93 * P.α - 392) * (P.p : ℝ) ^ (4 * P.α + 392) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at hcomb
  have hp_bd : (P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 :=
    lt_of_mul_lt_mul_right hcomb (by positivity)
  have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5z K hABC
  set D : ℕ := 93 * P.α - 392
  have hD_pos : 0 < D := by omega
  have hexp_le : 384 * (3 * P.α) ≤ 79 * D := by omega
  have hn_pow : (n : ℝ) ^ D < (K (1 / 96) ^ 79) ^ D := by
    calc (n : ℝ) ^ D < ((P.p : ℝ) ^ (3 * P.α)) ^ D :=
          pow_lt_pow_left₀ (n_lt_p_pow_3α_lba5z P hm_lt) (by positivity) hD_pos.ne'
      _ = ((P.p : ℝ) ^ D) ^ (3 * P.α) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (K (1 / 96) ^ 384) ^ (3 * P.α) :=
          pow_lt_pow_left₀ hp_bd (by positivity) (by omega)
      _ = K (1 / 96) ^ (384 * (3 * P.α)) := by rw [← pow_mul]
      _ ≤ K (1 / 96) ^ (79 * D) := pow_le_pow_right₀ hK1.le hexp_le
      _ = (K (1 / 96) ^ 79) ^ D := by rw [← pow_mul]
  exact ⟨hp_bd, lt_of_pow_lt_pow_left₀ D (by positivity) hn_pow⟩

/-- **Oracle-2 Unified Breakthrough — Complete 0-`Poly` Annihilation of `P.p % 3 = 2` Across ALL
Lock B OPNs (`5 ≤ P.α ∧ P.m < P.p ^ P.α`)**:
`(P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384` AND `(n : ℝ) < K (1 / 96) ^ 79`
UNIFORMLY for ALL `5 ≤ P.α` (worst case is `α = 5`, where `5760 ≤ 79 * 73 = 5767`)! -/
theorem lock_b_all_alpha_mod3_eq2_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2) :
    (P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79 := by
  have hm_pos : 0 < P.m := m_pos_lba5z P
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have he_ge2 : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
    intro q hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    by_contra hlt
    have heq1 : P.m.factorization q = 1 := by omega
    have hdvd := (Finset.mem_filter.mp hq).2
    rw [heq1, mul_one, sigma_one_prime_pow hq_pr 2] at hdvd
    have hsum : ∑ i ∈ Finset.range 3, q ^ i = q ^ 2 + q + 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    rw [hsum] at hdvd
    exact not_dvd_phi3_of_mod_three_eq_two_lba5z P.hp_prime hp32 hdvd
  have hprod_dvd_km : (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ∣ P.m / radical P.m := by
    refine prod_pow_dvd_of_prime_pow_dvd_lba5z _ _
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rw [hq_pr.pow_dvd_iff_le_factorization hkm_pos.ne', fac_div_radical_eq_pred_lba5z hm_pos.ne' q]
  have hprod_sq_le : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 ≤
      (P.m / radical P.m) ^ 4 := by
    have hle1 : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 ≤
        (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ^ 4 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have h2 := he_ge2 q hq
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hq_pr.pos (by omega)
    exact le_trans hle1 (Nat.pow_le_pow_left (Nat.le_of_dvd hkm_pos hprod_dvd_km) 4)
  have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P)
    (Finset.filter_subset _ _)).2
  have hval_sum : eulerPreimagesValSum P (eulerPreimages P) = P.α :=
    (eulerPreimages_sum_factorization_and_card_bounds P).1
  rw [hval_sum] at hmir
  have h2km_lt := (radical_quotient_m_dvd_u_gcd_Kv P).2 hm_lt
  have hpα_lt : P.p ^ P.α < (4 * eulerVsq P) ^ 4 := by
    calc P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := hmir
      _ ≤ 2 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_left 2 hprod_sq_le
      _ ≤ 16 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (P.m / radical P.m)) ^ 4 := by ring
      _ < (4 * eulerVsq P) ^ 4 := Nat.pow_lt_pow_left h2km_lt (by decide)
  exact p_pow_alpha_lt_vsq4_imp_bounds_lba5z K hABC P hα5 hm_lt hpα_lt

/-- **Instant Corollary for `ResLockBAlpha5`**: 100% eliminates `ResLockBAlpha5 ∧ P.p % 3 = 2`
(ALL `|S_p|`!) at 0 `Poly`, forcing `P.p % 12 = 1` above `K (1 / 96) ^ 79`! -/
theorem resLockBAlpha5_mod3_eq2_all_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) (hp32 : P.p % 3 = 2) :
    (P.p : ℝ) ^ 73 < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79 := by
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have h := lock_b_all_alpha_mod3_eq2_closed_of_effective_abc K hABC P (by rw [hB.hα5]) hm_lt hp32
  simpa only [hB.hα5] using h

/-! ### Block 3 — Complete 0-`Poly` Annihilation of ALL Surplus Preimages (`3 ≤ r_q`) in `ResLockBAlpha5` -/

/-- **100% 0-`Poly` Annihilation of ALL Surplus Preimages (`3 ≤ r_q`, Type I & LTE lifts) in
`ResLockBAlpha5`**:
if ANY `q ∈ eulerPreimages P` satisfies `3 ≤ eulerPreimageOrderQuot P q`, then
`(P.p : ℝ) ^ 85 < K (1 / 96) ^ 289` and `(n : ℝ) < K (1 / 96) ^ 51` (exact `51 * 85 = 4335`)!
Above `K (1 / 96) ^ 51`, EVERY `q ∈ eulerPreimages P` has `r_q = 1`, `b_q = 0`, and
`orderOf (q : ZMod P.p) = 2 * P.m.factorization q + 1 ∣ P.p - 1`. -/
theorem resLockBAlpha5_surplus_preimage_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n q : ℕ} {P : OddPerfectParams n}
    (hodd : Odd n) (hB : ResLockBAlpha5 a b R S n P)
    (hq : q ∈ eulerPreimages P) (hr3 : 3 ≤ eulerPreimageOrderQuot P q) :
    (P.p : ℝ) ^ 85 < K (1 / 96) ^ 289 ∧ (n : ℝ) < K (1 / 96) ^ 51 := by
  have hm_pos : 0 < P.m := m_pos_lba5z P
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_odd : Odd q := by
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
    exact odd_of_dvd_odd_lba5z hodd hq_n
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, rfl⟩; omega
  have hq_pow_le_km : q ^ (P.m.factorization q - 1) ≤ P.m / radical P.m := by
    refine Nat.le_of_dvd hkm_pos ?_
    rw [hq_pr.pow_dvd_iff_le_factorization hkm_pos.ne', fac_div_radical_eq_pred_lba5z hm_pos.ne' q]
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have h2km_lt : 2 * (P.m / radical P.m) < 4 * eulerVsq P :=
    (radical_quotient_m_dvd_u_gcd_Kv P).2 hm_lt
  have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq
  dsimp only at hdecomp
  obtain ⟨hd1, hd_odd, _, _, _, hdr_eq, _, hv_eq_ab, _, htypeII⟩ := hdecomp
  have hv_ge1 : 1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    have hσ_pos := sigma_pp_pos_lba5z hq_pr (2 * P.m.factorization q)
    exact (P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp (Finset.mem_filter.mp hq).2
  have hp3_lt : P.p ^ 3 < 2 * (4 * eulerVsq P) ^ 2 := by
    rcases Nat.eq_zero_or_pos (eulerPreimageLiftVal P q) with hb0 | hb_pos
    · -- Case 2: `b_q = 0`, so `d_q ≠ 1`, `3 ≤ d_q`, and `1 ≤ a_q`
      have hd_ne1 : eulerPreimageOrder P q ≠ 1 := by
        intro hd1_eq
        have ha0 : eulerPreimageBaseVal P q = 0 := by
          unfold eulerPreimageBaseVal
          rw [hd1_eq]
          simp only [Nat.sub_self, pow_zero, sigma_one_apply, Nat.divisors_one,
            Finset.sum_singleton, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply]
        omega
      have hd3 : 3 ≤ eulerPreimageOrder P q := by rcases hd_odd with ⟨t, ht⟩; omega
      have ha1 : 1 ≤ eulerPreimageBaseVal P q := (htypeII hd_ne1).2.1
      have hσd_pos := sigma_pp_pos_lba5z hq_pr (eulerPreimageOrder P q - 1)
      have hp_dvd_σd : P.p ∣ σ 1 (q ^ (eulerPreimageOrder P q - 1)) :=
        (P.hp_prime.dvd_iff_one_le_factorization hσd_pos.ne').mpr ha1
      have hp_lt_2qd : P.p < 2 * q ^ (eulerPreimageOrder P q - 1) :=
        lt_of_le_of_lt (Nat.le_of_dvd hσd_pos hp_dvd_σd)
          (sigma_pp_lt_two_mul_pow_lba5z hq_pr (eulerPreimageOrder P q - 1))
      have hexp_le : 3 * (eulerPreimageOrder P q - 1) ≤ 2 * (P.m.factorization q - 1) := by
        have hmul_ge : 3 * eulerPreimageOrder P q ≤
            eulerPreimageOrder P q * eulerPreimageOrderQuot P q := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ hr3
        omega
      calc P.p ^ 3 < (2 * q ^ (eulerPreimageOrder P q - 1)) ^ 3 :=
            Nat.pow_lt_pow_left hp_lt_2qd (by decide)
        _ = 8 * q ^ (3 * (eulerPreimageOrder P q - 1)) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 8 * q ^ (2 * (P.m.factorization q - 1)) :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hq_pr.pos hexp_le)
        _ = 2 * (2 * q ^ (P.m.factorization q - 1)) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 * (2 * (P.m / radical P.m)) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hq_pow_le_km) 2)
        _ < 2 * (4 * eulerVsq P) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2km_lt (by decide)) (by decide)
    · -- Case 1: `1 ≤ b_q` (covers ALL Type I `d_q = 1` and all LTE lifts)
      have hr_pos : 0 < eulerPreimageOrderQuot P q := by omega
      have hp_dvd_r : P.p ∣ eulerPreimageOrderQuot P q :=
        (P.hp_prime.dvd_iff_one_le_factorization hr_pos.ne').mpr hb_pos
      have hp_le_2e1 : P.p ≤ 2 * P.m.factorization q + 1 :=
        Nat.le_of_dvd (by omega)
          (dvd_trans hp_dvd_r ⟨eulerPreimageOrder P q, by rw [← hdr_eq, mul_comm]⟩)
      have hexp_le : P.p - 3 ≤ 2 * (P.m.factorization q - 1) := by
        have := hB.hp13; omega
      have hp3_lt_3pow : P.p ^ 3 < 3 ^ (P.p - 3) :=
        three_pow_sub_three_gt_cube_of_ge_13_lba5z hB.hp13
      have hkm_lt_4V : P.m / radical P.m < 4 * eulerVsq P := by omega
      calc P.p ^ 3 < 3 ^ (P.p - 3) := hp3_lt_3pow
        _ ≤ q ^ (P.p - 3) := Nat.pow_le_pow_left hq3 _
        _ ≤ q ^ (2 * (P.m.factorization q - 1)) := Nat.pow_le_pow_right hq_pr.pos hexp_le
        _ = (q ^ (P.m.factorization q - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ (P.m / radical P.m) ^ 2 := Nat.pow_le_pow_left hq_pow_le_km 2
        _ < (4 * eulerVsq P) ^ 2 := Nat.pow_lt_pow_left hkm_lt_4V (by decide)
        _ ≤ 2 * (4 * eulerVsq P) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
  have hv97 : ((4 * eulerVsq P : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
    have h := euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide)
    rwa [hB.hα5] at h
  have h2_lt_K : (2 : ℝ) < K (1 / 96) := two_lt_K_96_lba5z K hABC
  have hp3_r : (P.p : ℝ) ^ 3 < 2 * ((4 * eulerVsq P : ℕ) : ℝ) ^ 2 := by exact_mod_cast hp3_lt
  have hcomb : (P.p : ℝ) ^ 291 < K (1 / 96) ^ 289 * (P.p : ℝ) ^ 206 := by
    calc (P.p : ℝ) ^ 291 = ((P.p : ℝ) ^ 3) ^ 97 := by rw [← pow_mul]
      _ < (2 * ((4 * eulerVsq P : ℕ) : ℝ) ^ 2) ^ 97 :=
          pow_lt_pow_left₀ hp3_r (by positivity) (by decide)
      _ = (2 : ℝ) ^ 97 * (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 97]
      _ < K (1 / 96) ^ 97 * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 2 :=
          mul_lt_mul'' (pow_lt_pow_left₀ h2_lt_K (by positivity) (by decide : 97 ≠ 0))
            (pow_lt_pow_left₀ hv97 (by positivity) (by decide : 2 ≠ 0))
            (by positivity) (by positivity)
      _ = K (1 / 96) ^ 289 * (P.p : ℝ) ^ 206 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hsplit : (P.p : ℝ) ^ 291 = (P.p : ℝ) ^ 85 * (P.p : ℝ) ^ 206 := by rw [← pow_add]
  rw [hsplit] at hcomb
  have hp85 : (P.p : ℝ) ^ 85 < K (1 / 96) ^ 289 := lt_of_mul_lt_mul_right hcomb (by positivity)
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have h := n_lt_p_pow_3α_lba5z P hm_lt
    rwa [hB.hα5] at h
  have hn_pow : (n : ℝ) ^ 85 < (K (1 / 96) ^ 51) ^ 85 := by
    calc (n : ℝ) ^ 85 < ((P.p : ℝ) ^ 15) ^ 85 :=
          pow_lt_pow_left₀ hn15 (by positivity) (by decide)
      _ = ((P.p : ℝ) ^ 85) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (K (1 / 96) ^ 289) ^ 15 := pow_lt_pow_left₀ hp85 (by positivity) (by decide)
      _ = (K (1 / 96) ^ 51) ^ 85 := by rw [← pow_mul, ← pow_mul]
  exact ⟨hp85, lt_of_pow_lt_pow_left₀ 85 (by positivity) hn_pow⟩

/-! ### Block 4 — Pure-`ℕ` Unconditional No-Go `e_q = 1 ⇒ q ∤ P.v` & General `q²`-Reciprocity Jump -/

private theorem sigma_p5_dvd_pow_cases_lba5z
    {p q k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq3 : 3 < q) (hk : 1 ≤ k)
    (hdvd : q ^ k ∣ σ 1 (p ^ 5)) :
    q ^ k ∣ (p + 1) / 2 ∨ q ^ k ∣ p ^ 2 - p + 1 ∨ q ^ k ∣ p ^ 2 + p + 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨t, rfl⟩; omega
  have h2_p1 : 2 ∣ p + 1 := by rcases hp_odd with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
  set A : ℕ := (p + 1) / 2
  set B : ℕ := p ^ 2 - p + 1
  set C : ℕ := p ^ 2 + p + 1
  have h2A : 2 * A = p + 1 := Nat.mul_div_cancel' h2_p1
  have hσ_fac : σ 1 (p ^ 5) = 2 * (A * B * C) := by
    have hsum : σ 1 (p ^ 5) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 := by
      rw [sigma_one_prime_pow hp 5]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    rw [hsum]
    have hmul : 2 * (A * B * C) = (2 * A) * B * C := by ring
    rw [hmul, h2A]
    dsimp only [B, C]
    have hp_le_sq : p ≤ p ^ 2 := by nlinarith
    zify [hp_le_sq]
    ring
  rw [hσ_fac] at hdvd
  have hq_ndvd2 : ¬ q ∣ 2 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) h; omega
  have hcop2 : Nat.Coprime (q ^ k) 2 := (hq.coprime_iff_not_dvd.mpr hq_ndvd2).pow_left k
  have hdvd_ABC : q ^ k ∣ A * B * C := hcop2.dvd_of_dvd_mul_left hdvd
  have hnot_AB : ¬ (q ∣ A ∧ q ∣ B) := by
    rintro ⟨hqA, hqB⟩
    have hq_p1 : q ∣ p + 1 := h2A ▸ dvd_mul_of_dvd_right hqA 2
    have hid : (p + 1) * (p - 2) + 3 = B := by
      dsimp only [B]
      have hp_le_sq : p ≤ p ^ 2 := by nlinarith
      zify [(by omega : 2 ≤ p), hp_le_sq]; ring
    have hq3_dvd : q ∣ 3 := by
      have hsub : B - (p + 1) * (p - 2) = 3 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hqB (dvd_mul_of_dvd_left hq_p1 _)
    have := Nat.le_of_dvd (by decide) hq3_dvd
    omega
  have hnot_AC : ¬ (q ∣ A ∧ q ∣ C) := by
    rintro ⟨hqA, hqC⟩
    have hq_p1 : q ∣ p + 1 := h2A ▸ dvd_mul_of_dvd_right hqA 2
    have hCeq : C = p * (p + 1) + 1 := by dsimp only [C]; ring
    have hsub : C - p * (p + 1) = 1 := by omega
    have hq1 : q ∣ 1 := by rw [← hsub]; exact Nat.dvd_sub hqC (dvd_mul_of_dvd_right hq_p1 p)
    exact hq.not_dvd_one hq1
  have hnot_BC : ¬ (q ∣ B ∧ q ∣ C) := by
    rintro ⟨hqB, hqC⟩
    have hp_le_sq : p ≤ p ^ 2 := by nlinarith
    have hBC : B + 2 * p = C := by dsimp only [B, C]; omega
    have hsub : C - B = 2 * p := by omega
    have hq2p : q ∣ 2 * p := by rw [← hsub]; exact Nat.dvd_sub hqC hqB
    rcases hq.dvd_mul.mp hq2p with hq2 | hqp
    · exact hq_ndvd2 hq2
    · have hCeq : C = p * (p + 1) + 1 := by dsimp only [C]; ring
      have hsub1 : C - p * (p + 1) = 1 := by omega
      have hq1 : q ∣ 1 := by rw [← hsub1]; exact Nat.dvd_sub hqC (dvd_mul_of_dvd_left hqp _)
      exact hq.not_dvd_one hq1
  have hq_ABC : q ∣ A * B * C := dvd_trans (dvd_pow_self q (by omega)) hdvd_ABC
  rcases hq.dvd_mul.mp hq_ABC with hqAB | hqC
  · rcases hq.dvd_mul.mp hqAB with hqA | hqB
    · left
      have hcop_BC : Nat.Coprime (q ^ k) (B * C) :=
        ((hq.coprime_iff_not_dvd.mpr fun h ↦ hnot_AB ⟨hqA, h⟩).mul_right
          (hq.coprime_iff_not_dvd.mpr fun h ↦ hnot_AC ⟨hqA, h⟩)).pow_left k
      exact hcop_BC.dvd_of_dvd_mul_right (by rwa [mul_assoc] at hdvd_ABC)
    · right; left
      have hcop_AC : Nat.Coprime (q ^ k) (A * C) :=
        ((hq.coprime_iff_not_dvd.mpr fun h ↦ hnot_AB ⟨h, hqB⟩).mul_right
          (hq.coprime_iff_not_dvd.mpr fun h ↦ hnot_BC ⟨hqB, h⟩)).pow_left k
      have hrew : A * B * C = B * (A * C) := by ring
      exact hcop_AC.dvd_of_dvd_mul_right (hrew ▸ hdvd_ABC)
  · right; right
    have hcop_AB : Nat.Coprime (q ^ k) (A * B) :=
      ((hq.coprime_iff_not_dvd.mpr fun h ↦ hnot_AC ⟨h, hqC⟩).mul_right
        (hq.coprime_iff_not_dvd.mpr fun h ↦ hnot_BC ⟨h, hqC⟩)).pow_left k
    exact hcop_AB.dvd_of_dvd_mul_left hdvd_ABC

private theorem sigma_even_pow_mod_sq_lba5z {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    ∃ S : ℕ, σ 1 (q ^ (2 * e)) = 1 + q + q ^ 2 * S := by
  rw [sigma_one_prime_pow hq (2 * e)]
  have hm : 2 * e + 1 = (2 * e - 1) + 2 := by omega
  rw [hm, Finset.sum_range_succ', Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range (2 * e - 1), q ^ i, ?_⟩
  have hpow : ∑ i ∈ Finset.range (2 * e - 1), q ^ (i + 1 + 1) =
      q ^ 2 * ∑ i ∈ Finset.range (2 * e - 1), q ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hpow, pow_zero, pow_one]
  ring

/-- Auxiliary general-`e` pure-`ℕ` `q²`-Reciprocity Jump (`p1_prober2.md` §2A, Oracle-2 approved):
for odd primes `p, q` with `7 < q`, `e ≥ 1`, `p ∣ σ 1 (q ^ (2 * e))`, if
`q ^ 2 ∣ p ^ 2 + p + 1 ∨ q ^ 2 ∣ p ^ 2 - p + 1`, then `q ≤ σ 1 (q ^ (2 * e)) / p`. -/
theorem quadratic_reciprocity_sq_jump_general_e
    {p q e : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq7 : 7 < q)
    (he : 1 ≤ e) (hdvd : p ∣ σ 1 (q ^ (2 * e)))
    (hq2 : q ^ 2 ∣ p ^ 2 + p + 1 ∨ q ^ 2 ∣ p ^ 2 - p + 1) :
    q ≤ σ 1 (q ^ (2 * e)) / p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨t, rfl⟩; omega
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_pp_pos_lba5z hq (2 * e)
  have hL_ex : ∃ L : ℕ, L = σ 1 (q ^ (2 * e)) / p ∧ L * p = σ 1 (q ^ (2 * e)) :=
    ⟨σ 1 (q ^ (2 * e)) / p, rfl, Nat.div_mul_cancel hdvd⟩
  obtain ⟨L, hL_def, hLp⟩ := hL_ex
  rw [← hL_def]
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · rw [h0, zero_mul] at hLp; omega
    · exact hpos
  obtain ⟨S, hS⟩ := sigma_even_pow_mod_sq_lba5z hq he
  have hLpS : (L : ℤ) * (p : ℤ) = 1 + (q : ℤ) + (q : ℤ) ^ 2 * (S : ℤ) := by
    have hnat : L * p = 1 + q + q ^ 2 * S := by rw [hLp, hS]
    exact_mod_cast hnat
  have hqZ_ne : (q : ℤ) ≠ 0 := by omega
  by_contra hlt
  push Not at hlt
  have hL_le : L + 1 ≤ q := by omega
  rcases hq2 with hplus | hminus
  · -- `+` branch: `q ^ 2 ∣ p ^ 2 + p + 1`
    obtain ⟨t, ht⟩ := hplus
    have htZ : (p : ℤ) ^ 2 + (p : ℤ) + 1 = (q : ℤ) ^ 2 * (t : ℤ) := by exact_mod_cast ht
    set A : ℤ := (L : ℤ) ^ 2 * (t : ℤ) -
      (1 + 2 * (S : ℤ) + 2 * (q : ℤ) * (S : ℤ) + (q : ℤ) ^ 2 * (S : ℤ) ^ 2 + (L : ℤ) * (S : ℤ))
    have hcong : ((L : ℤ) ^ 2 + (L : ℤ) + 1) + (q : ℤ) * ((L : ℤ) + 2) = (q : ℤ) ^ 2 * A := by
      have hid : ((L : ℤ) * (p : ℤ)) ^ 2 + (L : ℤ) * ((L : ℤ) * (p : ℤ)) + (L : ℤ) ^ 2 =
          (L : ℤ) ^ 2 * ((p : ℤ) ^ 2 + (p : ℤ) + 1) := by ring
      rw [htZ, hLpS] at hid
      dsimp only [A]
      linarith
    have hq_dvd_nat : q ∣ L ^ 2 + L + 1 := by
      have hq_dvd_Z : (q : ℤ) ∣ ((L ^ 2 + L + 1 : ℕ) : ℤ) := by
        refine ⟨(q : ℤ) * A - ((L : ℤ) + 2), ?_⟩
        push_cast
        linarith
      exact Int.natCast_dvd_natCast.mp hq_dvd_Z
    obtain ⟨k, hqk_raw⟩ := hq_dvd_nat
    have hqk : q * k = L ^ 2 + L + 1 := hqk_raw.symm
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, mul_zero] at hqk; omega
      · exact hpos
    have hk_lt : k < q := by
      have hL_le1 : L ≤ q - 1 := by omega
      have hmul : q * k < q * q := by
        calc q * k = L ^ 2 + L + 1 := hqk
          _ ≤ (q - 1) ^ 2 + (q - 1) + 1 := by
              have hsq : L ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left hL_le1 2
              omega
          _ < q * q := by
              have hq1 : 1 ≤ q := hq.one_le
              zify [hq1]
              nlinarith only [hq7]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hqkZ : (L : ℤ) ^ 2 + (L : ℤ) + 1 = (q : ℤ) * (k : ℤ) := by exact_mod_cast hqk.symm
    have hdiv_q : (k : ℤ) + (L : ℤ) + 2 = (q : ℤ) * A := by
      apply mul_left_cancel₀ hqZ_ne
      calc (q : ℤ) * ((k : ℤ) + (L : ℤ) + 2)
          = ((L : ℤ) ^ 2 + (L : ℤ) + 1) + (q : ℤ) * ((L : ℤ) + 2) := by rw [hqkZ]; ring
        _ = (q : ℤ) ^ 2 * A := hcong
        _ = (q : ℤ) * ((q : ℤ) * A) := by ring
    have hq_dvd_sum : q ∣ k + L + 2 := by
      apply Int.natCast_dvd_natCast.mp
      exact ⟨A, by push_cast; linarith⟩
    obtain ⟨r, hr⟩ := hq_dvd_sum
    have hr_ge1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · omega
      · exact hpos
    have hr_le2 : r ≤ 2 := by
      by_contra hgt
      have hr3 : 3 ≤ r := by omega
      have h3q : 3 * q ≤ q * r := by rw [mul_comm]; exact Nat.mul_le_mul_left q hr3
      omega
    have hr_cases : r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl
    · -- `k + L + 2 = q` ⇒ `(2*L + q + 1)^2 + 6*q + 3 = 5*q^2`, impossible mod 3
      have hrel : L ^ 2 + L + 1 + q * (L + 2) = q ^ 2 := by
        calc L ^ 2 + L + 1 + q * (L + 2)
            = q * k + q * (L + 2) := by rw [hqk]
          _ = q * (k + L + 2) := by ring
          _ = q * (q * 1) := by rw [hr]
          _ = q ^ 2 := by ring
      have hsq_id : (2 * L + q + 1) ^ 2 + 6 * q + 3 = 5 * q ^ 2 := by
        have hexp : (2 * L + q + 1) ^ 2 = 4 * L ^ 2 + 4 * L * q + 4 * L + q ^ 2 + 2 * q + 1 := by
          ring
        linarith only [hrel, hexp]
      have hq3_ne : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q
        omega
      have hmod : ((2 * L + q + 1) ^ 2 + 6 * q + 3) % 3 = (5 * q ^ 2) % 3 :=
        congrArg (· % 3) hsq_id
      set x : ℕ := 2 * L + q + 1
      have hx_mod : (x ^ 2 + 6 * q + 3) % 3 = ((x % 3) * (x % 3)) % 3 := by
        have h1 : (x ^ 2 + 6 * q + 3) % 3 = (x ^ 2) % 3 := by omega
        rw [h1, sq, Nat.mul_mod]
      have hq_mod : (5 * q ^ 2) % 3 = (2 * ((q % 3) * (q % 3))) % 3 := by
        rw [sq, Nat.mul_mod, Nat.mul_mod q q 3]
        have := Nat.mod_lt q (by decide : 0 < 3)
        omega
      rw [hx_mod, hq_mod] at hmod
      have hxm : x % 3 < 3 := Nat.mod_lt x (by decide)
      have hqm : q % 3 < 3 := Nat.mod_lt q (by decide)
      interval_cases (x % 3) <;> interval_cases (q % 3) <;> omega
    · -- `k + L + 2 = 2 * q` ⇒ `k = q - 1, L = q - 1`, impossible
      have hk_eq : k = q - 1 := by omega
      have hL_eq : L = q - 1 := by omega
      rw [hk_eq, hL_eq] at hqk
      have hq1 : 1 ≤ q := hq.one_le
      zify [hq1] at hqk
      have hid : ((q : ℤ) - 1) ^ 2 + ((q : ℤ) - 1) + 1 = (q : ℤ) * ((q : ℤ) - 1) + 1 := by ring
      linarith only [hqk, hid]
  · -- `-` branch: `q ^ 2 ∣ p ^ 2 - p + 1`
    obtain ⟨t, ht⟩ := hminus
    have hp_le_sq : p ≤ p ^ 2 := by nlinarith
    have htZ : (p : ℤ) ^ 2 - (p : ℤ) + 1 = (q : ℤ) ^ 2 * (t : ℤ) := by
      have : ((p ^ 2 - p + 1 : ℕ) : ℤ) = ((q ^ 2 * t : ℕ) : ℤ) := by exact_mod_cast ht
      zify [hp_le_sq] at this
      linarith
    have hcong_ex : ∃ A : ℤ,
        ((L : ℤ) ^ 2 - (L : ℤ) + 1) + (q : ℤ) * (2 - (L : ℤ)) = (q : ℤ) ^ 2 * A := by
      refine ⟨(L : ℤ) ^ 2 * (t : ℤ) -
        (1 + 2 * (S : ℤ) + 2 * (q : ℤ) * (S : ℤ) + (q : ℤ) ^ 2 * (S : ℤ) ^ 2 - (L : ℤ) * (S : ℤ)), ?_⟩
      have hid : ((L : ℤ) * (p : ℤ)) ^ 2 - (L : ℤ) * ((L : ℤ) * (p : ℤ)) + (L : ℤ) ^ 2 =
          (L : ℤ) ^ 2 * ((p : ℤ) ^ 2 - (p : ℤ) + 1) := by ring
      rw [htZ, hLpS] at hid
      linarith
    obtain ⟨A, hcong⟩ := hcong_ex
    have hL_le_sq : L ≤ L ^ 2 := by nlinarith
    have hq_dvd_nat : q ∣ L ^ 2 - L + 1 := by
      have hq_dvd_Z : (q : ℤ) ∣ ((L ^ 2 - L + 1 : ℕ) : ℤ) := by
        refine ⟨(q : ℤ) * A - (2 - (L : ℤ)), ?_⟩
        zify [hL_le_sq]
        linarith
      exact Int.natCast_dvd_natCast.mp hq_dvd_Z
    obtain ⟨k, hqk_raw⟩ := hq_dvd_nat
    have hqk : q * k = L ^ 2 - L + 1 := hqk_raw.symm
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, mul_zero] at hqk; omega
      · exact hpos
    have hqkZ : (L : ℤ) ^ 2 - (L : ℤ) + 1 = (q : ℤ) * (k : ℤ) := by
      have h1 : ((q * k : ℕ) : ℤ) = ((L ^ 2 - L + 1 : ℕ) : ℤ) := by exact_mod_cast hqk
      rw [Nat.cast_add, Nat.cast_sub hL_le_sq, Nat.cast_pow, Nat.cast_mul, Nat.cast_one] at h1
      linarith
    have hk_le : k + 3 ≤ q := by
      have hL_le1 : L ≤ q - 1 := by omega
      have hmul : q * k < q * (q - 2) := by
        have hsub_id : L ^ 2 - L = L * (L - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, sq]
        have hle_prod : L * (L - 1) ≤ (q - 1) * (q - 2) :=
          Nat.mul_le_mul hL_le1 (by omega)
        calc q * k = L ^ 2 - L + 1 := hqk
          _ = L * (L - 1) + 1 := by rw [hsub_id]
          _ ≤ (q - 1) * (q - 2) + 1 := by omega
          _ < q * (q - 2) := by
              have hq2 : 2 ≤ q := hq.two_le
              zify [hq.one_le, hq2]
              nlinarith only [hq7]
      have hlt' : k < q - 2 := Nat.lt_of_mul_lt_mul_left hmul
      omega
    have hdiv_q : (k : ℤ) + 2 - (L : ℤ) = (q : ℤ) * A := by
      apply mul_left_cancel₀ hqZ_ne
      calc (q : ℤ) * ((k : ℤ) + 2 - (L : ℤ))
          = ((L : ℤ) ^ 2 - (L : ℤ) + 1) + (q : ℤ) * (2 - (L : ℤ)) := by rw [hqkZ]; ring
        _ = (q : ℤ) ^ 2 * A := hcong
        _ = (q : ℤ) * ((q : ℤ) * A) := by ring
    have hA_lt1 : A < 1 := by
      by_contra h; push Not at h
      have : (q : ℤ) * 1 ≤ (q : ℤ) * A := mul_le_mul_of_nonneg_left h (by omega)
      omega
    have hA_gt_m1 : -1 < A := by
      by_contra h; push Not at h
      have : (q : ℤ) * A ≤ (q : ℤ) * (-1) := mul_le_mul_of_nonneg_left h (by omega)
      omega
    have hA0 : A = 0 := by omega
    have hL_eq : L = k + 2 := by rw [hA0, mul_zero] at hdiv_q; omega
    have hqk_eq : q * k = k * (k + 3) + 3 := by
      have h1 : (q : ℤ) * (k : ℤ) = ((k : ℤ) + 2) ^ 2 - ((k : ℤ) + 2) + 1 := by
        rw [← hqkZ, hL_eq]; push_cast; ring
      have h2 : (q : ℤ) * (k : ℤ) = (k : ℤ) * ((k : ℤ) + 3) + 3 := by linarith
      exact_mod_cast h2
    have hprod3 : k * (q - (k + 3)) = 3 := by
      rw [Nat.mul_sub_left_distrib, mul_comm k q, hqk_eq]
      omega
    have hk_le3 : k ≤ 3 := Nat.le_of_dvd (by decide) ⟨q - (k + 3), hprod3.symm⟩
    interval_cases k <;> omega

/-- **Unconditional Pure-`ℕ` Reciprocity No-Go (ZERO `abc`!)**:
for EVERY odd prime `p ≡ 1 [MOD 4]` and EVERY odd prime `q ≠ p`,
`p ∣ q ^ 2 + q + 1 → ¬ (q ^ 2 ∣ σ 1 (p ^ 5))`.
(Unique odd-prime exception for `p ≡ 3 [MOD 4]` is `(q = 7, p = 19)`!) -/
theorem sigma_p5_not_dvd_sq_of_dvd_phi3_unconditional
    {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hq_odd : Odd q)
    (hqp : q ≠ p) (hdvd : p ∣ q ^ 2 + q + 1) :
    ¬ (q ^ 2 ∣ σ 1 (p ^ 5)) := by
  have _ := hqp
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  intro hq2_dvd
  by_cases hq7 : 7 < q
  · have hq3 : 3 < q := by omega
    have hcases := sigma_p5_dvd_pow_cases_lba5z hp hp_odd hq hq3 (by decide) hq2_dvd
    rcases hcases with hA | hBC
    · have hp1_pos : 0 < (p + 1) / 2 := by omega
      have hle_A : q ^ 2 ≤ (p + 1) / 2 := Nat.le_of_dvd hp1_pos hA
      have h2q2 : 2 * q ^ 2 ≤ p + 1 := by omega
      have hp_le : p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hdvd
      nlinarith
    · have hdvd' : p ∣ σ 1 (q ^ (2 * 1)) := by
        rw [mul_one, sigma_one_prime_pow hq 2]
        have hsum : ∑ i ∈ Finset.range 3, q ^ i = q ^ 2 + q + 1 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          ring
        rwa [hsum]
      have hBC' : q ^ 2 ∣ p ^ 2 + p + 1 ∨ q ^ 2 ∣ p ^ 2 - p + 1 := hBC.symm
      have hL_ge := quadratic_reciprocity_sq_jump_general_e hp hp_odd hq hq7 (le_refl 1) hdvd' hBC'
      have hσ_eq : σ 1 (q ^ (2 * 1)) = q ^ 2 + q + 1 := by
        rw [mul_one, sigma_one_prime_pow hq 2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        ring
      rw [hσ_eq] at hL_ge
      have hqp_le : q * p ≤ q ^ 2 + q + 1 := by
        calc q * p ≤ ((q ^ 2 + q + 1) / p) * p := Nat.mul_le_mul_right p hL_ge
          _ = q ^ 2 + q + 1 := Nat.div_mul_cancel hdvd
      have hp_le_q1 : p ≤ q + 1 := by nlinarith
      rcases hBC with hB | hC
      · obtain ⟨c, hc⟩ := hB
        have hp_le_sq : p ≤ p ^ 2 := by nlinarith
        have hB_odd : Odd (p ^ 2 - p + 1) := by
          rcases hp_odd with ⟨t, rfl⟩
          refine ⟨2 * t ^ 2 + t, ?_⟩
          zify [hp_le_sq]; ring
        have hc_odd : Odd c := odd_of_dvd_odd_lba5z hB_odd ⟨q ^ 2, by rw [hc, mul_comm]⟩
        have hc_ne1 : c ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hc
          rcases le_or_gt p q with h | h
          · have hlt : p ^ 2 - p + 1 < p ^ 2 := by omega
            have hsq : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h 2
            omega
          · have h1' : q + 1 ≤ p := h
            zify [hp_le_sq] at hc
            nlinarith
        have hc3 : 3 ≤ c := by rcases hc_odd with ⟨t, ht⟩; omega
        have h3q2 : 3 * q ^ 2 ≤ p ^ 2 - p + 1 := by rw [hc]; nlinarith
        have hle_phi : p ^ 2 - p + 1 ≤ p ^ 2 + p + 1 := by omega
        nlinarith
      · obtain ⟨c, hc⟩ := hC
        have hC_odd : Odd (p ^ 2 + p + 1) := by
          rcases hp_odd with ⟨t, rfl⟩
          exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
        have hc_odd : Odd c := odd_of_dvd_odd_lba5z hC_odd ⟨q ^ 2, by rw [hc, mul_comm]⟩
        have hc_ne1 : c ≠ 1 := by
          intro h1
          rw [h1, mul_one] at hc
          rcases le_or_gt q p with h | h <;> nlinarith
        have hc3 : 3 ≤ c := by rcases hc_odd with ⟨t, ht⟩; omega
        have h3q2 : 3 * q ^ 2 ≤ p ^ 2 + p + 1 := by rw [hc]; nlinarith
        nlinarith
  · -- Small odd primes `q ∈ {3, 5, 7}`
    have hq_le7 : q ≤ 7 := by omega
    have hq_ge3 : 3 ≤ q := by have := hq.two_le; rcases hq_odd with ⟨t, rfl⟩; omega
    interval_cases q
    · -- `q = 3`: `p ∣ 13` ⇒ `p = 13`, check `¬ (9 ∣ σ 1 (13 ^ 5))`
      have hp13 : p = 13 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).mp (by simpa using hdvd)
      rw [hp13, sigma_one_prime_pow (by norm_num : Nat.Prime 13) 5] at hq2_dvd
      revert hq2_dvd; decide
    · exfalso; exact absurd hq (by norm_num)
    · -- `q = 5`: `p ∣ 31` ⇒ `p = 31`, contradicts `p % 4 = 1`
      have hp31 : p = 31 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31)).mp (by simpa using hdvd)
      omega
    · exfalso; exact absurd hq (by norm_num)
    · -- `q = 7`: `p ∣ 57 = 3 * 19` ⇒ `p = 3 ∨ p = 19`, both `% 4 = 3`
      have hd57 : p ∣ 3 * 19 := by simpa using hdvd
      rcases hp.dvd_mul.mp hd57 with h3 | h19
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19)).mp h19; omega

/-- Immediate pure-`ℕ` corollary: in ANY `α = 5` OPN, every `e_q = 1` Euler preimage satisfies
`¬ (q ∣ P.v)` (`S_{v,1} = ∅`)! -/
theorem alpha_five_e1_preimage_not_dvd_v
    {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq : q ∈ eulerPreimages P) (he1 : P.m.factorization q = 1) :
    ¬ (q ∣ P.v) := by
  intro hqv
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_odd : Odd q := by
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
    exact odd_of_dvd_odd_lba5z hodd hq_n
  have hqp : q ≠ P.p := by
    intro h
    have hdvd : P.p ∣ P.m := h ▸ Nat.dvd_of_mem_primeFactors hqm
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hdvd : P.p ∣ q ^ 2 + q + 1 := by
    have h1 := (Finset.mem_filter.mp hq).2
    rw [he1, mul_one, sigma_one_prime_pow hq_pr 2] at h1
    have hsum : ∑ i ∈ Finset.range 3, q ^ i = q ^ 2 + q + 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    rwa [hsum] at h1
  have hq2_dvd : q ^ 2 ∣ σ 1 (P.p ^ 5) := by
    rw [← hα5, P.hsigma_p]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqv 2) (2 * P.s)
  exact sigma_p5_not_dvd_sq_of_dvd_phi3_unconditional P.hp_prime P.hp4 hq_pr hq_odd hqp hdvd hq2_dvd

/-! ### Block 5 — Complete 0-`Poly` Structural Collapse of `|S_p| = 4` & `|S_p| = 5` + Master Theorem -/

private theorem p_lt_two_mul_q_pow_2e_lba5z {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P) : P.p < 2 * q ^ (2 * P.m.factorization q) := by
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hσ_pos := sigma_pp_pos_lba5z hq_pr (2 * P.m.factorization q)
  have hp_le := Nat.le_of_dvd hσ_pos (Finset.mem_filter.mp hq).2
  exact lt_of_le_of_lt hp_le (sigma_pp_lt_two_mul_pow_lba5z hq_pr (2 * P.m.factorization q))

/-- **Complete `|S_p| = 4` Structural Collapse (`n ≥ K (1 / 96) ^ 209`, 0 `Poly`)**:
above `K (1 / 96) ^ 209`, when `(eulerPreimages P).card = 4`, the unique `v_p = 2` preimage
`q₁` has `q₁ ∣ P.u` and `e₁ ∈ {1, 2}`, and ALL THREE remaining preimages `q ∈ (eulerPreimages P).erase q₁`
satisfy `q ∈ eulerPreimagesSqfreeS P ∧ ¬ (q ∣ P.u) ∧ ¬ (q ∣ P.v)`! -/
theorem resLockBAlpha5_card4_structural_collapse_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hodd : Odd n) (hB : ResLockBAlpha5 a b R S n P)
    (hcard4 : (eulerPreimages P).card = 4) (hn209 : K (1 / 96) ^ 209 ≤ (n : ℝ)) :
    ∃ q₁ ∈ eulerPreimages P,
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 ∧
      q₁ ∣ P.u ∧ (P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) ∧
      ∀ q ∈ (eulerPreimages P).erase q₁,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∧
        P.m.factorization q = 1 ∧ q ∣ P.s ∧ ¬ (q ∣ P.u) ∧ ¬ (q ∣ P.v) := by
  have hm_pos : 0 < P.m := m_pos_lba5z P
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5z K hABC
  have hval_ge1 : ∀ q ∈ eulerPreimages P,
      1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := fun q hq ↦ by
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (P.hp_prime.dvd_iff_one_le_factorization
      (sigma_pp_pos_lba5z hq_pr _).ne').mp (Finset.mem_filter.mp hq).2
  have hsum5 : ∑ q ∈ eulerPreimages P,
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 5 := by
    have h := (eulerPreimages_sum_factorization_and_card_bounds P).1
    rwa [hB.hα5] at h
  have hex_q1 : ∃ q₁ ∈ eulerPreimages P,
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 := by
    by_contra hno
    push Not at hno
    have hle1 : ∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 1 := fun q hq ↦ by
      have hle2 := hB.hcandA_val q hq
      have hne2 := hno q hq
      omega
    have hsum_le : ∑ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 4 := by
      calc ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
          ≤ ∑ _q ∈ eulerPreimages P, 1 := Finset.sum_le_sum hle1
        _ = (eulerPreimages P).card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ = 4 := hcard4
    omega
  obtain ⟨q₁, hq₁, hv₁2⟩ := hex_q1
  have hq₁m : q₁ ∈ P.m.primeFactors := (Finset.mem_filter.mp hq₁).1
  have hq₁_pr : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁m
  have hq₁_u : q₁ ∣ P.u := by
    rcases resLockBAlpha5_v2_preimage_dvd_u_or_n_lt K hABC hB hq₁ hv₁2 with hqu | hlt
    · exact hqu
    · exfalso
      have hle : K (1 / 96) ^ 68 ≤ K (1 / 96) ^ 209 := pow_le_pow_right₀ hK1.le (by decide)
      linarith
  have he₁_ge1 : 1 ≤ P.m.factorization q₁ :=
    (hq₁_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₁m)
  have he₁_le2 : P.m.factorization q₁ ≤ 2 := hB.hcandA_v2 q₁ hq₁ hv₁2
  have he₁_12 : P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2 := by omega
  have hp97_q1 : (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 := by
    rcases he₁_12 with he1 | he2
    · exact resLockBAlpha5_v2_e1_preimage_abc_96 K hABC P hq₁ he1
        (by simpa only [he1, mul_one] using hv₁2)
    · exact resLockBAlpha5_v2_preimage_abc_96 K hABC P hq₁ he2 hv₁2
  have hv97 : ((4 * eulerVsq P : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
    have h := euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide)
    rwa [hB.hα5] at h
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have h := n_lt_p_pow_3α_lba5z P hm_lt
    rwa [hB.hα5] at h
  set W : ℕ := P.u * Nat.gcd P.s P.v * (P.v / radical P.v)
  have hW_lt : W < 2 * eulerVsq P := W_lt_two_eulerVsq_lba5z P hm_lt
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have hkm_dvd_W : P.m / radical P.m ∣ W := (radical_quotient_m_dvd_u_gcd_Kv P).1
  have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkv_pos : 0 < P.v / radical P.v :=
    Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
  have hW_pos : 0 < W := Nat.mul_pos (Nat.mul_pos P.hu_pos hg_pos) hkv_pos
  have hq₁_W : q₁ ∣ W := dvd_trans hq₁_u ⟨Nat.gcd P.s P.v * (P.v / radical P.v), by dsimp only [W]; ring⟩
  refine ⟨q₁, hq₁, hv₁2, hq₁_u, he₁_12, fun q hq_er ↦ ?_⟩
  have hq_ne : q ≠ q₁ := (Finset.mem_erase.mp hq_er).1
  have hq : q ∈ eulerPreimages P := (Finset.mem_erase.mp hq_er).2
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hvq1 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 := by
    have hsum_er : ∑ r ∈ (eulerPreimages P).erase q₁,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p = 3 := by
      have hadd := Finset.sum_erase_add (eulerPreimages P)
        (fun r ↦ (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) hq₁
      omega
    have hcard_er : ((eulerPreimages P).erase q₁).card = 3 := by
      rw [Finset.card_erase_of_mem hq₁, hcard4]
    have hcard_er2 : (((eulerPreimages P).erase q₁).erase q).card = 2 := by
      rw [Finset.card_erase_of_mem hq_er, hcard_er]
    have hge2 : 2 ≤ ∑ r ∈ ((eulerPreimages P).erase q₁).erase q,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p := by
      calc 2 = (((eulerPreimages P).erase q₁).erase q).card := hcard_er2.symm
        _ = ∑ _r ∈ ((eulerPreimages P).erase q₁).erase q, 1 := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ r ∈ ((eulerPreimages P).erase q₁).erase q,
              (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p :=
            Finset.sum_le_sum fun r hr ↦ hval_ge1 r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
    have hadd2 := Finset.sum_erase_add ((eulerPreimages P).erase q₁)
      (fun r ↦ (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) hq_er
    have hge1 := hval_ge1 q hq
    omega
  have heq_ge1 : 1 ≤ P.m.factorization q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
  have heq1 : P.m.factorization q = 1 := by
    by_contra hne1
    have heq2 : 2 ≤ P.m.factorization q := by omega
    have hq_km : q ^ (P.m.factorization q - 1) ∣ P.m / radical P.m := by
      rw [hq_pr.pow_dvd_iff_le_factorization hkm_pos.ne', fac_div_radical_eq_pred_lba5z hm_pos.ne' q]
    have hcop : Nat.Coprime q₁ (q ^ (P.m.factorization q - 1)) :=
      ((Nat.coprime_primes hq₁_pr hq_pr).mpr hq_ne.symm).pow_right _
    have hprod_le_W : q₁ * q ^ (P.m.factorization q - 1) ≤ W :=
      Nat.le_of_dvd hW_pos (hcop.mul_dvd_of_dvd_of_dvd hq₁_W (dvd_trans hq_km hkm_dvd_W))
    have hp_lt_q := p_lt_two_mul_q_pow_2e_lba5z P hq
    have hexp_le : 2 * P.m.factorization q ≤ 4 * (P.m.factorization q - 1) := by omega
    have hq1_4_p : q₁ ^ 4 * P.p < (4 * eulerVsq P) ^ 4 := by
      calc q₁ ^ 4 * P.p
          < q₁ ^ 4 * (2 * q ^ (2 * P.m.factorization q)) :=
            Nat.mul_lt_mul_of_pos_left hp_lt_q (pow_pos hq₁_pr.pos 4)
        _ ≤ q₁ ^ 4 * (2 * q ^ (4 * (P.m.factorization q - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq_pr.pos hexp_le))
        _ = 2 * (q₁ * q ^ (P.m.factorization q - 1)) ^ 4 := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 16 * (q₁ * q ^ (P.m.factorization q - 1)) ^ 4 := Nat.mul_le_mul_right _ (by decide)
        _ = (2 * (q₁ * q ^ (P.m.factorization q - 1))) ^ 4 := by ring
        _ ≤ (2 * W) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hprod_le_W) 4
        _ < (4 * eulerVsq P) ^ 4 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hq1_4_p_r : (q₁ : ℝ) ^ 4 * (P.p : ℝ) < ((4 * eulerVsq P : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast hq1_4_p
    have hq1_388 : (q₁ : ℝ) ^ 388 < K (1 / 96) ^ 384 * (P.p : ℝ) ^ 315 := by
      have h1 : (q₁ : ℝ) ^ 388 * (P.p : ℝ) ^ 97 < K (1 / 96) ^ 384 * (P.p : ℝ) ^ 412 := by
        calc (q₁ : ℝ) ^ 388 * (P.p : ℝ) ^ 97
            = ((q₁ : ℝ) ^ 4 * (P.p : ℝ)) ^ 97 := by rw [mul_pow, ← pow_mul]
          _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ 97 :=
              pow_lt_pow_left₀ hq1_4_p_r (by positivity) (by decide)
          _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 4 :=
              pow_lt_pow_left₀ hv97 (by positivity) (by decide)
          _ = K (1 / 96) ^ 384 * (P.p : ℝ) ^ 412 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      have hsp : K (1 / 96) ^ 384 * (P.p : ℝ) ^ 412 =
          (K (1 / 96) ^ 384 * (P.p : ℝ) ^ 315) * (P.p : ℝ) ^ 97 := by
        rw [mul_assoc, ← pow_add]
      rw [hsp] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hp2753 : (P.p : ℝ) ^ 2753 < K (1 / 96) ^ 38208 := by
      have h1 : (P.p : ℝ) ^ 18818 < K (1 / 96) ^ 38208 * (P.p : ℝ) ^ 16065 := by
        calc (P.p : ℝ) ^ 18818 = ((P.p : ℝ) ^ 97) ^ 194 := by rw [← pow_mul]
          _ < (K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102) ^ 194 :=
              pow_lt_pow_left₀ hp97_q1 (by positivity) (by decide)
          _ = K (1 / 96) ^ 18624 * ((q₁ : ℝ) ^ 388) ^ 51 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ < K (1 / 96) ^ 18624 * (K (1 / 96) ^ 384 * (P.p : ℝ) ^ 315) ^ 51 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_388 (by positivity) (by decide))
                (by positivity)
          _ = K (1 / 96) ^ 38208 * (P.p : ℝ) ^ 16065 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      have hsp : (P.p : ℝ) ^ 18818 = (P.p : ℝ) ^ 2753 * (P.p : ℝ) ^ 16065 := by rw [← pow_add]
      rw [hsp] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hn_pow : (n : ℝ) ^ 2753 < (K (1 / 96) ^ 209) ^ 2753 := by
      calc (n : ℝ) ^ 2753 < ((P.p : ℝ) ^ 15) ^ 2753 :=
            pow_lt_pow_left₀ hn15 (by positivity) (by decide)
        _ = ((P.p : ℝ) ^ 2753) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (K (1 / 96) ^ 38208) ^ 15 := pow_lt_pow_left₀ hp2753 (by positivity) (by decide)
        _ = K (1 / 96) ^ 573120 := by rw [← pow_mul]
        _ ≤ K (1 / 96) ^ 575377 := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 96) ^ 209) ^ 2753 := by rw [← pow_mul]
    have hn_lt : (n : ℝ) < K (1 / 96) ^ 209 := lt_of_pow_lt_pow_left₀ 2753 (by positivity) hn_pow
    linarith
  have hq_nv : ¬ (q ∣ P.v) := alpha_five_e1_preimage_not_dvd_v hodd P hB.hα5 hq heq1
  have hq_nu : ¬ (q ∣ P.u) := by
    intro hqu
    have hcop : Nat.Coprime q₁ q := (Nat.coprime_primes hq₁_pr hq_pr).mpr hq_ne.symm
    have hq1q_W : q₁ * q ≤ W :=
      Nat.le_of_dvd hW_pos (dvd_trans (hcop.mul_dvd_of_dvd_of_dvd hq₁_u hqu)
        ⟨Nat.gcd P.s P.v * (P.v / radical P.v), by dsimp only [W]; ring⟩)
    have hp_lt_2q2 : P.p < 2 * q ^ 2 := by
      have h := p_lt_two_mul_q_pow_2e_lba5z P hq
      rwa [heq1, mul_one] at h
    have hq1_2_p : q₁ ^ 2 * P.p < (4 * eulerVsq P) ^ 2 := by
      calc q₁ ^ 2 * P.p
          < q₁ ^ 2 * (2 * q ^ 2) := Nat.mul_lt_mul_of_pos_left hp_lt_2q2 (pow_pos hq₁_pr.pos 2)
        _ = 2 * (q₁ * q) ^ 2 := by ring
        _ ≤ 4 * (q₁ * q) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = (2 * (q₁ * q)) ^ 2 := by ring
        _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hq1q_W) 2
        _ < (4 * eulerVsq P) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hq1_2_p_r : (q₁ : ℝ) ^ 2 * (P.p : ℝ) < ((4 * eulerVsq P : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hq1_2_p
    have hq1_194 : (q₁ : ℝ) ^ 194 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109 := by
      have h1 : (q₁ : ℝ) ^ 194 * (P.p : ℝ) ^ 97 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 206 := by
        calc (q₁ : ℝ) ^ 194 * (P.p : ℝ) ^ 97
            = ((q₁ : ℝ) ^ 2 * (P.p : ℝ)) ^ 97 := by rw [mul_pow, ← pow_mul]
          _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 2) ^ 97 :=
              pow_lt_pow_left₀ hq1_2_p_r (by positivity) (by decide)
          _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 2 :=
              pow_lt_pow_left₀ hv97 (by positivity) (by decide)
          _ = K (1 / 96) ^ 192 * (P.p : ℝ) ^ 206 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      have hsp : K (1 / 96) ^ 192 * (P.p : ℝ) ^ 206 =
          (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109) * (P.p : ℝ) ^ 97 := by
        rw [mul_assoc, ← pow_add]
      rw [hsp] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hp3850 : (P.p : ℝ) ^ 3850 < K (1 / 96) ^ 19104 := by
      have h1 : (P.p : ℝ) ^ 9409 < K (1 / 96) ^ 19104 * (P.p : ℝ) ^ 5559 := by
        calc (P.p : ℝ) ^ 9409 = ((P.p : ℝ) ^ 97) ^ 97 := by rw [← pow_mul]
          _ < (K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102) ^ 97 :=
              pow_lt_pow_left₀ hp97_q1 (by positivity) (by decide)
          _ = K (1 / 96) ^ 9312 * ((q₁ : ℝ) ^ 194) ^ 51 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ < K (1 / 96) ^ 9312 * (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109) ^ 51 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_194 (by positivity) (by decide))
                (by positivity)
          _ = K (1 / 96) ^ 19104 * (P.p : ℝ) ^ 5559 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      have hsp : (P.p : ℝ) ^ 9409 = (P.p : ℝ) ^ 3850 * (P.p : ℝ) ^ 5559 := by rw [← pow_add]
      rw [hsp] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hn_pow : (n : ℝ) ^ 3850 < (K (1 / 96) ^ 75) ^ 3850 := by
      calc (n : ℝ) ^ 3850 < ((P.p : ℝ) ^ 15) ^ 3850 :=
            pow_lt_pow_left₀ hn15 (by positivity) (by decide)
        _ = ((P.p : ℝ) ^ 3850) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (K (1 / 96) ^ 19104) ^ 15 := pow_lt_pow_left₀ hp3850 (by positivity) (by decide)
        _ = K (1 / 96) ^ 286560 := by rw [← pow_mul]
        _ ≤ K (1 / 96) ^ 288750 := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 96) ^ 75) ^ 3850 := by rw [← pow_mul]
    have hn_lt75 : (n : ℝ) < K (1 / 96) ^ 75 := lt_of_pow_lt_pow_left₀ 3850 (by positivity) hn_pow
    have hle : K (1 / 96) ^ 75 ≤ K (1 / 96) ^ 209 := pow_le_pow_right₀ hK1.le (by decide)
    linarith
  have hq_s : q ∣ P.s := by
    have hq_dvd_m : q ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hqm
    rcases hq_pr.dvd_mul.mp hq_dvd_m with hsu | hv
    · exact (hq_pr.dvd_mul.mp hsu).resolve_right hq_nu
    · exact absurd hv hq_nv
  exact ⟨hvq1, heq1, hq_s, hq_nu, hq_nv⟩

/-- **Sharp `|S_p| = 5` Weighted Bound (`n ≥ K (1 / 96) ^ 79`, Oracle-2 Tightening!)**:
applying `eulerPreimages_product_miracle_pure_nat` directly to `S_{u,1}` and `S_{≥2}` gives
`2 * A(S_{u,1}) + A(S_{≥2}) ≤ 4` above `K (1 / 96) ^ 79` (sharper than `K(1/96)^279`!),
forcing `1 ≤ (eulerPreimagesSqfreeS P).card`! -/
theorem resLockBAlpha5_card5_weighted_bound_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hodd : Odd n) (hB : ResLockBAlpha5 a b R S n P)
    (hn79 : K (1 / 96) ^ 79 ≤ (n : ℝ)) :
    2 * eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
        eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ≤ 4 ∧
    1 ≤ (eulerPreimagesSqfreeS P).card := by
  classical
  set S_u1 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)
  set S_ge2 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)
  have hSu1_sub : S_u1 ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSge2_sub : S_ge2 ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisj : Disjoint S_u1 S_ge2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have he1 := (Finset.mem_filter.mp h1).2.1
    have he2 := (Finset.mem_filter.mp h2).2
    omega
  have hm_pos : 0 < P.m := m_pos_lba5z P
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  set W : ℕ := P.u * Nat.gcd P.s P.v * (P.v / radical P.v)
  have hW_lt : W < 2 * eulerVsq P := W_lt_two_eulerVsq_lba5z P hm_lt
  have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkv_pos : 0 < P.v / radical P.v :=
    Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
  have hW_pos : 0 < W := Nat.mul_pos (Nat.mul_pos P.hu_pos hg_pos) hkv_pos
  have hkm_dvd_W : P.m / radical P.m ∣ W := (radical_quotient_m_dvd_u_gcd_Kv P).1
  have hmir1 := (eulerPreimages_product_miracle_pure_nat P S_u1 hSu1_sub).2
  have hmir2 := (eulerPreimages_product_miracle_pure_nat P S_ge2 hSge2_sub).2
  have hprod1_eq : ∏ q ∈ S_u1, q ^ P.m.factorization q = ∏ q ∈ S_u1, q := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2.1, pow_one]
  rw [hprod1_eq] at hmir1
  have hmir1_sq : P.p ^ (2 * eulerPreimagesValSum P S_u1) < 4 * (∏ q ∈ S_u1, q) ^ 4 := by
    have hsq := Nat.pow_lt_pow_left hmir1 (by decide : 2 ≠ 0)
    calc P.p ^ (2 * eulerPreimagesValSum P S_u1)
        = (P.p ^ eulerPreimagesValSum P S_u1) ^ 2 := by rw [← pow_mul, mul_comm]
      _ < (2 * (∏ q ∈ S_u1, q) ^ 2) ^ 2 := hsq
      _ = 4 * (∏ q ∈ S_u1, q) ^ 4 := by ring
  have hprod2_le : (∏ q ∈ S_ge2, q ^ P.m.factorization q) ^ 2 ≤
      (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSge2_sub hq)
    have h2 : 2 ≤ P.m.factorization q := (Finset.mem_filter.mp hq).2
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hq_pr.pos (by omega)
  have hmir2' : P.p ^ eulerPreimagesValSum P S_ge2 <
      2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4 :=
    lt_of_lt_of_le hmir2 (Nat.mul_le_mul_left 2 hprod2_le)
  have hprod_dvd_W : (∏ q ∈ S_u1, q) * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ∣ W := by
    let f : ℕ → ℕ := fun q ↦ if q ∈ S_u1 then 1 else P.m.factorization q - 1
    have hcongr1 : ∏ q ∈ S_u1, q = ∏ q ∈ S_u1, q ^ f q := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      simp only [f, hq, ↓reduceIte, pow_one]
    have hcongr2 : ∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1) = ∏ q ∈ S_ge2, q ^ f q := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hnot : q ∉ S_u1 := Finset.disjoint_right.mp hdisj hq
      simp only [f, hnot, ↓reduceIte]
    rw [hcongr1, hcongr2, ← Finset.prod_union hdisj]
    refine prod_pow_dvd_of_prime_pow_dvd_lba5z (S_u1 ∪ S_ge2) f ?_ ?_
    · intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact Nat.prime_of_mem_primeFactors (hSu1_sub h1)
      · exact Nat.prime_of_mem_primeFactors (hSge2_sub h2)
    · intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · simp only [f, h1, ↓reduceIte, pow_one]
        exact dvd_trans (Finset.mem_filter.mp h1).2.2
          ⟨Nat.gcd P.s P.v * (P.v / radical P.v), by dsimp only [W]; ring⟩
      · have hnot : q ∉ S_u1 := Finset.disjoint_right.mp hdisj h2
        simp only [f, hnot, ↓reduceIte]
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hSge2_sub h2)
        have hq_km : q ^ (P.m.factorization q - 1) ∣ P.m / radical P.m := by
          rw [hq_pr.pow_dvd_iff_le_factorization hkm_pos.ne',
            fac_div_radical_eq_pred_lba5z hm_pos.ne' q]
        exact dvd_trans hq_km hkm_dvd_W
  have hprod_le_W : (∏ q ∈ S_u1, q) * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ≤ W :=
    Nat.le_of_dvd hW_pos hprod_dvd_W
  have hweight_lt : P.p ^ (2 * eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2) <
      (4 * eulerVsq P) ^ 4 := by
    calc P.p ^ (2 * eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2)
        = P.p ^ (2 * eulerPreimagesValSum P S_u1) * P.p ^ eulerPreimagesValSum P S_ge2 :=
          pow_add _ _ _
      _ < (4 * (∏ q ∈ S_u1, q) ^ 4) * (2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4) :=
          Nat.mul_lt_mul_of_lt_of_lt hmir1_sq hmir2'
      _ = 8 * ((∏ q ∈ S_u1, q) * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1))) ^ 4 := by
          rw [mul_pow]; ring
      _ ≤ 8 * W ^ 4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hprod_le_W 4)
      _ < 8 * (2 * eulerVsq P) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hW_lt (by decide)) (by decide)
      _ = 128 * (eulerVsq P) ^ 4 := by ring
      _ ≤ 256 * (eulerVsq P) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (4 * eulerVsq P) ^ 4 := by ring
  have hle4 : 2 * eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2 ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ 2 * eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2 := by omega
    have hpα_lt : P.p ^ P.α < (4 * eulerVsq P) ^ 4 := by
      rw [hB.hα5]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right P.hp_prime.pos hge5) hweight_lt
    have hn_lt := (p_pow_alpha_lt_vsq4_imp_bounds_lba5z K hABC P (by rw [hB.hα5]) hm_lt hpα_lt).2
    linarith
  have hsqfree_card : 1 ≤ (eulerPreimagesSqfreeS P).card := by
    by_contra hlt1
    have hempty : eulerPreimagesSqfreeS P = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hsub : eulerPreimages P ⊆ S_u1 ∪ S_ge2 := by
      intro q hq
      have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
      have he1 : 1 ≤ P.m.factorization q :=
        (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
      by_cases h2 : 2 ≤ P.m.factorization q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2⟩)
      · have heq1 : P.m.factorization q = 1 := by omega
        have hnv : ¬ (q ∣ P.v) := alpha_five_e1_preimage_not_dvd_v hodd P hB.hα5 hq heq1
        by_cases hqu : q ∣ P.u
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, heq1, hqu⟩)
        · exfalso
          have hq_dvd_m : q ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hqm
          have hqs : q ∣ P.s := by
            rcases hq_pr.dvd_mul.mp hq_dvd_m with hsu | hv
            · exact (hq_pr.dvd_mul.mp hsu).resolve_right hqu
            · exact absurd hv hnv
          have hmem : q ∈ eulerPreimagesSqfreeS P :=
            Finset.mem_filter.mpr ⟨hq, hqs, heq1⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty q hmem
    have hsum5 : eulerPreimagesValSum P (eulerPreimages P) = 5 := by
      have h := (eulerPreimages_sum_factorization_and_card_bounds P).1
      rwa [hB.hα5] at h
    have hsum_le : eulerPreimagesValSum P (eulerPreimages P) ≤
        eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2 := by
      unfold eulerPreimagesValSum
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset hsub
    omega
  exact ⟨hle4, hsqfree_card⟩

/-- **Unified 0-`Poly` Master Summary for `ResLockBAlpha5`** (combining Blocks 2–5):
above `K (1 / 96) ^ 209`: `P.p % 12 = 1`, `4 ≤ |S_p| ≤ 5`, every `q ∈ S_p` has `r_q = 1 ∧ b_q = 0`,
`S_{v,1} = ∅`, `1 ≤ |S_1^s|`, and either `|S_p| = 4` (with `q₂, q₃, q₄ ∈ S_1^s`) or `|S_p| = 5`
(with `2 * A(S_{u,1}) + A(S_{≥2}) ≤ 4`). -/
theorem resLockBAlpha5_complete_zero_poly_master
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hodd : Odd n) (hB : ResLockBAlpha5 a b R S n P)
    (hn209 : K (1 / 96) ^ 209 ≤ (n : ℝ)) :
    P.p % 12 = 1 ∧
    4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5 ∧
    (∀ q ∈ eulerPreimages P,
      eulerPreimageOrderQuot P q = 1 ∧ eulerPreimageLiftVal P q = 0 ∧
      (P.m.factorization q = 1 → ¬ (q ∣ P.v))) ∧
    1 ≤ (eulerPreimagesSqfreeS P).card ∧
    (2 * eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
        eulerPreimagesValSum P
          ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ≤ 4) := by
  have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5z K hABC
  have hn51 : K (1 / 96) ^ 51 ≤ (n : ℝ) :=
    le_trans (pow_le_pow_right₀ hK1.le (by decide)) hn209
  have hn68 : K (1 / 96) ^ 68 ≤ (n : ℝ) :=
    le_trans (pow_le_pow_right₀ hK1.le (by decide)) hn209
  have hn79 : K (1 / 96) ^ 79 ≤ (n : ℝ) :=
    le_trans (pow_le_pow_right₀ hK1.le (by decide)) hn209
  have hp12 : P.p % 12 = 1 := by
    have hp4 : P.p % 4 = 1 := P.hp4
    have hp3_ne0 : P.p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ P.p := Nat.dvd_of_mod_eq_zero h0
      have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
      have := hB.hp13; omega
    have hp3_ne2 : P.p % 3 ≠ 2 := by
      intro h32
      have hlt := (resLockBAlpha5_mod3_eq2_all_closed_of_effective_abc K hABC hB h32).2
      linarith
    omega
  have htight := (resLockBAlpha5_effective_abc_master_tight K hABC hB).1 hn68
  have hall_q : ∀ q ∈ eulerPreimages P,
      eulerPreimageOrderQuot P q = 1 ∧ eulerPreimageLiftVal P q = 0 ∧
      (P.m.factorization q = 1 → ¬ (q ∣ P.v)) := by
    intro q hq
    have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq
    dsimp only at hdecomp
    have hr_odd : Odd (eulerPreimageOrderQuot P q) := hdecomp.2.2.2.2.1
    have hr1 : eulerPreimageOrderQuot P q = 1 := by
      by_contra hne1
      have hr3 : 3 ≤ eulerPreimageOrderQuot P q := by rcases hr_odd with ⟨t, ht⟩; omega
      have hlt := (resLockBAlpha5_surplus_preimage_closed_of_effective_abc K hABC hodd hB hq hr3).2
      linarith
    have hb0 : eulerPreimageLiftVal P q = 0 := by
      unfold eulerPreimageLiftVal
      rw [hr1]
      simp only [Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply]
    exact ⟨hr1, hb0, alpha_five_e1_preimage_not_dvd_v hodd P hB.hα5 hq⟩
  have hcard5 := resLockBAlpha5_card5_weighted_bound_abc K hABC hodd hB hn79
  exact ⟨hp12, htight.1, htight.2.1, hall_q, hcard5.2, hcard5.1⟩

/-! ### Block 6 — Anti-Spoof Filter & Sharpness Witnesses -/

/-- Anti-spoof filter & sharpness witnesses for `LockBAlphaFiveCompleteZeroPoly`:
1. Descartes' spoof `198585576189` (`22021` composite, `α_spoof = 1 ≠ 5`);
2. Sharpness of `p % 4 = 1` in `sigma_p5_not_dvd_sq_of_dvd_phi3_unconditional`:
   for `(q = 7, p = 19)` (`19 % 4 = 3`), `19 ∣ 7^2 + 7 + 1` AND `7^2 ∣ σ 1 (19^5)`!
3. Exact exponent balances (`73/384/79`, `85/289/51`, `2753/38208/209`, `3850/19104/75`). -/
theorem descartesSpoof_lockB_alpha5_complete_zero_poly_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    (Nat.Prime 19 ∧ 19 % 4 = 3 ∧ 19 ∣ 7 ^ 2 + 7 + 1 ∧ 7 ^ 2 ∣ σ 1 (19 ^ 5)) ∧
    (5 * 97 - 4 * 103 = 73 ∧ 15 * 384 ≤ 79 * 73) ∧
    (3 * 97 - 2 * 103 = 85 ∧ 15 * 289 = 51 * 85) ∧
    (97 * 194 - 315 * 51 = 2753 ∧ 15 * 38208 ≤ 209 * 2753) ∧
    (97 * 97 - 109 * 51 = 3850 ∧ 15 * 19104 ≤ 75 * 3850) := by
  have h19 : 7 ^ 2 ∣ σ 1 (19 ^ 5) := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 19) 5]
    decide
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by norm_num,
    ⟨by norm_num, by decide, by decide, h19⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end Strategy.Proofs
