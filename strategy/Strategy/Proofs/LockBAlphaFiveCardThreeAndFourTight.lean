module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LinearForms2Log.Pell7AndDrisApplications
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lock B (`α = 5`) — Tight *abc* Closures for `|S_p| = 3` (All `p`), `|S_p| = 4` (`p % 3 = 2`), and `gcd(p - 1, 105) = 1`

Full formalization in Lean 4 (`v4.37.0`, zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global `instance` [`IMP-06`]):

1. **Block 1 — Sharpened Euler-*abc* with `Nat.gcd P.s P.v`, `e = 1, v_p = 2` Bound, and `σ(p^5)` Coprimality**:
   - **`euler_eq_v_gcd_upper_of_effective_abc_96`**:
     `((4 * P.v * Nat.gcd P.s P.v : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98)`.
   - **`resLockBAlpha5_v2_e1_preimage_abc_96`**:
     `(P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q : ℝ) ^ 102` for `e_q = 1, v_p(σ(q^2)) = 2`.
   - **`sigma_p5_three_factors_coprime_prime_gt3`**:
     pure `ℕ`, `q ^ k ∣ σ 1 (p ^ 5) → q ^ k ≤ p ^ 2 + p + 1` for odd prime `p` and prime `q > 3`.
2. **Block 2 — `v_p = 2 → q ∣ P.u` Dichotomy & Complete Closure of `|S_p| = 3` (ALL `P.p`)**:
   - **`resLockBAlpha5_v2_preimage_dvd_u_or_n_lt`**:
     `q ∣ P.u ∨ (n : ℝ) < K (1 / 96) ^ 68` for every `q ∈ eulerPreimages P` with `v_p = 2`.
   - **`resLockBAlpha5_card3_all_p_closed_of_effective_abc`**:
     eliminates `|S_p| = 3` for ALL `P.p` (dropping `P.p % 3 = 2`!) with bound `n < K (1 / 96) ^ 68`.
3. **Block 3 — Complete Closure of `|S_p| = 4` (`P.p % 3 = 2`) & `gcd(P.p - 1, 105) = 1`**:
   - Pure-`ℕ` factorization bounds `m_fac_le_two_u_v_gcd_of_ge_two`,
     `four_mul_m_fac_le_five_u_four_v_four_gcd_of_ge_five`, and
     `resLockBAlpha5_gcd105_eq1_min_exp_five_unconditional`.
   - **`resLockBAlpha5_mod3_eq2_card4_closed_of_effective_abc`**:
     eliminates `|S_p| = 4` when `P.p % 3 = 2` (`(P.p : ℝ) ^ 2141 < K (1 / 96) ^ 48000`,
     `(n : ℝ) < K (1 / 96) ^ 337`), forcing `|S_p| = 5` and `v_p = 1` everywhere above `K (1 / 96) ^ 337`.
   - **`resLockBAlpha5_gcd105_eq1_closed_of_effective_abc`**:
     eliminates `P.p % 3 = 2 ∧ ¬ (5 ∣ P.p - 1) ∧ ¬ (7 ∣ P.p - 1)`
     (`(P.p : ℝ) ^ 43 < K (1 / 96) ^ 864`, `(n : ℝ) < K (1 / 96) ^ 302`).
4. **Block 4 — Unified Master Theorem & Anti-Spoof Filter**:
   - **`resLockBAlpha5_effective_abc_master_tight`** and **`descartesSpoof_lockB_alpha5_tight_filter`**.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Private helpers (`_lba5t`) -/

private theorem rpow_97_96_pow96_lba5t {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 + 1 / 96 : ℝ)) ^ 96 = x ^ 97 := by
  rw [← Real.rpow_natCast (x ^ _) 96, ← Real.rpow_mul hx]
  norm_num

private theorem one_lt_K_96_lba5t (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    1 < K (1 / 96) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
  norm_num at h7
  linarith

private theorem two_lt_K_96_lba5t (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    2 < K (1 / 96) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
  norm_num at h7
  linarith

private theorem n_lt_p15_lba5t {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) : (n : ℝ) < (P.p : ℝ) ^ 15 := by
  have hnat : n < P.p ^ 15 := by
    calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ = P.p ^ 5 * P.m ^ 2 := by rw [hB.hα5]
      _ < P.p ^ 5 * (P.p ^ 5) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hB.hm_lt (by decide))
            (pow_pos P.hp_prime.pos 5)
      _ = P.p ^ 15 := by ring
  exact_mod_cast hnat

private theorem sigma_pp_pos_lba5t {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem p_lt_two_mul_q_pow_2e_lba5t {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P) : P.p < 2 * q ^ (2 * P.m.factorization q) := by
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) :=
    sigma_pp_pos_lba5t hq_pr (2 * P.m.factorization q)
  have hp_le_σ : P.p ≤ σ 1 (q ^ (2 * P.m.factorization q)) :=
    Nat.le_of_dvd hσ_pos (Finset.mem_filter.mp hq).2
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * P.m.factorization q)
  have hq2 : 2 ≤ q := hq_pr.two_le
  have hmul : (q - 1) * σ 1 (q ^ (2 * P.m.factorization q)) <
      (q - 1) * (2 * q ^ (2 * P.m.factorization q)) := by
    have hq_le : q ≤ 2 * (q - 1) := by omega
    calc (q - 1) * σ 1 (q ^ (2 * P.m.factorization q))
        < q ^ (2 * P.m.factorization q + 1) := by omega
      _ = q * q ^ (2 * P.m.factorization q) := by rw [pow_succ']
      _ ≤ 2 * (q - 1) * q ^ (2 * P.m.factorization q) := Nat.mul_le_mul_right _ hq_le
      _ = (q - 1) * (2 * q ^ (2 * P.m.factorization q)) := by ring
  exact lt_of_le_of_lt hp_le_σ (Nat.lt_of_mul_lt_mul_left hmul)

private theorem sqfree_s_fac_le_one_lba5t {n : ℕ} (P : OddPerfectParams n) (q : ℕ) :
    P.s.factorization q ≤ 1 := by
  by_cases hqp : q.Prime
  · by_contra hgt
    have hsq : q ^ 2 ∣ P.s := (hqp.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
    exact hqp.not_isUnit (P.hs_squarefree q (by simpa only [sq] using hsq))
  · rw [Nat.factorization_eq_zero_of_not_prime P.s hqp]; omega

private theorem fac_m_eq_sum_lba5t {n : ℕ} (P : OddPerfectParams n) (q : ℕ) :
    P.m.factorization q = P.s.factorization q + P.u.factorization q + P.v.factorization q := by
  dsimp only [OddPerfectParams.m]
  rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
    Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]

private theorem fac_gcd_sv_eq_min_lba5t {n : ℕ} (P : OddPerfectParams n) (q : ℕ) :
    (Nat.gcd P.s P.v).factorization q = min (P.s.factorization q) (P.v.factorization q) := by
  rw [Nat.factorization_gcd P.hs_pos.ne' P.hv_pos.ne', Finsupp.inf_apply]

private theorem prod_pow_dvd_of_prime_pow_dvd_lba5t {M : ℕ} (T : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) :
    (∏ q ∈ T, q ^ f q) ∣ M := by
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

private theorem prod_lt_prod_of_nonempty_lba5t {T : Finset ℕ} (hT : T.Nonempty)
    {f g : ℕ → ℕ} (hf : ∀ q ∈ T, 0 < f q) (hlt : ∀ q ∈ T, f q < g q) :
    ∏ q ∈ T, f q < ∏ q ∈ T, g q := by
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hlt a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.prod_empty, mul_one]; exact ha_lt
    · have hs_lt := ih hs (fun q hq ↦ hf q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hlt q (Finset.mem_insert_of_mem hq))
      exact Nat.mul_lt_mul_of_lt_of_lt ha_lt hs_lt

private theorem val_bounds_lba5t {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) {q : ℕ} (hq : q ∈ eulerPreimages P) :
    1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∧
    (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2 := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hσ_pos := sigma_pp_pos_lba5t hq_pr (2 * P.m.factorization q)
  exact ⟨(P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp (Finset.mem_filter.mp hq).2,
    hB.hcandA_val q hq⟩

private theorem sum_val_eq_five_lba5t {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) :
    ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 5 := by
  have h := (eulerPreimages_sum_factorization_and_card_bounds P).1
  rwa [hB.hα5] at h

/-! ### Block 1 — Sharpened Euler-*abc* with `Nat.gcd P.s P.v`, `e = 1, v_p = 2` Bound, and `σ(p^5)` Coprimality -/

/-- **Sharpened Euler-*abc* with `Nat.gcd P.s P.v` at `ε = 1 / 96`**:
using `rad(P.s * P.v ^ 2) ≤ (P.s / Nat.gcd P.s P.v) * P.v`, strengthens
`euler_eq_v_upper_of_effective_abc_96` by a full factor of `Nat.gcd P.s P.v`:
`((4 * P.v * Nat.gcd P.s P.v : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98)`. -/
theorem euler_eq_v_gcd_upper_of_effective_abc_96
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) :
    ((4 * P.v * Nat.gcd P.s P.v : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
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
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 96) (by norm_num)
  have habc := hbound 1 ((P.p - 1) * (2 * P.s * P.v ^ 2)) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1))
  have h4_dvd_p1 : 4 ∣ P.p - 1 := by have := P.hp4; omega
  set q4 : ℕ := (P.p - 1) / 4
  have hq4_eq : 4 * q4 = P.p - 1 := Nat.mul_div_cancel' h4_dvd_p1
  have hq4_pos : 0 < q4 := by omega
  have hMpos : 0 < 2 * q4 * s' * P.v * P.p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq4_pos) hs'_pos) P.hv_pos)
      P.hp_prime.pos
  have hR_le_M : R ≤ 2 * q4 * s' * P.v * P.p := by
    refine radical_le_of_primeFactors_dvd hMpos fun r hr_mem ↦ ?_
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_d : r ∣ ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr_mem
    rcases hr.dvd_mul.mp hr_d with hrb | hrp
    · rcases hr.dvd_mul.mp hrb with hrp1 | hr2sv
      · rw [← hq4_eq] at hrp1
        rcases hr.dvd_mul.mp hrp1 with hr4 | hrq4
        · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
          exact dvd_trans hr2 ⟨q4 * s' * P.v * P.p, by ring⟩
        · exact dvd_trans hrq4 ⟨2 * s' * P.v * P.p, by ring⟩
      · rcases hr.dvd_mul.mp hr2sv with hr2s | hrv2
        · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_trans hr2 ⟨q4 * s' * P.v * P.p, by ring⟩
          · rw [← hgs'] at hrs
            rcases hr.dvd_mul.mp hrs with hrg | hrs'
            · exact dvd_trans (dvd_trans hrg hg_dvd_v) ⟨2 * q4 * s' * P.p, by ring⟩
            · exact dvd_trans hrs' ⟨2 * q4 * P.v * P.p, by ring⟩
        · exact dvd_trans (hr.dvd_of_dvd_pow hrv2) ⟨2 * q4 * s' * P.p, by ring⟩
    · exact dvd_trans (hr.dvd_of_dvd_pow hrp) ⟨2 * q4 * s' * P.v, by ring⟩
  have hR_lt : (4 * P.v * g) * R < P.p ^ (P.α + 2) := by
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
    calc (4 * P.v * g) * R
        ≤ (4 * P.v * g) * (2 * q4 * s' * P.v * P.p) := Nat.mul_le_mul_left _ hR_le_M
      _ = (4 * q4) * (2 * (g * s') * P.v ^ 2) * P.p := by ring
      _ = (P.p - 1) * (2 * P.s * P.v ^ 2) * P.p := by rw [hq4_eq, hgs']
      _ < P.p ^ (P.α + 1) * P.p := Nat.mul_lt_mul_of_pos_right hsub P.hp_prime.pos
      _ = P.p ^ (P.α + 2) := by rw [← pow_succ]
  have habc96 : (P.p : ℝ) ^ (96 * (P.α + 1)) < K (1 / 96) ^ 96 * (R : ℝ) ^ 97 := by
    have h1 : (P.p : ℝ) ^ (P.α + 1) < K (1 / 96) * (R : ℝ) ^ (1 + 1 / 96 : ℝ) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
    rw [← pow_mul, mul_comm (P.α + 1) 96, mul_pow, rpow_97_96_pow96_lba5t (Nat.cast_nonneg R)] at hpow
    exact hpow
  have h4vg_rpos : (0 : ℝ) < ((4 * P.v * g : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) P.hv_pos) hg_pos)
  have h4vgR : (((4 * P.v * g : ℕ) : ℝ) * (R : ℝ)) ^ 97 < ((P.p : ℝ) ^ (P.α + 2)) ^ 97 :=
    pow_lt_pow_left₀ (by exact_mod_cast hR_lt) (by positivity) (by decide : 97 ≠ 0)
  have hcomb : ((4 * P.v * g : ℕ) : ℝ) ^ 97 * (P.p : ℝ) ^ (96 * (P.α + 1)) <
      K (1 / 96) ^ 96 * (P.p : ℝ) ^ ((P.α + 2) * 97) := by
    calc ((4 * P.v * g : ℕ) : ℝ) ^ 97 * (P.p : ℝ) ^ (96 * (P.α + 1))
        < ((4 * P.v * g : ℕ) : ℝ) ^ 97 * (K (1 / 96) ^ 96 * (R : ℝ) ^ 97) :=
          mul_lt_mul_of_pos_left habc96 (by positivity)
      _ = K (1 / 96) ^ 96 * (((4 * P.v * g : ℕ) : ℝ) * (R : ℝ)) ^ 97 := by rw [mul_pow]; ring
      _ < K (1 / 96) ^ 96 * ((P.p : ℝ) ^ (P.α + 2)) ^ 97 :=
          mul_lt_mul_of_pos_left h4vgR (by positivity)
      _ = K (1 / 96) ^ 96 * (P.p : ℝ) ^ ((P.α + 2) * 97) := by rw [← pow_mul]
  have hsplit : K (1 / 96) ^ 96 * (P.p : ℝ) ^ ((P.α + 2) * 97) =
      (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98)) * (P.p : ℝ) ^ (96 * (P.α + 1)) := by
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [hsplit] at hcomb
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

/-- **Unified `v_p = 2, e_q = 1` Preimage Bound at `ε = 1 / 96`**:
from `P.p ^ 2 ∣ σ 1 (q ^ 2) = q ^ 2 + q + 1 < (q + 1) ^ 2` and `P.p ≠ q`, we have `P.p < q`,
immediately yielding `(P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q : ℝ) ^ 102` (matching
`resLockBAlpha5_v2_preimage_abc_96` for `e_q = 2`). -/
theorem resLockBAlpha5_v2_e1_preimage_abc_96
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P) (_he1 : P.m.factorization q = 1)
    (hv2 : (σ 1 (q ^ 2)).factorization P.p = 2) :
    (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q : ℝ) ^ 102 := by
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hσ_eq : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq_pr 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hσ_pos : 0 < σ 1 (q ^ 2) := sigma_pp_pos_lba5t hq_pr 2
  have hp2_dvd : P.p ^ 2 ∣ σ 1 (q ^ 2) :=
    (P.hp_prime.pow_dvd_iff_le_factorization hσ_pos.ne').mpr (by omega)
  have hp2_le : P.p ^ 2 ≤ q ^ 2 + q + 1 := hσ_eq ▸ Nat.le_of_dvd hσ_pos hp2_dvd
  have hq_pos : 0 < q := hq_pr.pos
  have hp_le_q : P.p ≤ q := by nlinarith
  have hp_ne_q : P.p ≠ q := by
    intro h
    have hdvd : P.p ∣ P.m := h ▸ Nat.dvd_of_mem_primeFactors hqm
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hp_lt_q : P.p < q := lt_of_le_of_ne hp_le_q hp_ne_q
  have hp_lt_q_r : (P.p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hp_lt_q
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pr.one_le
  have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5t K hABC
  calc (P.p : ℝ) ^ 97 < (q : ℝ) ^ 97 := pow_lt_pow_left₀ hp_lt_q_r (by positivity) (by decide)
    _ ≤ (q : ℝ) ^ 102 := pow_le_pow_right₀ hq_ge1 (by decide)
    _ ≤ K (1 / 96) ^ 96 * (q : ℝ) ^ 102 :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK1.le)

/-- **Pure-`ℕ` Pairwise Coprimality Bound on `σ 1 (p ^ 5)` at Primes `q > 3`**:
since `σ 1 (p ^ 5) = 2 * ((p + 1) / 2) * (p ^ 2 - p + 1) * (p ^ 2 + p + 1)` and the three
factors are pairwise coprime at every prime `q > 3`, any prime power `q ^ k ∣ σ 1 (p ^ 5)`
divides a single factor and satisfies `q ^ k ≤ p ^ 2 + p + 1`. -/
theorem sigma_p5_three_factors_coprime_prime_gt3
    {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hq3 : 3 < q) :
    ∀ k : ℕ, q ^ k ∣ σ 1 (p ^ 5) → q ^ k ≤ p ^ 2 + p + 1 := by
  intro k hdvd
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hp_odd with ⟨t, rfl⟩
    omega
  have h2_p1 : 2 ∣ p + 1 := by rcases hp_odd with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
  set A : ℕ := (p + 1) / 2
  set B : ℕ := p ^ 2 - p + 1
  set C : ℕ := p ^ 2 + p + 1
  have h2A : 2 * A = p + 1 := Nat.mul_div_cancel' h2_p1
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by dsimp only [B]; nlinarith
  have hC_pos : 0 < C := by dsimp only [C]; nlinarith
  have hA_le_C : A ≤ C := by
    have h1 : A ≤ p + 1 := Nat.div_le_self _ 2
    dsimp only [C]
    nlinarith
  have hB_le_C : B ≤ C := by dsimp only [B, C]; omega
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
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [pow_zero]; omega
  · have hq_ABC : q ∣ A * B * C := dvd_trans (dvd_pow_self q hk_pos.ne') hdvd_ABC
    rcases hq.dvd_mul.mp hq_ABC with hqAB | hqC
    · rcases hq.dvd_mul.mp hqAB with hqA | hqB
      · have hq_nB : ¬ q ∣ B := fun h ↦ hnot_AB ⟨hqA, h⟩
        have hq_nC : ¬ q ∣ C := fun h ↦ hnot_AC ⟨hqA, h⟩
        have hcop_BC : Nat.Coprime (q ^ k) (B * C) :=
          ((hq.coprime_iff_not_dvd.mpr hq_nB).mul_right
            (hq.coprime_iff_not_dvd.mpr hq_nC)).pow_left k
        have hdvd_A : q ^ k ∣ A :=
          hcop_BC.dvd_of_dvd_mul_right (by rwa [mul_assoc] at hdvd_ABC)
        exact le_trans (Nat.le_of_dvd hA_pos hdvd_A) hA_le_C
      · have hq_nA : ¬ q ∣ A := fun h ↦ hnot_AB ⟨h, hqB⟩
        have hq_nC : ¬ q ∣ C := fun h ↦ hnot_BC ⟨hqB, h⟩
        have hcop_AC : Nat.Coprime (q ^ k) (A * C) :=
          ((hq.coprime_iff_not_dvd.mpr hq_nA).mul_right
            (hq.coprime_iff_not_dvd.mpr hq_nC)).pow_left k
        have hdvd_B : q ^ k ∣ B := by
          have hrew : A * B * C = B * (A * C) := by ring
          exact hcop_AC.dvd_of_dvd_mul_right (hrew ▸ hdvd_ABC)
        exact le_trans (Nat.le_of_dvd hB_pos hdvd_B) hB_le_C
    · have hq_nA : ¬ q ∣ A := fun h ↦ hnot_AC ⟨h, hqC⟩
      have hq_nB : ¬ q ∣ B := fun h ↦ hnot_BC ⟨h, hqC⟩
      have hcop_AB : Nat.Coprime (q ^ k) (A * B) :=
        ((hq.coprime_iff_not_dvd.mpr hq_nA).mul_right
          (hq.coprime_iff_not_dvd.mpr hq_nB)).pow_left k
      have hdvd_C : q ^ k ∣ C := hcop_AB.dvd_of_dvd_mul_left hdvd_ABC
      exact Nat.le_of_dvd hC_pos hdvd_C

/-! ### Block 2 — `v_p = 2 → q ∣ P.u` Dichotomy & Complete Closure of `|S_p| = 3` (ALL `P.p`) -/

/-- **Structural Dichotomy for `v_p = 2` Preimages in `ResLockBAlpha5`**:
under `EffectiveABCConjectureStmt K`, every Euler preimage `q ∈ eulerPreimages P` with
`(σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2` either divides `P.u` or forces
`(n : ℝ) < K (1 / 96) ^ 68`. -/
theorem resLockBAlpha5_v2_preimage_dvd_u_or_n_lt
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n q : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P)
    (hq : q ∈ eulerPreimages P)
    (hv2 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2) :
    q ∣ P.u ∨ (n : ℝ) < K (1 / 96) ^ 68 := by
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have he_ge1 : 1 ≤ P.m.factorization q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
  have he_le2 : P.m.factorization q ≤ 2 := hB.hcandA_v2 q hq hv2
  rcases (by omega : P.m.factorization q = 1 ∨ P.m.factorization q = 2) with he1 | he2
  · rw [he1, mul_one] at hv2
    exact Or.inl (hB.he1_v2_pure_u q hq he1 hv2).1
  · by_cases hqu : q ∣ P.u
    · exact Or.inl hqu
    · right
      have hq3 : 3 < q := by
        have hσ4_pos : 0 < σ 1 (q ^ 4) := sigma_pp_pos_lba5t hq_pr 4
        have hv2' : (σ 1 (q ^ 4)).factorization P.p = 2 := by
          simpa only [he2] using hv2
        have hp2_dvd : P.p ^ 2 ∣ σ 1 (q ^ 4) :=
          (P.hp_prime.pow_dvd_iff_le_factorization hσ4_pos.ne').mpr (by omega)
        have h169 : 169 ≤ σ 1 (q ^ 4) := by
          have hp13 := hB.hp13
          have hle := Nat.le_of_dvd hσ4_pos hp2_dvd
          nlinarith
        by_contra hle3
        have hq2 := hq_pr.two_le
        rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl
        · have h31 : σ 1 (2 ^ 4) = 31 := by
            rw [sigma_one_prime_pow (by decide : Nat.Prime 2) 4]
            decide
          omega
        · have h121 : σ 1 (3 ^ 4) = 121 := by
            rw [sigma_one_prime_pow (by decide : Nat.Prime 3) 4]
            decide
          omega
      have hq3_dvd_σp5 : q ^ 3 ∣ σ 1 (P.p ^ 5) := by
        have hu0 : P.u.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqu
        have hsum := fac_m_eq_sum_lba5t P q
        have hs1 := sqfree_s_fac_le_one_lba5t P q
        have hfac_sv2 : 3 ≤ (P.s * P.v ^ 2).factorization q := by
          rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
            Nat.factorization_pow, smul_apply, smul_eq_mul]
          omega
        have hq3_sv2 : q ^ 3 ∣ P.s * P.v ^ 2 :=
          (hq_pr.pow_dvd_iff_le_factorization
            (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne').mpr hfac_sv2
        have hσp5 : σ 1 (P.p ^ 5) = 2 * (P.s * P.v ^ 2) := by
          have h := P.hsigma_p
          rw [hB.hα5] at h
          linarith
        rw [hσp5]
        exact dvd_mul_of_dvd_right hq3_sv2 2
      have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
      have hq3_le : q ^ 3 ≤ P.p ^ 2 + P.p + 1 :=
        sigma_p5_three_factors_coprime_prime_gt3 P.hp_prime hp_odd hq_pr hq3 3 hq3_dvd_σp5
      have hq3_lt : q ^ 3 < 2 * P.p ^ 2 := by
        have := hB.hp13; nlinarith
      have habc : (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q : ℝ) ^ 102 :=
        resLockBAlpha5_v2_preimage_abc_96 K hABC P hq he2 hv2
      have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
      have h2_lt_K : (2 : ℝ) < K (1 / 96) := two_lt_K_96_lba5t K hABC
      have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5t K hABC
      have hp87 : (P.p : ℝ) ^ 87 < K (1 / 96) ^ 390 := by
        have hcube := pow_lt_pow_left₀ habc (by positivity) (by decide : 3 ≠ 0)
        have hq3_r : (q : ℝ) ^ 3 < 2 * (P.p : ℝ) ^ 2 := by exact_mod_cast hq3_lt
        have hq306 : ((q : ℝ) ^ 3) ^ 102 < (2 * (P.p : ℝ) ^ 2) ^ 102 :=
          pow_lt_pow_left₀ hq3_r (by positivity) (by decide : 102 ≠ 0)
        have hcomb : (P.p : ℝ) ^ 291 < (2 : ℝ) ^ 102 * K (1 / 96) ^ 288 * (P.p : ℝ) ^ 204 := by
          calc (P.p : ℝ) ^ 291 = ((P.p : ℝ) ^ 97) ^ 3 := by rw [← pow_mul]
            _ < (K (1 / 96) ^ 96 * (q : ℝ) ^ 102) ^ 3 := hcube
            _ = K (1 / 96) ^ 288 * ((q : ℝ) ^ 3) ^ 102 := by
                rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            _ < K (1 / 96) ^ 288 * (2 * (P.p : ℝ) ^ 2) ^ 102 :=
                mul_lt_mul_of_pos_left hq306 (by positivity)
            _ = (2 : ℝ) ^ 102 * K (1 / 96) ^ 288 * (P.p : ℝ) ^ 204 := by
                rw [mul_pow, ← pow_mul]; ring
        have hsplit : (P.p : ℝ) ^ 291 = (P.p : ℝ) ^ 87 * (P.p : ℝ) ^ 204 := by rw [← pow_add]
        rw [hsplit] at hcomb
        have h87 : (P.p : ℝ) ^ 87 < (2 : ℝ) ^ 102 * K (1 / 96) ^ 288 :=
          lt_of_mul_lt_mul_right hcomb (by positivity)
        have h2pow : (2 : ℝ) ^ 102 < K (1 / 96) ^ 102 :=
          pow_lt_pow_left₀ h2_lt_K (by positivity) (by decide : 102 ≠ 0)
        calc (P.p : ℝ) ^ 87 < (2 : ℝ) ^ 102 * K (1 / 96) ^ 288 := h87
          _ < K (1 / 96) ^ 102 * K (1 / 96) ^ 288 := mul_lt_mul_of_pos_right h2pow (by positivity)
          _ = K (1 / 96) ^ 390 := by rw [← pow_add]
      have hn87 : (n : ℝ) ^ 87 < (K (1 / 96) ^ 68) ^ 87 := by
        calc (n : ℝ) ^ 87 < ((P.p : ℝ) ^ 15) ^ 87 :=
              pow_lt_pow_left₀ (n_lt_p15_lba5t hB) (by positivity) (by decide)
          _ = ((P.p : ℝ) ^ 87) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (K (1 / 96) ^ 390) ^ 15 := pow_lt_pow_left₀ hp87 (by positivity) (by decide)
          _ = K (1 / 96) ^ 5850 := by rw [← pow_mul]
          _ ≤ K (1 / 96) ^ 5916 := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 96) ^ 68) ^ 87 := by rw [← pow_mul]
      exact lt_of_pow_lt_pow_left₀ 87 (by positivity) hn87

/-- **Complete Closure of `|S_p| = 3` for ALL `P.p` (Dropping `P.p % 3 = 2`!)**:
under `EffectiveABCConjectureStmt K`, any `ResLockBAlpha5` instance with `(eulerPreimages P).card = 3`
satisfies `(n : ℝ) < K (1 / 96) ^ 68`, upgrading `ResLockBAlpha5` above `K (1 / 96) ^ 68` to
`4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5` for ALL `P.p`. -/
theorem resLockBAlpha5_card3_all_p_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) :
    ((eulerPreimages P).card = 3 → (n : ℝ) < K (1 / 96) ^ 68) ∧
    (K (1 / 96) ^ 68 ≤ (n : ℝ) →
      4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5) := by
  have hcard3 : (eulerPreimages P).card = 3 → (n : ℝ) < K (1 / 96) ^ 68 := by
    intro h3
    obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hSp_eq⟩ := Finset.card_eq_three.mp h3
    have hsum5 := sum_val_eq_five_lba5t hB
    have hsum_xyz :
        (σ 1 (x₁ ^ (2 * P.m.factorization x₁))).factorization P.p +
        (σ 1 (x₂ ^ (2 * P.m.factorization x₂))).factorization P.p +
        (σ 1 (x₃ ^ (2 * P.m.factorization x₃))).factorization P.p = 5 := by
      rw [hSp_eq,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hx23),
        Finset.sum_singleton] at hsum5
      omega
    have hx1_mem : x₁ ∈ eulerPreimages P := hSp_eq ▸ Finset.mem_insert_self _ _
    have hx2_mem : x₂ ∈ eulerPreimages P :=
      hSp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hx3_mem : x₃ ∈ eulerPreimages P :=
      hSp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hv1 := val_bounds_lba5t hB hx1_mem
    have hv2 := val_bounds_lba5t hB hx2_mem
    have hv3 := val_bounds_lba5t hB hx3_mem
    have hex_pair : ∃ q₁ q₂ : ℕ,
        q₁ ∈ eulerPreimages P ∧ q₂ ∈ eulerPreimages P ∧ q₁ ≠ q₂ ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 ∧
        (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization P.p = 2 := by
      by_cases h1 : (σ 1 (x₁ ^ (2 * P.m.factorization x₁))).factorization P.p = 1
      · exact ⟨x₂, x₃, hx2_mem, hx3_mem, hx23, by omega, by omega⟩
      · by_cases h2 : (σ 1 (x₂ ^ (2 * P.m.factorization x₂))).factorization P.p = 1
        · exact ⟨x₁, x₃, hx1_mem, hx3_mem, hx13, by omega, by omega⟩
        · exact ⟨x₁, x₂, hx1_mem, hx2_mem, hx12, by omega, by omega⟩
    obtain ⟨q₁, q₂, hq1, hq2, h12, hvq1, hvq2⟩ := hex_pair
    rcases resLockBAlpha5_v2_preimage_dvd_u_or_n_lt K hABC hB hq1 hvq1 with hq1_u | hn_lt
    · rcases resLockBAlpha5_v2_preimage_dvd_u_or_n_lt K hABC hB hq2 hvq2 with hq2_u | hn_lt
      · have hq1_pr : q₁.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1
        have hq2_pr : q₂.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq2).1
        have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1_pr hq2_pr).mpr h12
        have hq12_dvd_u : q₁ * q₂ ∣ P.u := hcop12.mul_dvd_of_dvd_of_dvd hq1_u hq2_u
        have hq12_lt_4v : q₁ * q₂ < 4 * P.v := by
          have hle := Nat.le_of_dvd P.hu_pos hq12_dvd_u
          have hu2v := hB.hv_bounds.1
          omega
        have hv2_abc : ∀ q ∈ eulerPreimages P,
            (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 →
            (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q : ℝ) ^ 102 := by
          intro q hq hvq
          have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
          have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
          have he_ge1 : 1 ≤ P.m.factorization q :=
            (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
          have he_le2 : P.m.factorization q ≤ 2 := hB.hcandA_v2 q hq hvq
          rcases (by omega : P.m.factorization q = 1 ∨ P.m.factorization q = 2) with he1 | he2
          · rw [he1, mul_one] at hvq
            exact resLockBAlpha5_v2_e1_preimage_abc_96 K hABC P hq he1 hvq
          · exact resLockBAlpha5_v2_preimage_abc_96 K hABC P hq he2 hvq
        have habc1 := hv2_abc q₁ hq1 hvq1
        have habc2 := hv2_abc q₂ hq2 hvq2
        have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
        have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5t K hABC
        have hp194 : (P.p : ℝ) ^ 194 < K (1 / 96) ^ 192 * (4 * (P.v : ℝ)) ^ 102 := by
          have hmul := mul_lt_mul'' habc1 habc2 (by positivity) (by positivity)
          have hq12_r : ((q₁ * q₂ : ℕ) : ℝ) < 4 * (P.v : ℝ) := by exact_mod_cast hq12_lt_4v
          have hpow102 : ((q₁ * q₂ : ℕ) : ℝ) ^ 102 < (4 * (P.v : ℝ)) ^ 102 :=
            pow_lt_pow_left₀ hq12_r (by positivity) (by decide : 102 ≠ 0)
          have hL : (P.p : ℝ) ^ 97 * (P.p : ℝ) ^ 97 = (P.p : ℝ) ^ 194 := by ring
          have hR : K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 * (K (1 / 96) ^ 96 * (q₂ : ℝ) ^ 102) =
              K (1 / 96) ^ 192 * ((q₁ * q₂ : ℕ) : ℝ) ^ 102 := by push_cast; ring
          rw [hL, hR] at hmul
          exact hmul.trans (mul_lt_mul_of_pos_left hpow102 (by positivity))
        have h4v97 : (4 * (P.v : ℝ)) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
          have h := euler_eq_v_upper_of_effective_abc_96 K hABC P (by rw [hB.hα5])
          rwa [hB.hα5] at h
        have hp8312 : (P.p : ℝ) ^ 8312 < K (1 / 96) ^ 28416 := by
          have h97 := pow_lt_pow_left₀ hp194 (by positivity) (by decide : 97 ≠ 0)
          have h102 := pow_lt_pow_left₀ h4v97 (by positivity) (by decide : 102 ≠ 0)
          have hcomb : (P.p : ℝ) ^ 18818 < K (1 / 96) ^ 28416 * (P.p : ℝ) ^ 10506 := by
            calc (P.p : ℝ) ^ 18818 = ((P.p : ℝ) ^ 194) ^ 97 := by rw [← pow_mul]
              _ < (K (1 / 96) ^ 192 * (4 * (P.v : ℝ)) ^ 102) ^ 97 := h97
              _ = K (1 / 96) ^ 18624 * ((4 * (P.v : ℝ)) ^ 97) ^ 102 := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              _ < K (1 / 96) ^ 18624 * (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 102 :=
                  mul_lt_mul_of_pos_left h102 (by positivity)
              _ = K (1 / 96) ^ 28416 * (P.p : ℝ) ^ 10506 := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
          have hsplit : (P.p : ℝ) ^ 18818 = (P.p : ℝ) ^ 8312 * (P.p : ℝ) ^ 10506 := by
            rw [← pow_add]
          rw [hsplit] at hcomb
          exact lt_of_mul_lt_mul_right hcomb (by positivity)
        have hn8312 : (n : ℝ) ^ 8312 < (K (1 / 96) ^ 68) ^ 8312 := by
          calc (n : ℝ) ^ 8312 < ((P.p : ℝ) ^ 15) ^ 8312 :=
                pow_lt_pow_left₀ (n_lt_p15_lba5t hB) (by positivity) (by decide)
            _ = ((P.p : ℝ) ^ 8312) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ < (K (1 / 96) ^ 28416) ^ 15 := pow_lt_pow_left₀ hp8312 (by positivity) (by decide)
            _ = K (1 / 96) ^ 426240 := by rw [← pow_mul]
            _ ≤ K (1 / 96) ^ 565216 := pow_le_pow_right₀ hK1.le (by decide)
            _ = (K (1 / 96) ^ 68) ^ 8312 := by rw [← pow_mul]
        exact lt_of_pow_lt_pow_left₀ 8312 (by positivity) hn8312
      · exact hn_lt
    · exact hn_lt
  refine ⟨hcard3, fun hn_ge ↦ ?_⟩
  have hle := hB.hcandA_card
  have hne3 : (eulerPreimages P).card ≠ 3 := fun h3 ↦ by
    have := hcard3 h3; linarith
  omega

/-! ### Block 3 — Complete Closure of `|S_p| = 4` (`P.p % 3 = 2`) & `gcd(P.p - 1, 105) = 1` -/

/-- **Pure-`ℕ` Factorization Inequality (`2 ≤ e_q`)**:
for any prime `q` with `2 ≤ P.m.factorization q`, since `P.s` is squarefree and
`g_q = min(s_q, v_q)`, we have `e_q ≤ 2 * u_q + v_q + g_q`. -/
theorem m_fac_le_two_u_v_gcd_of_ge_two {n : ℕ} (P : OddPerfectParams n) (q : ℕ)
    (he2 : 2 ≤ P.m.factorization q) :
    P.m.factorization q ≤
      2 * P.u.factorization q + P.v.factorization q + (Nat.gcd P.s P.v).factorization q := by
  have hsum := fac_m_eq_sum_lba5t P q
  have hs1 := sqfree_s_fac_le_one_lba5t P q
  have hmin := fac_gcd_sv_eq_min_lba5t P q
  omega

/-- **Pure-`ℕ` Factorization Inequality (`5 ≤ e_q`)**:
for any prime `q` with `5 ≤ P.m.factorization q`, since `P.s` is squarefree and
`g_q = min(s_q, v_q)`, we have `4 * e_q ≤ 5 * u_q + 4 * v_q + 4 * g_q`. -/
theorem four_mul_m_fac_le_five_u_four_v_four_gcd_of_ge_five {n : ℕ} (P : OddPerfectParams n) (q : ℕ)
    (he5 : 5 ≤ P.m.factorization q) :
    4 * P.m.factorization q ≤
      5 * P.u.factorization q + 4 * P.v.factorization q + 4 * (Nat.gcd P.s P.v).factorization q := by
  have hsum := fac_m_eq_sum_lba5t P q
  have hs1 := sqfree_s_fac_le_one_lba5t P q
  have hmin := fac_gcd_sv_eq_min_lba5t P q
  omega

/-- **Complete Closure of `|S_p| = 4` when `P.p % 3 = 2`**:
under `EffectiveABCConjectureStmt K`, in `ResLockBAlpha5` with `P.p % 3 = 2`,
`(eulerPreimages P).card = 4` implies `(P.p : ℝ) ^ 2141 < K (1 / 96) ^ 48000` and
`(n : ℝ) < K (1 / 96) ^ 337`. Consequently, above `K (1 / 96) ^ 337`,
`(eulerPreimages P).card = 5` and every `q ∈ eulerPreimages P` has `v_p = 1`. -/
theorem resLockBAlpha5_mod3_eq2_card4_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) (hp32 : P.p % 3 = 2) :
    ((eulerPreimages P).card = 4 →
      (P.p : ℝ) ^ 2141 < K (1 / 96) ^ 48000 ∧ (n : ℝ) < K (1 / 96) ^ 337) ∧
    (K (1 / 96) ^ 337 ≤ (n : ℝ) →
      (eulerPreimages P).card = 5 ∧
      ∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1) := by
  have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5t K hABC
  have hcard4 : (eulerPreimages P).card = 4 →
      (P.p : ℝ) ^ 2141 < K (1 / 96) ^ 48000 ∧ (n : ℝ) < K (1 / 96) ^ 337 := by
    intro h4
    have hsum5 := sum_val_eq_five_lba5t hB
    have hex_q1 : ∃ q₁ ∈ eulerPreimages P,
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 := by
      by_contra hall
      push Not at hall
      have hsum_eq4 : ∑ q ∈ eulerPreimages P,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 4 := by
        calc ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            = ∑ _q ∈ eulerPreimages P, 1 := by
                refine Finset.sum_congr rfl fun q hq ↦ ?_
                have hvb := val_bounds_lba5t hB hq
                have hne2 := hall q hq
                omega
          _ = (eulerPreimages P).card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
          _ = 4 := h4
      omega
    obtain ⟨q₁, hq1, hvq1⟩ := hex_q1
    have heq1 : P.m.factorization q₁ = 2 := by
      have hge := hB.hcandA_p32 hp32 q₁ hq1
      have hle := hB.hcandA_v2 q₁ hq1 hvq1
      omega
    set T : Finset ℕ := (eulerPreimages P).erase q₁
    have hT_card : T.card = 3 := by rw [Finset.card_erase_of_mem hq1, h4]
    have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
    set g : ℕ := Nat.gcd P.s P.v
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P.v P.hs_pos
    have hM_pos : 0 < P.u ^ 2 * P.v * g :=
      Nat.mul_pos (Nat.mul_pos (pow_pos P.hu_pos 2) P.hv_pos) hg_pos
    have hprod_dvd : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ∣ P.u ^ 2 * P.v * g := by
      refine prod_pow_dvd_of_prime_pow_dvd_lba5t (eulerPreimages P) (fun q ↦ P.m.factorization q)
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hle := m_fac_le_two_u_v_gcd_of_ge_two P q (hB.hcandA_p32 hp32 q hq)
      have hfac_M : (P.u ^ 2 * P.v * g).factorization q =
          2 * P.u.factorization q + P.v.factorization q + g.factorization q := by
        rw [Nat.factorization_mul (Nat.mul_pos (pow_pos P.hu_pos 2) P.hv_pos).ne' hg_pos.ne',
          add_apply, Nat.factorization_mul (pow_ne_zero 2 P.hu_pos.ne') P.hv_pos.ne', add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      exact (hq_pr.pow_dvd_iff_le_factorization hM_pos.ne').mpr (hfac_M.symm ▸ hle)
    have hprod_lt : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) < 4 * (P.v * g) ^ 3 := by
      have hle_M := Nat.le_of_dvd hM_pos hprod_dvd
      have hu2v := hB.hv_bounds.1
      have hu2_lt : P.u ^ 2 < 4 * P.v ^ 2 := by nlinarith
      have hg_le_g3 : g ≤ g ^ 3 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hg_pos (by decide : 1 ≤ 3)
      calc ∏ q ∈ eulerPreimages P, q ^ P.m.factorization q
          ≤ P.u ^ 2 * P.v * g := hle_M
        _ < (4 * P.v ^ 2) * P.v * g :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hu2_lt P.hv_pos) hg_pos
        _ = (4 * P.v ^ 3) * g := by ring
        _ ≤ (4 * P.v ^ 3) * g ^ 3 := Nat.mul_le_mul_left _ hg_le_g3
        _ = 4 * (P.v * g) ^ 3 := by ring
    have hp3_lt : P.p ^ 3 < 8 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 := by
      have hprod_p : ∏ _q ∈ T, P.p < ∏ q ∈ T, (2 * q ^ (2 * P.m.factorization q)) :=
        prod_lt_prod_of_nonempty_lba5t hT_nonempty (fun _ _ ↦ P.hp_prime.pos)
          (fun q hq ↦ p_lt_two_mul_q_pow_2e_lba5t P (Finset.mem_of_mem_erase hq))
      rw [Finset.prod_const, hT_card, Finset.prod_mul_distrib, Finset.prod_const, hT_card] at hprod_p
      have hsq_prod : (∏ q ∈ T, q ^ (2 * P.m.factorization q)) =
          (∏ q ∈ T, q ^ P.m.factorization q) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← pow_mul, mul_comm 2]
      rwa [hsq_prod] at hprod_p
    have hkey_nat : q₁ ^ 4 * P.p ^ 3 < (4 * P.v * g) ^ 6 := by
      have hq1_pos : 0 < q₁ ^ 4 := pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1).pos 4
      have hsplit_prod : ∏ q ∈ eulerPreimages P, q ^ P.m.factorization q =
          q₁ ^ 2 * ∏ q ∈ T, q ^ P.m.factorization q := by
        rw [← Finset.mul_prod_erase (eulerPreimages P) (fun q ↦ q ^ P.m.factorization q) hq1, heq1]
      have hsq_lt : (q₁ ^ 2 * ∏ q ∈ T, q ^ P.m.factorization q) ^ 2 < (4 * (P.v * g) ^ 3) ^ 2 := by
        rw [← hsplit_prod]
        exact Nat.pow_lt_pow_left hprod_lt (by decide : 2 ≠ 0)
      calc q₁ ^ 4 * P.p ^ 3
          < q₁ ^ 4 * (8 * (∏ q ∈ T, q ^ P.m.factorization q) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hp3_lt hq1_pos
        _ = 8 * (q₁ ^ 2 * ∏ q ∈ T, q ^ P.m.factorization q) ^ 2 := by ring
        _ < 8 * (4 * (P.v * g) ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq_lt (by decide)
        _ = 128 * (P.v * g) ^ 6 := by ring
        _ ≤ 4 ^ 6 * (P.v * g) ^ 6 := Nat.mul_le_mul_right _ (by decide)
        _ = (4 * P.v * g) ^ 6 := by ring
    have h4vg97 : ((4 * P.v * g : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
      have h := euler_eq_v_gcd_upper_of_effective_abc_96 K hABC P
      rwa [hB.hα5] at h
    have hq1_388 : (q₁ : ℝ) ^ 388 < K (1 / 96) ^ 576 * (P.p : ℝ) ^ 327 := by
      have hkey_r : (q₁ : ℝ) ^ 4 * (P.p : ℝ) ^ 3 < ((4 * P.v * g : ℕ) : ℝ) ^ 6 := by
        exact_mod_cast hkey_nat
      have h97 := pow_lt_pow_left₀ hkey_r (by positivity) (by decide : 97 ≠ 0)
      have h6 := pow_lt_pow_left₀ h4vg97 (by positivity) (by decide : 6 ≠ 0)
      have hcomb : (q₁ : ℝ) ^ 388 * (P.p : ℝ) ^ 291 < K (1 / 96) ^ 576 * (P.p : ℝ) ^ 618 := by
        calc (q₁ : ℝ) ^ 388 * (P.p : ℝ) ^ 291
            = ((q₁ : ℝ) ^ 4 * (P.p : ℝ) ^ 3) ^ 97 := by rw [mul_pow, ← pow_mul, ← pow_mul]
          _ < (((4 * P.v * g : ℕ) : ℝ) ^ 6) ^ 97 := h97
          _ = (((4 * P.v * g : ℕ) : ℝ) ^ 97) ^ 6 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 6 := h6
          _ = K (1 / 96) ^ 576 * (P.p : ℝ) ^ 618 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      have hsplit : K (1 / 96) ^ 576 * (P.p : ℝ) ^ 618 =
          (K (1 / 96) ^ 576 * (P.p : ℝ) ^ 327) * (P.p : ℝ) ^ 291 := by
        rw [mul_assoc, ← pow_add]
      rw [hsplit] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have habc1 : (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 :=
      resLockBAlpha5_v2_preimage_abc_96 K hABC P hq1 heq1 hvq1
    have hp2141 : (P.p : ℝ) ^ 2141 < K (1 / 96) ^ 48000 := by
      have h194 := pow_lt_pow_left₀ habc1 (by positivity) (by decide : 194 ≠ 0)
      have h51 := pow_lt_pow_left₀ hq1_388 (by positivity) (by decide : 51 ≠ 0)
      have hcomb : (P.p : ℝ) ^ 18818 < K (1 / 96) ^ 48000 * (P.p : ℝ) ^ 16677 := by
        calc (P.p : ℝ) ^ 18818 = ((P.p : ℝ) ^ 97) ^ 194 := by rw [← pow_mul]
          _ < (K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102) ^ 194 := h194
          _ = K (1 / 96) ^ 18624 * ((q₁ : ℝ) ^ 388) ^ 51 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ < K (1 / 96) ^ 18624 * (K (1 / 96) ^ 576 * (P.p : ℝ) ^ 327) ^ 51 :=
              mul_lt_mul_of_pos_left h51 (by positivity)
          _ = K (1 / 96) ^ 48000 * (P.p : ℝ) ^ 16677 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      have hsplit : (P.p : ℝ) ^ 18818 = (P.p : ℝ) ^ 2141 * (P.p : ℝ) ^ 16677 := by rw [← pow_add]
      rw [hsplit] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hn2141 : (n : ℝ) ^ 2141 < (K (1 / 96) ^ 337) ^ 2141 := by
      calc (n : ℝ) ^ 2141 < ((P.p : ℝ) ^ 15) ^ 2141 :=
            pow_lt_pow_left₀ (n_lt_p15_lba5t hB) (by positivity) (by decide)
        _ = ((P.p : ℝ) ^ 2141) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (K (1 / 96) ^ 48000) ^ 15 := pow_lt_pow_left₀ hp2141 (by positivity) (by decide)
        _ = K (1 / 96) ^ 720000 := by rw [← pow_mul]
        _ ≤ K (1 / 96) ^ 721517 := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 96) ^ 337) ^ 2141 := by rw [← pow_mul]
    exact ⟨hp2141, lt_of_pow_lt_pow_left₀ 2141 (by positivity) hn2141⟩
  refine ⟨hcard4, fun hn_ge ↦ ?_⟩
  have hn68 : K (1 / 96) ^ 68 ≤ (n : ℝ) :=
    le_trans (pow_le_pow_right₀ hK1.le (by decide : 68 ≤ 337)) hn_ge
  have h45 := (resLockBAlpha5_card3_all_p_closed_of_effective_abc K hABC hB).2 hn68
  have hne4 : (eulerPreimages P).card ≠ 4 := fun h4 ↦ by
    have := (hcard4 h4).2; linarith
  have hcard5 : (eulerPreimages P).card = 5 := by omega
  refine ⟨hcard5, fun q hq ↦ ?_⟩
  by_contra hv_ne1
  have hvb := val_bounds_lba5t hB hq
  have hv2 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 := by omega
  have hsum_ge6 : 6 ≤ ∑ r ∈ eulerPreimages P,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p := by
    rw [← Finset.add_sum_erase (eulerPreimages P) _ hq, hv2]
    have herase : 4 ≤ ∑ r ∈ (eulerPreimages P).erase q,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p := by
      calc 4 = ((eulerPreimages P).erase q).card := by rw [Finset.card_erase_of_mem hq, hcard5]
        _ = ∑ _r ∈ (eulerPreimages P).erase q, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ r ∈ (eulerPreimages P).erase q,
            (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p :=
            Finset.sum_le_sum fun r hr ↦ (val_bounds_lba5t hB (Finset.mem_of_mem_erase hr)).1
    omega
  have hsum5 := sum_val_eq_five_lba5t hB
  omega

/-- **Unconditional Pure-`ℕ` Min-Exponent Lemma for `gcd(P.p - 1, 105) = 1`**:
in `ResLockBAlpha5`, whenever `P.p % 3 = 2`, `¬ (5 ∣ P.p - 1)`, and `¬ (7 ∣ P.p - 1)`,
every Euler preimage `q ∈ eulerPreimages P` satisfies `5 ≤ P.m.factorization q` and `v_p = 1`,
forcing `(eulerPreimages P).card = 5`. -/
theorem resLockBAlpha5_gcd105_eq1_min_exp_five_unconditional
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P)
    (hp32 : P.p % 3 = 2) (hp5 : ¬ (5 ∣ P.p - 1)) (hp7 : ¬ (7 ∣ P.p - 1)) :
    (∀ q ∈ eulerPreimages P,
      5 ≤ P.m.factorization q ∧
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1) ∧
    (eulerPreimages P).card = 5 := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have hall : ∀ q ∈ eulerPreimages P,
      5 ≤ P.m.factorization q ∧
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 := by
    intro q hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := (Finset.mem_filter.mp hq).2
    set e := P.m.factorization q
    have hgeom : (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) - 1 := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e)
      omega
    have hp_dvd_pow : P.p ∣ q ^ (2 * e + 1) - 1 := by
      rw [← hgeom]; exact dvd_mul_of_dvd_right hp_dvd _
    have hq_ne_p : q ≠ P.p := by
      intro h
      have hdvd : P.p ∣ P.m := h ▸ Nat.dvd_of_mem_primeFactors hqm
      exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hp_ndvd_q : ¬ P.p ∣ q := fun hd ↦
      hq_ne_p ((Nat.prime_dvd_prime_iff_eq P.hp_prime hq_pr).mp hd).symm
    have hq_zmod_ne : (q : ZMod P.p) ≠ 0 := fun h0 ↦
      hp_ndvd_q ((ZMod.natCast_eq_zero_iff q P.p).mp h0)
    have hq_pow_one : (q : ZMod P.p) ^ (2 * e + 1) = 1 := by
      have hmod : q ^ (2 * e + 1) ≡ 1 [MOD P.p] :=
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow (2 * e + 1) q hq_pr.pos)).mpr hp_dvd_pow).symm
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ P.p).mpr hmod
    set d := orderOf (q : ZMod P.p)
    have hd_dvd_odd : d ∣ 2 * e + 1 := orderOf_dvd_of_pow_eq_one hq_pow_one
    have hd_dvd_pm1 : d ∣ P.p - 1 := ZMod.orderOf_dvd_card_sub_one hq_zmod_ne
    have he5 : 5 ≤ e := by
      by_cases hd1 : d = 1
      · have hq1 : (q : ZMod P.p) = 1 := by
          have hpow := pow_orderOf_eq_one (q : ZMod P.p)
          change (q : ZMod P.p) ^ d = 1 at hpow
          rwa [hd1, pow_one] at hpow
        have hσ_z : ((σ 1 (q ^ (2 * e)) : ℕ) : ZMod P.p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ P.p).mpr hp_dvd
        rw [sigma_one_prime_pow hq_pr (2 * e), Nat.cast_sum] at hσ_z
        have hsum_eq : (∑ i ∈ Finset.range (2 * e + 1), ((q ^ i : ℕ) : ZMod P.p)) =
            ((2 * e + 1 : ℕ) : ZMod P.p) := by
          calc ∑ i ∈ Finset.range (2 * e + 1), ((q ^ i : ℕ) : ZMod P.p)
              = ∑ _i ∈ Finset.range (2 * e + 1), (1 : ZMod P.p) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Nat.cast_pow, hq1, one_pow]
            _ = ((2 * e + 1 : ℕ) : ZMod P.p) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsum_eq] at hσ_z
        have hp_dvd_2e1 : P.p ∣ 2 * e + 1 := (ZMod.natCast_eq_zero_iff (2 * e + 1) P.p).mp hσ_z
        have hle := Nat.le_of_dvd (by omega) hp_dvd_2e1
        have := hB.hp13
        omega
      · set r := d.minFac
        have hr_pr : r.Prime := Nat.minFac_prime hd1
        have hr_d : r ∣ d := Nat.minFac_dvd d
        have hr_odd : r ∣ 2 * e + 1 := dvd_trans hr_d hd_dvd_odd
        have hr_pm1 : r ∣ P.p - 1 := dvd_trans hr_d hd_dvd_pm1
        have hr_ne2 : r ≠ 2 := fun h ↦ by
          rw [h] at hr_odd; omega
        have hr_ne3 : r ≠ 3 := fun h ↦ by
          rw [h] at hr_pm1; omega
        have hr_ne5 : r ≠ 5 := fun h ↦ hp5 (h ▸ hr_pm1)
        have hr_ne7 : r ≠ 7 := fun h ↦ hp7 (h ▸ hr_pm1)
        have hr11 : 11 ≤ r := by
          by_contra hlt
          have h2 := hr_pr.two_le
          interval_cases r <;> contradiction
        have hle := Nat.le_of_dvd (by omega) hr_odd
        omega
    obtain ⟨hv1, hv2⟩ := val_bounds_lba5t hB hq
    have hv_ne2 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≠ 2 := fun h2 ↦ by
      have := hB.hcandA_v2 q hq h2
      dsimp only [e] at he5
      omega
    exact ⟨he5, by dsimp only [e]; omega⟩
  refine ⟨hall, ?_⟩
  have hsum5 := sum_val_eq_five_lba5t hB
  have hcard_eq : (eulerPreimages P).card =
      ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    calc (eulerPreimages P).card = ∑ _q ∈ eulerPreimages P, 1 := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p :=
          Finset.sum_congr rfl fun q hq ↦ (hall q hq).2.symm
  omega

/-- **Complete Closure of `ResLockBAlpha5 ∧ P.p % 3 = 2 ∧ ¬ (5 ∣ P.p - 1) ∧ ¬ (7 ∣ P.p - 1)`**:
under `EffectiveABCConjectureStmt K`, proves `(P.p : ℝ) ^ 43 < K (1 / 96) ^ 864` and
`(n : ℝ) < K (1 / 96) ^ 302`. -/
theorem resLockBAlpha5_gcd105_eq1_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P)
    (hp32 : P.p % 3 = 2) (hp5 : ¬ (5 ∣ P.p - 1)) (hp7 : ¬ (7 ∣ P.p - 1)) :
    (P.p : ℝ) ^ 43 < K (1 / 96) ^ 864 ∧ (n : ℝ) < K (1 / 96) ^ 302 := by
  obtain ⟨hall, hcard5⟩ := resLockBAlpha5_gcd105_eq1_min_exp_five_unconditional hB hp32 hp5 hp7
  have hSp_nonempty : (eulerPreimages P).Nonempty := Finset.card_pos.mp (by omega)
  set g : ℕ := Nat.gcd P.s P.v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hM_pos : 0 < P.u ^ 5 * P.v ^ 4 * g ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos P.hu_pos 5) (pow_pos P.hv_pos 4)) (pow_pos hg_pos 4)
  have hprod_dvd : (∏ q ∈ eulerPreimages P, q ^ (4 * P.m.factorization q)) ∣
      P.u ^ 5 * P.v ^ 4 * g ^ 4 := by
    refine prod_pow_dvd_of_prime_pow_dvd_lba5t (eulerPreimages P)
      (fun q ↦ 4 * P.m.factorization q)
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hle := four_mul_m_fac_le_five_u_four_v_four_gcd_of_ge_five P q (hall q hq).1
    have hfac_M : (P.u ^ 5 * P.v ^ 4 * g ^ 4).factorization q =
        5 * P.u.factorization q + 4 * P.v.factorization q + 4 * g.factorization q := by
      rw [Nat.factorization_mul
            (Nat.mul_pos (pow_pos P.hu_pos 5) (pow_pos P.hv_pos 4)).ne' (pow_ne_zero 4 hg_pos.ne'),
        add_apply, Nat.factorization_mul (pow_ne_zero 5 P.hu_pos.ne') (pow_ne_zero 4 P.hv_pos.ne'),
        add_apply, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
        smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact (hq_pr.pow_dvd_iff_le_factorization hM_pos.ne').mpr (hfac_M.symm ▸ hle)
  have hprod_lt : (∏ q ∈ eulerPreimages P, q ^ (4 * P.m.factorization q)) < 32 * (P.v * g) ^ 9 := by
    have hle_M := Nat.le_of_dvd hM_pos hprod_dvd
    have hu5_lt : P.u ^ 5 < (2 * P.v) ^ 5 := Nat.pow_lt_pow_left hB.hv_bounds.1 (by decide)
    have hg4_le_g9 : g ^ 4 ≤ g ^ 9 := Nat.pow_le_pow_right hg_pos (by decide : 4 ≤ 9)
    calc ∏ q ∈ eulerPreimages P, q ^ (4 * P.m.factorization q)
        ≤ P.u ^ 5 * P.v ^ 4 * g ^ 4 := hle_M
      _ < (2 * P.v) ^ 5 * P.v ^ 4 * g ^ 4 :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_right hu5_lt (pow_pos P.hv_pos 4)) (pow_pos hg_pos 4)
      _ = (32 * P.v ^ 9) * g ^ 4 := by ring
      _ ≤ (32 * P.v ^ 9) * g ^ 9 := Nat.mul_le_mul_left _ hg4_le_g9
      _ = 32 * (P.v * g) ^ 9 := by ring
  have hp5_lt : P.p ^ 5 < 2 ^ 5 * ∏ q ∈ eulerPreimages P, q ^ (2 * P.m.factorization q) := by
    have hprod_p : ∏ _q ∈ eulerPreimages P, P.p <
        ∏ q ∈ eulerPreimages P, (2 * q ^ (2 * P.m.factorization q)) :=
      prod_lt_prod_of_nonempty_lba5t hSp_nonempty (fun _ _ ↦ P.hp_prime.pos)
        (fun q hq ↦ p_lt_two_mul_q_pow_2e_lba5t P hq)
    rwa [Finset.prod_const, hcard5, Finset.prod_mul_distrib, Finset.prod_const, hcard5] at hprod_p
  have hp10_lt : P.p ^ 10 < (4 * P.v * g) ^ 9 := by
    have hsq := Nat.pow_lt_pow_left hp5_lt (by decide : 2 ≠ 0)
    have hsq_prod : (∏ q ∈ eulerPreimages P, q ^ (2 * P.m.factorization q)) ^ 2 =
        ∏ q ∈ eulerPreimages P, q ^ (4 * P.m.factorization q) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [← pow_mul, show 2 * P.m.factorization q * 2 = 4 * P.m.factorization q by ring]
    calc P.p ^ 10 = (P.p ^ 5) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 5 * ∏ q ∈ eulerPreimages P, q ^ (2 * P.m.factorization q)) ^ 2 := hsq
      _ = 2 ^ 10 * (∏ q ∈ eulerPreimages P, q ^ (2 * P.m.factorization q)) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ = 2 ^ 10 * ∏ q ∈ eulerPreimages P, q ^ (4 * P.m.factorization q) := by rw [hsq_prod]
      _ < 2 ^ 10 * (32 * (P.v * g) ^ 9) := Nat.mul_lt_mul_of_pos_left hprod_lt (by decide)
      _ = 32768 * (P.v * g) ^ 9 := by ring
      _ ≤ 4 ^ 9 * (P.v * g) ^ 9 := Nat.mul_le_mul_right _ (by decide)
      _ = (4 * P.v * g) ^ 9 := by ring
  have h4vg97 : ((4 * P.v * g : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
    have h := euler_eq_v_gcd_upper_of_effective_abc_96 K hABC P
    rwa [hB.hα5] at h
  have hp43 : (P.p : ℝ) ^ 43 < K (1 / 96) ^ 864 := by
    have hp10_r : (P.p : ℝ) ^ 10 < ((4 * P.v * g : ℕ) : ℝ) ^ 9 := by exact_mod_cast hp10_lt
    have h97 := pow_lt_pow_left₀ hp10_r (by positivity) (by decide : 97 ≠ 0)
    have h9 := pow_lt_pow_left₀ h4vg97 (by positivity) (by decide : 9 ≠ 0)
    have hcomb : (P.p : ℝ) ^ 970 < K (1 / 96) ^ 864 * (P.p : ℝ) ^ 927 := by
      calc (P.p : ℝ) ^ 970 = ((P.p : ℝ) ^ 10) ^ 97 := by rw [← pow_mul]
        _ < (((4 * P.v * g : ℕ) : ℝ) ^ 9) ^ 97 := h97
        _ = (((4 * P.v * g : ℕ) : ℝ) ^ 97) ^ 9 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 9 := h9
        _ = K (1 / 96) ^ 864 * (P.p : ℝ) ^ 927 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have hsplit : (P.p : ℝ) ^ 970 = (P.p : ℝ) ^ 43 * (P.p : ℝ) ^ 927 := by rw [← pow_add]
    rw [hsplit] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5t K hABC
  have hn43 : (n : ℝ) ^ 43 < (K (1 / 96) ^ 302) ^ 43 := by
    calc (n : ℝ) ^ 43 < ((P.p : ℝ) ^ 15) ^ 43 :=
          pow_lt_pow_left₀ (n_lt_p15_lba5t hB) (by positivity) (by decide)
      _ = ((P.p : ℝ) ^ 43) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (K (1 / 96) ^ 864) ^ 15 := pow_lt_pow_left₀ hp43 (by positivity) (by decide)
      _ = K (1 / 96) ^ 12960 := by rw [← pow_mul]
      _ ≤ K (1 / 96) ^ 12986 := pow_le_pow_right₀ hK1.le (by decide)
      _ = (K (1 / 96) ^ 302) ^ 43 := by rw [← pow_mul]
  exact ⟨hp43, lt_of_pow_lt_pow_left₀ 43 (by positivity) hn43⟩

/-! ### Block 4 — Unified Master Theorem & Anti-Spoof Filter -/

/-- **Unified Master Theorem for `ResLockBAlpha5` under `EffectiveABC` at `ε = 1 / 96`**:
1. Above `K (1 / 96) ^ 68` (for ALL `P.p`):
   `4 ≤ (eulerPreimages P).card ≤ 5` and every `v_p = 2` preimage divides `P.u`;
2. Above `K (1 / 96) ^ 337` when `P.p % 3 = 2`:
   `(eulerPreimages P).card = 5`, every preimage has `v_p = 1`, and `5 ∣ P.p - 1 ∨ 7 ∣ P.p - 1`. -/
theorem resLockBAlpha5_effective_abc_master_tight
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) :
    (K (1 / 96) ^ 68 ≤ (n : ℝ) →
      4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5 ∧
      (∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → q ∣ P.u)) ∧
    (K (1 / 96) ^ 337 ≤ (n : ℝ) → P.p % 3 = 2 →
      (eulerPreimages P).card = 5 ∧
      (∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1) ∧
      (5 ∣ P.p - 1 ∨ 7 ∣ P.p - 1)) := by
  have hK1 : 1 < K (1 / 96) := one_lt_K_96_lba5t K hABC
  refine ⟨fun hn68 ↦ ?_, fun hn337 hp32 ↦ ?_⟩
  · have h45 := (resLockBAlpha5_card3_all_p_closed_of_effective_abc K hABC hB).2 hn68
    refine ⟨h45.1, h45.2, fun q hq hv2 ↦ ?_⟩
    rcases resLockBAlpha5_v2_preimage_dvd_u_or_n_lt K hABC hB hq hv2 with hqu | hlt
    · exact hqu
    · exfalso; linarith
  · have h5 := (resLockBAlpha5_mod3_eq2_card4_closed_of_effective_abc K hABC hB hp32).2 hn337
    refine ⟨h5.1, h5.2, ?_⟩
    by_contra h
    push Not at h
    have hlt := (resLockBAlpha5_gcd105_eq1_closed_of_effective_abc K hABC hB hp32 h.1 h.2).2
    have hle : K (1 / 96) ^ 302 ≤ K (1 / 96) ^ 337 := pow_le_pow_right₀ hK1.le (by decide)
    linarith

/-- **Pure-`ℕ` Anti-Spoof Filter & Arithmetic Boundary Witnesses** for `LockBAlphaFiveCardThreeAndFourTight`:
verifies Descartes' spoof (`22021` composite), concrete primes in the closed `gcd(p - 1, 105) = 1`
sector (`p = 17, 53, 89`) vs. the surviving `5 ∣ p - 1 ∨ 7 ∣ p - 1` sector (`p = 29, 41`),
and all exponent balance identities of Blocks 2–3. -/
theorem descartesSpoof_lockB_alpha5_tight_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    (Nat.Prime 17 ∧ 17 % 4 = 1 ∧ 17 % 3 = 2 ∧ ¬ (5 ∣ 17 - 1) ∧ ¬ (7 ∣ 17 - 1)) ∧
    (Nat.Prime 53 ∧ 53 % 4 = 1 ∧ 53 % 3 = 2 ∧ ¬ (5 ∣ 53 - 1) ∧ ¬ (7 ∣ 53 - 1)) ∧
    (Nat.Prime 89 ∧ 89 % 4 = 1 ∧ 89 % 3 = 2 ∧ ¬ (5 ∣ 89 - 1) ∧ ¬ (7 ∣ 89 - 1)) ∧
    (Nat.Prime 29 ∧ 29 % 4 = 1 ∧ 29 % 3 = 2 ∧ 7 ∣ 29 - 1) ∧
    (Nat.Prime 41 ∧ 41 % 4 = 1 ∧ 41 % 3 = 2 ∧ 5 ∣ 41 - 1) ∧
    (3 * 97 - 2 * 102 = 87 ∧ 15 * (102 + 3 * 96) ≤ 68 * 87) ∧
    (194 * 97 - 103 * 102 = 8312 ∧ 15 * (192 * 97 + 96 * 102) ≤ 68 * 8312) ∧
    (97 * 194 - 327 * 51 = 2141 ∧ 15 * (96 * 194 + 576 * 51) ≤ 337 * 2141) ∧
    (10 * 97 - 103 * 9 = 43 ∧ 15 * (96 * 9) ≤ 302 * 43) := by
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by norm_num,
    ⟨by norm_num, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end Strategy.Proofs
