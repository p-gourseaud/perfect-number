module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoGeThreeComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lock C (`P.α = 1`, `e₀ = 2` COMPLETE) — 3F (`Fin (k+1)`) & 3F-Mod (`Fin k`) Breakthroughs

Formalization in Lean 4 (`v4.37.0`, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `instance` [`IMP-06`], strictly anti-`IMP-12`) of the `T15a` breakthroughs:
- **Block 0**: canonical point `@[expose] def mixedEq2ExtraEvalPoint` and `_e2` helpers.
- **Block 1**: modular `ℕ` lemmas (`not_twentyfive_dvd_phi5`, `prime_dvd_phi5_t_of_dvd_phi3_and_phi5`,
  `q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three`, `q0_cube_lt_two_mul_g_of_v_index_eq_one`).
- **Block 2**: Case A (`Fin (k + 1)`, 3F Breakthrough at `N = 38`, `rad(d) < 16 * M ^ 6 ∧ n < B_fin`).
- **Block 3**: unified Case B (`Fin k`, `N = 336`, B.0 + B.1 + B.2 + B.3.b [`g³`] + B.3.c [3F-Mod]).
- **Block 4**: complete closure for `e₀ = 2`, uniform envelope `k ≤ K_d`, and anti-*spoof* filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Finset
open scoped sigma

/-! ### Block 0 — Canonical `@[expose]` point and private helpers (`_e2`) -/

/-- Canonical evaluation point `Fin (k + 1) → ℚ` for the 3F Breakthrough (Case A: extra prime
`r ∈ P.m.primeFactors \ P.index.primeFactors`). -/
@[expose] def mixedEq2ExtraEvalPoint {n k : ℕ} (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k) (r : ℕ) : Fin (k + 1) → ℚ :=
  Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * P.m.factorization r + 1)))
    (mixedEq2EvalPoint P q i₀)

private theorem m_pos_e2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_e2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_e2 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_e2 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_dvd_prod_iff_e2 {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_e2 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
        Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem prime_mem_m_of_mem_index_e2 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_e2 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_e2 P).ne').mp hq_m⟩

private theorem sigma_other_dvd_index_e2 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_e2 P).ne'
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  set a₀ := 2 * P.m.factorization q₀
  set a := 2 * P.m.factorization q
  have hfact₀ : (P.m ^ 2).factorization q₀ = a₀ := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hfact : (P.m ^ 2).factorization q = a := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd₀ : q₀ ^ a₀ ∣ P.m ^ 2 := by rw [← hfact₀]; exact Nat.ordProj_dvd (P.m ^ 2) q₀
  have hdvd : q ^ a ∣ P.m ^ 2 := by rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hcop_qq₀ : Nat.Coprime (q₀ ^ a₀) (q ^ a) :=
    ((Nat.coprime_primes hq₀_p hq_p).mpr hne.symm).pow _ _
  have hprod_dvd : q₀ ^ a₀ * q ^ a ∣ P.m ^ 2 := hcop_qq₀.mul_dvd_of_dvd_of_dvd hdvd₀ hdvd
  set rest := (P.m ^ 2) / (q₀ ^ a₀ * q ^ a)
  have hsplit : P.m ^ 2 = (q₀ ^ a₀ * q ^ a) * rest := (Nat.mul_div_cancel' hprod_dvd).symm
  have hcop_rest : Nat.Coprime (q₀ ^ a₀ * q ^ a) rest := by
    have hcop0 : Nat.Coprime q₀ rest := by
      refine hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q₀ ^ (a₀ + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q ^ a * t, by rw [ht]; ring⟩
      have hle := (hq₀_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    have hcopq : Nat.Coprime q rest := by
      refine hq_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q ^ (a + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q₀ ^ a₀ * t, by rw [ht]; ring⟩
      have hle := (hq_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    exact (hcop0.pow_left a₀).mul_left (hcopq.pow_left a)
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ a₀) * σ 1 (q ^ a) * σ 1 rest := by
    conv_lhs => rw [hsplit]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_rest,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qq₀]
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  rcases hp_dvd with ⟨k₀, hk₀⟩
  have hmul_eq : P.p * (k₀ * σ 1 (q ^ a) * σ 1 rest) = P.p * P.index := by
    rw [← hσ_eq, hσ_mul, hk₀]; ring
  have hdvd_d : k₀ * σ 1 (q ^ a) * σ 1 rest = P.index :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul_eq
  exact ⟨k₀ * σ 1 rest, by rw [← hdvd_d]; ring⟩

private theorem bound_n_of_rad_bound_e2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B_fin := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
    (le_max_right _ _)
    (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _)
    (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    n hodd hperf P hrad
  exact lt_of_le_of_lt hle (Nat.lt_succ_self _)

private theorem q0_lt_two_mul_pow_e2 {q₀ qj ej : ℕ} (hqj : qj.Prime)
    (hdvd : q₀ ∣ σ 1 (qj ^ (2 * ej))) : q₀ < 2 * qj ^ (2 * ej) := by
  have hσ_lt : σ 1 (qj ^ (2 * ej)) < 2 * qj ^ (2 * ej) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hqj (2 * ej)
    have hqj2 := hqj.two_le
    have hmul : (qj - 1) * σ 1 (qj ^ (2 * ej)) < (qj - 1) * (2 * qj ^ (2 * ej)) := by
      have hL : (qj - 1) * σ 1 (qj ^ (2 * ej)) = qj ^ (2 * ej + 1) - 1 := by omega
      rw [hL, pow_succ]
      have hqle : qj ≤ 2 * (qj - 1) := by omega
      calc
        qj ^ (2 * ej) * qj - 1 < qj ^ (2 * ej) * qj :=
            Nat.sub_lt (Nat.mul_pos (pow_pos hqj.pos _) hqj.pos) Nat.zero_lt_one
        _ ≤ qj ^ (2 * ej) * (2 * (qj - 1)) := Nat.mul_le_mul_left _ hqle
        _ = (qj - 1) * (2 * qj ^ (2 * ej)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_e2 hqj (2 * ej)) hdvd) hσ_lt

private theorem factorization_prod_apply_e2 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_empty]
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Nat.factorization_mul hfa hprod_ne, add_apply,
      Finset.sum_insert ha, ih hfs]

private theorem sigma_prod_prime_pows_e2 (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    σ 1 (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, σ 1 (p ^ e p) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact ArithmeticFunction.isMultiplicative_sigma.1
  | @insert a s ha ih =>
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsp : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact ((Nat.coprime_primes hap (hsp p hp)).mpr (fun heq ↦ ha (heq ▸ hp))).pow _ _
    rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Finset.prod_insert ha, ih hsp]

private theorem phi5_lt_two_pow4_e2 {t : ℕ} (ht : 2 ≤ t) :
    t ^ 4 + t ^ 3 + t ^ 2 + t + 1 < 2 * t ^ 4 := by
  have h1 : t ^ 2 ≥ 2 * t := by nlinarith
  have h2 : t ^ 3 ≥ 2 * t ^ 2 := by nlinarith
  have h3 : t ^ 4 ≥ 2 * t ^ 3 := by nlinarith
  omega

private theorem phi3_lt_two_pow2_e2 {q : ℕ} (hq : 2 ≤ q) :
    q ^ 2 + q + 1 < 2 * q ^ 2 := by
  nlinarith

/-! ### Block 1 — Pure `ℕ` modular lemmas (3F-Mod Breakthrough & B.1) -/

/-- `100% ℕ`: `25 ∤ x^4 + x^3 + x^2 + x + 1` for all `x : ℕ`. -/
theorem not_twentyfive_dvd_phi5 (x : ℕ) : ¬ (25 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  intro hdvd
  have hmod : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 25 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hr : x % 25 < 25 := Nat.mod_lt x (by decide)
  have hcong : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≡
      (x % 25) ^ 4 + (x % 25) ^ 3 + (x % 25) ^ 2 + (x % 25) + 1 [MOD 25] := by
    have hx : x ≡ x % 25 [MOD 25] := (Nat.mod_modEq x 25).symm
    exact ((((hx.pow 4).add (hx.pow 3)).add (hx.pow 2)).add hx).add_right 1
  have h0 : ((x % 25) ^ 4 + (x % 25) ^ 3 + (x % 25) ^ 2 + (x % 25) + 1) % 25 = 0 := by
    rw [← hcong]; exact hmod
  have hne : ∀ r : Fin 25, (r.1 ^ 4 + r.1 ^ 3 + r.1 ^ 2 + r.1 + 1) % 25 ≠ 0 := by decide
  exact hne ⟨x % 25, hr⟩ h0

/-- Unified modular criterion (`a ∈ {1, 2}`): if `qj ≠ 5` is prime, `qj ∣ Φ₅(q₀)`, and
`qj² + qj + 1 = t * q₀^a` with `a ∈ {1, 2}`, then `2 ≤ t`, `qj ∣ Φ₅(t)`, and `q₀ ^ (4 * a) < 32 * qj ^ 7`. -/
theorem prime_dvd_phi5_t_of_dvd_phi3_and_phi5
    {q₀ qj t a : ℕ} (hqj : qj.Prime) (hqj_ne5 : qj ≠ 5)
    (hqj_phi5 : qj ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
    (hphi3 : qj ^ 2 + qj + 1 = t * q₀ ^ a) (ha : a = 1 ∨ a = 2) :
    2 ≤ t ∧ qj ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 ∧ q₀ ^ (4 * a) < 32 * qj ^ 7 := by
  have hqj2 : 2 ≤ qj := hqj.two_le
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hq0_pos : 0 < q₀ := by
    rcases Nat.eq_zero_or_pos q₀ with rfl | hpos
    · rcases ha with rfl | rfl <;> norm_num at hphi3
    · exact hpos
  have hq0_ne1 : ¬ (q₀ ≡ 1 [MOD qj]) := by
    intro h1
    have h5 : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≡ 5 [MOD qj] := by
      have hsum := ((((h1.pow 4).add (h1.pow 3)).add (h1.pow 2)).add h1).add_right 1
      simpa only [show 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 = 5 by decide] using hsum
    have hqj_dvd5 : qj ∣ 5 :=
      Nat.dvd_iff_mod_eq_zero.mpr (by rw [← h5]; exact Nat.dvd_iff_mod_eq_zero.mp hqj_phi5)
    have h5p : Nat.Prime 5 := by decide
    exact hqj_ne5 ((h5p.eq_one_or_self_of_dvd qj hqj_dvd5).resolve_left hqj.ne_one)
  have hq0_pow5 : q₀ ^ 5 ≡ 1 [MOD qj] := by
    have hmul : qj ∣ (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) := dvd_mul_of_dvd_right hqj_phi5 _
    have hid : (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) + 1 = q₀ ^ 5 := by
      zify [show 1 ≤ q₀ by omega]; ring
    exact Nat.modEq_iff_dvd.mpr (by
      rcases hmul with ⟨k, hk⟩
      exact ⟨-(k : ℤ), by zify [← hid, hk]; ring⟩)
  have hq0_powa_ne1 : ¬ (q₀ ^ a ≡ 1 [MOD qj]) := by
    rcases ha with rfl | rfl
    · simpa only [pow_one] using hq0_ne1
    · intro h2
      have h4 : q₀ ^ 4 ≡ 1 [MOD qj] := by
        simpa only [← pow_mul, show 2 * 2 = 4 by decide, one_pow] using h2.pow 2
      have h5 : q₀ ^ 5 ≡ q₀ [MOD qj] := by
        simpa only [show q₀ ^ 5 = q₀ ^ 4 * q₀ by ring, one_mul] using h4.mul_right q₀
      exact hq0_ne1 (h5.symm.trans hq0_pow5)
  have htq_mod : t * q₀ ^ a ≡ 1 [MOD qj] := by
    rw [← hphi3]
    exact Nat.modEq_iff_dvd.mpr ⟨-((qj + 1 : ℕ) : ℤ), by push_cast; ring⟩
  have ht_ne1 : ¬ (t ≡ 1 [MOD qj]) := by
    intro ht1
    have h1 : q₀ ^ a ≡ t * q₀ ^ a [MOD qj] := by
      simpa only [one_mul] using ht1.symm.mul_right (q₀ ^ a)
    exact hq0_powa_ne1 (h1.trans htq_mod)
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    exact ht_ne1 (by rw [ht1])
  have ht_pow5 : t ^ 5 ≡ 1 [MOD qj] := by
    have hpow5 : (t * q₀ ^ a) ^ 5 ≡ 1 [MOD qj] := by
      simpa only [one_pow] using htq_mod.pow 5
    have hq5a : (q₀ ^ a) ^ 5 ≡ 1 [MOD qj] := by
      rw [← pow_mul, mul_comm, pow_mul]
      simpa only [one_pow] using hq0_pow5.pow a
    have h1 : t ^ 5 ≡ t ^ 5 * (q₀ ^ a) ^ 5 [MOD qj] := by
      simpa only [mul_one] using hq5a.symm.mul_left (t ^ 5)
    rw [← mul_pow] at h1
    exact h1.trans hpow5
  have hqj_dvd_t5 : qj ∣ (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) := by
    have hid : (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) + 1 = t ^ 5 := by
      zify [show 1 ≤ t by omega]
      ring
    have hsub : qj ∣ t ^ 5 - 1 := by
      have h1le : 1 ≤ t ^ 5 := one_le_pow₀ (by omega)
      exact Nat.dvd_iff_mod_eq_zero.mpr (by
        rcases Nat.modEq_iff_dvd.mp ht_pow5.symm with ⟨k, hk⟩
        have h1z : (1 : ℤ) ≤ ((t ^ 5 : ℕ) : ℤ) := by exact_mod_cast h1le
        have hqj_zpos : (0 : ℤ) < (qj : ℤ) := by omega
        have hsub_nn : (0 : ℤ) ≤ ((t ^ 5 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by push_cast at h1z ⊢; linarith
        have hk_nn : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ hsub_nn) hqj_zpos
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
        have hnat : t ^ 5 - 1 = qj * m := by omega
        rw [hnat, Nat.mul_mod_right])
    rwa [show t ^ 5 - 1 = (t - 1) * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) by omega] at hsub
  have hqj_ndvd_t1 : ¬ (qj ∣ t - 1) := by
    intro hd
    apply ht_ne1
    rcases hd with ⟨m, hm⟩
    exact Nat.modEq_iff_dvd.mpr ⟨-(m : ℤ), by zify [show 1 ≤ t by omega] at hm ⊢; linarith⟩
  have hqj_dvd_phi5t : qj ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 :=
    (hqj.dvd_mul.mp hqj_dvd_t5).resolve_left hqj_ndvd_t1
  have hqj_lt_2t4 : qj < 2 * t ^ 4 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hqj_dvd_phi5t) (phi5_lt_two_pow4_e2 ht_ge2)
  have htq_lt : t * q₀ ^ a < 2 * qj ^ 2 := hphi3 ▸ phi3_lt_two_pow2_e2 hqj2
  have hpow4 : (t * q₀ ^ a) ^ 4 < (2 * qj ^ 2) ^ 4 := Nat.pow_lt_pow_left htq_lt (by decide)
  have hineq_mul : qj * q₀ ^ (4 * a) < qj * (32 * qj ^ 7) := by
    have h1 : qj * q₀ ^ (4 * a) < (2 * t ^ 4) * q₀ ^ (4 * a) :=
      Nat.mul_lt_mul_of_pos_right hqj_lt_2t4 (pow_pos hq0_pos _)
    have h2 : (2 * t ^ 4) * q₀ ^ (4 * a) = 2 * (t * q₀ ^ a) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm a 4]; ring
    have h3 : 2 * (t * q₀ ^ a) ^ 4 < 2 * (2 * qj ^ 2) ^ 4 :=
      Nat.mul_lt_mul_of_pos_left hpow4 (by decide)
    have h4 : 2 * (2 * qj ^ 2) ^ 4 = qj * (32 * qj ^ 7) := by ring
    exact lt_trans (h2 ▸ h1) (h4 ▸ h3)
  exact ⟨ht_ge2, hqj_dvd_phi5t, Nat.lt_of_mul_lt_mul_left hineq_mul⟩

/-- M2 (`3 ≤ a`): if `qj^2 + qj + 1 = t * q₀^a` with `3 ≤ a`, `0 < t`, `2 ≤ qj`, `1 ≤ q₀`,
then `q₀^8 < 32 * qj^7`. -/
theorem q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three
    {q₀ qj t a : ℕ} (hqj2 : 2 ≤ qj) (hq0_ge1 : 1 ≤ q₀) (ht_pos : 0 < t)
    (hphi3 : qj ^ 2 + qj + 1 = t * q₀ ^ a) (ha : 3 ≤ a) :
    q₀ ^ 8 < 32 * qj ^ 7 := by
  have hq3_lt : q₀ ^ 3 < 2 * qj ^ 2 := by
    have h1 : q₀ ^ 3 ≤ q₀ ^ a := Nat.pow_le_pow_right hq0_ge1 ha
    have h2 : q₀ ^ a ≤ t * q₀ ^ a := Nat.le_mul_of_pos_left _ ht_pos
    exact lt_of_le_of_lt (le_trans h1 h2) (hphi3 ▸ phi3_lt_two_pow2_e2 hqj2)
  have hq9 : q₀ ^ 9 < 8 * qj ^ 6 := by
    have h := Nat.pow_lt_pow_left hq3_lt (by decide : 3 ≠ 0)
    simpa only [← pow_mul, mul_pow, show 3 * 3 = 9 by decide, show 2 ^ 3 = 8 by decide,
      show 2 * 3 = 6 by decide] using h
  have h8le9 : q₀ ^ 8 ≤ q₀ ^ 9 := Nat.pow_le_pow_right hq0_ge1 (by decide)
  have h6le7 : 8 * qj ^ 6 ≤ 32 * qj ^ 7 := by
    have : qj ^ 6 ≤ qj ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  exact lt_of_le_of_lt h8le9 (lt_of_lt_of_le hq9 h6le7)

/-- Pure `ℕ` B.1: if `P.α = 1`, `P.m.factorization q₀ = 2`, and `P.index.factorization q₀ = 1`,
then `q₀ ^ 3 < 2 * eulerGeneratorCofactor P q₀`. -/
theorem q0_cube_lt_two_mul_g_of_v_index_eq_one
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 2) (hvd : P.index.factorization q₀ = 1) :
    q₀ ^ 3 < 2 * eulerGeneratorCofactor P q₀ := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_e2 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hvd_sum : P.s.factorization q₀ + 2 * P.u.factorization q₀ = 1 := by
    have h := hvd
    dsimp only [OddPerfectParams.index] at h
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul] at h
    exact h
  have hvm_sum : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = 2 := by
    have h := he0
    dsimp only [OddPerfectParams.m] at h
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h
    exact h
  have hq_dvd_s : q₀ ∣ P.s :=
    (hq₀_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
  have hq_dvd_v : q₀ ∣ P.v :=
    (hq₀_p.dvd_iff_one_le_factorization P.hv_pos.ne').mpr (by omega)
  have hq3_dvd_p1 : q₀ ^ 3 ∣ P.p + 1 := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        add_comm] using h
    rw [hp1, show 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) by ring,
      show q₀ ^ 3 = q₀ * q₀ ^ 2 by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hq_dvd_s (pow_dvd_pow_of_dvd hq_dvd_v 2)) 2
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  set g := eulerGeneratorCofactor P q₀
  have hσ_eq : σ 1 (q₀ ^ 4) = g * P.p := by
    have h := hstruct.2.1; rw [he0] at h; rw [mul_comm] at h; exact h.symm
  have hσ_val : σ 1 (q₀ ^ 4) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hq3_dvd_sum : q₀ ^ 3 ∣ q₀ ^ 2 + q₀ + 1 + g := by
    have h1 : q₀ ^ 3 ∣ g * (P.p + 1) := dvd_mul_of_dvd_right hq3_dvd_p1 g
    have h2 : g * (P.p + 1) = q₀ ^ 3 * (q₀ + 1) + (q₀ ^ 2 + q₀ + 1 + g) := by
      have : g * (P.p + 1) = g * P.p + g := by ring
      rw [this, ← hσ_eq, hσ_val]; ring
    rw [h2] at h1
    exact (Nat.dvd_add_right (dvd_mul_right (q₀ ^ 3) (q₀ + 1))).mp h1
  have hle : q₀ ^ 3 ≤ q₀ ^ 2 + q₀ + 1 + g := Nat.le_of_dvd (by positivity) hq3_dvd_sum
  have hcub : 2 * (q₀ ^ 2 + q₀ + 1) < q₀ ^ 3 := by
    have hsq : 3 * q₀ ^ 2 ≤ q₀ ^ 3 := by nlinarith
    nlinarith
  omega

/-! ### Block 2 — Case A: 3F Breakthrough `Fin (k + 1)` at `N = 38` -/

private theorem gr_sq_extra_lt_e2
    {A₀ B₀ C₀ G a₀' R_joint g q₀ e₀ R' s v r er : ℕ}
    (hg_pos : 0 < g) (hq₀_pos : 0 < q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hR'_pos : 0 < R') (hs_pos : 0 < s) (hv_pos : 0 < v) (hr_pos : 0 < r)
    (hA0_def : A₀ = g * (q₀ - 1) - 1) (hB0_def : B₀ = q₀ ^ (2 * e₀ + 1))
    (hC0_def : C₀ = 2 * g * (q₀ - 1) * s * v ^ 2)
    (h3g_lt : 3 * g < q₀ ^ (2 * e₀)) (habc2_eq : A₀ + B₀ = C₀) (hA_eq : G * a₀' = A₀)
    (hR_mul_le : r ^ er * R_joint ≤ a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * v) :
    r ^ (2 * er) * (G ^ 2 * R_joint ^ 2) < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) * r ^ 4 := by
  have hB₀_pos : 0 < B₀ := by rw [hB0_def]; exact pow_pos hq₀_pos _
  have hA_lt : A₀ < g * (q₀ - 1) := by have h1 : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega); omega
  have hgv2_lt : g * (q₀ - 1) * v ^ 2 < B₀ := by
    have hC_lt2B : C₀ < 2 * B₀ := by
      have hgb : g * (q₀ - 1) < B₀ := by
        have h1 : g * (q₀ - 1) < 3 * g * q₀ := by
          have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
          have h1b : g * q₀ ≤ 3 * g * q₀ := by nlinarith
          exact lt_of_lt_of_le h1a h1b
        have h2 : 3 * g * q₀ < q₀ ^ (2 * e₀ + 1) := by
          rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_pos
        rw [hB0_def]; exact lt_trans h1 h2
      omega
    have h1 : 2 * (g * (q₀ - 1) * v ^ 2) ≤ C₀ := by
      rw [hC0_def]
      calc
        2 * (g * (q₀ - 1) * v ^ 2) = 2 * g * (q₀ - 1) * 1 * v ^ 2 := by ring
        _ ≤ 2 * g * (q₀ - 1) * s * v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_pos)
    omega
  have hGa'_sq : G ^ 2 * a₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
    rw [show G ^ 2 * a₀' ^ 2 = (G * a₀') ^ 2 by ring, hA_eq, ← mul_pow]
    exact Nat.pow_lt_pow_left hA_lt (by decide)
  have hq1_pos : 0 < q₀ - 1 := by omega
  have hsq : r ^ (2 * er) * R_joint ^ 2 ≤ (a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * v) ^ 2 := by
    have h1 := Nat.pow_le_pow_left hR_mul_le 2
    simpa only [mul_pow, ← pow_mul, mul_comm er 2] using h1
  calc
    r ^ (2 * er) * (G ^ 2 * R_joint ^ 2) = G ^ 2 * (r ^ (2 * er) * R_joint ^ 2) := by ring
    _ ≤ G ^ 2 * (a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * v) ^ 2 := Nat.mul_le_mul_left _ hsq
    _ = (G ^ 2 * a₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 * r ^ 4 := by ring
    _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 * r ^ 4 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hv_pos 2)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_right hGa'_sq (pow_pos hq1_pos 2)
    _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * (g * (q₀ - 1) * v ^ 2) * r ^ 4 := by ring
    _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ * r ^ 4 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_pos 4)
        exact Nat.mul_lt_mul_of_pos_left hgv2_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_pos
          (pow_pos hq1_pos 3)) (pow_pos hq₀_pos 2)) (pow_pos hR'_pos 4))
    _ < g * q₀ ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ * r ^ 4 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hr_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ hB₀_pos
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
    _ = g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) * r ^ 4 := by
        rw [hB0_def, show q₀ ^ (2 * e₀ + 6) = q₀ ^ 3 * q₀ ^ 2 * q₀ ^ (2 * e₀ + 1) by
          rw [← pow_add, ← pow_add]; congr 1; omega]; ring

/-- Master inequality `★_3F` (`Fin (k + 1)`, integer power `2 * N`) for Case A. -/
theorem lock_c_mixed_eq2_extra_jrb_pow2N_master
    (hJ : JointRadicalBoundStmt) (k N : ℕ) (hN : 2 ≤ N) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ : Fin k) (r : ℕ),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let q₀ : ℕ := q i₀
        let g : ℕ := eulerGeneratorCofactor P q₀
        let R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
        let P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
        let er : ℕ := P.m.factorization r
        P.p ∣ σ 1 (q₀ ^ (2 * e i₀)) →
        r ∈ P.m.primeFactors →
        r ∉ P.index.primeFactors →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly ≠ 0 →
        (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e i₀ + 1)) * P_rest ^ (2 * N - 2) *
            (r : ℝ) ^ ((2 * N - 2) * (2 * er + 1) + 2 * N * er) <
          C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e i₀ + 6)) *
            (r : ℝ) ^ (4 * N) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (k + 1) (1 / (N : ℝ)) (by positivity)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e₀ : ℕ := e i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set er : ℕ := P.m.factorization r
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e2 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_ne_q₀ : r ≠ q₀ := fun heq ↦ hr_nd (heq ▸ hq_d i₀)
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_e2 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hr_v_eq : P.v.factorization r = er := by
    have hr_ns : P.s.factorization r = 0 := by
      by_contra hne0
      have hr_s : r ∣ P.s := (hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
      exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p, dvd_mul_of_dvd_left hr_s _, (index_pos_e2 P).ne'⟩)
    have hr_nu : P.u.factorization r = 0 := by
      by_contra hne0
      have hr_u : r ∣ P.u := (hr_p.dvd_iff_one_le_factorization P.hu_pos.ne').mpr (by omega)
      exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
        dvd_mul_of_dvd_right (dvd_pow hr_u (by decide : 2 ≠ 0)) _, (index_pos_e2 P).ne'⟩)
    have hm_f : er = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
      dsimp only [er, OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    omega
  have hr_pow_dvd_v : r ^ er ∣ P.v := (hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr hr_v_eq.ge
  set v_rem : ℕ := P.v / r ^ er
  have hv_split : r ^ er * v_rem = P.v := Nat.mul_div_cancel' hr_pow_dvd_v
  have hv_rem_pos : 0 < v_rem := Nat.div_pos (Nat.le_of_dvd P.hv_pos hr_pow_dvd_v) (pow_pos hr_p.pos _)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := by
    intro ℓ hℓ hℓg
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_e2 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hB₀_pos : 0 < B₀ := pow_pos hq₀_p.pos (2 * e₀ + 1)
  set G : ℕ := Nat.gcd A₀ B₀
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ ha_ge1
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := by rw [← habc2_eq]; exact dvd_add hG_dvd_A hG_dvd_B
  set a₀' : ℕ := A₀ / G
  set b₀' : ℕ := B₀ / G
  set c₀' : ℕ := C₀ / G
  have hA_eq : G * a₀' = A₀ := Nat.mul_div_cancel' hG_dvd_A
  have hB_eq : G * b₀' = B₀ := Nat.mul_div_cancel' hG_dvd_B
  have hC_eq : G * c₀' = C₀ := Nat.mul_div_cancel' hG_dvd_C
  have ha₀'_pos : 0 < a₀' := Nat.div_pos (Nat.le_of_dvd ha_ge1 hG_dvd_A) hG_pos
  have hb₀'_pos : 0 < b₀' := Nat.div_pos (Nat.le_of_dvd hB₀_pos hG_dvd_B) hG_pos
  have habc'_eq : a₀' + b₀' = c₀' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact habc2_eq)
  have hcop' : Nat.Coprime a₀' b₀' := Nat.coprime_div_gcd_div_gcd hG_pos
  let a : Fin (k + 1) → ℕ := Fin.cases 1 (fun i ↦ if i = i₀ then a₀' else 1)
  let b : Fin (k + 1) → ℕ := Fin.cases ((r - 1) * σ 1 (r ^ (2 * er)))
    (fun i ↦ if i = i₀ then b₀' else (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (k + 1) → ℕ := Fin.cases (r ^ (2 * er + 1))
    (fun i ↦ if i = i₀ then c₀' else (q i) ^ (2 * e i + 1))
  have htriplets : ∀ i : Fin (k + 1), 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hr2 := hr_p.two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_e2 hr_p (2 * er)),
        one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er), Nat.coprime_one_left _⟩
    · by_cases hj : j = i₀
      · subst hj; simp only [a, b, c, Fin.cases_succ, ↓reduceIte]
        exact ⟨ha₀'_pos, hb₀'_pos, habc'_eq, hcop'⟩
      · simp only [a, b, c, Fin.cases_succ, hj, ↓reduceIte]
        have hqj2 := (hq_p j).two_le
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_e2 (hq_p j) (2 * e j)),
          one_add_pred_mul_sigma_one_prime_pow (hq_p j) (2 * e j), Nat.coprime_one_left _⟩
  have hne' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
    have hpt : (fun i ↦ (a i : ℚ) / (c i : ℚ)) = mixedEq2ExtraEvalPoint P q i₀ r := by
      ext i; unfold mixedEq2ExtraEvalPoint
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [a, c, er, Fin.cases_zero, Nat.cast_one, Nat.cast_pow]
      · simp only [a, c, Fin.cases_succ]; unfold mixedEq2EvalPoint
        by_cases hj : j = i₀
        · subst hj; simp only [↓reduceIte]
          have hG_q : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
          have hAq : (A₀ : ℚ) = (G : ℚ) * (a₀' : ℚ) := by exact_mod_cast hA_eq.symm
          have hCq : (C₀ : ℚ) = (G : ℚ) * (c₀' : ℚ) := by exact_mod_cast hC_eq.symm
          change (a₀' : ℚ) / (c₀' : ℚ) = (A₀ : ℚ) / (C₀ : ℚ)
          rw [hAq, hCq, mul_div_mul_left _ _ hG_q]
        · simp only [hj, ↓reduceIte, e, Nat.cast_one, Nat.cast_pow]
    rwa [hpt]
  set R_joint : ℕ := radical (∏ i : Fin (k + 1), a i * b i * c i)
  have hR_mul_le : r ^ er * R_joint ≤ a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * P.v := by
    set M_rad : ℕ := a₀' * (q₀ - 1) * (∏ j ∈ Finset.univ.erase i₀, (q j - 1)) * (r - 1) * (q₀ * R') * (r * v_rem)
    have hM_rad_pos : 0 < M_rad :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha₀'_pos (by omega))
        (Finset.prod_pos fun j _ ↦ by have := (hq_p j).two_le; omega)) (by have := hr_p.two_le; omega))
        (Nat.mul_pos hq₀_p.pos hR'_pos)) (Nat.mul_pos hr_p.pos hv_rem_pos)
    have h1 : R_joint ≤ M_rad := by
      refine radical_le_of_prime_dvd_e2 hM_rad_pos fun ℓ hℓ hℓ_prod ↦ ?_
      obtain ⟨i, -, hℓ_i⟩ := (prime_dvd_prod_iff_e2 Finset.univ _ hℓ).mp hℓ_prod
      refine Fin.cases ?_ (fun j ↦ ?_) i hℓ_i
      · intro hℓ0
        simp only [a, b, c, Fin.cases_zero, one_mul] at hℓ0
        rcases hℓ.dvd_mul.mp hℓ0 with hℓb | hℓc
        · rcases hℓ.dvd_mul.mp hℓb with hℓr1 | hℓσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓr1 _) _) _
          · have hσ_d := sigma_other_dvd_index_e2 P hα1 (hq_m i₀) hr_m hr_ne_q₀ hp_dvd
            have hℓ_d : ℓ ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓσ hσ_d, (index_pos_e2 P).ne'⟩
            have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hℓc) _) _
      · intro hℓj
        by_cases hj : j = i₀
        · subst hj; simp only [a, b, c, Fin.cases_succ, ↓reduceIte] at hℓj
          rcases hℓ.dvd_mul.mp hℓj with hℓab | hℓc'
          · rcases hℓ.dvd_mul.mp hℓab with hℓa' | hℓb'
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hℓa' _) _) _) _) _
            · have hℓb : ℓ ∣ B₀ := dvd_trans hℓb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hℓb) R') _) _
          · have hℓc : ℓ ∣ C₀ := dvd_trans hℓc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
            dsimp only [C₀] at hℓc
            rcases hℓ.dvd_mul.mp hℓc with hℓc1 | hℓv2
            · rcases hℓ.dvd_mul.mp hℓc1 with hℓc2 | hℓs
              · rcases hℓ.dvd_mul.mp hℓc2 with hℓ2g | hℓq1
                · rcases hℓ.dvd_mul.mp hℓ2g with hℓ2 | hℓg
                  · have h2_q1 : 2 ∣ q₀ - 1 := by have := Nat.odd_iff.mp hq₀_odd; omega
                    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hℓ2 h2_q1) _) _) _) _) _
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                      (dvd_mul_of_dvd_right (hrad_g_dvd ℓ hℓ hℓg) q₀) _) _
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓq1 _) _) _) _) _
              · have hℓ_d : ℓ ∈ P.index.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hℓ, dvd_mul_of_dvd_left hℓs (P.u ^ 2), (index_pos_e2 P).ne'⟩
                have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
            · have hℓv : ℓ ∣ P.v := hℓ.dvd_of_dvd_pow hℓv2
              rw [← hv_split] at hℓv
              rcases hℓ.dvd_mul.mp hℓv with hℓrp | hℓvr
              · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hℓrp) _) _
              · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hℓvr _) _
        · simp only [a, b, c, Fin.cases_succ, hj, ↓reduceIte, one_mul] at hℓj
          rcases hℓ.dvd_mul.mp hℓj with hℓb | hℓc
          · rcases hℓ.dvd_mul.mp hℓb with hℓq1 | hℓσ
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (dvd_trans hℓq1 (Finset.dvd_prod_of_mem (fun j' ↦ q j' - 1)
                  (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))) _) _) _) _
            · have hσ_d := sigma_other_dvd_index_e2 P hα1 (hq_m i₀) (hq_m j) (fun h ↦ hj (hq_inj h)) hp_dvd
              have hℓ_d : ℓ ∈ P.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓσ hσ_d, (index_pos_e2 P).ne'⟩
              have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
          · have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x)
              (Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans (hℓ.dvd_of_dvd_pow hℓc)
                (Nat.dvd_of_mem_primeFactors (hq_d j)), (index_pos_e2 P).ne'⟩)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_rad _) _
    have hpred_le : ∏ j ∈ Finset.univ.erase i₀, (q j - 1) ≤ R' :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le (q j) 1
    have h2 : M_rad ≤ a₀' * (q₀ - 1) * R' * r * (q₀ * R') * (r * v_rem) := by
      dsimp only [M_rad]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpred_le) (Nat.sub_le r 1)))
    calc
      r ^ er * R_joint ≤ r ^ er * (a₀' * (q₀ - 1) * R' * r * (q₀ * R') * (r * v_rem)) :=
        Nat.mul_le_mul_left _ (le_trans h1 h2)
      _ = a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * (r ^ er * v_rem) := by ring
      _ = a₀' * (q₀ - 1) * q₀ * R' ^ 2 * r ^ 2 * P.v := by rw [hv_split]
  have hGR_sq : r ^ (2 * er) * (G ^ 2 * R_joint ^ 2) < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) * r ^ 4 :=
    gr_sq_extra_lt_e2 hg_pos hq₀_p.pos hq₀_ge3 hR'_pos P.hs_pos P.hv_pos hr_p.pos
      rfl rfl rfl h3g_lt habc2_eq hA_eq hR_mul_le
  have hmain := hbound a b c (fun i ↦ (htriplets i).1) (fun i ↦ (htriplets i).2.1)
    (fun i ↦ (htriplets i).2.2.1) (fun i ↦ (htriplets i).2.2.2) hne'
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hP_rest_pos : 0 < P_rest := Finset.prod_pos fun j _ ↦ pow_pos (Nat.cast_pos.mpr (hq_p j).pos) _
  have hc_split : (∏ i : Fin (k + 1), (c i : ℝ)) = (r : ℝ) ^ (2 * er + 1) * ((c₀' : ℝ) * P_rest) := by
    rw [Fin.prod_univ_succ]; simp only [c, Fin.cases_zero, Fin.cases_succ, Nat.cast_pow]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin k ↦ ((if j = i₀ then c₀' else q j ^ (2 * e j + 1) : ℕ) : ℝ))
      (Finset.mem_univ i₀)]
    simp only [↓reduceIte]; congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    simp only [hne_j, ↓reduceIte, Nat.cast_pow]
  rw [hc_split] at hmain
  have hb_lt_c : (r : ℝ) ^ (2 * er + 1) * ((b₀' : ℝ) * P_rest) <
      (r : ℝ) ^ (2 * er + 1) * ((c₀' : ℝ) * P_rest) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : b₀' < c₀')) hP_rest_pos)
      (pow_pos (Nat.cast_pos.mpr hr_p.pos) _)
  have h1_sub_pos : (0 : ℝ) < 1 - 1 / (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [sub_pos, div_lt_one hN_pos]; linarith
  have hstep_b : ((r : ℝ) ^ (2 * er + 1) * ((b₀' : ℝ) * P_rest)) ^ (1 - 1 / (N : ℝ)) < C * (R_joint : ℝ) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow (by positivity) hb_lt_c h1_sub_pos) hmain
  have hpow2N := pow_lt_pow_left₀ hstep_b (by positivity) (by omega : 2 * N ≠ 0)
  have hL2N : (((r : ℝ) ^ (2 * er + 1) * ((b₀' : ℝ) * P_rest)) ^ (1 - 1 / (N : ℝ))) ^ (2 * N) =
      (r : ℝ) ^ ((2 * N - 2) * (2 * er + 1)) * (b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2) := by
    rw [← Real.rpow_natCast (_ ^ _) (2 * N), ← Real.rpow_mul (by positivity)]
    have hexp : (1 - 1 / (N : ℝ)) * ((2 * N : ℕ) : ℝ) = ((2 * N - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_natCast, mul_pow, mul_pow, ← pow_mul, mul_comm (2 * er + 1) (2 * N - 2), mul_assoc]
  rw [hL2N, mul_pow] at hpow2N
  have hG_le : (G : ℝ) ^ (2 * N - 2) ≤ (G : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by omega)
  have hGR_N : ((r : ℝ) ^ (2 * er) * ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2)) ^ N <
      ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6) * (r : ℝ) ^ 4) ^ N :=
    pow_lt_pow_left₀ (by exact_mod_cast hGR_sq) (by positivity) (by omega)
  have hG_b : (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e₀ + 1)) = (G : ℝ) ^ (2 * N - 2) * (b₀' : ℝ) ^ (2 * N - 2) := by
    have hnat : q₀ ^ ((2 * N - 2) * (2 * e₀ + 1)) = G ^ (2 * N - 2) * b₀' ^ (2 * N - 2) := by
      rw [← mul_pow, hB_eq]; dsimp only [B₀]; rw [← pow_mul, mul_comm]
    exact_mod_cast hnat
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
  have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  calc
    (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e₀ + 1)) * P_rest ^ (2 * N - 2) *
        (r : ℝ) ^ ((2 * N - 2) * (2 * er + 1) + 2 * N * er)
        = (G : ℝ) ^ (2 * N - 2) * (r : ℝ) ^ (2 * N * er) *
            ((r : ℝ) ^ ((2 * N - 2) * (2 * er + 1)) * (b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2)) := by
          rw [hG_b, pow_add]; ring
    _ ≤ (G : ℝ) ^ (2 * N) * (r : ℝ) ^ (2 * N * er) *
          ((r : ℝ) ^ ((2 * N - 2) * (2 * er + 1)) * (b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_le (by positivity)) (by positivity)
    _ < (G : ℝ) ^ (2 * N) * (r : ℝ) ^ (2 * N * er) * (C ^ (2 * N) * (R_joint : ℝ) ^ (2 * N)) :=
        mul_lt_mul_of_pos_left hpow2N (by positivity)
    _ = C ^ (2 * N) * ((r : ℝ) ^ (2 * er) * ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2)) ^ N := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 2 * er * N = 2 * N * er by ring]; ring
    _ < C ^ (2 * N) * ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6) * (r : ℝ) ^ 4) ^ N :=
        mul_lt_mul_of_pos_left hGR_N (by positivity)
    _ = C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e₀ + 6)) *
          (r : ℝ) ^ (4 * N) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 * e₀ + 6) N]; ring

/-- Complete Case A (`N = 38`, 3F Breakthrough) under `hJ : JointRadicalBoundStmt` ALONE:
`radical P.index < 16 * M ^ 6 ∧ n < B_fin`. -/
theorem lock_c_any_k_e0_two_extra_v_prime_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ : Fin k) (r : ℕ),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        r ∈ P.m.primeFactors →
        r ∉ P.index.primeFactors →
        q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly ≠ 0 →
        (radical P.index : ℝ) < 16 * M ^ 6 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_extra_jrb_pow2N_master hJ k 38 (by decide)
  set M : ℝ := max (max C (K (1 / 38))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 38) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_pos : 0 < K (1 / 38) := (hABC (1 / 38) (by norm_num)).1
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e2 K hABC (Nat.ceil (16 * M ^ 6))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd he0 hr_m hr_nd hq0_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set er : ℕ := P.m.factorization r
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e2 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e2 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have her_pos : 1 ≤ er := (hr_p.dvd_iff_one_le_factorization (m_pos_e2 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_e2 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e i₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := by
    intro ℓ hℓ hℓg
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_e2 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  have hEq3F := hmaster n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne
  dsimp only at hEq3F
  have hEq1 := alpha_one_eq1_cofactor_abc_bound K hABC 38 (by decide) P hq₀_p hq₀_ge3 hg_pos hR'_pos
    hσ_eq_gp hrad_g_dvd
  have hEq3F' : (q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74) <
      C ^ 76 * (g : ℝ) ^ 38 * (R' : ℝ) ^ 152 * (q₀ : ℝ) ^ 380 * (r : ℝ) ^ 152 := by
    have he0' : P.m.factorization (q i₀) = 2 := he0
    rw [he0'] at hEq3F
    rw [show (2 * 38 - 2) * (2 * 2 + 1) = 370 by decide, show 2 * 38 - 2 = 74 by decide,
      show 2 * 38 = 76 by decide, show 4 * 38 = 152 by decide,
      show 38 * (2 * 2 + 6) = 380 by decide,
      show 74 * (2 * P.m.factorization r + 1) + 76 * P.m.factorization r = 224 * er + 74 by
        dsimp only [er]; ring] at hEq3F
    exact hEq3F
  have hEq1' : (g : ℝ) ^ 38 < K (1 / 38) ^ 38 * (R' : ℝ) ^ 39 * (q₀ : ℝ) ^ 44 := by
    have he0' : e i₀ = 2 := he0
    rw [he0'] at hEq1; norm_num only at hEq1; exact hEq1
  have hC76K38 : C ^ 76 * K (1 / 38) ^ 38 ≤ M ^ 114 := by
    calc
      C ^ 76 * K (1 / 38) ^ 38 ≤ M ^ 76 * M ^ 38 :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM 76) (pow_le_pow_left₀ hK_pos.le hKM 38)
          (by positivity) (by positivity)
      _ = M ^ 114 := by rw [← pow_add]
  have hcomb : (q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74) <
      M ^ 114 * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 := by
    have hR'_rpos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
    have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
    calc
      (q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)
          < C ^ 76 * (g : ℝ) ^ 38 * (R' : ℝ) ^ 152 * (q₀ : ℝ) ^ 380 * (r : ℝ) ^ 152 := hEq3F'
      _ < C ^ 76 * (K (1 / 38) ^ 38 * (R' : ℝ) ^ 39 * (q₀ : ℝ) ^ 44) *
            (R' : ℝ) ^ 152 * (q₀ : ℝ) ^ 380 * (r : ℝ) ^ 152 := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hEq1' (by positivity)) (by positivity)) (by positivity)) (by positivity)
      _ = (C ^ 76 * K (1 / 38) ^ 38) * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 := by ring
      _ ≤ M ^ 114 * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC76K38 (by positivity)) (by positivity)) (by positivity)
  have hq0_lt_r : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by
    exact_mod_cast q0_lt_two_mul_pow_e2 hr_p hq0_dvd
  have hq0_73 : (q₀ : ℝ) ^ 73 < (2 : ℝ) ^ 73 * (r : ℝ) ^ (146 * er) := by
    have h := pow_lt_pow_left₀ hq0_lt_r (Nat.cast_nonneg _) (by decide : 73 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * er * 73 = 146 * er by ring] using h
  have hr_low : (r : ℝ) ^ (146 * er) * (r : ℝ) ^ 152 ≤ (r : ℝ) ^ (224 * er + 74) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)
  have hP_low : (R' : ℝ) ^ 19 * (R' : ℝ) ^ 191 ≤ P_rest ^ 74 := by
    rw [← pow_add]; dsimp only [R', P_rest]; push_cast
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
  have hrad_lt : (radical P.index : ℝ) < 16 * M ^ 6 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have hpos_f : (0 : ℝ) < (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152 := by
      have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
      positivity
    have hL : (radical P.index : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) <
        (2 : ℝ) ^ 73 * ((q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)) := by
      rw [hrad_r, mul_pow]
      have h1 : (q₀ : ℝ) ^ 19 * (R' : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) =
          (q₀ : ℝ) ^ 370 * ((R' : ℝ) ^ 19 * (R' : ℝ) ^ 191) * ((q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152) := by ring
      rw [h1]
      have h2 : (q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152 < (2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74) := by
        calc
          (q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152
              < ((2 : ℝ) ^ 73 * (r : ℝ) ^ (146 * er)) * (r : ℝ) ^ 152 :=
            mul_lt_mul_of_pos_right hq0_73 (pow_pos (Nat.cast_pos.mpr hr_p.pos) 152)
          _ = (2 : ℝ) ^ 73 * ((r : ℝ) ^ (146 * er) * (r : ℝ) ^ 152) := by ring
          _ ≤ (2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74) :=
            mul_le_mul_of_nonneg_left hr_low (by positivity)
      calc
        (q₀ : ℝ) ^ 370 * ((R' : ℝ) ^ 19 * (R' : ℝ) ^ 191) * ((q₀ : ℝ) ^ 73 * (r : ℝ) ^ 152)
            < (q₀ : ℝ) ^ 370 * ((R' : ℝ) ^ 19 * (R' : ℝ) ^ 191) * ((2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74)) := by
              have hq0_p' : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
              have hR'_p' : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
              exact mul_lt_mul_of_pos_left h2 (by positivity)
        _ ≤ (q₀ : ℝ) ^ 370 * P_rest ^ 74 * ((2 : ℝ) ^ 73 * (r : ℝ) ^ (224 * er + 74)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_low (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ 73 * ((q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)) := by ring
    have hlt : (radical P.index : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) <
        (16 * M ^ 6) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) := by
      have h2le : (2 : ℝ) ^ 73 ≤ (16 : ℝ) ^ 19 := by norm_num
      calc
        (radical P.index : ℝ) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152)
            < (2 : ℝ) ^ 73 * ((q₀ : ℝ) ^ 370 * P_rest ^ 74 * (r : ℝ) ^ (224 * er + 74)) := hL
        _ < (2 : ℝ) ^ 73 * (M ^ 114 * (R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) :=
            mul_lt_mul_of_pos_left hcomb (by positivity)
        _ = ((2 : ℝ) ^ 73 * M ^ 114) * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) := by ring
        _ ≤ (16 * M ^ 6) ^ 19 * ((R' : ℝ) ^ 191 * (q₀ : ℝ) ^ 424 * (r : ℝ) ^ 152) := by
            rw [mul_pow, ← pow_mul, show 6 * 19 = 114 by decide]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 19 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_f.le)
  have hrad_ceil : radical P.index ≤ Nat.ceil (16 * M ^ 6) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hrad_lt, hB_fin n hodd hperf P hrad_ceil⟩

/-! ### Block 3 — Unified Case B `Fin k` at `N = 336`: B.0 + B.1 + B.2 + B.3.b (`g³`) + B.3.c (3F-Mod) -/

private theorem e0_two_no_extra_b3_q0_lt_e2
    {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k)
    {C M : ℝ} (hC_pos : 0 < C) (hM1 : 1 ≤ M) (hCM : C ≤ M)
    (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (he0 : P.m.factorization (q i₀) = 2)
    (hq_p : ∀ i, (q i).Prime)
    (he_pos : ∀ i, 1 ≤ P.m.factorization (q i))
    (hR'_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, q j)
    (hg_pos : 0 < eulerGeneratorCofactor P (q i₀))
    (hσ_eq_gp : σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) =
      eulerGeneratorCofactor P (q i₀) * P.p)
    (hcop_g_q₀ : Nat.Coprime (eulerGeneratorCofactor P (q i₀)) (q i₀))
    (hg_dvd_d : eulerGeneratorCofactor P (q i₀) ∣ P.index)
    (h3g_lt : 3 * eulerGeneratorCofactor P (q i₀) < (q i₀) ^ 4)
    (hEq2 : (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ 670 <
      C ^ 672 * (eulerGeneratorCofactor P (q i₀) : ℝ) ^ 336 *
        ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ 1344 * (q i₀ : ℝ) ^ 10)
    (hA1_R' : ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ 329 < M ^ 1008 * (q i₀ : ℝ) ^ 352)
    (hvd_eq_sum : P.index.factorization (q i₀) =
      ∑ j ∈ (Finset.univ.erase i₀).filter (fun j ↦ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j)))),
        (σ 1 ((q j) ^ (2 * P.m.factorization (q j)))).factorization (q i₀))
    (hvd_ge2 : 2 ≤ P.index.factorization (q i₀))
    (hall_e1 : ∀ j ∈ (Finset.univ.erase i₀).filter
      (fun j ↦ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j)))),
      P.m.factorization (q j) = 1) :
    (q i₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 42 := by
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  let J : Finset (Fin k) := (Finset.univ.erase i₀).filter (fun j ↦ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))
  have hq₀_p : q₀.Prime := hq_p i₀
  have h4M5 : (4 : ℝ) * M ^ 5 ≤ (2 : ℝ) ^ 20 * M ^ 42 := by
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    have hM : M ^ 5 ≤ M ^ 42 := pow_le_pow_right₀ hM1 (by decide)
    exact mul_le_mul h2 hM (by positivity) (by positivity)
  by_cases hB3b : ∃ j ∈ J, g.factorization (q j) ≤ 1
  · obtain ⟨j₀, hj₀_J, hvj₀_le1⟩ := hB3b
    have hj₀_er : j₀ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₀_J).1
    have hj₀_dvd : q₀ ∣ σ 1 ((q j₀) ^ (2 * e j₀)) := (Finset.mem_filter.mp hj₀_J).2
    have hej₀_eq1 : e j₀ = 1 := hall_e1 j₀ hj₀_J
    have hg_prod : g = ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (g.factorization (q j)) := by
      have hsub_g : g.primeFactors ⊆ Finset.image q (Finset.univ.erase i₀) := by
        intro r hr
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_g := Nat.dvd_of_mem_primeFactors hr
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_e2 P).ne'⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hq_img.symm ▸ hr_d)
        have hj_ne : j ≠ i₀ := fun heq ↦ hr_p.not_dvd_one (by
          rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_g (heq ▸ dvd_rfl))
        exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩, rfl⟩
      have hg_self : ∏ r ∈ g.primeFactors, r ^ g.factorization r = g := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hg_pos.ne'
      calc
        g = ∏ r ∈ g.primeFactors, r ^ g.factorization r := hg_self.symm
        _ = ∏ r ∈ Finset.image q (Finset.univ.erase i₀), r ^ g.factorization r :=
            Finset.prod_subset hsub_g fun r _ hr_ng ↦ by
              have h0 : g.factorization r = 0 :=
                Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
              rw [h0, pow_zero]
        _ = ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (g.factorization (q j)) :=
            Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)
    have hv_le_2e : ∀ j : Fin k, g.factorization (q j) ≤ 2 * e j := fun j ↦ by
      have hd_m2 : g ∣ P.m ^ 2 :=
        dvd_trans hg_dvd_d ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
      have hle := (Nat.factorization_le_iff_dvd hg_pos.ne' (pow_ne_zero 2 (m_pos_e2 P).ne')).mpr hd_m2 (q j)
      simpa only [Nat.factorization_pow, smul_apply, smul_eq_mul] using hle
    have hg3_low : (q j₀ : ℝ) ^ 333 * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) ≤ (g : ℝ) ^ 3 * P_rest ^ 670 := by
      have hgr : (g : ℝ) = ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (g.factorization (q j)) := by
        exact_mod_cast hg_prod
      rw [hgr]; dsimp only [R', P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun j ↦ ((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344) hj₀_er]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀)
        (fun j ↦ ((q j : ℝ) ^ g.factorization (q j)) ^ 3 * ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) hj₀_er]
      have hj₀_le : (q j₀ : ℝ) ^ 333 *
          (((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 336 * (q j₀ : ℝ) ^ 1344) ≤
          ((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 3 * ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by omega)
      have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
          (((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344) ≤
          ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
            (((q j : ℝ) ^ g.factorization (q j)) ^ 3 * ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le)
          (by have : 1 ≤ e j := he_pos j; have := hv_le_2e j; omega)
      calc
        (q j₀ : ℝ) ^ 333 * ((((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 336 * (q j₀ : ℝ) ^ 1344) *
            ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
              (((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344))
            = ((q j₀ : ℝ) ^ 333 * (((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 336 * (q j₀ : ℝ) ^ 1344)) *
                ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
                  (((q j : ℝ) ^ g.factorization (q j)) ^ 336 * (q j : ℝ) ^ 1344) := by ring
        _ ≤ (((q j₀ : ℝ) ^ g.factorization (q j₀)) ^ 3 * ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670) *
              ∏ j ∈ (Finset.univ.erase i₀).erase j₀,
                (((q j : ℝ) ^ g.factorization (q j)) ^ 3 * ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) :=
            mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
    have hqj_333 : (q j₀ : ℝ) ^ 333 < C ^ 672 * (q₀ : ℝ) ^ 22 := by
      have hg3_lt : (g : ℝ) ^ 3 < (q₀ : ℝ) ^ 12 := by
        have hg_lt : (g : ℝ) < (q₀ : ℝ) ^ 4 := by exact_mod_cast (by omega : g < q₀ ^ 4)
        have h := pow_lt_pow_left₀ hg_lt (by positivity) (by decide : 3 ≠ 0)
        simpa only [← pow_mul] using h
      have hpos_f : (0 : ℝ) < (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 := by
        have : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
        have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
        positivity
      have hlt : (q j₀ : ℝ) ^ 333 * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) <
          (C ^ 672 * (q₀ : ℝ) ^ 22) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) := by
        calc
          (q j₀ : ℝ) ^ 333 * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344)
              ≤ (g : ℝ) ^ 3 * P_rest ^ 670 := hg3_low
          _ < (g : ℝ) ^ 3 * (C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) :=
              mul_lt_mul_of_pos_left hEq2 (pow_pos (Nat.cast_pos.mpr hg_pos) 3)
          _ = (C ^ 672 * ((g : ℝ) ^ 3 * (q₀ : ℝ) ^ 10)) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) := by ring
          _ < (C ^ 672 * ((q₀ : ℝ) ^ 12 * (q₀ : ℝ) ^ 10)) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
                (mul_lt_mul_of_pos_right hg3_lt (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 10))
                (by positivity)) hpos_f
          _ = (C ^ 672 * (q₀ : ℝ) ^ 22) * ((g : ℝ) ^ 336 * (R' : ℝ) ^ 1344) := by ring
      exact lt_of_mul_lt_mul_right hlt hpos_f.le
    have hq0_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ 2 := by
      have := q0_lt_two_mul_pow_e2 (hq_p j₀) hj₀_dvd
      rw [hej₀_eq1] at this; exact_mod_cast this
    have hq0_166 : (q₀ : ℝ) ^ 166 < (2 : ℝ) ^ 166 * (q j₀ : ℝ) ^ 333 := by
      have h := pow_lt_pow_left₀ hq0_2qj (Nat.cast_nonneg _) (by decide : 166 ≠ 0)
      rw [mul_pow, ← pow_mul] at h
      have hle : (q j₀ : ℝ) ^ 332 ≤ (q j₀ : ℝ) ^ 333 :=
        pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by decide)
      exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hle (by positivity))
    have hpos_q22 : (0 : ℝ) < (q₀ : ℝ) ^ 22 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 22
    have hlt : (q₀ : ℝ) ^ 144 * (q₀ : ℝ) ^ 22 < (4 * M ^ 5) ^ 144 * (q₀ : ℝ) ^ 22 := by
      have h2le : (2 : ℝ) ^ 166 ≤ (4 : ℝ) ^ 144 := by norm_num
      have hCle : C ^ 672 ≤ (M ^ 5) ^ 144 :=
        le_trans (pow_le_pow_left₀ hC_pos.le hCM 672)
          (by rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide))
      calc
        (q₀ : ℝ) ^ 144 * (q₀ : ℝ) ^ 22 = (q₀ : ℝ) ^ 166 := by ring
        _ < (2 : ℝ) ^ 166 * (q j₀ : ℝ) ^ 333 := hq0_166
        _ < (2 : ℝ) ^ 166 * (C ^ 672 * (q₀ : ℝ) ^ 22) := mul_lt_mul_of_pos_left hqj_333 (by positivity)
        _ = ((2 : ℝ) ^ 166 * C ^ 672) * (q₀ : ℝ) ^ 22 := by ring
        _ ≤ (4 * M ^ 5) ^ 144 * (q₀ : ℝ) ^ 22 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hCle (by positivity) (by positivity)) (by positivity)
    exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 144 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_q22.le)) h4M5
  · have hall_g2 : ∀ j ∈ J, (q j) ^ 2 ∣ g := fun j hj ↦ by
      have hge2 : 2 ≤ g.factorization (q j) := by by_contra hlt; exact hB3b ⟨j, hj, by omega⟩
      exact ((hq_p j).pow_dvd_iff_le_factorization hg_pos.ne').mpr hge2
    have hσ0_val : σ 1 (q₀ ^ (2 * e i₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
      have he0' : e i₀ = 2 := he0
      rw [he0', sigma_one_prime_pow hq₀_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hj_bound : ∀ j ∈ J,
        let aj := (σ 1 ((q j) ^ (2 * e j))).factorization q₀
        (aj = 1 → q₀ ^ 4 < 32 * (q j) ^ 7) ∧ (2 ≤ aj → q₀ ^ 8 < 32 * (q j) ^ 7) := by
      intro j hj
      set aj := (σ 1 ((q j) ^ (2 * e j))).factorization q₀
      have hej1 : e j = 1 := hall_e1 j hj
      have hσj_val : σ 1 ((q j) ^ (2 * e j)) = (q j) ^ 2 + q j + 1 := by
        rw [hej1, sigma_one_prime_pow (hq_p j)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hq0a_dvd : q₀ ^ aj ∣ (q j) ^ 2 + q j + 1 := by rw [← hσj_val]; exact Nat.ordProj_dvd _ _
      set tj := ((q j) ^ 2 + q j + 1) / q₀ ^ aj
      have hphi3_eq : (q j) ^ 2 + q j + 1 = tj * q₀ ^ aj := by
        rw [mul_comm]; exact (Nat.mul_div_cancel' hq0a_dvd).symm
      have hqj2_phi5 : (q j) ^ 2 ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
        rw [← hσ0_val, hσ_eq_gp]; exact dvd_mul_of_dvd_left (hall_g2 j hj) P.p
      have hqj_ne5 : q j ≠ 5 := fun h5 ↦ by rw [h5] at hqj2_phi5; exact not_twentyfive_dvd_phi5 q₀ hqj2_phi5
      have hqj_phi5 : q j ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 :=
        dvd_trans (dvd_pow_self (q j) (by decide : 2 ≠ 0)) hqj2_phi5
      refine ⟨fun ha1 ↦ ?_, fun ha2 ↦ ?_⟩
      · simpa only [ha1, mul_one] using
          (prime_dvd_phi5_t_of_dvd_phi3_and_phi5 (hq_p j) hqj_ne5 hqj_phi5 hphi3_eq (Or.inl ha1)).2.2
      · by_cases ha_eq2 : aj = 2
        · simpa only [ha_eq2] using
            (prime_dvd_phi5_t_of_dvd_phi3_and_phi5 (hq_p j) hqj_ne5 hqj_phi5 hphi3_eq (Or.inr ha_eq2)).2.2
        · exact q0_pow_eight_lt_32_mul_qj_pow_seven_of_ge_three (hq_p j).two_le hq₀_p.one_le
            (Nat.div_pos (Nat.le_of_dvd (by positivity) hq0a_dvd) (pow_pos hq₀_p.pos _))
            hphi3_eq (by omega)
    have hq0_8_R' : q₀ ^ 8 < 1024 * R' ^ 7 := by
      by_cases hex2 : ∃ j₁ ∈ J, 2 ≤ (σ 1 ((q j₁) ^ (2 * e j₁))).factorization q₀
      · obtain ⟨j₁, hj₁_J, ha_ge2⟩ := hex2
        have h1 := (hj_bound j₁ hj₁_J).2 ha_ge2
        have hqj₁_le : q j₁ ≤ R' :=
          Nat.le_of_dvd hR'_pos (Finset.dvd_prod_of_mem q (Finset.mem_filter.mp hj₁_J).1)
        have hpow : (q j₁) ^ 7 ≤ R' ^ 7 := Nat.pow_le_pow_left hqj₁_le 7
        omega
      · have hall_a1 : ∀ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ = 1 := fun j hj ↦ by
          have hge1 : 1 ≤ (σ 1 ((q j) ^ (2 * e j))).factorization q₀ :=
            (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e2 (hq_p j) _).ne').mp
              (Finset.mem_filter.mp hj).2
          have hle1 : ¬ (2 ≤ (σ 1 ((q j) ^ (2 * e j))).factorization q₀) := fun h2 ↦ hex2 ⟨j, hj, h2⟩
          omega
        have hcard_ge2 : 2 ≤ J.card := by
          have hsum_card : ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ = J.card := by
            rw [Finset.sum_congr rfl hall_a1, Finset.sum_const, smul_eq_mul, mul_one]
          have hvd_card : P.index.factorization q₀ = J.card := by
            change P.index.factorization (q i₀) = J.card
            rw [hvd_eq_sum]
            exact hsum_card
          omega
        obtain ⟨j₁, hj₁_J, j₂, hj₂_J, hj_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
        have h1 := (hj_bound j₁ hj₁_J).1 (hall_a1 j₁ hj₁_J)
        have h2 := (hj_bound j₂ hj₂_J).1 (hall_a1 j₂ hj₂_J)
        have hmul := Nat.mul_lt_mul'' h1 h2
        have hprod_le : q j₁ * q j₂ ≤ R' := by
          have hj₁_er : j₁ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₁_J).1
          have hj₂_er : j₂ ∈ (Finset.univ.erase i₀).erase j₁ :=
            Finset.mem_erase.mpr ⟨hj_ne.symm, (Finset.mem_filter.mp hj₂_J).1⟩
          have hdvd : q j₁ * q j₂ ∣ R' := by
            dsimp only [R']
            rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) q hj₁_er]
            exact mul_dvd_mul_left (q j₁) (Finset.dvd_prod_of_mem q hj₂_er)
          exact Nat.le_of_dvd hR'_pos hdvd
        have hpow : (q j₁ * q j₂) ^ 7 ≤ R' ^ 7 := Nat.pow_le_pow_left hprod_le 7
        calc
          q₀ ^ 8 = q₀ ^ 4 * q₀ ^ 4 := by ring
          _ < (32 * (q j₁) ^ 7) * (32 * (q j₂) ^ 7) := hmul
          _ = 1024 * (q j₁ * q j₂) ^ 7 := by rw [mul_pow]; ring
          _ ≤ 1024 * R' ^ 7 := Nat.mul_le_mul_left 1024 hpow
    have hq0_8r : (q₀ : ℝ) ^ 8 < (2 : ℝ) ^ 10 * (R' : ℝ) ^ 7 := by exact_mod_cast hq0_8_R'
    have hpow329 := pow_lt_pow_left₀ hq0_8r (by positivity) (by decide : 329 ≠ 0)
    have hA1_7 := pow_lt_pow_left₀ hA1_R' (by positivity) (by decide : 7 ≠ 0)
    have hpos_q : (0 : ℝ) < (q₀ : ℝ) ^ 2464 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 2464
    have hlt : (q₀ : ℝ) ^ 168 * (q₀ : ℝ) ^ 2464 < ((2 : ℝ) ^ 20 * M ^ 42) ^ 168 * (q₀ : ℝ) ^ 2464 := by
      have h2le : (2 : ℝ) ^ 3290 ≤ ((2 : ℝ) ^ 20) ^ 168 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hMeq : M ^ 7056 = (M ^ 42) ^ 168 := by rw [← pow_mul]
      calc
        (q₀ : ℝ) ^ 168 * (q₀ : ℝ) ^ 2464 = ((q₀ : ℝ) ^ 8) ^ 329 := by rw [← pow_add, ← pow_mul]
        _ < ((2 : ℝ) ^ 10 * (R' : ℝ) ^ 7) ^ 329 := hpow329
        _ = (2 : ℝ) ^ 3290 * ((R' : ℝ) ^ 329) ^ 7 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 7 329]
        _ < (2 : ℝ) ^ 3290 * (M ^ 1008 * (q₀ : ℝ) ^ 352) ^ 7 := mul_lt_mul_of_pos_left hA1_7 (by positivity)
        _ = ((2 : ℝ) ^ 3290 * M ^ 7056) * (q₀ : ℝ) ^ 2464 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; simp only [mul_assoc]
        _ ≤ ((2 : ℝ) ^ 20 * M ^ 42) ^ 168 * (q₀ : ℝ) ^ 2464 := by
            rw [mul_pow, hMeq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 168 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_q.le)

private theorem e0_two_no_extra_b012_q0_lt_e2
    {n k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k)
    {C M K336 : ℝ} (hC_pos : 0 < C) (hM1 : 1 ≤ M) (hCM : C ≤ M)
    (hK_pos : 0 < K336) (hKM : K336 ≤ M)
    (hα1 : P.α = 1) (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (he0 : P.m.factorization (q i₀) = 2)
    (hq_p : ∀ i, (q i).Prime)
    (hq_m : ∀ i, q i ∈ P.m.primeFactors)
    (he_pos : ∀ i, 1 ≤ P.m.factorization (q i))
    (hR'_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, q j)
    (hEq2 : (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ 670 <
      C ^ 672 * (eulerGeneratorCofactor P (q i₀) : ℝ) ^ 336 *
        ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ 1344 * (q i₀ : ℝ) ^ 10)
    (hEq1 : (eulerGeneratorCofactor P (q i₀) : ℝ) ^ 336 <
      K336 ^ 336 * ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ 337 * (q i₀ : ℝ) ^ 342)
    (hcomb : (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ 670 <
      M ^ 1008 * ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ 1681 * (q i₀ : ℝ) ^ 352)
    (hA1_R' : ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ 329 < M ^ 1008 * (q i₀ : ℝ) ^ 352)
    (hJ_ne : ((Finset.univ.erase i₀).filter
      (fun j ↦ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j))))).Nonempty)
    (hcase : eulerGeneratorCofactor P (q i₀) = 1 ∨
      P.index.factorization (q i₀) = 1 ∨
      ∃ j₀ ∈ (Finset.univ.erase i₀).filter
        (fun j ↦ q i₀ ∣ σ 1 ((q j) ^ (2 * P.m.factorization (q j)))),
        2 ≤ P.m.factorization (q j₀)) :
    (q i₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 42 := by
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq₀_p : q₀.Prime := hq_p i₀
  have h4M5 : (4 : ℝ) * M ^ 5 ≤ (2 : ℝ) ^ 20 * M ^ 42 := by
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    have hM : M ^ 5 ≤ M ^ 42 := pow_le_pow_right₀ hM1 (by decide)
    exact mul_le_mul h2 hM (by positivity) (by positivity)
  rcases hcase with hg1 | hvd1 | ⟨j₀, hj₀_J, hej₀_ge2⟩
  · obtain ⟨j₀, hj₀_J⟩ := hJ_ne
    have hj₀_er : j₀ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₀_J).1
    have hj₀_dvd : q₀ ∣ σ 1 ((q j₀) ^ (2 * e j₀)) := (Finset.mem_filter.mp hj₀_J).2
    have hq0_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ (2 * e j₀) := by
      exact_mod_cast q0_lt_two_mul_pow_e2 (hq_p j₀) hj₀_dvd
    have hq0_154 : (q₀ : ℝ) ^ 154 < (2 : ℝ) ^ 154 * (q j₀ : ℝ) ^ (308 * e j₀) := by
      have h := pow_lt_pow_left₀ hq0_2qj (Nat.cast_nonneg _) (by decide : 154 ≠ 0)
      simpa only [mul_pow, ← pow_mul, show 2 * e j₀ * 154 = 308 * e j₀ by ring] using h
    have hP_low : (q j₀ : ℝ) ^ (308 * e j₀) * (R' : ℝ) ^ 1344 ≤ P_rest ^ 670 := by
      dsimp only [R', P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 1344) hj₀_er]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) hj₀_er]
      have hj₀_le : (q j₀ : ℝ) ^ (308 * e j₀) * (q j₀ : ℝ) ^ 1344 ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 := by
        rw [← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le)
          (by have : 1 ≤ e j₀ := he_pos j₀; omega)
      have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1344 ≤
          ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have : 1 ≤ e j := he_pos j; omega)
      calc
        (q j₀ : ℝ) ^ (308 * e j₀) * ((q j₀ : ℝ) ^ 1344 * ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1344)
            = ((q j₀ : ℝ) ^ (308 * e j₀) * (q j₀ : ℝ) ^ 1344) *
                ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1344 := by ring
        _ ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 *
              ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 :=
            mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
    have hEq2_g1 : P_rest ^ 670 < M ^ 672 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
      have hg1' : g = 1 := hg1
      have hEq2' : P_rest ^ 670 < C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := hEq2
      rw [hg1', Nat.cast_one, one_pow, mul_one] at hEq2'
      exact lt_of_lt_of_le hEq2' (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC_pos.le hCM 672) (by positivity)) (by positivity))
    have hpos : (0 : ℝ) < (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
      have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      positivity
    have hlt : (q₀ : ℝ) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) <
        (4 * M ^ 5) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by
      have h2le : (2 : ℝ) ^ 154 ≤ (4 : ℝ) ^ 144 := by norm_num
      have hMle : M ^ 672 ≤ (M ^ 5) ^ 144 := by rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      calc
        (q₀ : ℝ) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10)
            = (q₀ : ℝ) ^ 154 * (R' : ℝ) ^ 1344 := by ring
        _ < ((2 : ℝ) ^ 154 * (q j₀ : ℝ) ^ (308 * e j₀)) * (R' : ℝ) ^ 1344 :=
            mul_lt_mul_of_pos_right hq0_154 (pow_pos (Nat.cast_pos.mpr hR'_pos) 1344)
        _ = (2 : ℝ) ^ 154 * ((q j₀ : ℝ) ^ (308 * e j₀) * (R' : ℝ) ^ 1344) := by ring
        _ ≤ (2 : ℝ) ^ 154 * P_rest ^ 670 := mul_le_mul_of_nonneg_left hP_low (by positivity)
        _ < (2 : ℝ) ^ 154 * (M ^ 672 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) :=
            mul_lt_mul_of_pos_left hEq2_g1 (by positivity)
        _ = ((2 : ℝ) ^ 154 * M ^ 672) * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by ring
        _ ≤ (4 * M ^ 5) ^ 144 * ((R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
    exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 144 (by positivity) (lt_of_mul_lt_mul_right hlt hpos.le)) h4M5
  · have hq3_2g : (q₀ : ℝ) ^ 3 < 2 * (g : ℝ) := by
      exact_mod_cast q0_cube_lt_two_mul_g_of_v_index_eq_one hodd hperf P hα1 (hq_m i₀) hp_dvd he0 hvd1
    have hA2 : (q₀ : ℝ) ^ 666 < (2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337 := by
      have hpow := pow_lt_pow_left₀ hq3_2g (by positivity) (by decide : 336 ≠ 0)
      rw [← pow_mul, mul_pow] at hpow
      have hq0_pos : (0 : ℝ) < (q₀ : ℝ) ^ 342 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 342
      have hlt : (q₀ : ℝ) ^ 666 * (q₀ : ℝ) ^ 342 <
          ((2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337) * (q₀ : ℝ) ^ 342 := by
        calc
          (q₀ : ℝ) ^ 666 * (q₀ : ℝ) ^ 342 = (q₀ : ℝ) ^ (3 * 336) := by rw [← pow_add]
          _ < (2 : ℝ) ^ 336 * (g : ℝ) ^ 336 := hpow
          _ < (2 : ℝ) ^ 336 * (K336 ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342) :=
              mul_lt_mul_of_pos_left hEq1 (by positivity)
          _ ≤ (2 : ℝ) ^ 336 * (M ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKM 336) (by positivity))
                (by positivity)) (by positivity)
          _ = ((2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337) * (q₀ : ℝ) ^ 342 := by simp only [mul_assoc]
      exact lt_of_mul_lt_mul_right hlt hq0_pos.le
    have hA2_329 := pow_lt_pow_left₀ hA2 (by positivity) (by decide : 329 ≠ 0)
    have hA1_337 := pow_lt_pow_left₀ hA1_R' (by positivity) (by decide : 337 ≠ 0)
    have hpos_q : (0 : ℝ) < (q₀ : ℝ) ^ (352 * 337) := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _
    have hlt : (q₀ : ℝ) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) <
        (4 * M ^ 5) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) := by
      have h2le : (2 : ℝ) ^ (336 * 329) ≤ (4 : ℝ) ^ 100490 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hMle : M ^ (336 * 329 + 1008 * 337) ≤ (M ^ 5) ^ 100490 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      calc
        (q₀ : ℝ) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) = ((q₀ : ℝ) ^ 666) ^ 329 := by
          rw [← pow_add, ← pow_mul]
        _ < ((2 : ℝ) ^ 336 * M ^ 336 * (R' : ℝ) ^ 337) ^ 329 := hA2_329
        _ = (2 : ℝ) ^ (336 * 329) * M ^ (336 * 329) * ((R' : ℝ) ^ 329) ^ 337 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 337 329]
        _ < (2 : ℝ) ^ (336 * 329) * M ^ (336 * 329) * (M ^ 1008 * (q₀ : ℝ) ^ 352) ^ 337 :=
            mul_lt_mul_of_pos_left hA1_337 (by positivity)
        _ = ((2 : ℝ) ^ (336 * 329) * M ^ (336 * 329 + 1008 * 337)) * (q₀ : ℝ) ^ (352 * 337) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; simp only [mul_assoc]
        _ ≤ (4 * M ^ 5) ^ 100490 * (q₀ : ℝ) ^ (352 * 337) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
    exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 100490 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_q.le)) h4M5
  · have hj₀_er : j₀ ∈ Finset.univ.erase i₀ := (Finset.mem_filter.mp hj₀_J).1
    have hj₀_dvd : q₀ ∣ σ 1 ((q j₀) ^ (2 * e j₀)) := (Finset.mem_filter.mp hj₀_J).2
    have hq0_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ (2 * e j₀) := by
      exact_mod_cast q0_lt_two_mul_pow_e2 (hq_p j₀) hj₀_dvd
    have hq0_416 : (q₀ : ℝ) ^ 416 < (2 : ℝ) ^ 416 * (q j₀ : ℝ) ^ (832 * e j₀) := by
      have h := pow_lt_pow_left₀ hq0_2qj (Nat.cast_nonneg _) (by decide : 416 ≠ 0)
      simpa only [mul_pow, ← pow_mul, show 2 * e j₀ * 416 = 832 * e j₀ by ring] using h
    have hP_low : (q j₀ : ℝ) ^ (832 * e j₀) * (R' : ℝ) ^ 1681 ≤ P_rest ^ 670 := by
      dsimp only [R', P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 1681) hj₀_er]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 670) hj₀_er]
      have hj₀_le : (q j₀ : ℝ) ^ (832 * e j₀) * (q j₀ : ℝ) ^ 1681 ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 := by
        rw [← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by have : 2 ≤ e j₀ := hej₀_ge2; omega)
      have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1681 ≤
          ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have : 1 ≤ e j := he_pos j; omega)
      calc
        (q j₀ : ℝ) ^ (832 * e j₀) * ((q j₀ : ℝ) ^ 1681 * ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1681)
            = ((q j₀ : ℝ) ^ (832 * e j₀) * (q j₀ : ℝ) ^ 1681) *
                ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 1681 := by ring
        _ ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 670 *
              ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 670 :=
            mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
    have hpos : (0 : ℝ) < (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 := by
      have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      positivity
    have hlt : (q₀ : ℝ) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) <
        ((2 : ℝ) ^ 7 * M ^ 16) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) := by
      have h2le : (2 : ℝ) ^ 416 ≤ ((2 : ℝ) ^ 7) ^ 64 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hMle : M ^ 1008 ≤ (M ^ 16) ^ 64 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      calc
        (q₀ : ℝ) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352)
            = (q₀ : ℝ) ^ 416 * (R' : ℝ) ^ 1681 := by ring
        _ < ((2 : ℝ) ^ 416 * (q j₀ : ℝ) ^ (832 * e j₀)) * (R' : ℝ) ^ 1681 :=
            mul_lt_mul_of_pos_right hq0_416 (pow_pos (Nat.cast_pos.mpr hR'_pos) 1681)
        _ = (2 : ℝ) ^ 416 * ((q j₀ : ℝ) ^ (832 * e j₀) * (R' : ℝ) ^ 1681) := by simp only [mul_assoc]
        _ ≤ (2 : ℝ) ^ 416 * P_rest ^ 670 := mul_le_mul_of_nonneg_left hP_low (by positivity)
        _ < (2 : ℝ) ^ 416 * (M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) :=
            mul_lt_mul_of_pos_left hcomb (by positivity)
        _ = ((2 : ℝ) ^ 416 * M ^ 1008) * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) := by simp only [mul_assoc]
        _ ≤ ((2 : ℝ) ^ 7 * M ^ 16) ^ 64 * ((R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
    have hq7 : (q₀ : ℝ) < (2 : ℝ) ^ 7 * M ^ 16 :=
      lt_of_pow_lt_pow_left₀ 64 (by positivity) (lt_of_mul_lt_mul_right hlt hpos.le)
    have h720 : (2 : ℝ) ^ 7 * M ^ 16 ≤ (2 : ℝ) ^ 20 * M ^ 42 :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
        (pow_le_pow_right₀ hM1 (by decide)) (by positivity) (by positivity)
    exact lt_of_lt_of_le hq7 h720

/-- COMPLETE Case B (`N = 336`, B.0 + B.1 + B.2 + B.3.b [`g³` trick] + B.3.c [3F-Mod]) under `hJ` ALONE:
a single `Poly : MvPolynomial (Fin k) ℚ` evaluated at `mixedEq2EvalPoint P q i₀`! -/
theorem lock_c_any_k_e0_two_no_extra_v_prime_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        ((q i₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 42 ∧
          ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) : ℕ) : ℝ) <
            (2 : ℝ) ^ 22 * M ^ 48 ∧
          (radical P.index : ℝ) < (2 : ℝ) ^ 42 * M ^ 90 ∧
          n < B_fin) := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 336 (by decide)
  set M : ℝ := max (max C (K (1 / 336))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 336) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_pos : 0 < K (1 / 336) := (hABC (1 / 336) (by norm_num)).1
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e2 K hABC (Nat.ceil ((2 : ℝ) ^ 42 * M ^ 90))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hno_extra hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e2 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e2 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_e2 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hB_pos : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hR'_le_B : R' ≤ B := by
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have := he_pos j
    exact Nat.le_self_pow (by omega) (q j)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e i₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ 4 := by
    have := hstruct.2.2.2.2.2.2.2.1
    rwa [show 2 * P.m.factorization q₀ = 4 by omega] at this
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := by
    intro ℓ hℓ hℓg
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_e2 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  have hEq2_raw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hEq2_raw
  have hEq2 : P_rest ^ 670 < C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
    have he0' : P.m.factorization (q i₀) = 2 := he0
    rw [he0'] at hEq2_raw
    have hq0_pos : (0 : ℝ) < (q₀ : ℝ) ^ 3350 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 3350
    have hrew : C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 3360 =
        (q₀ : ℝ) ^ 3350 * (C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10) := by ring
    rw [hrew] at hEq2_raw
    exact lt_of_mul_lt_mul_left hEq2_raw hq0_pos.le
  have hEq1 : (g : ℝ) ^ 336 < K (1 / 336) ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342 := by
    have h := alpha_one_eq1_cofactor_abc_bound K hABC 336 (by decide) P hq₀_p hq₀_ge3 hg_pos hR'_pos
      hσ_eq_gp hrad_g_dvd
    have he0' : e i₀ = 2 := he0
    rw [he0'] at h; norm_num only at h; exact h
  have hC672K336 : C ^ 672 * K (1 / 336) ^ 336 ≤ M ^ 1008 := by
    calc
      C ^ 672 * K (1 / 336) ^ 336 ≤ M ^ 672 * M ^ 336 :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM 672) (pow_le_pow_left₀ hK_pos.le hKM 336)
          (by positivity) (by positivity)
      _ = M ^ 1008 := by rw [← pow_add]
  have hcomb : P_rest ^ 670 < M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 := by
    calc
      P_rest ^ 670 < C ^ 672 * (g : ℝ) ^ 336 * (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := hEq2
      _ < C ^ 672 * (K (1 / 336) ^ 336 * (R' : ℝ) ^ 337 * (q₀ : ℝ) ^ 342) *
            (R' : ℝ) ^ 1344 * (q₀ : ℝ) ^ 10 := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hEq1 (by positivity)) (by positivity)) (by positivity)
      _ = (C ^ 672 * K (1 / 336) ^ 336) * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 := by ring
      _ ≤ M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC672K336 (by positivity)) (by positivity)
  have hA1 : (B : ℝ) ^ 329 < M ^ 1008 * (q₀ : ℝ) ^ 352 := by
    have hlow : (R' : ℝ) ^ 1681 * (B : ℝ) ^ 329 ≤ P_rest ^ 670 := by
      dsimp only [R', B, P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    have hpos : (0 : ℝ) < (R' : ℝ) ^ 1681 := pow_pos (Nat.cast_pos.mpr hR'_pos) 1681
    have hlt := lt_of_le_of_lt hlow hcomb
    rw [show M ^ 1008 * (R' : ℝ) ^ 1681 * (q₀ : ℝ) ^ 352 =
      (R' : ℝ) ^ 1681 * (M ^ 1008 * (q₀ : ℝ) ^ 352) by ring] at hlt
    exact lt_of_mul_lt_mul_left hlt hpos.le
  have hA1_R' : (R' : ℝ) ^ 329 < M ^ 1008 * (q₀ : ℝ) ^ 352 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hR'_le_B) 329) hA1
  let J : Finset (Fin k) := (Finset.univ.erase i₀).filter (fun j ↦ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))
  have hvd_eq_sum : P.index.factorization q₀ = ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
    have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
      have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self (m_pos_e2 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
      rw [hm2_prod]
      exact sigma_prod_prime_pows_e2 P.m.primeFactors (fun r ↦ 2 * P.m.factorization r)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hd_prod : P.index = g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
      have hmul : P.p * P.index =
          P.p * (g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) := by
        rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀)]
        change σ 1 (q₀ ^ (2 * e i₀)) * _ = _
        rw [hσ_eq_gp]; ring
      exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
    have hne_prod : (∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦
        (sigma_pp_pos_e2 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne'
    have hg_fq0 : g.factorization q₀ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hq₀_p.not_dvd_one
        (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hd dvd_rfl)
    have hstep1 : P.index.factorization q₀ =
        ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
      rw [hd_prod, Nat.factorization_mul hg_pos.ne' hne_prod, add_apply, hg_fq0, zero_add]
      exact factorization_prod_apply_e2 _ _ (fun r hr ↦
        (sigma_pp_pos_e2 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne') q₀
    have hsub : P.index.primeFactors.erase q₀ ⊆ P.m.primeFactors.erase q₀ := fun r hr ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
        (prime_mem_m_of_mem_index_e2 P (Finset.mem_of_mem_erase hr)).1⟩
    have hstep2 : ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
        ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
      symm
      refine Finset.sum_subset hsub fun r hr hr_nd ↦ ?_
      have hr_not_d : r ∉ P.index.primeFactors := fun hd ↦
        hr_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, hd⟩)
      exact Nat.factorization_eq_zero_of_not_dvd (hno_extra r (Finset.mem_of_mem_erase hr) hr_not_d)
    have himg_erase : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase q₀ := by
      rw [← hq_img]; ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨fun h ↦ hj (hq_inj h), ⟨j, rfl⟩⟩
      · rintro ⟨hne_x, j, rfl⟩; exact ⟨j, fun h ↦ hne_x (by rw [h]), rfl⟩
    have hstep3 : ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
        ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      rw [← himg_erase, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    have hstep4 : ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ =
        ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_notJ ↦ ?_
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hj_notJ (Finset.mem_filter.mpr ⟨hj, hd⟩))
    rw [hstep1, hstep2, hstep3, hstep4]
  have hvd_pos : 1 ≤ P.index.factorization q₀ :=
    (hq₀_p.dvd_iff_one_le_factorization (index_pos_e2 P).ne').mp (Nat.dvd_of_mem_primeFactors (hq_d i₀))
  have hJ_nonempty : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hvd_eq_sum
    omega
  have hq0_lt : (q₀ : ℝ) < (2 : ℝ) ^ 20 * M ^ 42 := by
    by_cases hg1 : g = 1
    · exact e0_two_no_extra_b012_q0_lt_e2 hodd hperf P q i₀ hC_pos hM1 hCM hK_pos hKM hα1
        hp_dvd he0 hq_p hq_m he_pos hR'_pos hEq2 hEq1 hcomb hA1_R' hJ_nonempty (Or.inl hg1)
    · by_cases hvd1 : P.index.factorization q₀ = 1
      · exact e0_two_no_extra_b012_q0_lt_e2 hodd hperf P q i₀ hC_pos hM1 hCM hK_pos hKM hα1
          hp_dvd he0 hq_p hq_m he_pos hR'_pos hEq2 hEq1 hcomb hA1_R' hJ_nonempty (Or.inr (Or.inl hvd1))
      · by_cases hB2 : ∃ j₀ ∈ J, 2 ≤ e j₀
        · exact e0_two_no_extra_b012_q0_lt_e2 hodd hperf P q i₀ hC_pos hM1 hCM hK_pos hKM hα1
            hp_dvd he0 hq_p hq_m he_pos hR'_pos hEq2 hEq1 hcomb hA1_R' hJ_nonempty (Or.inr (Or.inr hB2))
        · have hall_e1 : ∀ j ∈ J, e j = 1 := fun j hj ↦ by
            have h1 := he_pos j; by_contra hne1; exact hB2 ⟨j, hj, by omega⟩
          exact e0_two_no_extra_b3_q0_lt_e2 P q i₀ hC_pos hM1 hCM hq_inj hq_img he0 hq_p he_pos
            hR'_pos hg_pos hσ_eq_gp hcop_g_q₀ hg_dvd_d h3g_lt hEq2 hA1_R' hvd_eq_sum
            (by change 2 ≤ P.index.factorization q₀; omega) hall_e1
  have hB_lt : (B : ℝ) < (2 : ℝ) ^ 22 * M ^ 48 := by
    have hq_352 := pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg _) (by decide : 352 ≠ 0)
    have hlt : (B : ℝ) ^ 329 < ((2 : ℝ) ^ 22 * M ^ 48) ^ 329 := by
      have h2le : (2 : ℝ) ^ 7040 ≤ ((2 : ℝ) ^ 22) ^ 329 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hMeq : M ^ 15792 = (M ^ 48) ^ 329 := by rw [← pow_mul]
      calc
        (B : ℝ) ^ 329 < M ^ 1008 * (q₀ : ℝ) ^ 352 := hA1
        _ < M ^ 1008 * ((2 : ℝ) ^ 20 * M ^ 42) ^ 352 := mul_lt_mul_of_pos_left hq_352 (by positivity)
        _ = (2 : ℝ) ^ 7040 * M ^ 15792 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (M ^ 1008), mul_assoc, ← pow_add]
        _ ≤ ((2 : ℝ) ^ 22 * M ^ 48) ^ 329 := by
            rw [mul_pow, hMeq]; exact mul_le_mul_of_nonneg_right h2le (by positivity)
    exact lt_of_pow_lt_pow_left₀ 329 (by positivity) hlt
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 42 * M ^ 90 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have hR'_lt : (R' : ℝ) < (2 : ℝ) ^ 22 * M ^ 48 := lt_of_le_of_lt (by exact_mod_cast hR'_le_B) hB_lt
    rw [hrad_r]
    calc
      (q₀ : ℝ) * (R' : ℝ) < ((2 : ℝ) ^ 20 * M ^ 42) * ((2 : ℝ) ^ 22 * M ^ 48) :=
        mul_lt_mul'' hq0_lt hR'_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ 42 * M ^ 90 := by ring
  have hrad_ceil : radical P.index ≤ Nat.ceil ((2 : ℝ) ^ 42 * M ^ 90) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hq0_lt, hB_lt, hrad_lt, hB_fin n hodd hperf P hrad_ceil⟩

/-! ### Block 4 — Complete closure for `e₀ = 2`, uniform envelope `k ≤ K_d` & anti-*spoof* -/

/-- 100% closure of `P.α = 1 ∧ e₀ = 2` (all `k, g, e_j`) under `JointRadicalBoundStmt` alone,
combining Case A (`Fin (k + 1)`, `N = 38`) and Case B (`Fin k`, `N = 336`). -/
theorem lock_c_any_k_e0_two_complete_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly_B : MvPolynomial (Fin k) ℚ) (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (B_fin : ℕ),
      Poly_B ≠ 0 ∧ Poly_A ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0) →
        n < B_fin := by
  classical
  obtain ⟨Poly_A, _, B_A, hPolyA_ne, _, hCasA⟩ :=
    lock_c_any_k_e0_two_extra_v_prime_of_joint_radical hJ k
  obtain ⟨Poly_B, _, B_B, hPolyB_ne, _, hCasB⟩ :=
    lock_c_any_k_e0_two_no_extra_v_prime_of_joint_radical hJ k
  refine ⟨Poly_B, Poly_A, max B_A B_B, hPolyB_ne, hPolyA_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hneB hneA ↦ ?_⟩
  by_cases hEx : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧
      q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))
  · obtain ⟨r, hr_m, hr_nd, hq0_dvd⟩ := hEx
    have hlt := (hCasA n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd he0 hr_m hr_nd hq0_dvd
      (hneA r hr_m hr_nd hq0_dvd)).2
    exact lt_of_lt_of_le hlt (le_max_left B_A B_B)
  · have hno_extra : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
        ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun r hr_m hr_nd hq0_dvd ↦
      hEx ⟨r, hr_m, hr_nd, hq0_dvd⟩
    have hlt := (hCasB n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hno_extra hneB).2.2.2
    exact lt_of_lt_of_le hlt (le_max_right B_A B_B)

/-- Uniform envelope `ω(d) ≤ K_d ∧ e₀ = 2` under `JointRadicalBoundStmt` alone:
lowers the Part B ceiling to `e₀ = 1` for all `k ≤ K_d`. -/
theorem lock_c_bounded_omega_d_e0_two_uniform_bound
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ) (B_J : ℕ),
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ)
        (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → k ≤ K_d →
        Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        n < B_J := by
  classical
  let Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ :=
    fun k ↦ (lock_c_any_k_e0_two_complete_of_joint_radical hJ k).choose
  let Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ :=
    fun k ↦ (lock_c_any_k_e0_two_complete_of_joint_radical hJ k).choose_spec.choose
  let B_fn : ℕ → ℕ :=
    fun k ↦ (lock_c_any_k_e0_two_complete_of_joint_radical hJ k).choose_spec.choose_spec.choose
  have hspec : ∀ k, Poly_B k ≠ 0 ∧ Poly_A k ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 2 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        n < B_fn k := fun k ↦
    (lock_c_any_k_e0_two_complete_of_joint_radical hJ k).choose_spec.choose_spec.choose_spec
  set B_J : ℕ := (Finset.range (K_d + 1)).sup B_fn
  refine ⟨Poly_B, Poly_A, B_J, fun k ↦ (hspec k).1, fun k ↦ (hspec k).2.1,
    fun n ho hp P k q i₀ hα1 hk hq_inj hq_img hp_dvd he0 hneB hneA ↦ ?_⟩
  have hlt := (hspec k).2.2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he0 hneB hneA
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := B_fn) (Finset.mem_range.mpr (by omega)))

/-- Anti-*spoof* filter & `100% ℕ` witnesses for `LockCEoTwoComplete.lean`. -/
theorem descartesSpoof_and_eo_two_complete_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), (3003 : ℕ).factorization q = 1)) ∧
    (10 * 5 ^ 7 < 31 ^ 4 ∧ 31 ^ 4 < 32 * 5 ^ 7 ∧
      ¬ (25 ∣ 31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 1)) ∧
    (313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧ ¬ (313 ∣ 3 ^ 5 - 1)) ∧
    (21 * 336 = 42 * 168 ∧ 1008 + 42 * 352 = 48 * 329) := by
  have h3e := descartesSpoof_and_eo_ge_three_complete_filter
  refine ⟨h3e.1, ⟨by decide, by decide, not_twentyfive_dvd_phi5 31⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end Strategy.Proofs
