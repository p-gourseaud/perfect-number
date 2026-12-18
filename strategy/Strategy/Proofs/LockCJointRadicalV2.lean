module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCJointRadicalTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou C V2 (`JointRadicalBoundStmt` seul, `drop_q0`, `2 e₀ + 1` composé, `e₀ = 3` & `Poly = 0`)

Formalisation intégrale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`,
zéro `instance` [`IMP-06`]) des percées du Sprint 20 (`T13b`, Volet B) :

1. **Bloc 1 — Spécialisation `k = 1`** :
   - `abc_of_jointRadicalBound` & `exists_effective_abc_of_jointRadicalBound` :
     `JointRadicalBoundStmt` seul implique `ABCConjectureStmt` et `∃ K, EffectiveABCConjectureStmt K`
     (pour tout `ε > 0`, éliminant `(K, hABC)` des prémisses de Volet B).
2. **Bloc 2 — Réduction `drop_q0` (`Fin (k - 1)`) et courbe plane `3C`** :
   - `lock_c_drop_q0_joint_radical_bound` : `B ^ (1 - 3 * η) ≤ C * q₀` sans facteur `2` ni terme
     parasite `+ (2 e₀ + 1) η` ;
   - `lock_c_drop_q0_bounded_of_excess` : fermeture paramétrique **sans plafond `E₀`** dès
     `q₀ ^ (1 + δ) ≤ B` ;
   - `lock_c_omega_three_non_max_plane_curve_of_joint_radical` : fermeture de 100 % de
     `P.α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max` sous `hJ` seul, sur une seule courbe plane
     `Poly : MvPolynomial (Fin 2) ℚ ≠ 0`.
3. **Bloc 3 — Exposants impairs composés (`2 e₀ + 1 = r * t`, dont `e₀ = 4`) & norme cubique** :
   - `sigma_prime_pow_composite_factorization`, `alpha_one_prime_dvd_xor_composite_sigma`,
     `lock_c_composite_two_e0_add_one_joint_radical` (fermeture universelle de tout `2 e₀ + 1 = r * t`
     avec `3 ≤ r, t` à `η = 1 / 6` donnant `rad(d) ≤ C ^ 2`) ;
   - (Passe 2) norme cubique `cubic_norm_poly_ne_zero`, fermeture de `e₀ = 4` au point `z_std`,
     fermeture `e₀ = 3 ∧ 3 ≤ e₂` sur courbe plane `Fin 2`, et bilan `Poly = 0` (`k ≥ 2`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_jrb2`) -/

private theorem m_pos_jrb2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_jrb2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_dvd_m_sq_jrb2 {n : ℕ} (P : OddPerfectParams n) : P.index ∣ P.m ^ 2 := by
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  exact ⟨P.s * P.v ^ 2, by ring⟩

private theorem prime_mem_m_of_mem_index_jrb2 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_m : q ∣ P.m :=
    hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) (index_dvd_m_sq_jrb2 P))
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_jrb2 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_jrb2 P).ne').mp hq_m⟩

private theorem sigma_prime_pow_pos_jrb2 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem sigma_prime_pow_dvd_sigma_m_sq_jrb2 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_jrb2 P).ne'
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hfact : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
    rw [Nat.factorization_pow]; simp
  have hdvd : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
    rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hsplit : P.m ^ 2 =
      q ^ (2 * P.m.factorization q) * ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (q ^ (2 * P.m.factorization q))
      ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    rw [← hfact]; exact (Nat.coprime_ordCompl hq_p hm2_ne).pow_left _
  have hσ_mul : σ 1 (P.m ^ 2) =
      σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    conv_lhs => rw [hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq, hσ_mul]; exact dvd_mul_right _ _

private theorem sigma_other_prime_dvd_index_jrb2 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_jrb2 P).ne'
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  set a₀ := 2 * P.m.factorization q₀
  set a := 2 * P.m.factorization q
  have hfact₀ : (P.m ^ 2).factorization q₀ = a₀ := by rw [Nat.factorization_pow]; simp [a₀]
  have hfact : (P.m ^ 2).factorization q = a := by rw [Nat.factorization_pow]; simp [a]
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
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
  rcases hp_dvd with ⟨k₀, hk₀⟩
  have hmul_eq : P.p * (k₀ * σ 1 (q ^ a) * σ 1 rest) = P.p * P.index := by
    rw [← hσ_eq, hσ_mul, hk₀]; ring
  have hdvd_d : k₀ * σ 1 (q ^ a) * σ 1 rest = P.index :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul_eq
  exact ⟨k₀ * σ 1 rest, by rw [← hdvd_d]; ring⟩

private theorem one_add_pred_mul_geom_sum_jrb2 {x : ℕ} (hx : 1 ≤ x) :
    ∀ t : ℕ, 1 + (x - 1) * ∑ j ∈ Finset.range t, x ^ j = x ^ t
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, one_add_pred_mul_geom_sum_jrb2 hx t, pow_succ']
    zify [hx]
    ring

private theorem prime_dvd_prod_iff_jrb2 {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_jrb2 {a M : ℕ} (hM : 0 < M)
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
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 := by simp
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem finset_prod_rpow_jrb2 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem bound_n_of_rad_bound_jrb2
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

/-! ### Bloc 1 (`B1`) — Spécialisation `k = 1` : `JointRadicalBoundStmt → EffectiveABC` -/

private theorem eval_uniqueAlgEquiv_jrb2 (P : MvPolynomial (Fin 1) ℚ) (x : ℚ) :
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) P).eval x =
      MvPolynomial.aeval (fun _ : Fin 1 ↦ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C, Polynomial.eval_C]
  | add f g hf hg =>
    rw [map_add, Polynomial.eval_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hf]
    simp [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X, Polynomial.eval_X]

/-- **[Bloc 1 — Thm 1 (`B1`) : `JointRadicalBoundStmt → ABCConjectureStmt`]** :
Spécialisation `k = 1` sans aucune hypersurface exceptionnelle résiduelle (valable pour tout
`ε > 0`, via `η = ε / (1 + ε)` et `D := p.roots.toFinset.sup Rat.den`). -/
theorem abc_of_jointRadicalBound (hJ : JointRadicalBoundStmt) : ABCConjectureStmt := by
  intro ε hε
  set η : ℝ := ε / (1 + ε)
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have hη_pos : 0 < η := div_pos hε h1ε_pos
  have h1_sub : 1 - η = (1 + ε)⁻¹ := by
    dsimp only [η]
    field_simp [h1ε_pos.ne']
    ring
  obtain ⟨P, C, hP_ne, hC_pos, hbound⟩ := hJ 1 η hη_pos
  let e1 := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
  let p : Polynomial ℚ := e1 P
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hP_ne
    exact e1.injective (by rw [_root_.map_zero]; exact hp0)
  have heval : ∀ x : ℚ, p.eval x = MvPolynomial.aeval (fun _ : Fin 1 ↦ x) P :=
    eval_uniqueAlgEquiv_jrb2 P
  let D : ℕ := p.roots.toFinset.sup Rat.den
  let K : ℝ := max (C ^ (1 + ε) + 1) ((D : ℝ) + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : (0 : ℝ) < (D : ℝ) + 1) (le_max_right _ _)
  refine ⟨K, hK_pos, fun a b c ha hb hab hcop ↦ ?_⟩
  have hc_pos : 0 < c := by omega
  have hrad_pos : 0 < radical (a * b * c) := by
    unfold radical
    exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
  have hrad_rpow_ge1 : (1 : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hrad_pos) h1ε_pos.le
  by_cases hroot : MvPolynomial.aeval (fun _ : Fin 1 ↦ (a : ℚ) / (c : ℚ)) P = 0
  · have hp0 : p.eval ((a : ℚ) / (c : ℚ)) = 0 := by rw [heval]; exact hroot
    have hmem : ((a : ℚ) / (c : ℚ)) ∈ p.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hp0)
    have hden_le : ((a : ℚ) / (c : ℚ)).den ≤ D := Finset.le_sup (f := Rat.den) hmem
    have hcop_ac : Nat.Coprime a c := by
      rw [← hab]
      exact Nat.coprime_self_add_right.mpr hcop
    have hden_eq : ((a : ℚ) / (c : ℚ)).den = c := by
      have h1 := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (c : ℤ))
        (by exact_mod_cast hc_pos) (by simpa using hcop_ac)
      simpa using h1
    have hc_le_D : c ≤ D := hden_eq ▸ hden_le
    have hc_lt_K : (c : ℝ) < K := by
      have h1 : (c : ℝ) < (D : ℝ) + 1 := by
        have : (c : ℝ) ≤ (D : ℝ) := by exact_mod_cast hc_le_D
        linarith
      exact lt_of_lt_of_le h1 (le_max_right _ _)
    calc
      (c : ℝ) < K := hc_lt_K
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hrad_rpow_ge1 hK_pos.le
  · have hstep := hbound (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)
      (fun _ ↦ ha) (fun _ ↦ hb) (fun _ ↦ hab) (fun _ ↦ hcop) hroot
    simp only [Fin.prod_univ_one] at hstep
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg c) _) hstep h1ε_pos.le
    rw [← Real.rpow_mul (Nat.cast_nonneg c), h1_sub, inv_mul_cancel₀ h1ε_pos.ne', Real.rpow_one,
      Real.mul_rpow hC_pos.le (Nat.cast_nonneg _)] at hrpow
    have hC_lt : C ^ (1 + ε) < K :=
      lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hrad_rpow_pos : (0 : ℝ) < (radical (a * b * c) : ℝ) ^ (1 + ε) := by positivity
    exact lt_of_le_of_lt hrpow (mul_lt_mul_of_pos_right hC_lt hrad_rpow_pos)

/-- **[Bloc 1 — Thm 2 (`B1`) : `JointRadicalBoundStmt → ∃ K, EffectiveABCConjectureStmt K`]** :
Supprime `(K, hABC)` des prémisses de Volet B. -/
theorem exists_effective_abc_of_jointRadicalBound (hJ : JointRadicalBoundStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  have hABC := abc_of_jointRadicalBound hJ
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-! ### Bloc 2 (`B2`) — Réduction `drop_q0` (`Fin (k - 1)`) et fermeture `3C` sur courbe plane `Fin 2` -/

/-- **[Bloc 2 — Thm 3 (`B2`) : Lemme cœur `drop_q0` (`Fin (k - 1)`)]** :
En omettant l'équation de `q₀`, `P.p` n'apparaît plus dans le radical joint ; on obtient
`B ^ (1 - 3 * η) ≤ C * q₀` sans facteur `2` ni terme parasite `+ (2 * e₀ + 1) * η`. -/
theorem lock_c_drop_q0_joint_radical_bound (hJ : JointRadicalBoundStmt)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin (k - 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) (q : Fin (k - 1) → ℕ),
        P.α = 1 →
        q₀ ∈ P.index.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors.erase q₀ →
        let e : Fin (k - 1) → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ i : Fin (k - 1), (q i) ^ (2 * e i - 1)
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ^ (1 - 3 * η) ≤ C * (q₀ : ℝ) := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (k - 1) η hη
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n P q₀ q hα1 hq₀_d hp_dvd hq_inj hq_img hne ↦ ?_⟩
  let e : Fin (k - 1) → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ i : Fin (k - 1), (q i) ^ (2 * e i - 1)
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₀_m : q₀ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_jrb2 P hq₀_d).1
  have hq_erase : ∀ i, q i ∈ P.index.primeFactors.erase q₀ := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ Finset.mem_of_mem_erase (hq_erase i)
  have hq_ne : ∀ i, q i ≠ q₀ := fun i ↦ Finset.ne_of_mem_erase (hq_erase i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_jrb2 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrb2 P (hq_d i)).2
  let a : Fin (k - 1) → ℕ := fun _ ↦ 1
  let b : Fin (k - 1) → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
  let c : Fin (k - 1) → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
  have htriplets : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    have hq2 := (hq_p i).two_le
    exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb2 (hq_p i) _),
      one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
  have hprod_q : radical P.index = q₀ * ∏ i : Fin (k - 1), q i := by
    unfold radical
    rw [← Finset.mul_prod_erase P.index.primeFactors (fun x ↦ x) hq₀_d, ← hq_img,
      Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hrad_le : radical (∏ i : Fin (k - 1), a i * b i * c i) ≤
      q₀ * (∏ i : Fin (k - 1), q i) ^ 2 := by
    have hM_pos : 0 < radical P.index * ∏ i : Fin (k - 1), (q i - 1) := by
      refine Nat.mul_pos (by unfold radical; exact Finset.prod_pos fun r hr ↦
        (Nat.prime_of_mem_primeFactors hr).pos) ?_
      exact Finset.prod_pos fun i _ ↦ by have := (hq_p i).two_le; omega
    have h1 : radical (∏ i : Fin (k - 1), a i * b i * c i) ≤
        radical P.index * ∏ i : Fin (k - 1), (q i - 1) := by
      refine radical_le_of_prime_dvd_jrb2 hM_pos fun r hr hr_prod ↦ ?_
      obtain ⟨i, -, hr_i⟩ := (prime_dvd_prod_iff_jrb2 Finset.univ _ hr).mp hr_prod
      dsimp only [a, b, c] at hr_i
      rw [one_mul] at hr_i
      rcases hr.dvd_mul.mp hr_i with hr_b | hr_c
      · rcases hr.dvd_mul.mp hr_b with hr_pred | hr_sig
        · exact dvd_mul_of_dvd_right (dvd_trans hr_pred
            (Finset.dvd_prod_of_mem (fun j ↦ q j - 1) (Finset.mem_univ i))) _
        · have hsig_d : σ 1 ((q i) ^ (2 * e i)) ∣ P.index :=
            sigma_other_prime_dvd_index_jrb2 P hα1 hq₀_m (hq_m i) (hq_ne i) hp_dvd
          have hr_rad : r ∣ radical P.index := by
            unfold radical
            exact Finset.dvd_prod_of_mem (fun x ↦ x)
              (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hr_sig hsig_d, (index_pos_jrb2 P).ne'⟩)
          exact dvd_mul_of_dvd_left hr_rad _
      · have hr_qi : r ∣ q i := hr.dvd_of_dvd_pow hr_c
        have hr_rad : r ∣ radical P.index := by
          unfold radical
          exact Finset.dvd_prod_of_mem (fun x ↦ x)
            (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hr_qi (Nat.dvd_of_mem_primeFactors (hq_d i)),
              (index_pos_jrb2 P).ne'⟩)
        exact dvd_mul_of_dvd_left hr_rad _
    have hpred_le : ∏ i : Fin (k - 1), (q i - 1) ≤ ∏ i : Fin (k - 1), q i :=
      Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
    calc
      radical (∏ i : Fin (k - 1), a i * b i * c i)
          ≤ radical P.index * ∏ i : Fin (k - 1), (q i - 1) := h1
      _ ≤ radical P.index * ∏ i : Fin (k - 1), q i := Nat.mul_le_mul_left _ hpred_le
      _ = q₀ * (∏ i : Fin (k - 1), q i) ^ 2 := by rw [hprod_q]; ring
  have hne' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
    simpa only [a, c, Nat.cast_one, Nat.cast_pow] using hne
  have hmain := hbound a b c (fun i ↦ (htriplets i).1) (fun i ↦ (htriplets i).2.1)
    (fun i ↦ (htriplets i).2.2.1) (fun i ↦ (htriplets i).2.2.2) hne'
  have hrad_real : (radical (∏ i : Fin (k - 1), a i * b i * c i) : ℝ) ≤
      (q₀ : ℝ) * (∏ i : Fin (k - 1), (q i : ℝ)) ^ 2 := by
    have hcast : ((radical (∏ i : Fin (k - 1), a i * b i * c i) : ℕ) : ℝ) ≤
        ((q₀ * (∏ i : Fin (k - 1), q i) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hrad_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using hcast
  have hineq : (∏ i : Fin (k - 1), ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η) ≤
      C * (q₀ : ℝ) * (∏ i : Fin (k - 1), (q i : ℝ)) ^ 2 := by
    calc
      (∏ i : Fin (k - 1), ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η)
          = (∏ i : Fin (k - 1), (c i : ℝ)) ^ (1 - η) := by simp only [c, Nat.cast_pow]
      _ ≤ C * (radical (∏ i : Fin (k - 1), a i * b i * c i) : ℝ) := hmain
      _ ≤ C * ((q₀ : ℝ) * (∏ i : Fin (k - 1), (q i : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hrad_real hC_pos.le
      _ = C * (q₀ : ℝ) * (∏ i : Fin (k - 1), (q i : ℝ)) ^ 2 := by ring
  have hq_pos : ∀ i, (0 : ℝ) < (q i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hq_p i).pos
  have hq_ge1 : ∀ i, (1 : ℝ) ≤ (q i : ℝ) := fun i ↦ by exact_mod_cast (hq_p i).one_le
  have hB_mul_sq :
      (B : ℝ) ^ (1 - 3 * η) * (∏ i : Fin (k - 1), (q i : ℝ)) ^ 2 ≤
        (∏ i : Fin (k - 1), ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η) := by
    have hB_cast : (B : ℝ) = ∏ i : Fin (k - 1), ((q i : ℝ) ^ (2 * e i - 1)) := by
      dsimp only [B]; simp only [Nat.cast_prod, Nat.cast_pow]
    rw [hB_cast, finset_prod_rpow_jrb2 _ _ _ (fun i _ ↦ pow_nonneg (hq_pos i).le _),
      finset_prod_rpow_jrb2 _ _ _ (fun i _ ↦ pow_nonneg (hq_pos i).le _),
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (hq_pos i).le _) _) (sq_nonneg _)
    · rw [← Real.rpow_natCast (q i : ℝ) (2 * e i - 1), ← Real.rpow_mul (hq_pos i).le,
        ← Real.rpow_natCast (q i : ℝ) 2, ← Real.rpow_add (hq_pos i),
        ← Real.rpow_natCast (q i : ℝ) (2 * e i + 1), ← Real.rpow_mul (hq_pos i).le]
      refine Real.rpow_le_rpow_of_exponent_le (hq_ge1 i) ?_
      have h3 : ((2 * e i + 1 : ℕ) : ℝ) ≤ 3 * ((2 * e i - 1 : ℕ) : ℝ) := by
        have hnat : 2 * e i + 1 ≤ 3 * (2 * e i - 1) := by have := he_pos i; omega
        exact_mod_cast hnat
      have hdiff : ((2 * e i + 1 : ℕ) : ℝ) = ((2 * e i - 1 : ℕ) : ℝ) + 2 := by
        have hnat : 2 * e i + 1 = (2 * e i - 1) + 2 := by have := he_pos i; omega
        exact_mod_cast hnat
      rw [Nat.cast_ofNat]
      nlinarith
  have hsq_pos : (0 : ℝ) < (∏ i : Fin (k - 1), (q i : ℝ)) ^ 2 :=
    pow_pos (Finset.prod_pos fun i _ ↦ hq_pos i) 2
  exact le_of_mul_le_mul_right (hB_mul_sq.trans hineq) hsq_pos

/-- **[Bloc 2 — Thm 4 (`B2`) : Fermeture `drop_q0` sans plafond `E₀`]** :
Pour tout `k : ℕ` et tout `δ > 0`, en prenant `η = δ / (6 * (1 + δ))`, l'excès
`(q₀ : ℝ) ^ (1 + δ) ≤ (B : ℝ)` entraîne **sans aucune borne sur `e₀`** :
`B ≤ M`, `q₀ ≤ M` et `radical P.index ≤ M ^ 2`. -/
theorem lock_c_drop_q0_bounded_of_excess (hJ : JointRadicalBoundStmt)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Poly : MvPolynomial (Fin (k - 1)) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) (q : Fin (k - 1) → ℕ),
        P.α = 1 →
        q₀ ∈ P.index.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors.erase q₀ →
        let e : Fin (k - 1) → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ i : Fin (k - 1), (q i) ^ (2 * e i - 1)
        (q₀ : ℝ) ^ (1 + δ) ≤ (B : ℝ) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 := by
  let η : ℝ := δ / (6 * (1 + δ))
  have h1δ_pos : (0 : ℝ) < 1 + δ := by linarith
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hdrop⟩ := lock_c_drop_q0_joint_radical_bound hJ k hη_pos
  let μ : ℝ := δ / (2 * (1 + δ))
  have hμ_pos : 0 < μ := by positivity
  let M : ℝ := max 1 (C ^ (μ⁻¹))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨Poly, M, hPoly_ne, hM1, fun n P q₀ q hα1 hq₀_d hp_dvd hq_inj hq_img hexcess hne ↦ ?_⟩
  let e : Fin (k - 1) → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ i : Fin (k - 1), (q i) ^ (2 * e i - 1)
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by linarith
  have hq_erase : ∀ i, q i ∈ P.index.primeFactors.erase q₀ := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ Finset.mem_of_mem_erase (hq_erase i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrb2 P (hq_d i)).2
  have hB_pos_nat : 0 < B := Finset.prod_pos fun i _ ↦ pow_pos (hq_p i).pos _
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos_nat
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hbound := hdrop n P q₀ q hα1 hq₀_d hp_dvd hq_inj hq_img hne
  dsimp only at hbound
  have hq₀_le_Bpow : (q₀ : ℝ) ≤ (B : ℝ) ^ ((1 + δ)⁻¹) := by
    have h1 : ((q₀ : ℝ) ^ (1 + δ)) ^ ((1 + δ)⁻¹) ≤ (B : ℝ) ^ ((1 + δ)⁻¹) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hq₀_pos.le _) hexcess (by positivity)
    rw [← Real.rpow_mul hq₀_pos.le, mul_inv_cancel₀ h1δ_pos.ne', Real.rpow_one] at h1
    exact h1
  have hmargin : μ + (1 + δ)⁻¹ = 1 - 3 * η := by
    dsimp only [μ, η]
    field_simp [h1δ_pos.ne']
    ring
  have hB_mu_le : (B : ℝ) ^ μ ≤ C := by
    have hmul_le : (B : ℝ) ^ μ * (B : ℝ) ^ ((1 + δ)⁻¹) ≤ C * (B : ℝ) ^ ((1 + δ)⁻¹) := by
      calc
        (B : ℝ) ^ μ * (B : ℝ) ^ ((1 + δ)⁻¹)
            = (B : ℝ) ^ (1 - 3 * η) := by rw [← Real.rpow_add hB_pos, hmargin]
        _ ≤ C * (q₀ : ℝ) := hbound
        _ ≤ C * (B : ℝ) ^ ((1 + δ)⁻¹) := mul_le_mul_of_nonneg_left hq₀_le_Bpow hC_pos.le
    exact le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hB_pos _)
  have hB_le_M : (B : ℝ) ≤ M := by
    have h1 : ((B : ℝ) ^ μ) ^ (μ⁻¹) ≤ C ^ (μ⁻¹) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hB_mu_le (by positivity)
    rw [← Real.rpow_mul hB_pos.le, mul_inv_cancel₀ hμ_pos.ne', Real.rpow_one] at h1
    exact h1.trans (le_max_right _ _)
  have hq₀_le_M : (q₀ : ℝ) ≤ M := by
    have hq₀_le_B : (q₀ : ℝ) ≤ (B : ℝ) := by
      calc
        (q₀ : ℝ) = (q₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q₀ : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by linarith)
        _ ≤ (B : ℝ) := hexcess
    exact hq₀_le_B.trans hB_le_M
  have hrad_le_M2 : (radical P.index : ℝ) ≤ M ^ 2 := by
    have hprod_q : radical P.index = q₀ * ∏ i : Fin (k - 1), q i := by
      unfold radical
      rw [← Finset.mul_prod_erase P.index.primeFactors (fun x ↦ x) hq₀_d, ← hq_img,
        Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    have hrest_le_B : ∏ i : Fin (k - 1), q i ≤ B := by
      refine Finset.prod_le_prod fun i _ ↦ ?_
      have hei := he_pos i
      calc
        q i = (q i) ^ 1 := (pow_one _).symm
        _ ≤ (q i) ^ (2 * e i - 1) := Nat.pow_le_pow_right (hq_p i).pos (by omega)
    have hrad_nat : radical P.index ≤ q₀ * B := by
      rw [hprod_q]; exact Nat.mul_le_mul_left _ hrest_le_B
    have hrad_real : (radical P.index : ℝ) ≤ (q₀ : ℝ) * (B : ℝ) := by exact_mod_cast hrad_nat
    calc
      (radical P.index : ℝ) ≤ (q₀ : ℝ) * (B : ℝ) := hrad_real
      _ ≤ M * M := mul_le_mul hq₀_le_M hB_le_M hB_pos.le (by linarith)
      _ = M ^ 2 := (sq M).symm
  exact ⟨hB_le_M, hq₀_le_M, hrad_le_M2⟩

/-- **[Bloc 2 — Thm 5 (`B2`) : Fermeture 100 % de `ω(d) = 3, q₀ < q_max` sur une courbe plane `Fin 2`]** :
Sous `JointRadicalBoundStmt` seul (sans `hABC` ni `3B` ni plafond `E₀`), il existe **une seule
courbe plane** `Poly : MvPolynomial (Fin 2) ℚ ≠ 0` et des bornes `R_3C, B_3C : ℕ` majorant
**100 %** des nombres parfaits impairs à `P.α = 1`, `ω(d) = 3`, `q₀ < q_max` (tout `e₀, e₁, e₂ ≥ 1`,
tout `g ≥ 1`). -/
theorem lock_c_omega_three_non_max_plane_curve_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 2) ℚ) (R_3C B_3C : ℕ), Poly ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        (∃ j : Fin 3, q i₀ < q j) →
        MvPolynomial.aeval
          (fun j : Fin 2 ↦ (1 : ℚ) / ((q (i₀.succAbove j) : ℚ) ^ (2 * e (i₀.succAbove j) + 1)))
          Poly ≠ 0 →
        radical P.index ≤ R_3C ∧ n < B_3C := by
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, M₂, hPoly_ne, hM₂1, hExc⟩ :=
    lock_c_drop_q0_bounded_of_excess hJ 3 (by norm_num : (0 : ℝ) < 1 / 2)
  set M₀ : ℝ := max (K (1 / 24)) 1
  have hM₀1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hKM₀ : K (1 / 24) ≤ M₀ := le_max_left _ _
  set R_real : ℝ := max (M₀ ^ 18) (M₂ ^ 2)
  set R_3C : ℕ := ⌈R_real⌉₊
  obtain ⟨B_3C, hB_3C⟩ := bound_n_of_rad_bound_jrb2 K hABC R_3C
  refine ⟨Poly, R_3C, B_3C, hPoly_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hnotmax hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrb2 P (hq_mem i)).2
  have hω3 : omega P.index = 3 := by
    unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  have hprod_q : ∏ i : Fin 3, q i = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ q ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨j_gt, hj_gt⟩ := hnotmax
  have hq0_lt_max : q i₀ < q j_max := lt_of_lt_of_le hj_gt (hj_max j_gt (Finset.mem_univ j_gt))
  have hj_max_ne : j_max ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl _ hq0_lt_max
  have hq'_inj : Function.Injective (q ∘ i₀.succAbove) := hq_inj.comp (Fin.succAbove_right_injective)
  have hq'_img : Finset.image (q ∘ i₀.succAbove) Finset.univ = P.index.primeFactors.erase (q i₀) := by
    rw [← hq_img]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨fun h ↦ Fin.succAbove_ne i₀ j (hq_inj h), ⟨i₀.succAbove j, rfl⟩⟩
    · rintro ⟨hxne, i, rfl⟩
      have hi : i ≠ i₀ := fun h ↦ hxne (congrArg q h)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, rfl⟩
  have hrad_r_le : (radical P.index : ℝ) ≤ R_real := by
    by_cases hem2 : 2 ≤ e j_max
    · -- Branche 1 : `T12.1` (`EffectiveABC` issu de `hJ`)
      have hqm_max : ∀ r ∈ P.index.primeFactors, r ≤ q j_max := by
        intro r hr
        rw [← hq_img] at hr
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
        exact hj_max j (Finset.mem_univ j)
      have hem2' : 2 ≤ P.m.factorization (q j_max) := hem2
      have ht12 := (alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
        (by decide) hω3 (q i₀) (prime_mem_m_of_mem_index_jrb2 P (hq_mem i₀)).1 hp_dvd
        (q j_max) (hq_mem j_max) hqm_max (by omega) (by omega)).2 rfl
      have hq5 := ht12.1
      have hrad_lt_q3 : radical P.index < (q j_max) ^ 3 := by
        rw [← hprod_q, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
        have hcard : (Finset.univ.erase i₀).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        have hrest_le : ∏ j ∈ Finset.univ.erase i₀, q j ≤ (q j_max) ^ 2 := by
          calc
            ∏ j ∈ Finset.univ.erase i₀, q j
                ≤ ∏ _j ∈ Finset.univ.erase i₀, q j_max :=
                  Finset.prod_le_prod fun j _ ↦ hj_max j (Finset.mem_univ j)
            _ = (q j_max) ^ 2 := by rw [Finset.prod_const, hcard]
        calc
          q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j
              < q j_max * (q j_max) ^ 2 :=
                Nat.mul_lt_mul_of_lt_of_le' hq0_lt_max hrest_le
                  (Finset.prod_pos fun j _ ↦ (hq_p j).pos)
          _ = (q j_max) ^ 3 := by ring
      have hrad5 : ((radical P.index : ℝ)) ^ 5 < (M₀ ^ 18) ^ 5 := by
        have h1 : (radical P.index : ℝ) ^ 5 < ((q j_max : ℝ) ^ 5) ^ 3 := by
          have hr : (radical P.index : ℝ) < (q j_max : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q3
          have h5 := pow_lt_pow_left₀ hr (Nat.cast_nonneg _) (by decide : 5 ≠ 0)
          rwa [← pow_mul, mul_comm 3 5, pow_mul] at h5
        have h2 : ((q j_max : ℝ) ^ 5) ^ 3 < (K (1 / 24) ^ 6) ^ 3 :=
          pow_lt_pow_left₀ hq5 (by positivity) (by decide : 3 ≠ 0)
        have h3 : (K (1 / 24) ^ 6) ^ 3 ≤ M₀ ^ 18 := by
          rw [← pow_mul]; exact pow_le_pow_left₀ (hABC (1 / 24) (by norm_num)).1.le hKM₀ 18
        have h4 : M₀ ^ 18 ≤ (M₀ ^ 18) ^ 5 := by
          simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hM₀1) (by decide : 1 ≤ 5)
        exact lt_of_lt_of_le (lt_trans h1 h2) (h3.trans h4)
      have hrad_le_M0 : (radical P.index : ℝ) ≤ M₀ ^ 18 := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hgt.le 5) hrad5
      exact le_trans hrad_le_M0 (le_max_left _ _)
    · -- Branche 2 : `e j_max = 1`, fermeture sans plafond `E₀` via `drop_q0`
      have hem1 : e j_max = 1 := by have := he_pos j_max; omega
      have hcard_rem : ((Finset.univ.erase i₀).erase j_max).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_max_ne, Finset.mem_univ j_max⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      obtain ⟨j_oth, hj_oth_eq⟩ := Finset.card_eq_one.mp hcard_rem
      have hj_oth_mem : j_oth ∈ (Finset.univ.erase i₀).erase j_max := by rw [hj_oth_eq]; simp
      have hj_oth_ne_max : j_oth ≠ j_max := Finset.ne_of_mem_erase hj_oth_mem
      have hj_oth_ne_0 : j_oth ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj_oth_mem)
      have herase_eq : Finset.univ.erase i₀ = {j_oth, j_max} := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hj
          by_cases hjm : j = j_max
          · exact Or.inr hjm
          · have : j ∈ ({j_oth} : Finset (Fin 3)) := by
              rw [← hj_oth_eq]
              exact Finset.mem_erase.mpr ⟨hjm, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
            exact Or.inl (Finset.mem_singleton.mp this)
        · rintro (rfl | rfl)
          · exact hj_oth_ne_0
          · exact hj_max_ne
      let B2 : ℕ := ∏ j : Fin 2, (q (i₀.succAbove j)) ^ (2 * e (i₀.succAbove j) - 1)
      have hB2_eq_erase : B2 = ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1) := by
        dsimp only [B2]
        have himg_univ : Finset.image i₀.succAbove Finset.univ = Finset.univ.erase i₀ := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨t, rfl⟩; exact ⟨Fin.succAbove_ne i₀ t, trivial⟩
          · intro hj; exact Fin.exists_succAbove_eq hj.1
        rw [← himg_univ, Finset.prod_image (fun x _ y _ hxy ↦ Fin.succAbove_right_injective hxy)]
      have hB2_eq : B2 = (q j_oth) ^ (2 * e j_oth - 1) * q j_max := by
        rw [hB2_eq_erase, herase_eq,
          Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hj_oth_ne_max),
          Finset.prod_singleton, hem1]
        simp
      rcases lt_or_gt_of_ne (fun h ↦ hj_oth_ne_0 (hq_inj h)) with hoth_lt | h0_lt_oth
      · -- `q j_oth < q i₀ < q j_max` : Nagell–Ljunggren ou excès `(q i₀)^(3/2) < B2`
        have hpf_eq : P.index.primeFactors = {q j_oth, q i₀, q j_max} := by
          rw [← hq_img]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl⟩
            by_cases hj0 : j = i₀
            · exact Or.inr (Or.inl (congrArg q hj0))
            · have : j ∈ ({j_oth, j_max} : Finset (Fin 3)) := by
                rw [← herase_eq]; exact Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
              rcases Finset.mem_insert.mp this with rfl | hjm
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (congrArg q (Finset.mem_singleton.mp hjm)))
          · rintro (rfl | rfl | rfl)
            · exact ⟨j_oth, rfl⟩
            · exact ⟨i₀, rfl⟩
            · exact ⟨j_max, rfl⟩
        rcases lock_c_omega_three_q_mid_e_max_one_excess_or_nl K hABC n hodd hperf P hα1
          (q j_oth) (q i₀) (q j_max) hoth_lt hq0_lt_max hpf_eq
          (prime_mem_m_of_mem_index_jrb2 P (hq_mem i₀)).1 hp_dvd hem1 with hnl | ⟨_, hexcess⟩
        · have hM0_18 : K (1 / 24) ^ 18 ≤ M₀ ^ 18 :=
            pow_le_pow_left₀ (hABC (1 / 24) (by norm_num)).1.le hKM₀ 18
          exact le_trans (hnl.le.trans hM0_18) (le_max_left _ _)
        · have hexcess' : (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (B2 : ℝ) := by
            rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hB2_eq]
            exact hexcess.le
          have h2 := (hExc n P (q i₀) (q ∘ i₀.succAbove) hα1 (hq_mem i₀) hp_dvd
            hq'_inj hq'_img hexcess' hne).2.2
          exact le_trans h2 (le_max_right _ _)
      · -- `q i₀ < q j_oth` et `q i₀ < q j_max` : `q₀^2 ≤ B2`
        have hq0_sq_le_B2 : (q i₀) ^ 2 ≤ B2 := by
          rw [hB2_eq]
          have h1 : q i₀ ≤ (q j_oth) ^ (2 * e j_oth - 1) := by
            have := he_pos j_oth
            exact le_trans h0_lt_oth.le (by
              simpa only [pow_one] using Nat.pow_le_pow_right (hq_p j_oth).pos
                (by omega : 1 ≤ 2 * e j_oth - 1))
          calc
            (q i₀) ^ 2 = q i₀ * q i₀ := sq _
            _ ≤ (q j_oth) ^ (2 * e j_oth - 1) * q j_max := Nat.mul_le_mul h1 hq0_lt_max.le
        have hexcess : (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (B2 : ℝ) := by
          have hq₀_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_p i₀).one_le
          calc
            (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (q i₀ : ℝ) ^ ((2 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by norm_num)
            _ = ((q i₀ ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
            _ ≤ (B2 : ℝ) := by exact_mod_cast hq0_sq_le_B2
        have h2 := (hExc n P (q i₀) (q ∘ i₀.succAbove) hα1 (hq_mem i₀) hp_dvd
          hq'_inj hq'_img hexcess hne).2.2
        exact le_trans h2 (le_max_right _ _)
  have hrad_le_R3C : radical P.index ≤ R_3C := Nat.cast_le.mp (hrad_r_le.trans (Nat.le_ceil _))
  exact ⟨hrad_le_R3C, hB_3C n hodd hperf P hrad_le_R3C⟩

/-! ### Bloc 3a (`B3.1–B3.3`) — Exposants impairs composés `2 e₀ + 1 = r * t` (`3 ≤ r, t`, dont `e₀ = 4`) -/

/-- **[Bloc 3a — Thm 6 (`B3.1`) : Factorisation cyclotomique de `σ(q₀^(r*t - 1))`]** :
Pour `q₀` premier, `1 ≤ r` et `1 ≤ t`, en posant `A = σ 1 (q₀ ^ (r - 1))` et
`B_cyc = ∑ j ∈ range t, (q₀ ^ r) ^ j`, on a `1 + (q₀ - 1) * A = q₀ ^ r`,
`1 + (q₀ ^ r - 1) * B_cyc = q₀ ^ (r * t)` et `A * B_cyc = σ 1 (q₀ ^ (r * t - 1))`. -/
theorem sigma_prime_pow_composite_factorization {q₀ r t : ℕ} (hq₀ : q₀.Prime)
    (hr : 1 ≤ r) (ht : 1 ≤ t) :
    let A : ℕ := σ 1 (q₀ ^ (r - 1))
    let B_cyc : ℕ := ∑ j ∈ Finset.range t, (q₀ ^ r) ^ j
    0 < A ∧ 0 < B_cyc ∧
    1 + (q₀ - 1) * A = q₀ ^ r ∧
    1 + (q₀ ^ r - 1) * B_cyc = q₀ ^ (r * t) ∧
    A * B_cyc = σ 1 (q₀ ^ (r * t - 1)) := by
  intro A B_cyc
  have hq₀_ge2 : 2 ≤ q₀ := hq₀.two_le
  have hA_eq : 1 + (q₀ - 1) * A = q₀ ^ r := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₀ (r - 1)
    rwa [Nat.sub_add_cancel hr] at h
  have hqr_ge2 : 2 ≤ q₀ ^ r := le_trans hq₀_ge2 (Nat.le_self_pow (by omega) _)
  have hB_eq : 1 + (q₀ ^ r - 1) * B_cyc = q₀ ^ (r * t) := by
    have h := one_add_pred_mul_geom_sum_jrb2 (x := q₀ ^ r) (by omega) t
    rwa [← pow_mul] at h
  have hA_pos : 0 < A := sigma_prime_pow_pos_jrb2 hq₀ (r - 1)
  have hB_pos : 0 < B_cyc :=
    Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos hq₀.pos r) j) ⟨0, Finset.mem_range.mpr ht⟩
  have hrt1 : 1 ≤ r * t := Nat.mul_pos hr ht
  have hAB_eq : A * B_cyc = σ 1 (q₀ ^ (r * t - 1)) := by
    have hσ_eq := one_add_pred_mul_sigma_one_prime_pow hq₀ (r * t - 1)
    rw [Nat.sub_add_cancel hrt1] at hσ_eq
    have h1 : (q₀ - 1) * (A * B_cyc) = q₀ ^ (r * t) - 1 := by
      have hqr_sub : q₀ ^ r - 1 = (q₀ - 1) * A := by omega
      calc
        (q₀ - 1) * (A * B_cyc) = ((q₀ - 1) * A) * B_cyc := by ring
        _ = (q₀ ^ r - 1) * B_cyc := by rw [hqr_sub]
        _ = q₀ ^ (r * t) - 1 := by omega
    have h2 : (q₀ - 1) * σ 1 (q₀ ^ (r * t - 1)) = q₀ ^ (r * t) - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q₀ - 1) (h1.trans h2.symm)
  exact ⟨hA_pos, hB_pos, hA_eq, hB_eq, hAB_eq⟩

/-- **[Bloc 3a — Thm 7 (`B3.2`) : Disjonction exclusive `P.p ∣ A` vs `P.p ∣ B_cyc`]** :
Lorsque `P.α = 1`, `P.p ∣ σ 1 (q₀ ^ (2 e₀))` et `2 e₀ + 1 = r * t`, l'égalité `Nat.Coprime P.p P.index`
force soit `(¬ P.p ∣ A ∧ A ∣ P.index)`, soit `(P.p ∣ A ∧ ¬ P.p ∣ B_cyc ∧ B_cyc ∣ P.index)`. -/
theorem alpha_one_prime_dvd_xor_composite_sigma {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) {q₀ r t : ℕ} (hq₀ : q₀ ∈ P.m.primeFactors)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hrt : 2 * P.m.factorization q₀ + 1 = r * t)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let A : ℕ := σ 1 (q₀ ^ (r - 1))
    let B_cyc : ℕ := ∑ j ∈ Finset.range t, (q₀ ^ r) ^ j
    (¬ P.p ∣ A ∧ A ∣ P.index) ∨ (P.p ∣ A ∧ ¬ P.p ∣ B_cyc ∧ B_cyc ∣ P.index) := by
  intro A B_cyc
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨_, _, _, _, hAB_eq⟩ := sigma_prime_pow_composite_factorization hq₀_p hr ht
  have hAB_sigma : A * B_cyc = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
    rwa [← hrt, Nat.add_sub_cancel] at hAB_eq
  have hσ_dvd_pd : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∣ P.p * P.index := by
    have h := sigma_prime_pow_dvd_sigma_m_sq_jrb2 P hq₀
    rwa [hα1, pow_one] at h
  have hcop_pd : Nat.Coprime P.p P.index :=
    (P.hcop.pow_right 2).coprime_dvd_right (index_dvd_m_sq_jrb2 P)
  rw [← hAB_sigma] at hσ_dvd_pd hp_dvd
  rcases hσ_dvd_pd with ⟨rest, hrest⟩
  rcases P.hp_prime.dvd_mul.mp hp_dvd with ⟨a', ha'⟩ | ⟨b', hb'⟩
  · right
    have hB_dvd : B_cyc ∣ P.index := by
      have hmul : P.p * P.index = P.p * (B_cyc * (a' * rest)) := by rw [hrest, ha']; ring
      exact ⟨a' * rest, Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul⟩
    have hp_not_B : ¬ P.p ∣ B_cyc := fun hpB ↦
      P.hp_prime.not_dvd_one (hcop_pd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans hpB hB_dvd))
    exact ⟨⟨a', ha'⟩, hp_not_B, hB_dvd⟩
  · left
    have hA_dvd : A ∣ P.index := by
      have hmul : P.p * P.index = P.p * (A * (b' * rest)) := by rw [hrest, hb']; ring
      exact ⟨b' * rest, Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul⟩
    have hp_not_A : ¬ P.p ∣ A := fun hpA ↦
      P.hp_prime.not_dvd_one (hcop_pd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans hpA hA_dvd))
    exact ⟨hp_not_A, hA_dvd⟩

/-- **[Bloc 3a — Thm 8 (`B3.3`) : Fermeture universelle des exposants composés `2 e₀ + 1 = r * t` (`3 ≤ r, t`)]** :
À `η = 1 / 6` sous `JointRadicalBoundStmt` seul (dont `e₀ = 4` pour `r = t = 3`), dans les deux
branches `A ∣ P.index` ou `B_cyc ∣ P.index`, `P.p` disparaît du radical joint et l'on obtient
`(radical P.index : ℝ) ≤ C ^ 2`. -/
theorem lock_c_composite_two_e0_add_one_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k) (r t : ℕ),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        3 ≤ r → 3 ≤ t → 2 * e i₀ + 1 = r * t →
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        MvPolynomial.aeval (fun i ↦ if i = i₀ then (1 : ℚ) / ((q i₀ : ℚ) ^ r)
            else (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (radical P.index : ℝ) ≤ C ^ 2 := by
  classical
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ k (1 / 6) (by norm_num)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n P q i₀ r t hα1 hq_inj hq_img hr3 ht3 hrt hp_dvd hne1 hne2 ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  change 2 * e i₀ + 1 = r * t at hrt
  change P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) at hp_dvd
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_jrb2 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrb2 P (hq_d i)).2
  have hrad_dvd_of_d : ∀ {p : ℕ}, p.Prime → p ∣ P.index → p ∣ radical P.index := fun hp hpd ↦ by
    unfold radical
    exact Finset.dvd_prod_of_mem (fun x ↦ x)
      (Nat.mem_primeFactors.mpr ⟨hp, hpd, (index_pos_jrb2 P).ne'⟩)
  have hprod_q : ∏ i : Fin k, q i = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hrad_pos : 0 < radical P.index := by
    unfold radical; exact Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors hx).pos
  have hq₀_p := hq_p i₀
  have hq₀_ge2 : 2 ≤ q i₀ := hq₀_p.two_le
  set A : ℕ := σ 1 ((q i₀) ^ (r - 1))
  set B : ℕ := ∑ j ∈ Finset.range t, ((q i₀) ^ r) ^ j
  obtain ⟨hA_pos, hB_pos, hA_eq, hB_eq, _⟩ :=
    sigma_prime_pow_composite_factorization hq₀_p (by omega : 1 ≤ r) (by omega : 1 ≤ t)
  have hAB_xor := alpha_one_prime_dvd_xor_composite_sigma P hα1 (hq_m i₀)
    (by omega : 1 ≤ r) (by omega : 1 ≤ t) hrt hp_dvd
  have hAB_dvd : A ∣ P.index ∨ B ∣ P.index := by
    rcases hAB_xor with ⟨_, hA_d⟩ | ⟨_, _, hB_d⟩
    · exact Or.inl hA_d
    · exact Or.inr hB_d
  suffices hhalf : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) ≤ C by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hhalf 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    exact hsq
  have hσ_other : ∀ i : Fin k, i ≠ i₀ → σ 1 ((q i) ^ (2 * e i)) ∣ P.index := fun i hi ↦
    sigma_other_prime_dvd_index_jrb2 P hα1 (hq_m i₀) (hq_m i) (fun h ↦ hi (hq_inj h)) hp_dvd
  rcases hAB_dvd with hA_dvd | hB_dvd
  · -- Cas 1 : `A ∣ P.index`
    let a : Fin k → ℕ := fun _ ↦ 1
    let b : Fin k → ℕ := fun i ↦ if i = i₀ then (q i₀ - 1) * A else (q i - 1) * σ 1 ((q i) ^ (2 * e i))
    let c : Fin k → ℕ := fun i ↦ if i = i₀ then (q i₀) ^ r else (q i) ^ (2 * e i + 1)
    have ht1 : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp only [a, b, c, ↓reduceIte]
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) hA_pos, hA_eq, Nat.coprime_one_left _⟩
      · simp only [a, b, c, hi, ↓reduceIte]
        have hq2 := (hq_p i).two_le
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb2 (hq_p i) _),
          one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
    have hne1' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
      convert hne1 using 2
      ext i; by_cases hi : i = i₀ <;> simp [a, c, e, hi]
    have hmain := hbound a b c (fun i ↦ (ht1 i).1) (fun i ↦ (ht1 i).2.1)
      (fun i ↦ (ht1 i).2.2.1) (fun i ↦ (ht1 i).2.2.2) hne1'
    have hc_ge : (radical P.index) ^ 3 ≤ ∏ i : Fin k, c i := by
      rw [← hprod_q, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp only [c, ↓reduceIte]; exact Nat.pow_le_pow_right hq₀_p.pos hr3
      · simp only [c, hi, ↓reduceIte]
        exact Nat.pow_le_pow_right (hq_p i).pos (by have := he_pos i; omega)
    have hrad_le : radical (∏ i : Fin k, a i * b i * c i) ≤ (radical P.index) ^ 2 := by
      have hM_pos : 0 < radical P.index * ∏ i : Fin k, (q i - 1) :=
        Nat.mul_pos hrad_pos (Finset.prod_pos fun i _ ↦ by have := (hq_p i).two_le; omega)
      have h1 : radical (∏ i : Fin k, a i * b i * c i) ≤
          radical P.index * ∏ i : Fin k, (q i - 1) := by
        refine radical_le_of_prime_dvd_jrb2 hM_pos fun p hp hp_prod ↦ ?_
        obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_jrb2 Finset.univ _ hp).mp hp_prod
        dsimp only [a, b, c] at hp_i; rw [one_mul] at hp_i
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte] at hp_i
          rcases hp.dvd_mul.mp hp_i with hp_b | hp_c
          · rcases hp.dvd_mul.mp hp_b with hp_pred | hp_A
            · exact dvd_mul_of_dvd_right (dvd_trans hp_pred
                (Finset.dvd_prod_of_mem (fun j ↦ q j - 1) (Finset.mem_univ i))) _
            · exact dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans hp_A hA_dvd)) _
          · exact dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans (hp.dvd_of_dvd_pow hp_c)
              (Nat.dvd_of_mem_primeFactors (hq_d i)))) _
        · simp only [hi, ↓reduceIte] at hp_i
          rcases hp.dvd_mul.mp hp_i with hp_b | hp_c
          · rcases hp.dvd_mul.mp hp_b with hp_pred | hp_sig
            · exact dvd_mul_of_dvd_right (dvd_trans hp_pred
                (Finset.dvd_prod_of_mem (fun j ↦ q j - 1) (Finset.mem_univ i))) _
            · exact dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans hp_sig (hσ_other i hi))) _
          · exact dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans (hp.dvd_of_dvd_pow hp_c)
              (Nat.dvd_of_mem_primeFactors (hq_d i)))) _
      have hpred : ∏ i : Fin k, (q i - 1) ≤ radical P.index := by
        rw [← hprod_q]; exact Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
      calc
        radical (∏ i : Fin k, a i * b i * c i) ≤ radical P.index * ∏ i : Fin k, (q i - 1) := h1
        _ ≤ radical P.index * radical P.index := Nat.mul_le_mul_left _ hpred
        _ = (radical P.index) ^ 2 := (sq _).symm
    have hL : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) * (radical P.index : ℝ) ^ 2 ≤
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - (1 : ℝ) / 6) := by
      have hpow : ((radical P.index : ℝ) ^ 3) ^ (1 - (1 : ℝ) / 6) =
          (radical P.index : ℝ) ^ ((1 : ℝ) / 2) * (radical P.index : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (radical P.index : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_natCast (radical P.index : ℝ) 2,
          ← Real.rpow_add (Nat.cast_pos.mpr hrad_pos)]
        congr 1; norm_num
      rw [← hpow]
      have hc_real : ((radical P.index : ℝ) ^ 3) ≤ ∏ i : Fin k, (c i : ℝ) := by exact_mod_cast hc_ge
      exact Real.rpow_le_rpow (by positivity) hc_real (by norm_num)
    have hR : C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ) ≤ C * (radical P.index : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrad_le) hC_pos.le
    exact le_of_mul_le_mul_right ((hL.trans hmain).trans hR) (pow_pos (Nat.cast_pos.mpr hrad_pos) 2)
  · -- Cas 2 : `B ∣ P.index`
    let a : Fin k → ℕ := fun _ ↦ 1
    let b : Fin k → ℕ := fun i ↦ if i = i₀ then ((q i₀) ^ r - 1) * B else (q i - 1) * σ 1 ((q i) ^ (2 * e i))
    let c : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
    have hqr_ge2 : 2 ≤ (q i₀) ^ r := le_trans hq₀_ge2 (Nat.le_self_pow (by omega) _)
    have ht2 : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp only [a, b, c, ↓reduceIte]
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) hB_pos, hrt ▸ hB_eq, Nat.coprime_one_left _⟩
      · simp only [a, b, c, hi, ↓reduceIte]
        have hq2 := (hq_p i).two_le
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb2 (hq_p i) _),
          one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
    have hne2' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
      simpa only [a, c, Nat.cast_one, Nat.cast_pow] using hne2
    have hmain := hbound a b c (fun i ↦ (ht2 i).1) (fun i ↦ (ht2 i).2.1)
      (fun i ↦ (ht2 i).2.2.1) (fun i ↦ (ht2 i).2.2.2) hne2'
    set Qrest : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
    have hrad_split : radical P.index = q i₀ * Qrest := by
      rw [← hprod_q]; exact (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
    have hQrest_pos : 0 < Qrest := Finset.prod_pos fun j _ ↦ (hq_p j).pos
    have hrad_le : radical (∏ i : Fin k, a i * b i * c i) ≤ (q i₀) ^ (r + 1) * Qrest ^ 2 := by
      have hM_pos : 0 < radical P.index * ((q i₀) ^ r - 1) * ∏ j ∈ Finset.univ.erase i₀, (q j - 1) :=
        Nat.mul_pos (Nat.mul_pos hrad_pos (by omega))
          (Finset.prod_pos fun j _ ↦ by have := (hq_p j).two_le; omega)
      have h1 : radical (∏ i : Fin k, a i * b i * c i) ≤
          radical P.index * ((q i₀) ^ r - 1) * ∏ j ∈ Finset.univ.erase i₀, (q j - 1) := by
        refine radical_le_of_prime_dvd_jrb2 hM_pos fun p hp hp_prod ↦ ?_
        obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_jrb2 Finset.univ _ hp).mp hp_prod
        dsimp only [a, b, c] at hp_i; rw [one_mul] at hp_i
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte] at hp_i
          rcases hp.dvd_mul.mp hp_i with hp_b | hp_c
          · rcases hp.dvd_mul.mp hp_b with hp_pred | hp_B
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_pred _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans hp_B hB_dvd)) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans (hp.dvd_of_dvd_pow hp_c)
              (Nat.dvd_of_mem_primeFactors (hq_d i)))) _) _
        · simp only [hi, ↓reduceIte] at hp_i
          rcases hp.dvd_mul.mp hp_i with hp_b | hp_c
          · rcases hp.dvd_mul.mp hp_b with hp_pred | hp_sig
            · exact dvd_mul_of_dvd_right (dvd_trans hp_pred
                (Finset.dvd_prod_of_mem (fun j ↦ q j - 1) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans hp_sig (hσ_other i hi))) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrad_dvd_of_d hp (dvd_trans (hp.dvd_of_dvd_pow hp_c)
              (Nat.dvd_of_mem_primeFactors (hq_d i)))) _) _
      have hpred_rest : ∏ j ∈ Finset.univ.erase i₀, (q j - 1) ≤ Qrest :=
        Finset.prod_le_prod fun j _ ↦ Nat.sub_le (q j) 1
      calc
        radical (∏ i : Fin k, a i * b i * c i)
            ≤ radical P.index * ((q i₀) ^ r - 1) * ∏ j ∈ Finset.univ.erase i₀, (q j - 1) := h1
        _ ≤ radical P.index * (q i₀) ^ r * Qrest :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)) hpred_rest
        _ = (q i₀) ^ (r + 1) * Qrest ^ 2 := by rw [hrad_split, pow_succ]; ring
    have hc_ge : (q i₀) ^ (r * t) * Qrest ^ 3 ≤ ∏ i : Fin k, c i := by
      rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀)]
      have hc0 : c i₀ = (q i₀) ^ (r * t) := by dsimp only [c]; rw [hrt]
      rw [hc0]
      refine Nat.mul_le_mul_left _ ?_
      dsimp only [Qrest]; rw [← Finset.prod_pow]
      refine Finset.prod_le_prod fun j _ ↦ ?_
      exact Nat.pow_le_pow_right (hq_p j).pos (by have := he_pos j; omega)
    have hq₀_rpos : (0 : ℝ) < (q i₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    have hq₀_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
    have hQr_rpos : (0 : ℝ) < (Qrest : ℝ) := Nat.cast_pos.mpr hQrest_pos
    have hexp_q0 : (1 : ℝ) / 2 + ((r + 1 : ℕ) : ℝ) ≤ ((r * t : ℕ) : ℝ) * (1 - (1 : ℝ) / 6) := by
      have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      have ht_r : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      push_cast; nlinarith
    have hL : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) * ((q i₀ : ℝ) ^ (r + 1) * (Qrest : ℝ) ^ 2) ≤
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - (1 : ℝ) / 6) := by
      have h1 : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) * ((q i₀ : ℝ) ^ (r + 1) * (Qrest : ℝ) ^ 2) =
          (q i₀ : ℝ) ^ ((1 : ℝ) / 2 + ((r + 1 : ℕ) : ℝ)) * (Qrest : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [hrad_split, Nat.cast_mul, Real.mul_rpow hq₀_rpos.le hQr_rpos.le]
        have hq_c : (q i₀ : ℝ) ^ ((1 : ℝ) / 2) * (q i₀ : ℝ) ^ (r + 1) =
            (q i₀ : ℝ) ^ ((1 : ℝ) / 2 + ((r + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (q i₀ : ℝ) (r + 1), ← Real.rpow_add hq₀_rpos]
        have hQ_c : (Qrest : ℝ) ^ ((1 : ℝ) / 2) * (Qrest : ℝ) ^ 2 = (Qrest : ℝ) ^ ((5 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (Qrest : ℝ) 2, ← Real.rpow_add hQr_rpos]; congr 1; norm_num
        calc
          (q i₀ : ℝ) ^ ((1 : ℝ) / 2) * (Qrest : ℝ) ^ ((1 : ℝ) / 2) *
              ((q i₀ : ℝ) ^ (r + 1) * (Qrest : ℝ) ^ 2)
              = ((q i₀ : ℝ) ^ ((1 : ℝ) / 2) * (q i₀ : ℝ) ^ (r + 1)) *
                  ((Qrest : ℝ) ^ ((1 : ℝ) / 2) * (Qrest : ℝ) ^ 2) := by ring
          _ = (q i₀ : ℝ) ^ ((1 : ℝ) / 2 + ((r + 1 : ℕ) : ℝ)) * (Qrest : ℝ) ^ ((5 : ℝ) / 2) := by
              rw [hq_c, hQ_c]
      have h2 : (q i₀ : ℝ) ^ ((1 : ℝ) / 2 + ((r + 1 : ℕ) : ℝ)) * (Qrest : ℝ) ^ ((5 : ℝ) / 2) ≤
          ((q i₀ : ℝ) ^ (r * t) * (Qrest : ℝ) ^ 3) ^ (1 - (1 : ℝ) / 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (q i₀ : ℝ) (r * t), ← Real.rpow_mul hq₀_rpos.le,
          ← Real.rpow_natCast (Qrest : ℝ) 3, ← Real.rpow_mul hQr_rpos.le,
          show ((3 : ℕ) : ℝ) * (1 - (1 : ℝ) / 6) = 5 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hexp_q0) (by positivity)
      have hc_real : (q i₀ : ℝ) ^ (r * t) * (Qrest : ℝ) ^ 3 ≤ ∏ i : Fin k, (c i : ℝ) := by
        exact_mod_cast hc_ge
      exact (h1.le.trans h2).trans (Real.rpow_le_rpow (by positivity) hc_real (by norm_num))
    have hR : C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ) ≤
        C * ((q i₀ : ℝ) ^ (r + 1) * (Qrest : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrad_le) hC_pos.le
    exact le_of_mul_le_mul_right ((hL.trans hmain).trans hR) (by positivity)

/-! ### Bloc 3b (`B3.4–B3.5`) — Norme cubique & fermeture de `e₀ = 4` au point `z_std` -/

private theorem eval_map_finSuccEquiv_jrb2 {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ)
    (x : ℚ) (z' : Fin m → ℚ) :
    ((MvPolynomial.finSuccEquiv ℚ m P).map (MvPolynomial.aeval z').toRingHom).eval x =
      MvPolynomial.aeval (Fin.cons x z') P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hf]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
        MvPolynomial.aeval_X, Fin.cons_zero]
    · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        Fin.cons_succ]

private theorem poly_split_mod_three_jrb2 {R : Type*} [CommRing R] (F : Polynomial R) :
    let F₀ : Polynomial R :=
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1), Polynomial.C (F.coeff (3 * j)) * Polynomial.X ^ j
    let F₁ : Polynomial R :=
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1), Polynomial.C (F.coeff (3 * j + 1)) * Polynomial.X ^ j
    let F₂ : Polynomial R :=
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1), Polynomial.C (F.coeff (3 * j + 2)) * Polynomial.X ^ j
    F = F₀.comp (Polynomial.X ^ 3) + Polynomial.X * F₁.comp (Polynomial.X ^ 3) +
      Polynomial.X ^ 2 * F₂.comp (Polynomial.X ^ 3) := by
  intro F₀ F₁ F₂
  have hsum : ∀ (G : Polynomial R) (k : ℕ),
      (∑ j ∈ Finset.range (F.natDegree / 3 + 1),
        Polynomial.C (F.coeff (3 * j + k)) * Polynomial.X ^ j) = G →
      Polynomial.X ^ k * G.comp (Polynomial.X ^ 3) =
        ∑ j ∈ Finset.range (F.natDegree / 3 + 1),
          Polynomial.C (F.coeff (3 * j + k)) * Polynomial.X ^ (3 * j + k) := by
    intro G k hG
    rw [← hG, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    ring
  have h0 : F₀.comp (Polynomial.X ^ 3) =
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1),
        Polynomial.C (F.coeff (3 * j)) * Polynomial.X ^ (3 * j) := by
    have h := hsum F₀ 0 rfl
    simpa only [add_zero, pow_zero, one_mul] using h
  have h1 : Polynomial.X * F₁.comp (Polynomial.X ^ 3) =
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1),
        Polynomial.C (F.coeff (3 * j + 1)) * Polynomial.X ^ (3 * j + 1) := by
    have h := hsum F₁ 1 rfl
    simpa only [pow_one] using h
  have h2 : Polynomial.X ^ 2 * F₂.comp (Polynomial.X ^ 3) =
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1),
        Polynomial.C (F.coeff (3 * j + 2)) * Polynomial.X ^ (3 * j + 2) :=
    hsum F₂ 2 rfl
  rw [h0, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  ext n
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (n / 3)]
  · have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;>
      simp only [show n = 3 * (n / 3) ↔ n % 3 = 0 by omega,
        show n = 3 * (n / 3) + 1 ↔ n % 3 = 1 by omega,
        show n = 3 * (n / 3) + 2 ↔ n % 3 = 2 by omega, hm, ↓reduceIte] <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] <;>
      exact congrArg F.coeff (by omega)
  · intro j _ hj
    simp only [show n ≠ 3 * j by omega, show n ≠ 3 * j + 1 by omega,
      show n ≠ 3 * j + 2 by omega, ↓reduceIte, add_zero]
  · intro hn_not
    have hgt : F.natDegree < n := by
      rw [Finset.mem_range] at hn_not
      omega
    have hc0 : (if n = 3 * (n / 3) then F.coeff (3 * (n / 3)) else 0) = 0 := by
      split_ifs with h
      · exact h ▸ Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      · rfl
    have hc1 : (if n = 3 * (n / 3) + 1 then F.coeff (3 * (n / 3) + 1) else 0) = 0 := by
      split_ifs with h
      · exact h ▸ Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      · rfl
    have hc2 : (if n = 3 * (n / 3) + 2 then F.coeff (3 * (n / 3) + 2) else 0) = 0 := by
      split_ifs with h
      · exact h ▸ Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      · rfl
    rw [hc0, hc1, hc2, add_zero, add_zero]

private theorem cubic_norm_uni_ne_zero_jrb2 {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (F₀ F₁ F₂ : Polynomial R) (hne : F₀ ≠ 0 ∨ F₁ ≠ 0 ∨ F₂ ≠ 0) :
    F₀ ^ 3 + Polynomial.X * F₁ ^ 3 + Polynomial.X ^ 2 * F₂ ^ 3 -
      3 * Polynomial.X * F₀ * F₁ * F₂ ≠ 0 := by
  classical
  set P₀ := F₀ ^ 3
  set P₁ := Polynomial.X * F₁ ^ 3
  set P₂ := Polynomial.X ^ 2 * F₂ ^ 3
  set Q := 3 * Polynomial.X * F₀ * F₁ * F₂
  have hP₀_deg : F₀ ≠ 0 → P₀.natDegree = 3 * F₀.natDegree := fun h ↦ by
    dsimp only [P₀]
    rw [Polynomial.natDegree_pow' (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr h))]
  have hP₁_deg : F₁ ≠ 0 → P₁.natDegree = 3 * F₁.natDegree + 1 := fun h ↦ by
    dsimp only [P₁]
    have h3 : F₁ ^ 3 ≠ 0 := pow_ne_zero 3 h
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h3, Polynomial.natDegree_X,
      Polynomial.natDegree_pow' (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr h))]
    ring
  have hP₂_deg : F₂ ≠ 0 → P₂.natDegree = 3 * F₂.natDegree + 2 := fun h ↦ by
    dsimp only [P₂]
    have h3 : F₂ ^ 3 ≠ 0 := pow_ne_zero 3 h
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) h3,
      Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow' (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr h))]
    ring
  set d₀ : ℕ := if F₀ = 0 then 0 else 3 * F₀.natDegree
  set d₁ : ℕ := if F₁ = 0 then 0 else 3 * F₁.natDegree + 1
  set d₂ : ℕ := if F₂ = 0 then 0 else 3 * F₂.natDegree + 2
  set D : ℕ := max d₀ (max d₁ d₂)
  have hQ_coeff : Q.coeff D = 0 := by
    by_cases h0 : F₀ = 0
    · simp [Q, h0]
    · by_cases h1 : F₁ = 0
      · simp [Q, h1]
      · by_cases h2 : F₂ = 0
        · simp [Q, h2]
        · have hd₀_eq : d₀ = 3 * F₀.natDegree := by simp [d₀, h0]
          have hd₁_eq : d₁ = 3 * F₁.natDegree + 1 := by simp [d₁, h1]
          have hd₂_eq : d₂ = 3 * F₂.natDegree + 2 := by simp [d₂, h2]
          have hD_gt : 1 + F₀.natDegree + F₁.natDegree + F₂.natDegree < D := by
            have hle₀ : d₀ ≤ D := le_max_left _ _
            have hle₁ : d₁ ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
            have hle₂ : d₂ ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
            omega
          have hQ_deg : Q.natDegree ≤ 1 + F₀.natDegree + F₁.natDegree + F₂.natDegree := by
            dsimp only [Q]
            calc
              (3 * Polynomial.X * F₀ * F₁ * F₂).natDegree
                  ≤ (3 * Polynomial.X * F₀ * F₁).natDegree + F₂.natDegree :=
                    Polynomial.natDegree_mul_le
              _ ≤ ((3 * Polynomial.X * F₀).natDegree + F₁.natDegree) + F₂.natDegree :=
                    Nat.add_le_add_right Polynomial.natDegree_mul_le _
              _ ≤ (((3 * Polynomial.X).natDegree + F₀.natDegree) + F₁.natDegree) + F₂.natDegree :=
                    Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
              _ ≤ ((Polynomial.natDegree (3 : Polynomial R) + Polynomial.natDegree Polynomial.X +
                    F₀.natDegree) + F₁.natDegree) + F₂.natDegree :=
                    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
                      Polynomial.natDegree_mul_le _) _) _
              _ = 1 + F₀.natDegree + F₁.natDegree + F₂.natDegree := by
                    rw [Polynomial.natDegree_ofNat, Polynomial.natDegree_X]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hD_gt)
  have hP₀_coeff_if : F₀ ≠ 0 → D = d₀ → P₀.coeff D ≠ 0 := fun h0 hD ↦ by
    have hd : D = 3 * F₀.natDegree := by simpa [d₀, h0] using hD
    rw [hd, ← hP₀_deg h0, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero 3 h0)
  have hP₁_coeff_if : F₁ ≠ 0 → D = d₁ → P₁.coeff D ≠ 0 := fun h1 hD ↦ by
    have hd : D = 3 * F₁.natDegree + 1 := by simpa [d₁, h1] using hD
    rw [hd, ← hP₁_deg h1, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 3 h1))
  have hP₂_coeff_if : F₂ ≠ 0 → D = d₂ → P₂.coeff D ≠ 0 := fun h2 hD ↦ by
    have hd : D = 3 * F₂.natDegree + 2 := by simpa [d₂, h2] using hD
    rw [hd, ← hP₂_deg h2, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (pow_ne_zero 3 h2))
  have hD_pos_of_ne : F₁ ≠ 0 ∨ F₂ ≠ 0 → 0 < D := by
    rintro (h1 | h2)
    · have hd1 : d₁ = 3 * F₁.natDegree + 1 := by simp [d₁, h1]
      have hle1 : d₁ ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    · have hd2 : d₂ = 3 * F₂.natDegree + 2 := by simp [d₂, h2]
      have hle2 : d₂ ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
  have hP₀_zero_of_ne : (F₀ = 0 ∨ D ≠ d₀) → P₀.coeff D = 0 := by
    rintro (rfl | hneD)
    · simp [P₀]
    · by_cases h0 : F₀ = 0
      · simp [P₀, h0]
      · have hle : d₀ ≤ D := le_max_left _ _
        have hd : d₀ = 3 * F₀.natDegree := by simp [d₀, h0]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP₀_deg h0]; omega)
  have hP₁_zero_of_ne : (F₁ = 0 ∨ D ≠ d₁) → P₁.coeff D = 0 := by
    rintro (rfl | hneD)
    · simp [P₁]
    · by_cases h1 : F₁ = 0
      · simp [P₁, h1]
      · have hle : d₁ ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
        have hd : d₁ = 3 * F₁.natDegree + 1 := by simp [d₁, h1]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP₁_deg h1]; omega)
  have hP₂_zero_of_ne : (F₂ = 0 ∨ D ≠ d₂) → P₂.coeff D = 0 := by
    rintro (rfl | hneD)
    · simp [P₂]
    · by_cases h2 : F₂ = 0
      · simp [P₂, h2]
      · have hle : d₂ ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
        have hd : d₂ = 3 * F₂.natDegree + 2 := by simp [d₂, h2]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP₂_deg h2]; omega)
  intro hzero
  have hcoeffD : (P₀ + P₁ + P₂ - Q).coeff D = 0 := by rw [hzero, Polynomial.coeff_zero]
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add, hQ_coeff, sub_zero] at hcoeffD
  rcases eq_or_ne D d₀ with hD0 | hD0
  · by_cases h0 : F₀ = 0
    · have hd0 : d₀ = 0 := by simp [d₀, h0]
      have hne12 : F₁ ≠ 0 ∨ F₂ ≠ 0 := by
        rcases hne with h0' | h1' | h2'
        · exact absurd h0 h0'
        · exact Or.inl h1'
        · exact Or.inr h2'
      have := hD_pos_of_ne hne12
      omega
    · have hd0 : d₀ = 3 * F₀.natDegree := by simp [d₀, h0]
      have h1z : P₁.coeff D = 0 := hP₁_zero_of_ne (by
        by_cases h1 : F₁ = 0
        · exact Or.inl h1
        · right; have hd1 : d₁ = 3 * F₁.natDegree + 1 := by simp [d₁, h1]
          omega)
      have h2z : P₂.coeff D = 0 := hP₂_zero_of_ne (by
        by_cases h2 : F₂ = 0
        · exact Or.inl h2
        · right; have hd2 : d₂ = 3 * F₂.natDegree + 2 := by simp [d₂, h2]
          omega)
      rw [h1z, h2z, add_zero, add_zero] at hcoeffD
      exact hP₀_coeff_if h0 hD0 hcoeffD
  · rcases eq_or_ne D d₁ with hD1 | hD1
    · have h1 : F₁ ≠ 0 := fun h1 ↦ by
        have hd1 : d₁ = 0 := by simp [d₁, h1]
        have hD_pos : 0 < D := by
          rcases hne with h0' | h1' | h2'
          · have hd0 : d₀ = 3 * F₀.natDegree := by simp [d₀, h0']
            have hle0 : d₀ ≤ D := le_max_left _ _
            omega
          · exact absurd h1 h1'
          · exact hD_pos_of_ne (Or.inr h2')
        omega
      have hd1 : d₁ = 3 * F₁.natDegree + 1 := by simp [d₁, h1]
      have h0z : P₀.coeff D = 0 := hP₀_zero_of_ne (Or.inr hD0)
      have h2z : P₂.coeff D = 0 := hP₂_zero_of_ne (by
        by_cases h2 : F₂ = 0
        · exact Or.inl h2
        · right; have hd2 : d₂ = 3 * F₂.natDegree + 2 := by simp [d₂, h2]
          omega)
      rw [h0z, h2z, zero_add, add_zero] at hcoeffD
      exact hP₁_coeff_if h1 hD1 hcoeffD
    · have hD2 : D = d₂ := by dsimp only [D] at *; omega
      have h2 : F₂ ≠ 0 := fun h2 ↦ by
        have hd2 : d₂ = 0 := by simp [d₂, h2]
        rcases hne with h0' | h1' | h2'
        · have hd0 : d₀ = 3 * F₀.natDegree := by simp [d₀, h0']
          have hle0 : d₀ ≤ D := le_max_left _ _
          omega
        · exact absurd hD1 (by
            have hd1 : d₁ = 3 * F₁.natDegree + 1 := by simp [d₁, h1']
            have hle1 : d₁ ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
            omega)
        · exact h2' h2
      have h0z : P₀.coeff D = 0 := hP₀_zero_of_ne (Or.inr hD0)
      have h1z : P₁.coeff D = 0 := hP₁_zero_of_ne (Or.inr hD1)
      rw [h0z, h1z, zero_add, zero_add] at hcoeffD
      exact hP₂_coeff_if h2 hD2 hcoeffD

/-- **[Bloc 3b — Thm 9 (`B3.4`) : Lemme de norme cubique (`Poly ≠ 0`)]** :
Pour tout `Poly : MvPolynomial (Fin k) ℚ` non nul et tout indice `i₀ : Fin k`, il existe un
polynôme non nul `N : MvPolynomial (Fin k) ℚ` tel que si `y ^ 3 = z i₀` et `aeval z N ≠ 0`,
alors `aeval (Function.update z i₀ y) Poly ≠ 0` (élimine la branche cubique `1 / q₀ ^ 3` au profit
du seul point standard `z_std` pour `e₀ = 4`). -/
theorem cubic_norm_poly_ne_zero {k : ℕ} (Poly : MvPolynomial (Fin k) ℚ) (hPoly : Poly ≠ 0)
    (i₀ : Fin k) :
    ∃ N : MvPolynomial (Fin k) ℚ, N ≠ 0 ∧
      ∀ (z : Fin k → ℚ) (y : ℚ),
        y ^ 3 = z i₀ → MvPolynomial.aeval z N ≠ 0 →
        MvPolynomial.aeval (Function.update z i₀ y) Poly ≠ 0 := by
  cases k with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    let perm : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
    let Q : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename perm Poly
    let F : Polynomial (MvPolynomial (Fin m) ℚ) := MvPolynomial.finSuccEquiv ℚ m Q
    have hQ_ne : Q ≠ 0 := by
      intro h0
      apply hPoly
      exact (MvPolynomial.renameEquiv ℚ perm).injective (by simpa [Q, _root_.map_zero] using h0)
    have hF_ne : F ≠ 0 := by
      intro h0
      apply hQ_ne
      exact (MvPolynomial.finSuccEquiv ℚ m).injective (by simpa [F, _root_.map_zero] using h0)
    let F₀ : Polynomial (MvPolynomial (Fin m) ℚ) :=
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1),
        Polynomial.C (F.coeff (3 * j)) * Polynomial.X ^ j
    let F₁ : Polynomial (MvPolynomial (Fin m) ℚ) :=
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1),
        Polynomial.C (F.coeff (3 * j + 1)) * Polynomial.X ^ j
    let F₂ : Polynomial (MvPolynomial (Fin m) ℚ) :=
      ∑ j ∈ Finset.range (F.natDegree / 3 + 1),
        Polynomial.C (F.coeff (3 * j + 2)) * Polynomial.X ^ j
    have hsplit : F = F₀.comp (Polynomial.X ^ 3) + Polynomial.X * F₁.comp (Polynomial.X ^ 3) +
        Polynomial.X ^ 2 * F₂.comp (Polynomial.X ^ 3) := poly_split_mod_three_jrb2 F
    have hne_comp : F₀ ≠ 0 ∨ F₁ ≠ 0 ∨ F₂ ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h0, h1, h2⟩
      apply hF_ne
      rw [hsplit, h0, h1, h2]
      simp [Polynomial.zero_comp]
    let N_uni : Polynomial (MvPolynomial (Fin m) ℚ) :=
      F₀ ^ 3 + Polynomial.X * F₁ ^ 3 + Polynomial.X ^ 2 * F₂ ^ 3 -
        3 * Polynomial.X * F₀ * F₁ * F₂
    have hN_uni_ne : N_uni ≠ 0 := cubic_norm_uni_ne_zero_jrb2 F₀ F₁ F₂ hne_comp
    let N : MvPolynomial (Fin (m + 1)) ℚ :=
      MvPolynomial.rename perm ((MvPolynomial.finSuccEquiv ℚ m).symm N_uni)
    have hN_ne : N ≠ 0 := by
      intro h0
      apply hN_uni_ne
      have h1 : (MvPolynomial.finSuccEquiv ℚ m).symm N_uni = 0 :=
        (MvPolynomial.renameEquiv ℚ perm).injective (by simpa [N, _root_.map_zero] using h0)
      exact (MvPolynomial.finSuccEquiv ℚ m).symm.injective (by simpa [_root_.map_zero] using h1)
    refine ⟨N, hN_ne, fun z y hy3 hNz hPy ↦ ?_⟩
    apply hNz
    let z' : Fin m → ℚ := fun j ↦ z (perm j.succ)
    let φ : MvPolynomial (Fin m) ℚ →+* ℚ := (MvPolynomial.aeval z').toRingHom
    have hσ0 : perm 0 = i₀ := Equiv.swap_apply_left 0 i₀
    have hσ_succ_ne : ∀ j : Fin m, perm j.succ ≠ i₀ := fun j ↦ by
      rw [← hσ0]
      exact perm.injective.ne (Fin.succ_ne_zero j)
    have hcons_z : Fin.cons (z i₀) z' = z ∘ perm := by
      funext t
      refine Fin.cases ?_ (fun j ↦ ?_) t
      · simp [hσ0]
      · simp [z']
    have hcons_upd : Fin.cons y z' = Function.update z i₀ y ∘ perm := by
      funext t
      refine Fin.cases ?_ (fun j ↦ ?_) t
      · simp [hσ0]
      · simp [z', Function.update_of_ne (hσ_succ_ne j)]
    have hPoly_eval : (F.map φ).eval y = 0 := by
      have h1 := eval_map_finSuccEquiv_jrb2 Q y z'
      change (F.map φ).eval y = MvPolynomial.aeval (Fin.cons y z') Q at h1
      rw [h1, hcons_upd]
      have h2 : MvPolynomial.aeval (Function.update z i₀ y ∘ perm) (MvPolynomial.rename perm Poly) =
          MvPolynomial.aeval ((Function.update z i₀ y ∘ perm) ∘ perm) Poly := by
        rw [MvPolynomial.aeval_rename]
      have hσσ : (Function.update z i₀ y ∘ perm) ∘ perm = Function.update z i₀ y := by
        funext t; simp [perm, Equiv.swap_apply_self]
      dsimp only [Q]
      rw [h2, hσσ]
      exact hPy
    let f₀ : ℚ := (F₀.map φ).eval (z i₀)
    let f₁ : ℚ := (F₁.map φ).eval (z i₀)
    let f₂ : ℚ := (F₂.map φ).eval (z i₀)
    have hF_val : (F.map φ).eval y = f₀ + y * f₁ + y ^ 2 * f₂ := by
      have hmap : F.map φ =
          (F₀.map φ).comp (Polynomial.X ^ 3) + Polynomial.X * (F₁.map φ).comp (Polynomial.X ^ 3) +
            Polynomial.X ^ 2 * (F₂.map φ).comp (Polynomial.X ^ 3) := by
        rw [hsplit]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_comp]
      rw [hmap]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_comp, hy3]
      rfl
    have hsum0 : f₀ + y * f₁ + y ^ 2 * f₂ = 0 := hF_val ▸ hPoly_eval
    have hN_val : MvPolynomial.aeval z N =
        f₀ ^ 3 + z i₀ * f₁ ^ 3 + z i₀ ^ 2 * f₂ ^ 3 - 3 * z i₀ * f₀ * f₁ * f₂ := by
      have hN1 : MvPolynomial.aeval z N =
          MvPolynomial.aeval (z ∘ perm) ((MvPolynomial.finSuccEquiv ℚ m).symm N_uni) := by
        dsimp only [N]; rw [MvPolynomial.aeval_rename]
      have hN2 := eval_map_finSuccEquiv_jrb2 ((MvPolynomial.finSuccEquiv ℚ m).symm N_uni) (z i₀) z'
      rw [AlgEquiv.apply_symm_apply, hcons_z] at hN2
      change (N_uni.map φ).eval (z i₀) =
        MvPolynomial.aeval (z ∘ perm) ((MvPolynomial.finSuccEquiv ℚ m).symm N_uni) at hN2
      rw [hN1, ← hN2]
      dsimp only [N_uni, f₀, f₁, f₂]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [hN_val, ← hy3]
    have hfac : f₀ ^ 3 + y ^ 3 * f₁ ^ 3 + (y ^ 3) ^ 2 * f₂ ^ 3 - 3 * y ^ 3 * f₀ * f₁ * f₂ =
        (f₀ + y * f₁ + y ^ 2 * f₂) *
          (f₀ ^ 2 + (y * f₁) ^ 2 + (y ^ 2 * f₂) ^ 2 - f₀ * (y * f₁) -
            (y * f₁) * (y ^ 2 * f₂) - (y ^ 2 * f₂) * f₀) := by ring
    rw [hfac, hsum0, zero_mul]

/-- **[Bloc 3b — Thm 10 (`B3.5`) : Fermeture 100 % de `e₀ = 4` au seul point standard `z_std`]** :
Sous `JointRadicalBoundStmt` seul, pour tout `k : ℕ`, il existe **UN SEUL** polynôme
`Poly_e4 : MvPolynomial (Fin k) ℚ ≠ 0` et `C > 0` tels que **tout** nombre parfait impair à
`P.α = 1`, `ω(d) = k`, `e i₀ = 4` (tout `q₀`, tous `e_j ≥ 1`, tout `g ≥ 1`) échappant au seul
point standard `z_std` vérifie `(radical P.index : ℝ) ≤ C ^ 2` — abaissant le plafond Volet B à
**`e₀ ≤ 3`** ! -/
theorem lock_c_any_k_e0_four_single_poly_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly_e4 : MvPolynomial (Fin k) ℚ) (C : ℝ), Poly_e4 ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        e i₀ = 4 →
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly_e4 ≠ 0 →
        (radical P.index : ℝ) ≤ C ^ 2 := by
  classical
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hcomp⟩ := lock_c_composite_two_e0_add_one_joint_radical hJ k
  choose N hN_ne hN_spec using fun i : Fin k ↦ cubic_norm_poly_ne_zero Poly hPoly_ne i
  let Poly_e4 : MvPolynomial (Fin k) ℚ := Poly * ∏ i : Fin k, N i
  have hPoly_e4_ne : Poly_e4 ≠ 0 := by
    refine mul_ne_zero hPoly_ne ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hN_ne i
  refine ⟨Poly_e4, C, hPoly_e4_ne, hC_pos, fun n P q i₀ hα1 hq_inj hq_img he4 hp_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  let z_std : Fin k → ℚ := fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))
  have hmul : MvPolynomial.aeval z_std Poly_e4 =
      MvPolynomial.aeval z_std Poly * ∏ i : Fin k, MvPolynomial.aeval z_std (N i) := by
    dsimp only [Poly_e4]
    rw [map_mul, map_prod]
  have hne_split : MvPolynomial.aeval z_std Poly ≠ 0 ∧
      MvPolynomial.aeval z_std (N i₀) ≠ 0 := by
    rw [hmul] at hne
    have h1 := mul_ne_zero_iff.mp hne
    exact ⟨h1.1, Finset.prod_ne_zero_iff.mp h1.2 i₀ (Finset.mem_univ i₀)⟩
  let y : ℚ := (1 : ℚ) / ((q i₀ : ℚ) ^ 3)
  have he4' : e i₀ = 4 := he4
  have hy3 : y ^ 3 = z_std i₀ := by
    dsimp only [y, z_std]
    rw [he4']
    ring
  have hne1_upd : MvPolynomial.aeval (Function.update z_std i₀ y) Poly ≠ 0 :=
    hN_spec i₀ z_std y hy3 hne_split.2
  have hfun : (fun i ↦ if i = i₀ then (1 : ℚ) / ((q i₀ : ℚ) ^ 3)
      else (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) = Function.update z_std i₀ y := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [y]
    · simp [hi, z_std]
  have hne1 : MvPolynomial.aeval (fun i ↦ if i = i₀ then (1 : ℚ) / ((q i₀ : ℚ) ^ 3)
      else (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 := by
    rw [hfun]; exact hne1_upd
  exact hcomp n P q i₀ 3 3 hα1 hq_inj hq_img (by decide) (by decide)
    (by dsimp only [e] at he4 ⊢; omega) hp_dvd hne1 hne_split.1

/-! ### Bloc 4 (`B4`) — Fermeture `ω(d) = 3, q₀ = q_max, e₀ = 3, 3 ≤ e₂` sur la courbe plane `Fin 2` -/

private theorem factor_two_primes_jrb2 {S r₁ r₂ : ℕ} (hS0 : 0 < S) (_hr₁ : r₁.Prime) (_hr₂ : r₂.Prime)
    (hne : r₁ ≠ r₂) (hsub : ∀ r ∈ S.primeFactors, r = r₁ ∨ r = r₂) :
    S = r₁ ^ (S.factorization r₁) * r₂ ^ (S.factorization r₂) := by
  have hprod := (Nat.prod_factorization_pow_eq_self hS0.ne').symm
  change S = ∏ r ∈ S.factorization.support, r ^ S.factorization r at hprod
  rw [Nat.support_factorization] at hprod
  have hsub' : S.primeFactors ⊆ {r₁, r₂} := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hsub r hr
  have hbig : ∏ r ∈ S.primeFactors, r ^ S.factorization r =
      ∏ r ∈ ({r₁, r₂} : Finset ℕ), r ^ S.factorization r := by
    refine Finset.prod_subset hsub' fun r _ hr_not ↦ ?_
    have h0 : S.factorization r = 0 := by
      by_contra hne0
      exact hr_not (Nat.support_factorization S ▸ Finsupp.mem_support_iff.mpr hne0)
    rw [h0, pow_zero]
  conv_lhs =>
    rw [hprod, hbig, Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hne),
      Finset.prod_singleton]

/-- **[Bloc 4 — Thm 11 (`B4.1`) : Trichotomie `e₁ = 1` en pur `ℕ`]** :
Pour `ω(d) = 3` (`d.primeFactors = {q₁, q₂, q₀}` avec `q₁ < q₂ < q₀`), `P.α = 1`,
`P.p ∣ σ 1 (q₀ ^ (2 e₀))` et `e₁ = 1`, on a `q₁ ^ 2 + q₁ + 1 = q₂ ∨ q₁ ^ 2 + q₁ + 1 = q₀`. -/
theorem alpha_one_omega_three_e1_one_trichotomy {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) {q₁ q₂ q₀ : ℕ} (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₁ : P.m.factorization q₁ = 1) :
    q₁ ^ 2 + q₁ + 1 = q₂ ∨ q₁ ^ 2 + q₁ + 1 = q₀ := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₀_d : q₀ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₁_m : q₁ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_jrb2 P hq₁_d).1
  have hq₀_m : q₀ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_jrb2 P hq₀_d).1
  have hσ₁_dvd : σ 1 (q₁ ^ 2) ∣ P.index := by
    have h := sigma_other_prime_dvd_index_jrb2 P hα1 hq₀_m hq₁_m (by omega) hp_dvd
    rwa [he₁, mul_one] at h
  have hσ₁_val : σ 1 (q₁ ^ 2) = q₁ ^ 2 + q₁ + 1 := by
    rw [sigma_one_prime_pow hq₁_p]; simp [Finset.sum_range_succ]; ring
  have hσ₁_cop : ¬ q₁ ∣ q₁ ^ 2 + q₁ + 1 := by
    intro hd
    have hmul : q₁ ∣ q₁ ^ 2 + q₁ := ⟨q₁ + 1, by ring⟩
    exact hq₁_p.not_dvd_one ((Nat.dvd_add_right hmul).mp hd)
  have hpf_sub : ∀ r ∈ (q₁ ^ 2 + q₁ + 1).primeFactors, r = q₂ ∨ r = q₀ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ q₁ ^ 2 + q₁ + 1 := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_dvd (hσ₁_val ▸ hσ₁_dvd), (index_pos_jrb2 P).ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | h2 | h0
    · exact absurd hr_dvd hσ₁_cop
    · exact Or.inl h2
    · exact Or.inr h0
  set a₂ := (q₁ ^ 2 + q₁ + 1).factorization q₂
  set a₀ := (q₁ ^ 2 + q₁ + 1).factorization q₀
  have hfac : q₁ ^ 2 + q₁ + 1 = q₂ ^ a₂ * q₀ ^ a₀ :=
    factor_two_primes_jrb2 (by positivity) hq₂_p hq₀_p (by omega) hpf_sub
  have ha_sum : a₂ + a₀ = 1 := by
    by_contra hne1
    rcases (by omega : a₂ + a₀ = 0 ∨ 2 ≤ a₂ + a₀) with h0 | h2
    · have ha₂0 : a₂ = 0 := by omega
      have ha₀0 : a₀ = 0 := by omega
      rw [ha₂0, ha₀0, pow_zero, pow_zero, mul_one] at hfac
      have := hq₁_p.two_le
      nlinarith
    · by_cases ha₂0 : a₂ = 0
      · have ha₀2 : 2 ≤ a₀ := by omega
        have hge : q₀ ^ 2 ≤ q₂ ^ a₂ * q₀ ^ a₀ := by
          rw [ha₂0, pow_zero, one_mul]; exact Nat.pow_le_pow_right hq₀_p.pos ha₀2
        have hgt : q₁ ^ 2 + q₁ + 1 < q₀ ^ 2 := by
          have : (q₁ + 1) ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have := hq₁_p.pos
          nlinarith
        omega
      · by_cases ha₀0 : a₀ = 0
        · have ha₂2 : 2 ≤ a₂ := by omega
          have hge : q₂ ^ 2 ≤ q₂ ^ a₂ * q₀ ^ a₀ := by
            rw [ha₀0, pow_zero, mul_one]; exact Nat.pow_le_pow_right hq₂_p.pos ha₂2
          have hgt : q₁ ^ 2 + q₁ + 1 < q₂ ^ 2 := by
            have : (q₁ + 1) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have := hq₁_p.pos
            nlinarith
          omega
        · have hge : q₂ * q₀ ≤ q₂ ^ a₂ * q₀ ^ a₀ :=
            Nat.mul_le_mul (Nat.le_self_pow ha₂0 q₂) (Nat.le_self_pow ha₀0 q₀)
          have h1 : q₁ + 1 ≤ q₂ := by omega
          have h2' : q₁ + 2 ≤ q₀ := by omega
          have hmul := Nat.mul_le_mul h1 h2'
          nlinarith
  rcases (by omega : (a₂ = 1 ∧ a₀ = 0) ∨ (a₂ = 0 ∧ a₀ = 1)) with ⟨h2, h0⟩ | ⟨h2, h0⟩
  · left; rw [h2, h0, pow_one, pow_zero, mul_one] at hfac; exact hfac
  · right; rw [h2, h0, pow_zero, one_mul, pow_one] at hfac; exact hfac

/-- **[Bloc 4 — Thm 12 (`B4.2`) : Inégalité clé `3 ≤ e₂ ⇒ (q₁ * q₂) ^ 11 < B ^ 3 ∨ q₀ ^ 2 < B` (`100 % ℕ`)]** :
Couvre simultanément `(2 ≤ e₁, 3 ≤ e₂)`, `(e₁ = 1, 4 ≤ e₂)` (`α = 1/4`) et `(e₁ = 1, e₂ = 3)`
(`α = 3/11` si `q₂ = Φ₃(q₁)` ou `q₀ ^ 2 < B` si `q₀ = Φ₃(q₁)`). -/
theorem alpha_one_omega_three_e2_ge_three_B_ineq {q₁ q₂ q₀ e₁ e₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁₂ : q₁ < q₂)
    (he₁ : 1 ≤ e₁) (he₂ : 3 ≤ e₂)
    (htri : e₁ = 1 ∧ e₂ = 3 → q₁ ^ 2 + q₁ + 1 = q₂ ∨ q₁ ^ 2 + q₁ + 1 = q₀) :
    let B : ℕ := q₁ ^ (2 * e₁ - 1) * q₂ ^ (2 * e₂ - 1)
    (q₁ * q₂) ^ 11 < B ^ 3 ∨ q₀ ^ 2 < B := by
  intro B
  have h4_imp_11 : (q₁ * q₂) ^ 4 < B → (q₁ * q₂) ^ 11 < B ^ 3 := by
    intro h4
    have h6 : 1 < q₁ * q₂ := by nlinarith [hq₁.two_le, hq₂.two_le]
    have hpos11 : 0 < (q₁ * q₂) ^ 11 := pow_pos (by nlinarith [hq₁.pos, hq₂.pos]) 11
    have h11_12 : (q₁ * q₂) ^ 11 < (q₁ * q₂) ^ 12 := by
      calc
        (q₁ * q₂) ^ 11 = 1 * (q₁ * q₂) ^ 11 := (one_mul _).symm
        _ < (q₁ * q₂) * (q₁ * q₂) ^ 11 := Nat.mul_lt_mul_of_pos_right h6 hpos11
        _ = (q₁ * q₂) ^ 12 := (pow_succ' _ 11).symm
    have h12_B3 : (q₁ * q₂) ^ 12 < B ^ 3 := by
      rw [show (q₁ * q₂) ^ 12 = ((q₁ * q₂) ^ 4) ^ 3 by ring]
      exact Nat.pow_lt_pow_left h4 (by decide)
    exact lt_trans h11_12 h12_B3
  by_cases he₁2 : 2 ≤ e₁
  · left
    refine h4_imp_11 ?_
    have hq₁_3 : 3 ≤ 2 * e₁ - 1 := by omega
    have hq₂_5 : 5 ≤ 2 * e₂ - 1 := by omega
    have h1 : q₁ ^ 3 * q₂ ^ 5 ≤ B :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hq₁.pos hq₁_3) (Nat.pow_le_pow_right hq₂.pos hq₂_5)
    have h2 : (q₁ * q₂) ^ 4 < q₁ ^ 3 * q₂ ^ 5 := by
      have hmul : q₁ ^ 3 * q₂ ^ 4 * q₁ < q₁ ^ 3 * q₂ ^ 4 * q₂ :=
        Nat.mul_lt_mul_of_pos_left hq₁₂ (Nat.mul_pos (pow_pos hq₁.pos 3) (pow_pos hq₂.pos 4))
      calc
        (q₁ * q₂) ^ 4 = q₁ ^ 3 * q₂ ^ 4 * q₁ := by ring
        _ < q₁ ^ 3 * q₂ ^ 4 * q₂ := hmul
        _ = q₁ ^ 3 * q₂ ^ 5 := by ring
    exact lt_of_lt_of_le h2 h1
  · have he₁1 : e₁ = 1 := by omega
    by_cases he₂4 : 4 ≤ e₂
    · left
      refine h4_imp_11 ?_
      have hq₂_7 : 7 ≤ 2 * e₂ - 1 := by omega
      have h1 : q₁ * q₂ ^ 7 ≤ B := by
        have h21 : 2 * 1 - 1 = 1 := rfl
        dsimp only [B]; rw [he₁1, h21, pow_one]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq₂.pos hq₂_7)
      have h2 : (q₁ * q₂) ^ 4 < q₁ * q₂ ^ 7 := by
        have h3 : q₁ ^ 3 < q₂ ^ 3 := Nat.pow_lt_pow_left hq₁₂ (by decide)
        have hmul : (q₁ * q₂ ^ 4) * q₁ ^ 3 < (q₁ * q₂ ^ 4) * q₂ ^ 3 :=
          Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos hq₁.pos (pow_pos hq₂.pos 4))
        calc
          (q₁ * q₂) ^ 4 = (q₁ * q₂ ^ 4) * q₁ ^ 3 := by ring
          _ < (q₁ * q₂ ^ 4) * q₂ ^ 3 := hmul
          _ = q₁ * q₂ ^ 7 := by ring
      exact lt_of_lt_of_le h2 h1
    · have he₂3 : e₂ = 3 := by omega
      have hB_eq : B = q₁ * q₂ ^ 5 := by
        dsimp only [B]; rw [he₁1, he₂3]; norm_num
      rcases htri ⟨he₁1, he₂3⟩ with hq₂_eq | hq₀_eq
      · left
        rw [hB_eq]
        have hq₁_sq : q₁ ^ 2 < q₂ := by rw [← hq₂_eq]; omega
        have hq₁_8 : q₁ ^ 8 < q₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hq₁_sq (by decide : 4 ≠ 0)
          rwa [← pow_mul] at h
        have hmul : q₁ ^ 3 * q₁ ^ 8 * q₂ ^ 11 < q₁ ^ 3 * q₂ ^ 4 * q₂ ^ 11 :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left hq₁_8 (pow_pos hq₁.pos 3)) (pow_pos hq₂.pos 11)
        calc
          (q₁ * q₂) ^ 11 = q₁ ^ 3 * q₁ ^ 8 * q₂ ^ 11 := by ring
          _ < q₁ ^ 3 * q₂ ^ 4 * q₂ ^ 11 := hmul
          _ = (q₁ * q₂ ^ 5) ^ 3 := by ring
      · right
        rw [hB_eq]
        have hq₀_lt : q₀ < q₂ ^ 2 := by
          have h1 : q₁ + 1 ≤ q₂ := by omega
          have h2 : (q₁ + 1) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left h1 2
          have := hq₁.pos
          nlinarith
        have hq₀_sq : q₀ ^ 2 < q₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hq₀_lt (by decide : 2 ≠ 0)
          rwa [← pow_mul] at h
        have hq₂4_lt : q₂ ^ 4 < q₁ * q₂ ^ 5 := by
          have h2q₂ : 1 < q₁ * q₂ := by nlinarith [hq₁.two_le, hq₂.two_le]
          calc
            q₂ ^ 4 = 1 * q₂ ^ 4 := (one_mul _).symm
            _ < (q₁ * q₂) * q₂ ^ 4 := Nat.mul_lt_mul_of_pos_right h2q₂ (pow_pos hq₂.pos 4)
            _ = q₁ * q₂ ^ 5 := by ring
        exact lt_trans hq₀_sq hq₂4_lt

/-- **[Bloc 4 — Thm 13 (`B4.3`) : Fermeture 100 % de `ω(d) = 3, q₀ = q_max, e₀ = 3, 3 ≤ e₂` sur courbe plane `Fin 2`]** :
À `ε = η = 1 / 160` sous `JointRadicalBoundStmt` seul (sans `+ 7η` grâce à `drop_q0`), ferme
tous les cas `3 ≤ e₂` (tout `e₁ ≥ 1`, tout `g ≥ 1`) avec `q₀ < M ^ 120`, `radical P.index < M ^ 360`,
`radical P.index ≤ R_B4`, `n < B_B4` sur une courbe plane `Poly : MvPolynomial (Fin 2) ℚ ≠ 0`. -/
theorem lock_c_omega_three_e0_three_e2_ge_three_plane_curve_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 2) ℚ) (M : ℝ) (R_B4 B_B4 : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        (∀ j : Fin 3, q j ≤ q i₀) →
        e i₀ = 3 →
        (∃ j₂ : Fin 3, j₂ ≠ i₀ ∧ (∀ j : Fin 3, j ≠ i₀ → q j ≤ q j₂) ∧ 3 ≤ e j₂) →
        MvPolynomial.aeval
          (fun j : Fin 2 ↦ (1 : ℚ) / ((q (i₀.succAbove j) : ℚ) ^ (2 * e (i₀.succAbove j) + 1)))
          Poly ≠ 0 →
        (q i₀ : ℝ) < M ^ 120 ∧ (radical P.index : ℝ) < M ^ 360 ∧
        radical P.index ≤ R_B4 ∧ n < B_B4 := by
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  set ε : ℝ := 1 / 160
  have hε : 0 < ε := by norm_num
  obtain ⟨Poly₁, C₁, hPoly₁_ne, hC₁_pos, hdrop⟩ :=
    lock_c_drop_q0_joint_radical_bound hJ 3 hε
  obtain ⟨Poly₂, M₂, hPoly₂_ne, hM₂1, hExc⟩ :=
    lock_c_drop_q0_bounded_of_excess hJ 3 (by norm_num : (0 : ℝ) < 1 / 2)
  set Poly : MvPolynomial (Fin 2) ℚ := Poly₁ * Poly₂
  have hPoly_ne : Poly ≠ 0 := mul_ne_zero hPoly₁_ne hPoly₂_ne
  set M : ℝ := max (max (max (K ε) C₁) M₂) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < M := by linarith
  have hKM : K ε ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC₁M : C₁ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hM₂M : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  set R_B4 : ℕ := ⌈M ^ 360⌉₊
  obtain ⟨B_B4, hB_B4⟩ := bound_n_of_rad_bound_jrb2 K hABC R_B4
  refine ⟨Poly, M, R_B4, B_B4, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hq_max he3 he₂3 hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  let z2 : Fin 2 → ℚ := fun j ↦ (1 : ℚ) / ((q (i₀.succAbove j) : ℚ) ^ (2 * e (i₀.succAbove j) + 1))
  have hne12 : MvPolynomial.aeval z2 Poly₁ ≠ 0 ∧ MvPolynomial.aeval z2 Poly₂ ≠ 0 := by
    have hmul : MvPolynomial.aeval z2 Poly = MvPolynomial.aeval z2 Poly₁ * MvPolynomial.aeval z2 Poly₂ :=
      map_mul (MvPolynomial.aeval z2) Poly₁ Poly₂
    rw [hmul] at hne
    exact mul_ne_zero_iff.mp hne
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrb2 P (hq_mem i)).2
  have hq₀_m : q i₀ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_jrb2 P (hq_mem i₀)).1
  have hq₀_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_p i₀).one_le
  have hq₀_gt1 : (1 : ℝ) < (q i₀ : ℝ) := by exact_mod_cast (hq_p i₀).one_lt
  have hq₀_pos : (0 : ℝ) < (q i₀ : ℝ) := by linarith
  have hprod_q : ∏ i : Fin 3, q i = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hq'_inj : Function.Injective (q ∘ i₀.succAbove) := hq_inj.comp Fin.succAbove_right_injective
  have hq'_img : Finset.image (q ∘ i₀.succAbove) Finset.univ = P.index.primeFactors.erase (q i₀) := by
    rw [← hq_img]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨fun h ↦ Fin.succAbove_ne i₀ j (hq_inj h), ⟨i₀.succAbove j, rfl⟩⟩
    · rintro ⟨hxne, i, rfl⟩
      have hi : i ≠ i₀ := fun h ↦ hxne (congrArg q h)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, rfl⟩
  let B : ℕ := ∏ j : Fin 2, (q (i₀.succAbove j)) ^ (2 * e (i₀.succAbove j) - 1)
  have hB_pos_nat : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_p (i₀.succAbove j)).pos _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos_nat
  -- Identifier l'autre indice `j₁` et `j₂` (`q j₁ < q j₂ < q i₀`)
  obtain ⟨j₂, hj₂_ne, hj₂_max, hj₂_e3⟩ := he₂3
  have hj₂_lt0 : q j₂ < q i₀ :=
    lt_of_le_of_ne (hq_max j₂) (fun h ↦ hj₂_ne (hq_inj h))
  have hcard_rem : ((Finset.univ.erase i₀).erase j₂).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj₂_ne, Finset.mem_univ j₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  obtain ⟨j₁, hj₁_eq⟩ := Finset.card_eq_one.mp hcard_rem
  have hj₁_mem : j₁ ∈ (Finset.univ.erase i₀).erase j₂ := by rw [hj₁_eq]; simp
  have hj₁_ne2 : j₁ ≠ j₂ := Finset.ne_of_mem_erase hj₁_mem
  have hj₁_ne0 : j₁ ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj₁_mem)
  have hj₁_lt2 : q j₁ < q j₂ :=
    lt_of_le_of_ne (hj₂_max j₁ hj₁_ne0) (fun h ↦ hj₁_ne2 (hq_inj h))
  have herase_eq : Finset.univ.erase i₀ = {j₁, j₂} := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hj
      by_cases hjm : j = j₂
      · exact Or.inr hjm
      · have : j ∈ ({j₁} : Finset (Fin 3)) := by
          rw [← hj₁_eq]
          exact Finset.mem_erase.mpr ⟨hjm, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
        exact Or.inl (Finset.mem_singleton.mp this)
    · rintro (rfl | rfl)
      · exact hj₁_ne0
      · exact hj₂_ne
  have himg_univ : Finset.image i₀.succAbove Finset.univ = Finset.univ.erase i₀ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨Fin.succAbove_ne i₀ t, trivial⟩
    · intro hj; exact Fin.exists_succAbove_eq hj.1
  have hB_eq : B = (q j₁) ^ (2 * e j₁ - 1) * (q j₂) ^ (2 * e j₂ - 1) := by
    dsimp only [B]
    rw [← Finset.prod_image (f := fun t ↦ (q t) ^ (2 * e t - 1))
      (fun x _ y _ hxy ↦ Fin.succAbove_right_injective hxy), himg_univ, herase_eq,
      Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hj₁_ne2),
      Finset.prod_singleton]
  have hpf_eq : P.index.primeFactors = {q j₁, q j₂, q i₀} := by
    rw [← hq_img]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj0 : j = i₀
      · exact Or.inr (Or.inr (congrArg q hj0))
      · have : j ∈ ({j₁, j₂} : Finset (Fin 3)) := by
          rw [← herase_eq]; exact Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
        rcases Finset.mem_insert.mp this with rfl | hjm
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (congrArg q (Finset.mem_singleton.mp hjm)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨j₁, rfl⟩
      · exact ⟨j₂, rfl⟩
      · exact ⟨i₀, rfl⟩
  have htri : e j₁ = 1 ∧ e j₂ = 3 →
      (q j₁) ^ 2 + q j₁ + 1 = q j₂ ∨ (q j₁) ^ 2 + q j₁ + 1 = q i₀ := fun ⟨he1, _⟩ ↦
    alpha_one_omega_three_e1_one_trichotomy P hα1 hj₁_lt2 hj₂_lt0 hpf_eq hp_dvd he1
  have hineq_B := alpha_one_omega_three_e2_ge_three_B_ineq
    (hq_p j₁) (hq_p j₂) hj₁_lt2 (he_pos j₁) hj₂_e3 htri
  dsimp only at hineq_B
  rw [← hB_eq] at hineq_B
  have hrad_lt_q03 : radical P.index < (q i₀) ^ 3 := by
    rw [← hprod_q, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀), herase_eq,
      Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hj₁_ne2),
      Finset.prod_singleton]
    have hmul : q j₁ * q j₂ < q i₀ * q i₀ := Nat.mul_lt_mul'' (lt_trans hj₁_lt2 hj₂_lt0) hj₂_lt0
    calc
      q i₀ * (q j₁ * q j₂) < q i₀ * (q i₀ * q i₀) := Nat.mul_lt_mul_of_pos_left hmul (hq_p i₀).pos
      _ = (q i₀) ^ 3 := by ring
  have hq₀_and_rad : (q i₀ : ℝ) < M ^ 120 ∧ (radical P.index : ℝ) < M ^ 360 := by
    rcases hineq_B with h11 | hsq
    · -- Branche `(q₁ * q₂) ^ 11 < B ^ 3`
      have hR'_eq : radical P.index / q i₀ = q j₁ * q j₂ := by
        have hsplit : radical P.index = q i₀ * (q j₁ * q j₂) := by
          rw [← hprod_q, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀), herase_eq,
            Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hj₁_ne2),
            Finset.prod_singleton]
        exact Nat.eq_of_mul_eq_mul_left (hq_p i₀).pos (by
          rw [Nat.mul_div_cancel' (by rw [hsplit]; exact dvd_mul_right _ _), hsplit])
      have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 (q i₀) hq₀_m hp_dvd ε hε
      dsimp only at hu
      have he3' : P.m.factorization (q i₀) = 3 := he3
      rw [he3', hR'_eq] at hu
      have hq₁₂_pos : (0 : ℝ) < ((q j₁ * q j₂ : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (hq_p j₁).pos (hq_p j₂).pos)
      have hq₁₂_B : ((q j₁ * q j₂ : ℕ) : ℝ) < (B : ℝ) ^ ((3 : ℝ) / 11) := by
        have h11_r : (((q j₁ * q j₂ : ℕ) : ℝ) ^ 11) < (B : ℝ) ^ 3 := by exact_mod_cast h11
        have hr := Real.rpow_lt_rpow (pow_nonneg hq₁₂_pos.le 11) h11_r
          (by norm_num : (0 : ℝ) < 1 / 11)
        rw [← Real.rpow_natCast _ 11, ← Real.rpow_mul hq₁₂_pos.le,
          show ((11 : ℕ) : ℝ) * (1 / 11 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast (B : ℝ) 3, ← Real.rpow_mul hB_pos.le] at hr
        simpa only [show ((3 : ℕ) : ℝ) * (1 / 11 : ℝ) = (3 : ℝ) / 11 by norm_num] using hr
      have hK3 : K ε ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (hABC ε hε).1.le hKM 3
      have hB_pow_lt : ((q j₁ * q j₂ : ℕ) : ℝ) ^ (3 + 3 * ε) <
          (B : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) := by
        have h1 := Real.rpow_lt_rpow hq₁₂_pos.le hq₁₂_B (by positivity : (0 : ℝ) < 3 + 3 * ε)
        rwa [← Real.rpow_mul hB_pos.le] at h1
      have hu1 : (q i₀ : ℝ) ^ (14 : ℕ) <
          M ^ 3 * (B : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) *
            (q i₀ : ℝ) ^ (((2 * 3 + 7 : ℕ) : ℝ) + ((4 * 3 + 8 : ℕ) : ℝ) * ε) := by
        have hR : K ε ^ 3 * ((q j₁ * q j₂ : ℕ) : ℝ) ^ (3 + 3 * ε) <
            M ^ 3 * (B : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) := by
          calc
            K ε ^ 3 * ((q j₁ * q j₂ : ℕ) : ℝ) ^ (3 + 3 * ε)
                ≤ M ^ 3 * ((q j₁ * q j₂ : ℕ) : ℝ) ^ (3 + 3 * ε) :=
                  mul_le_mul_of_nonneg_right hK3 (Real.rpow_nonneg hq₁₂_pos.le _)
            _ < M ^ 3 * (B : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) :=
                  mul_lt_mul_of_pos_left hB_pow_lt (pow_pos hM_pos 3)
        exact lt_trans hu (mul_lt_mul_of_pos_right hR (Real.rpow_pos_of_pos hq₀_pos _))
      have hu2 : (q i₀ : ℝ) ^ (1 - 20 * ε) <
          M ^ 3 * (B : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) := by
        have hsp : (q i₀ : ℝ) ^ (14 : ℕ) =
            (q i₀ : ℝ) ^ (1 - 20 * ε) *
              (q i₀ : ℝ) ^ (((2 * 3 + 7 : ℕ) : ℝ) + ((4 * 3 + 8 : ℕ) : ℝ) * ε) := by
          rw [← Real.rpow_add hq₀_pos, ← Real.rpow_natCast (q i₀ : ℝ) 14]
          congr 1; push_cast; ring
        rw [hsp] at hu1
        exact lt_of_mul_lt_mul_right hu1 (Real.rpow_pos_of_pos hq₀_pos _).le
      have hdrop_b := hdrop n P (q i₀) (q ∘ i₀.succAbove) hα1 (hq_mem i₀) hp_dvd
        hq'_inj hq'_img hne12.1
      dsimp only at hdrop_b
      have hdrop_M : (B : ℝ) ^ (1 - 3 * ε) ≤ M * (q i₀ : ℝ) :=
        hdrop_b.trans (mul_le_mul_of_nonneg_right hC₁M hq₀_pos.le)
      have h1m3 : (0 : ℝ) < 1 - 3 * ε := by dsimp only [ε]; norm_num
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hu2 h1m3
      rw [← Real.rpow_mul hq₀_pos.le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
        ← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hB_pos.le,
        mul_comm (((3 : ℝ) / 11) * (3 + 3 * ε)) (1 - 3 * ε), Real.rpow_mul hB_pos.le] at hpow
      have hB_sub := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hdrop_M
        (by positivity : (0 : ℝ) ≤ ((3 : ℝ) / 11) * (3 + 3 * ε))
      rw [Real.mul_rpow hM_pos.le hq₀_pos.le] at hB_sub
      have hcomb := lt_of_lt_of_le hpow (mul_le_mul_of_nonneg_left hB_sub (by positivity))
      rw [← mul_assoc, ← Real.rpow_add hM_pos] at hcomb
      have hmarg : (q i₀ : ℝ) ^ ((1 : ℝ) / 30) < M ^ 4 := by
        have hL_exp : (1 : ℝ) / 30 + ((3 : ℝ) / 11) * (3 + 3 * ε) ≤ (1 - 20 * ε) * (1 - 3 * ε) := by
          dsimp only [ε]; norm_num
        have hM_exp : ((3 : ℕ) : ℝ) * (1 - 3 * ε) + ((3 : ℝ) / 11) * (3 + 3 * ε) ≤ ((4 : ℕ) : ℝ) := by
          dsimp only [ε]; push_cast; norm_num
        have hL : (q i₀ : ℝ) ^ ((1 : ℝ) / 30) *
              (q i₀ : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) ≤
            (q i₀ : ℝ) ^ ((1 - 20 * ε) * (1 - 3 * ε)) := by
          rw [← Real.rpow_add hq₀_pos]
          exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hL_exp
        have hR : M ^ (((3 : ℕ) : ℝ) * (1 - 3 * ε) + ((3 : ℝ) / 11) * (3 + 3 * ε)) *
              (q i₀ : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) ≤
            M ^ 4 * (q i₀ : ℝ) ^ (((3 : ℝ) / 11) * (3 + 3 * ε)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq₀_pos.le _)
          rw [← Real.rpow_natCast M 4]
          exact Real.rpow_le_rpow_of_exponent_le hM1 hM_exp
        exact lt_of_mul_lt_mul_right ((hL.trans_lt hcomb).trans_le hR)
          (Real.rpow_pos_of_pos hq₀_pos _).le
      have hq₀_lt : (q i₀ : ℝ) < M ^ 120 := by
        have h30 := pow_lt_pow_left₀ hmarg (Real.rpow_nonneg hq₀_pos.le _) (by decide : 30 ≠ 0)
        rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul hq₀_pos.le,
          show ((1 : ℝ) / 30) * ((30 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
          ← pow_mul] at h30
        exact h30
      have hrad_lt : (radical P.index : ℝ) < M ^ 360 := by
        have h1 : (radical P.index : ℝ) < (q i₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
        have h2 : (q i₀ : ℝ) ^ 3 < (M ^ 120) ^ 3 :=
          pow_lt_pow_left₀ hq₀_lt hq₀_pos.le (by decide : 3 ≠ 0)
        rw [← pow_mul] at h2
        exact lt_trans h1 h2
      exact ⟨hq₀_lt, hrad_lt⟩
    · -- Branche `q₀ ^ 2 < B` : `drop_q0` (`δ = 1 / 2`) donne `q₀ ≤ M₂ ≤ M` et `rad(d) ≤ M₂^2 ≤ M^2`
      have hexcess : (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (B : ℝ) := by
        have hq₀_sq_le : (q i₀) ^ 2 ≤ B := hsq.le
        calc
          (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (q i₀ : ℝ) ^ ((2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by norm_num)
          _ = ((q i₀ ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
          _ ≤ (B : ℝ) := by exact_mod_cast hq₀_sq_le
      have h2 := hExc n P (q i₀) (q ∘ i₀.succAbove) hα1 (hq_mem i₀) hp_dvd
        hq'_inj hq'_img hexcess hne12.2
      have hq₀_le_M : (q i₀ : ℝ) ≤ M := h2.2.1.trans hM₂M
      have hM_gt1 : 1 < M := lt_of_lt_of_le hq₀_gt1 hq₀_le_M
      have hq₀_lt : (q i₀ : ℝ) < M ^ 120 :=
        lt_of_le_of_lt hq₀_le_M (by
          simpa only [pow_one] using pow_lt_pow_right₀ hM_gt1 (by decide : 1 < 120))
      have hrad_le_M2 : (radical P.index : ℝ) ≤ M ^ 2 :=
        h2.2.2.trans (pow_le_pow_left₀ (by positivity) hM₂M 2)
      have hrad_lt : (radical P.index : ℝ) < M ^ 360 :=
        lt_of_le_of_lt hrad_le_M2 (pow_lt_pow_right₀ hM_gt1 (by decide : 2 < 360))
      exact ⟨hq₀_lt, hrad_lt⟩
  have hrad_le_R : radical P.index ≤ R_B4 :=
    Nat.cast_le.mp (hq₀_and_rad.2.le.trans (Nat.le_ceil _))
  exact ⟨hq₀_and_rad.1, hq₀_and_rad.2, hrad_le_R, hB_B4 n hodd hperf P hrad_le_R⟩

/-- **[Bloc 4 — Thm 14 (`B4.4`) : Courbe plane unifiée `Fin 2` (`3C` + `e₀ = 3, 3 ≤ e₂`)]** :
Le produit `Poly_plane := Poly_3C * Poly_B4 ≠ 0` unifie **100 % de `q₀ < q_max`** (tout `e₀ ≥ 1`)
et **100 % de `q₀ = q_max ∧ e₀ = 3 ∧ 3 ≤ e₂`** (tout `e₁ ≥ 1`, tout `g ≥ 1`) au **même point
canonique `Fin 2`** sous `JointRadicalBoundStmt` seul. -/
theorem lock_c_omega_three_unified_plane_curve_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly_plane : MvPolynomial (Fin 2) ℚ) (R_uni B_uni : ℕ), Poly_plane ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        ((∃ j : Fin 3, q i₀ < q j) ∨
          ((∀ j : Fin 3, q j ≤ q i₀) ∧ e i₀ = 3 ∧
            ∃ j₂ : Fin 3, j₂ ≠ i₀ ∧ (∀ j : Fin 3, j ≠ i₀ → q j ≤ q j₂) ∧ 3 ≤ e j₂)) →
        MvPolynomial.aeval
          (fun j : Fin 2 ↦ (1 : ℚ) / ((q (i₀.succAbove j) : ℚ) ^ (2 * e (i₀.succAbove j) + 1)))
          Poly_plane ≠ 0 →
        radical P.index ≤ R_uni ∧ n < B_uni := by
  obtain ⟨Poly_3C, R_3C, B_3C, hPoly_3C_ne, h3C⟩ :=
    lock_c_omega_three_non_max_plane_curve_of_joint_radical hJ
  obtain ⟨Poly_B4, _, R_B4, B_B4, hPoly_B4_ne, _, hB4⟩ :=
    lock_c_omega_three_e0_three_e2_ge_three_plane_curve_of_joint_radical hJ
  refine ⟨Poly_3C * Poly_B4, max R_3C R_B4, max B_3C B_B4,
    mul_ne_zero hPoly_3C_ne hPoly_B4_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hcase hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  let z2 : Fin 2 → ℚ := fun j ↦ (1 : ℚ) / ((q (i₀.succAbove j) : ℚ) ^ (2 * e (i₀.succAbove j) + 1))
  have hne12 : MvPolynomial.aeval z2 Poly_3C ≠ 0 ∧ MvPolynomial.aeval z2 Poly_B4 ≠ 0 := by
    have hmul : MvPolynomial.aeval z2 (Poly_3C * Poly_B4) =
        MvPolynomial.aeval z2 Poly_3C * MvPolynomial.aeval z2 Poly_B4 :=
      map_mul (MvPolynomial.aeval z2) Poly_3C Poly_B4
    rw [hmul] at hne
    exact mul_ne_zero_iff.mp hne
  rcases hcase with hnotmax | ⟨hqmax, he3, he₂3⟩
  · have hres := h3C n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hnotmax hne12.1
    exact ⟨le_trans hres.1 (le_max_left _ _), lt_of_lt_of_le hres.2 (le_max_left _ _)⟩
  · have hres := hB4 n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hqmax he3 he₂3 hne12.2
    exact ⟨le_trans hres.2.2.1 (le_max_right _ _), lt_of_lt_of_le hres.2.2.2 (le_max_right _ _)⟩

/-! ### Bloc 5 (`B5`) — Nécessité stricte et obstruction boîte noire sur `Poly = 0` (`k ≥ 2`) -/

/-- **[Bloc 5 — Thm 15 (`B5.1`) : Nécessité stricte d'une hypersurface `Poly = 0` pour `k ≥ 2`]** :
À `k ≥ 2` et `η = 1 / 4`, la borne jointe `(∏ c_i) ^ (1 - η) ≤ C * rad(∏ a_i b_i c_i)` est
**fausse sans exclusion polynomiale** : la famille diagonale `(1, 2 ^ (2 s) - 1, 2 ^ (2 s))`
viole toute constante `C > 0` pour `s` assez grand. -/
theorem jointRadicalBound_requires_poly_for_k_ge_two (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : Fin k → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - (1 : ℝ) / 4) ≤
          C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ) := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (2 * C)
  set s : ℕ := max s₀ 1
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs_gt : (2 * C) < (s : ℝ) := lt_of_lt_of_le hs₀ (by exact_mod_cast le_max_left s₀ 1)
  set m : ℕ := 2 * s
  have hm2 : 2 ≤ m := by omega
  have h2m_gt1 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  let a : Fin k → ℕ := fun _ ↦ 1
  let b : Fin k → ℕ := fun _ ↦ 2 ^ m - 1
  let c : Fin k → ℕ := fun _ ↦ 2 ^ m
  have hmain := hbound a b c (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ Nat.sub_pos_of_lt h2m_gt1)
    (fun _ ↦ by dsimp only [a, b, c]; omega) (fun _ ↦ Nat.coprime_one_left _)
  have hprod_c : ∏ i : Fin k, (c i : ℝ) = ((2 ^ m : ℕ) : ℝ) ^ k := by
    simp only [c, Finset.prod_const, Finset.card_fin]
  have hrad_le : radical (∏ i : Fin k, a i * b i * c i) ≤ 2 ^ (m + 1) := by
    have hM_pos : 0 < 2 * (2 ^ m - 1) := Nat.mul_pos (by decide) (by omega)
    have h1 : radical (∏ i : Fin k, a i * b i * c i) ≤ 2 * (2 ^ m - 1) := by
      refine radical_le_of_prime_dvd_jrb2 hM_pos fun r hr hr_prod ↦ ?_
      obtain ⟨i, -, hr_i⟩ := (prime_dvd_prod_iff_jrb2 Finset.univ _ hr).mp hr_prod
      dsimp only [a, b, c] at hr_i; rw [one_mul] at hr_i
      rcases hr.dvd_mul.mp hr_i with hr_b | hr_c
      · exact dvd_mul_of_dvd_right hr_b _
      · have hr_2 : r ∣ 2 := hr.dvd_of_dvd_pow hr_c
        exact dvd_mul_of_dvd_left hr_2 _
    calc
      radical (∏ i : Fin k, a i * b i * c i) ≤ 2 * (2 ^ m - 1) := h1
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)
      _ = 2 ^ (m + 1) := by rw [pow_succ']
  have hLHS_ge : (2 : ℝ) ^ (3 * s) ≤ (∏ i : Fin k, (c i : ℝ)) ^ (1 - (1 : ℝ) / 4) := by
    rw [hprod_c]
    have h1 : ((2 ^ m : ℕ) : ℝ) ^ 2 ≤ ((2 ^ m : ℕ) : ℝ) ^ k := by
      have hge1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ m)
      exact pow_le_pow_right₀ hge1 hk
    have h2 : (((2 ^ m : ℕ) : ℝ) ^ 2) ^ (1 - (1 : ℝ) / 4) ≤
        (((2 ^ m : ℕ) : ℝ) ^ k) ^ (1 - (1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (((2 ^ m : ℕ) : ℝ) ^ 2) ^ (1 - (1 : ℝ) / 4) = (2 : ℝ) ^ (3 * s) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (m * 2),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) (3 * s)]
      congr 1; dsimp only [m]; push_cast; ring
    exact h3 ▸ h2
  have hRHS_le : C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ) ≤
      (2 * C) * (2 : ℝ) ^ (2 * s) := by
    have hr : (radical (∏ i : Fin k, a i * b i * c i) : ℝ) ≤ (2 : ℝ) ^ (2 * s + 1) := by
      have hcast : ((radical (∏ i : Fin k, a i * b i * c i) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hrad_le
      simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using hcast
    calc
      C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ)
          ≤ C * (2 : ℝ) ^ (2 * s + 1) := mul_le_mul_of_nonneg_left hr hC_pos.le
      _ = (2 * C) * (2 : ℝ) ^ (2 * s) := by rw [pow_succ']; ring
  have hcomb : (2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s) ≤ (2 * C) * (2 : ℝ) ^ (2 * s) := by
    have hsp : (2 : ℝ) ^ (3 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s) := by
      rw [← pow_add, show s + 2 * s = 3 * s by ring]
    rw [← hsp]
    exact (hLHS_ge.trans hmain).trans hRHS_le
  have h2s_le : (2 : ℝ) ^ s ≤ 2 * C :=
    le_of_mul_le_mul_right hcomb (pow_pos (by norm_num : (0 : ℝ) < 2) (2 * s))
  have hs_lt_pow : (s : ℝ) < (2 : ℝ) ^ s := by
    have : s < 2 ^ s := Nat.lt_two_pow_self
    exact_mod_cast this
  linarith

/-- **[Bloc 5 — Thm 16 (`B5.2`) : Obstruction boîte noire `P ↦ P * Q` sur `JointRadicalBoundStmt`]** :
Tout couple témoin `(P, C)` de `JointRadicalBoundStmt` peut être multiplié par
`Q := ∏ i, (27 * X_i - 1)` (`Q ≠ 0`) tout en restant un témoin valide, mais s'annule sur tout
point ayant une coordonnée `a_i / c_i = 1 / 27` (`q_i = 3, e_i = 1`). -/
theorem jointRadicalBound_blackbox_adversarial_vanishing (hJ : JointRadicalBoundStmt)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (P_adv : MvPolynomial (Fin k) ℚ) (C : ℝ), P_adv ≠ 0 ∧ 0 < C ∧
      (∀ (a b c : Fin k → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P_adv ≠ 0 →
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
          C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ)) ∧
      (∀ x : Fin k → ℚ, (∃ i : Fin k, x i = 1 / 27) →
        MvPolynomial.aeval x P_adv = 0) := by
  obtain ⟨P, C, hP_ne, hC_pos, hbound⟩ := hJ k η hη
  let Q : MvPolynomial (Fin k) ℚ := ∏ i : Fin k, (27 * MvPolynomial.X i - 1)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev : MvPolynomial.aeval (fun _ : Fin k ↦ (0 : ℚ)) Q = 0 := by
      rw [h0, _root_.map_zero]
    have hval : MvPolynomial.aeval (fun _ : Fin k ↦ (0 : ℚ)) Q = (-1 : ℚ) ^ k := by
      dsimp only [Q]
      rw [map_prod]
      simp only [map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X, map_one, mul_zero,
        zero_sub, Finset.prod_const, Finset.card_fin]
    rw [hval] at hev
    exact pow_ne_zero k (by norm_num : (-1 : ℚ) ≠ 0) hev
  refine ⟨P * Q, C, mul_ne_zero hP_ne hQ_ne, hC_pos, ?_, ?_⟩
  · intro a b c ha hb hab hcop hne
    have hneP : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 := by
      rw [map_mul] at hne
      exact (mul_ne_zero_iff.mp hne).1
    exact hbound a b c ha hb hab hcop hneP
  · intro x ⟨i₀, hxi₀⟩
    rw [map_mul]
    have hQ0 : MvPolynomial.aeval x Q = 0 := by
      dsimp only [Q]
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hxi₀]
    rw [hQ0, mul_zero]

/-- **[Bloc 5 — Thm 17 (`B5.3`) : Évitement constructif sans division lorsque `P.coeff 0 ≠ 0`]** :
Si `P : MvPolynomial (Fin k) ℚ` a un terme constant non nul (`P.coeff 0 ≠ 0`), il existe un seuil
explicite `Q₀ ≥ 1` tel que `P` ne s'annule sur aucun point `x ∈ [0, 1 / Q₀]^k` (donc aucun point
standard `1 / q_i^(2e_i+1)` avec `q_i ≥ Q₀`). -/
theorem mvPolynomial_aeval_ne_zero_of_constantCoeff_ne_zero {k : ℕ}
    (P : MvPolynomial (Fin k) ℚ) (h0 : P.coeff 0 ≠ 0) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧
      ∀ x : Fin k → ℚ, (∀ i : Fin k, 0 ≤ x i ∧ x i ≤ 1 / (Q₀ : ℚ)) →
        MvPolynomial.aeval x P ≠ 0 := by
  classical
  set S : Finset (Fin k →₀ ℕ) := P.support.erase 0
  set M_sum : ℚ := ∑ m ∈ S, |P.coeff m|
  set c₀ : ℚ := |P.coeff 0|
  have hc₀_pos : 0 < c₀ := abs_pos.mpr h0
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_gt (M_sum / c₀)
  set Q₀ : ℕ := max Q₁ 1
  have hQ₀_ge1 : 1 ≤ Q₀ := le_max_right _ _
  have hQ₀_pos : (0 : ℚ) < (Q₀ : ℚ) := by exact_mod_cast (by omega : 0 < Q₀)
  have hsum_lt : M_sum * (1 / (Q₀ : ℚ)) < c₀ := by
    have hlt : M_sum / c₀ < (Q₀ : ℚ) := lt_of_lt_of_le hQ₁ (by exact_mod_cast le_max_left Q₁ 1)
    have h1 : M_sum < (Q₀ : ℚ) * c₀ := (div_lt_iff₀ hc₀_pos).mp hlt
    calc
      M_sum * (1 / (Q₀ : ℚ)) = M_sum / (Q₀ : ℚ) := mul_one_div _ _
      _ < ((Q₀ : ℚ) * c₀) / (Q₀ : ℚ) := (div_lt_div_iff_of_pos_right hQ₀_pos).mpr h1
      _ = c₀ := mul_div_cancel_left₀ c₀ hQ₀_pos.ne'
  refine ⟨Q₀, hQ₀_ge1, fun x hx hev ↦ ?_⟩
  have hQ₀_inv_le1 : 1 / (Q₀ : ℚ) ≤ 1 := by
    rw [div_le_one hQ₀_pos]
    exact_mod_cast hQ₀_ge1
  have hdecomp : MvPolynomial.aeval x P =
      P.coeff 0 + ∑ m ∈ S, P.coeff m * ∏ i : Fin k, x i ^ m i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hmem0 : (0 : Fin k →₀ ℕ) ∈ P.support := MvPolynomial.mem_support_iff.mpr h0
    rw [← Finset.add_sum_erase P.support _ hmem0]
    simp [S]
  have htail_le : |∑ m ∈ S, P.coeff m * ∏ i : Fin k, x i ^ m i| ≤ M_sum * (1 / (Q₀ : ℚ)) := by
    calc
      |∑ m ∈ S, P.coeff m * ∏ i : Fin k, x i ^ m i|
          ≤ ∑ m ∈ S, |P.coeff m * ∏ i : Fin k, x i ^ m i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S, |P.coeff m| * (1 / (Q₀ : ℚ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hm_ne : m ≠ 0 := Finset.ne_of_mem_erase hm
          have hsupp_ne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm_ne
          obtain ⟨i₀, hi₀⟩ := hsupp_ne
          have hmi₀ : 1 ≤ m i₀ := Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hi₀ |> Nat.pos_of_ne_zero)
          have hterm_nonneg : ∀ i : Fin k, 0 ≤ x i ^ m i := fun i ↦ pow_nonneg (hx i).1 _
          have hterm_le1 : ∀ i : Fin k, x i ^ m i ≤ 1 := fun i ↦
            pow_le_one₀ (hx i).1 ((hx i).2.trans hQ₀_inv_le1)
          have hprod_le_i₀ : ∏ i : Fin k, x i ^ m i ≤ x i₀ ^ m i₀ := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ m i) (Finset.mem_univ i₀)]
            have hrest_le1 : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, x i ^ m i ∧
                ∏ i ∈ Finset.univ.erase i₀, x i ^ m i ≤ 1 := by
              refine Finset.prod_induction _ (fun y ↦ 0 ≤ y ∧ y ≤ 1) ?_ ?_
                (fun i _ ↦ ⟨hterm_nonneg i, hterm_le1 i⟩)
              · intro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
                exact ⟨mul_nonneg ha0 hb0, (mul_le_of_le_one_left hb0 ha1).trans hb1⟩
              · exact ⟨zero_le_one, le_rfl⟩
            exact mul_le_of_le_one_right (hterm_nonneg i₀) hrest_le1.2
          have hi₀_le : x i₀ ^ m i₀ ≤ 1 / (Q₀ : ℚ) := by
            calc
              x i₀ ^ m i₀ ≤ x i₀ ^ 1 := pow_le_pow_of_le_one (hx i₀).1 ((hx i₀).2.trans hQ₀_inv_le1) hmi₀
              _ = x i₀ := pow_one _
              _ ≤ 1 / (Q₀ : ℚ) := (hx i₀).2
          have hprod_nonneg : 0 ≤ ∏ i : Fin k, x i ^ m i :=
            Finset.prod_nonneg fun i _ ↦ hterm_nonneg i
          rw [abs_of_nonneg hprod_nonneg]
          exact hprod_le_i₀.trans hi₀_le
      _ = M_sum * (1 / (Q₀ : ℚ)) := (Finset.sum_mul S (fun m ↦ |P.coeff m|) (1 / (Q₀ : ℚ))).symm
  have hP0_eq : P.coeff 0 = -(∑ m ∈ S, P.coeff m * ∏ i : Fin k, x i ^ m i) := by
    rw [hdecomp] at hev
    linarith
  have hc₀_le : c₀ ≤ M_sum * (1 / (Q₀ : ℚ)) := by
    dsimp only [c₀]
    rw [hP0_eq, abs_neg]
    exact htail_le
  linarith

/-- **[Bloc 5 — Thm 18 (`B5.4`) : Filtre anti-*spoof* & témoins exacts Volet B V6 (`100 % ℕ`)]** :
Certifie symboliquement sur `descartesSpoof` (`198585576189 = 22021 * 3003^2`, `d = 819 = 3^2 * 7 * 13`)
et sur les paramètres numériques de `B3` / `B4` :
1. `descartesSpoof` est composé (`¬ Nat.Prime 22021`) et `22021` ne divise aucun `σ(q^2)` pour
   `q ∈ {3, 7, 13}` ; de plus `σ(3^2) = 13 ∣ 819` mais `σ(7^2) = 57 ∤ 819` et `σ(13^2) = 183 ∤ 819`
   (2 facteurs fuient simultanément hors de `d` lorsque `p_fake` est composé) ;
2. Validation arithmétique exacte de `B3` (`2 * 4 + 1 = 3 * 3`) et de `B4` à `N = 160`
   (`497 * 30 > 14080`, `663 < 4 * 176`, `(3 * 13) ^ 11 < (3 * 13 ^ 5) ^ 3`, `13 ^ 2 < 3 * 19 ^ 5`). -/
theorem descartesSpoof_and_volet_b_v6_filter :
    (198585576189 = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021 ∧ 819 = 3 ^ 2 * 7 * 13) ∧
    (¬ 22021 ∣ (3 ^ 2 + 3 + 1) ∧ ¬ 22021 ∣ (7 ^ 2 + 7 + 1) ∧ ¬ 22021 ∣ (13 ^ 2 + 13 + 1) ∧
      (3 ^ 2 + 3 + 1) ∣ 819 ∧ ¬ (7 ^ 2 + 7 + 1) ∣ 819 ∧ ¬ (13 ^ 2 + 13 + 1) ∣ 819) ∧
    (2 * 4 + 1 = 3 * 3 ∧ 497 * 30 > 14080 ∧ 663 < 4 * 176 ∧
      (3 * 13) ^ 11 < (3 * 13 ^ 5) ^ 3 ∧ 13 ^ 2 < 3 * 19 ^ 5) := by
  refine ⟨⟨by norm_num, ?_, by norm_num⟩,
    ⟨by omega, by omega, by omega, ⟨63, by norm_num⟩, by omega, by omega⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  intro hprime
  have h19 : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
  rcases hprime.eq_one_or_self_of_dvd 19 h19 with h | h <;> omega

end Strategy.Proofs

end
