#!/usr/bin/env python3
"""
Sprint 20 — Track B (T13b) : 5 sondes Lean v4.37.0 lecture seule
(`lake env lean --stdin -DwarningAsError=true`), zéro `sorry`, zéro `axiom`, `#print axioms`.
NE LANCE JAMAIS `lake build`.

  - Sonde A : `jointRadicalBound_imp_abc` & `jointRadicalBound_imp_effectiveABC`
  - Sonde B : `lock_c_drop_q0_joint_radical_bound` (`Fin (k - 1)`, `B ^ (1 - 3η) ≤ C * q₀`)
  - Sonde C : `lock_c_composite_odd_exp_joint_radical_bound` (`2e₀+1 = r*t`, `rad(d) ≤ C^2` à `η = 1/6`)
  - Sonde D : `alpha_one_omega_three_e0_three_g7_complete_abc` (`g = 7`, `rad(d) < M₂₈^21 ∧ M₉₆^13`)
  - Sonde E : `e0_four_caseA_abc` + `e0_four_caseB_e11_impossible`
"""

import subprocess
import sys
import time


def run_lean_probe(name: str, code: str) -> tuple[bool, float, str, str]:
    cmd = ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, input=code, text=True, capture_output=True)
    dt = time.monotonic() - t0
    ok = proc.returncode == 0
    print("=" * 90)
    print(f"[{name}] rc={proc.returncode} | time={dt:.2f}s | status={'OK' if ok else 'KO'}")
    if proc.stdout.strip():
        print("  stdout:")
        for line in proc.stdout.strip().splitlines():
            print("    " + line)
    if proc.stderr.strip():
        print("  stderr:")
        for line in proc.stderr.strip().splitlines():
            print("    " + line)
    return ok, dt, proc.stdout, proc.stderr


SONDE_A = r"""module

public import Assumptions.ExternalConjectures
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Lemmas

open Assumptions Finset

public section

private theorem eval_uniqueAlgEquiv_a (P : MvPolynomial (Fin 1) ℚ) (x : ℚ) :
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

/-- Spécialisation `k = 1` : `JointRadicalBoundStmt` implique la conjecture *abc* standard
(`ABCConjectureStmt`) sans aucune hypersurface exceptionnelle résiduelle. -/
theorem jointRadicalBound_imp_abc (hJ : JointRadicalBoundStmt) : ABCConjectureStmt := by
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
    exact e1.injective (by rw [map_zero]; exact hp0)
  have heval : ∀ x : ℚ, p.eval x = MvPolynomial.aeval (fun _ : Fin 1 ↦ x) P :=
    eval_uniqueAlgEquiv_a P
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

/-- Conséquence directe : `JointRadicalBoundStmt` implique l'existence d'une fonction de constante
effective `K : ℝ → ℝ` satisfaisant `EffectiveABCConjectureStmt K`. -/
theorem jointRadicalBound_imp_effectiveABC (hJ : JointRadicalBoundStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  have hABC := jointRadicalBound_imp_abc hJ
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

end

#print axioms jointRadicalBound_imp_abc
#print axioms jointRadicalBound_imp_effectiveABC
"""


SONDE_B = r"""module

public import Strategy.Proofs.LockCJointRadical

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

private theorem m_pos_b {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_b {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_dvd_m_sq_b {n : ℕ} (P : OddPerfectParams n) : P.index ∣ P.m ^ 2 := by
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  exact ⟨P.s * P.v ^ 2, by ring⟩

private theorem prime_mem_m_of_mem_index_b {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) (index_dvd_m_sq_b P))
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_b P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_b P).ne').mp hq_m⟩

private theorem sigma_other_prime_dvd_index_b {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_b P).ne'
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
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  rcases hp_dvd with ⟨k₀, hk₀⟩
  have hmul_eq : P.p * (k₀ * σ 1 (q ^ a) * σ 1 rest) = P.p * P.index := by
    rw [← hσ_eq, hσ_mul, hk₀]; ring
  have hdvd_d : k₀ * σ 1 (q ^ a) * σ 1 rest = P.index :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul_eq
  exact ⟨k₀ * σ 1 rest, by rw [← hdvd_d]; ring⟩

private theorem prime_dvd_prod_iff_b {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_b {a M : ℕ} (hM : 0 < M)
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

private theorem finset_prod_rpow_b {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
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

/-- **Lemme cœur `drop_q0` (`Fin (k - 1)`)** : en omettant l'équation de `q₀`, `P.p` n'apparaît
plus du tout dans le radical joint ; on obtient `B ^ (1 - 3 * η) ≤ C * q₀` sans facteur `2` ni
terme parasite `+ (2 * e₀ + 1) * η` (valide pour tout `e₀ ≥ 1` !). -/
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
  have hq₀_m : q₀ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_b P hq₀_d).1
  have hq_erase : ∀ i, q i ∈ P.index.primeFactors.erase q₀ := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ Finset.mem_of_mem_erase (hq_erase i)
  have hq_ne : ∀ i, q i ≠ q₀ := fun i ↦ Finset.ne_of_mem_erase (hq_erase i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_b P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_b P (hq_d i)).2
  let a : Fin (k - 1) → ℕ := fun _ ↦ 1
  let b : Fin (k - 1) → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
  let c : Fin (k - 1) → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
  have htriplets : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    have hq2 := (hq_p i).two_le
    have hσ_pos : 0 < σ 1 ((q i) ^ (2 * e i)) := by
      rw [sigma_one_prime_pow (hq_p i)]
      exact Finset.sum_pos (fun j _ ↦ pow_pos (hq_p i).pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) hσ_pos,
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
      refine radical_le_of_prime_dvd_b hM_pos fun r hr hr_prod ↦ ?_
      obtain ⟨i, -, hr_i⟩ := (prime_dvd_prod_iff_b Finset.univ _ hr).mp hr_prod
      dsimp only [a, b, c] at hr_i
      rw [one_mul] at hr_i
      rcases hr.dvd_mul.mp hr_i with hr_b | hr_c
      · rcases hr.dvd_mul.mp hr_b with hr_pred | hr_sig
        · exact dvd_mul_of_dvd_right (dvd_trans hr_pred
            (Finset.dvd_prod_of_mem (fun j ↦ q j - 1) (Finset.mem_univ i))) _
        · have hsig_d : σ 1 ((q i) ^ (2 * e i)) ∣ P.index :=
            sigma_other_prime_dvd_index_b P hα1 hq₀_m (hq_m i) (hq_ne i) hp_dvd
          have hr_rad : r ∣ radical P.index := by
            unfold radical
            exact Finset.dvd_prod_of_mem (fun x ↦ x)
              (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hr_sig hsig_d, (index_pos_b P).ne'⟩)
          exact dvd_mul_of_dvd_left hr_rad _
      · have hr_qi : r ∣ q i := hr.dvd_of_dvd_pow hr_c
        have hr_rad : r ∣ radical P.index := by
          unfold radical
          exact Finset.dvd_prod_of_mem (fun x ↦ x)
            (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hr_qi (Nat.dvd_of_mem_primeFactors (hq_d i)),
              (index_pos_b P).ne'⟩)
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
    rw [hB_cast, finset_prod_rpow_b _ _ _ (fun i _ ↦ pow_nonneg (hq_pos i).le _),
      finset_prod_rpow_b _ _ _ (fun i _ ↦ pow_nonneg (hq_pos i).le _),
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

end

#print axioms lock_c_drop_q0_joint_radical_bound
"""


SONDE_C = r"""module

public import Strategy.Proofs.LockCJointRadical

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

private theorem m_pos_c {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_c {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_dvd_m_sq_c {n : ℕ} (P : OddPerfectParams n) : P.index ∣ P.m ^ 2 := by
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  exact ⟨P.s * P.v ^ 2, by ring⟩

private theorem prime_mem_m_of_mem_index_c {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) (index_dvd_m_sq_c P))
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_c P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_c P).ne').mp hq_m⟩

private theorem sigma_prime_pow_dvd_sigma_m_sq_c {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_c P).ne'
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hfact : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by rw [Nat.factorization_pow]; simp
  have hdvd : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hsplit : P.m ^ 2 = q ^ (2 * P.m.factorization q) * ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (q ^ (2 * P.m.factorization q)) ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    rw [← hfact]; exact (Nat.coprime_ordCompl hq_p hm2_ne).pow_left _
  have hσ_mul : σ 1 (P.m ^ 2) =
      σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    conv_lhs => rw [hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq, hσ_mul]; exact dvd_mul_right _ _

private theorem sigma_other_prime_dvd_index_c {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_c P).ne'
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

private theorem one_add_pred_mul_geom_sum_c {x : ℕ} (hx : 1 ≤ x) :
    ∀ t : ℕ, 1 + (x - 1) * ∑ j ∈ Finset.range t, x ^ j = x ^ t
  | 0 => by simp
  | t + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, one_add_pred_mul_geom_sum_c hx t, pow_succ']
    zify [hx]
    ring

private theorem prime_dvd_prod_iff_c {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_c {a M : ℕ} (hM : 0 < M)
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

/-- **Fermeture universelle des exposants composés `2 * e₀ + 1 = r * t` (`r, t ≥ 3`, dont `e₀ = 4`)
sous `JointRadicalBoundStmt` SEUL à `η = 1 / 6`** : dans les deux branches (`A ∣ d` via
`1 + (q₀ - 1) * A = q₀^r`, ou `B ∣ d` via `1 + (q₀^r - 1) * B = q₀^(r*t)`), `P.p` disparaît du
radical joint et l'on obtient directement `(radical P.index : ℝ) ≤ C ^ 2`. -/
theorem lock_c_composite_odd_exp_joint_radical_bound (hJ : JointRadicalBoundStmt) (k : ℕ) :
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
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).2
  have hrad_dvd_of_d : ∀ {p : ℕ}, p.Prime → p ∣ P.index → p ∣ radical P.index := fun hp hpd ↦ by
    unfold radical
    exact Finset.dvd_prod_of_mem (fun x ↦ x) (Nat.mem_primeFactors.mpr ⟨hp, hpd, (index_pos_c P).ne'⟩)
  have hprod_q : ∏ i : Fin k, q i = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hrad_pos : 0 < radical P.index := by
    unfold radical; exact Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors hx).pos
  have hq₀_p := hq_p i₀
  have hq₀_ge2 : 2 ≤ q i₀ := hq₀_p.two_le
  -- Factorisation `σ 1 (q₀ ^ (2 * e₀)) = A * B`
  set A : ℕ := σ 1 ((q i₀) ^ (r - 1))
  set B : ℕ := ∑ j ∈ Finset.range t, ((q i₀) ^ r) ^ j
  have hA_eq : 1 + (q i₀ - 1) * A = (q i₀) ^ r := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₀_p (r - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
  have hqr_ge2 : 2 ≤ (q i₀) ^ r := le_trans hq₀_ge2 (Nat.le_self_pow (by omega) _)
  have hB_eq : 1 + ((q i₀) ^ r - 1) * B = (q i₀) ^ (r * t) := by
    have h := one_add_pred_mul_geom_sum_c (x := (q i₀) ^ r) (by omega) t
    rwa [← pow_mul] at h
  have hA_pos : 0 < A := by
    by_contra h0; have : A = 0 := by omega
    rw [this, mul_zero, add_zero] at hA_eq; omega
  have hB_pos : 0 < B := by
    by_contra h0; have : B = 0 := by omega
    rw [this, mul_zero, add_zero] at hB_eq
    have : 2 ≤ (q i₀) ^ (r * t) := le_trans hq₀_ge2 (Nat.le_self_pow (by nlinarith) _)
    omega
  have hAB_eq : A * B = σ 1 ((q i₀) ^ (2 * e i₀)) := by
    have hσ_eq := one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e i₀)
    have h1 : (q i₀ - 1) * (A * B) = (q i₀) ^ (r * t) - 1 := by
      have hqr_sub : (q i₀) ^ r - 1 = (q i₀ - 1) * A := by omega
      calc
        (q i₀ - 1) * (A * B) = ((q i₀ - 1) * A) * B := by ring
        _ = ((q i₀) ^ r - 1) * B := by rw [hqr_sub]
        _ = (q i₀) ^ (r * t) - 1 := by omega
    have h2 : (q i₀ - 1) * σ 1 ((q i₀) ^ (2 * e i₀)) = (q i₀) ^ (r * t) - 1 := by
      rw [← hrt]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q i₀ - 1) (h1.trans h2.symm)
  -- `P.p ∣ A * B` ⇒ soit `A ∣ P.index` (si `P.p ∣ B`), soit `B ∣ P.index` (si `P.p ∣ A`)
  have hAB_dvd : A ∣ P.index ∨ B ∣ P.index := by
    have hσ_dvd_pd : σ 1 ((q i₀) ^ (2 * e i₀)) ∣ P.p * P.index := by
      have h := sigma_prime_pow_dvd_sigma_m_sq_c P (hq_m i₀)
      rwa [hα1, pow_one] at h
    rw [← hAB_eq] at hσ_dvd_pd hp_dvd
    rcases hσ_dvd_pd with ⟨rest, hrest⟩
    rcases P.hp_prime.dvd_mul.mp hp_dvd with ⟨a', ha'⟩ | ⟨b', hb'⟩
    · right
      have hmul : P.p * P.index = P.p * (B * (a' * rest)) := by rw [hrest, ha']; ring
      exact ⟨a' * rest, Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul⟩
    · left
      have hmul : P.p * P.index = P.p * (A * (b' * rest)) := by rw [hrest, hb']; ring
      exact ⟨b' * rest, Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul⟩
  -- Il suffit de prouver `(radical P.index : ℝ) ^ ((1 : ℝ) / 2) ≤ C`
  suffices hhalf : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) ≤ C by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hhalf 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    exact hsq
  have hσ_other : ∀ i : Fin k, i ≠ i₀ → σ 1 ((q i) ^ (2 * e i)) ∣ P.index := fun i hi ↦
    sigma_other_prime_dvd_index_c P hα1 (hq_m i₀) (hq_m i) (fun h ↦ hi (hq_inj h)) hp_dvd
  have hσ_pos : ∀ i : Fin k, 0 < σ 1 ((q i) ^ (2 * e i)) := fun i ↦ by
    rw [sigma_one_prime_pow (hq_p i)]
    exact Finset.sum_pos (fun j _ ↦ pow_pos (hq_p i).pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  rcases hAB_dvd with hA_dvd | hB_dvd
  · -- Cas 1 : `A ∣ P.index`, équation `1 + (q₀ - 1) * A = q₀ ^ r` à l'indice `i₀`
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
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (hσ_pos i),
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
        refine radical_le_of_prime_dvd_c hM_pos fun p hp hp_prod ↦ ?_
        obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_c Finset.univ _ hp).mp hp_prod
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
      have hc_real : ((radical P.index : ℝ) ^ 3) ≤ ∏ i : Fin k, (c i : ℝ) := by
        exact_mod_cast hc_ge
      exact Real.rpow_le_rpow (by positivity) hc_real (by norm_num)
    have hR : C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ) ≤
        C * (radical P.index : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrad_le) hC_pos.le
    exact le_of_mul_le_mul_right ((hL.trans hmain).trans hR) (pow_pos (Nat.cast_pos.mpr hrad_pos) 2)
  · -- Cas 2 : `B ∣ P.index`, équation `1 + (q₀^r - 1) * B = q₀^(r*t)` à l'indice `i₀`
    let a : Fin k → ℕ := fun _ ↦ 1
    let b : Fin k → ℕ := fun i ↦ if i = i₀ then ((q i₀) ^ r - 1) * B else (q i - 1) * σ 1 ((q i) ^ (2 * e i))
    let c : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
    have ht2 : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp only [a, b, c, ↓reduceIte]
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) hB_pos, hrt ▸ hB_eq, Nat.coprime_one_left _⟩
      · simp only [a, b, c, hi, ↓reduceIte]
        have hq2 := (hq_p i).two_le
        exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (hσ_pos i),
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
        refine radical_le_of_prime_dvd_c hM_pos fun p hp hp_prod ↦ ?_
        obtain ⟨i, -, hp_i⟩ := (prime_dvd_prod_iff_c Finset.univ _ hp).mp hp_prod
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

end

#print axioms lock_c_composite_odd_exp_joint_radical_bound
"""


SONDE_D = r"""module

public import Strategy.Proofs.LockCOmegaGeThreeDeep
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

private theorem seven_lt_K_of_effective_abc (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {N : ℕ} (hN5 : 5 ≤ N) :
    (7 : ℝ) < K (1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε_pos
  have habc := hbound 1 (2 * 3 ^ 7) (5 ^ 4 * 7) (by decide) (by decide) (by decide) (by decide)
  have hrad_le : radical (1 * (2 * 3 ^ 7) * (5 ^ 4 * 7)) ≤ 210 := by
    refine radical_le_of_primeFactors_dvd (by decide : 0 < 210) fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_d : r ∣ 2 * 3 ^ 7 * (5 ^ 4 * 7) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_d with h23 | h57
    · rcases hr_p.dvd_mul.mp h23 with h2 | h3
      · exact dvd_trans h2 (by decide)
      · exact dvd_trans (hr_p.dvd_of_dvd_pow h3) (by decide)
    · rcases hr_p.dvd_mul.mp h57 with h5 | h7
      · exact dvd_trans (hr_p.dvd_of_dvd_pow h5) (by decide)
      · exact dvd_trans h7 (by decide)
  have h4375 : (4375 : ℝ) < K (1 / (N : ℝ)) * (210 : ℝ) ^ ((6 : ℝ) / 5) := by
    have h1 : (radical (1 * (2 * 3 ^ 7) * (5 ^ 4 * 7)) : ℝ) ^ (1 + 1 / (N : ℝ)) ≤
        (210 : ℝ) ^ ((6 : ℝ) / 5) := by
      calc
        (radical (1 * (2 * 3 ^ 7) * (5 ^ 4 * 7)) : ℝ) ^ (1 + 1 / (N : ℝ))
            ≤ (210 : ℝ) ^ (1 + 1 / (N : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by positivity)
        _ ≤ (210 : ℝ) ^ ((6 : ℝ) / 5) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hle : 1 / (N : ℝ) ≤ 1 / 5 :=
                one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN5)
              linarith
    have hc_eq : ((5 ^ 4 * 7 : ℕ) : ℝ) = (4375 : ℝ) := by norm_num
    rw [hc_eq] at habc
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left h1 hK_pos.le)
  have h7_le : (7 : ℝ) * (210 : ℝ) ^ ((6 : ℝ) / 5) < (4375 : ℝ) := by
    have h5 : ((7 : ℝ) * (210 : ℝ) ^ ((6 : ℝ) / 5)) ^ 5 < (4375 : ℝ) ^ 5 := by
      rw [mul_pow, ← Real.rpow_natCast ((210 : ℝ) ^ _) 5, ← Real.rpow_mul (by norm_num),
        show ((6 : ℝ) / 5) * ((5 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h5
  exact lt_of_mul_lt_mul_right (lt_trans h7_le h4375) (by positivity)

/-- **Fermeture complète `ω(d) = 3, q₀ = q_max, e₀ = 3, g = 7` sous `EffectiveABC` seul** :
l'astuce `1 + 2 * 3 ^ 7 = 5 ^ 4 * 7` absorbe `g = 7 < K (1 / N) ≤ M_N` et `7 ∈ {q₁, q₂}` force
`s₁ < q₀` et `rad(d) < 7 * q₀ ^ 2 < M_N * q₀ ^ 2`, donnant `rad(d) < M₂₈ ^ 21 ∧ rad(d) < M₉₆ ^ 13`. -/
theorem alpha_one_omega_three_e0_three_g7_complete_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3) (hg7 : eulerGeneratorCofactor P q₀ = 7) :
    (radical P.index : ℝ) < (max (K (1 / 28)) 1) ^ 21 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 13 := by
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hcop_g_q₀ : Nat.Coprime (eulerGeneratorCofactor P q₀) q₀ := hstruct.2.2.2.1
  have hg_dvd_d : eulerGeneratorCofactor P q₀ ∣ P.index := hstruct.2.2.2.2.2.1
  rw [hg7] at hcop_g_q₀ hg_dvd_d
  have h7_mem : 7 ∈ P.index.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, hg_dvd_d, hd_pos.ne'⟩
  have h7_ne_q₀ : 7 ≠ q₀ := fun h ↦ by
    have h7p : Nat.Prime 7 := by decide
    exact h7p.not_dvd_one (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (h ▸ dvd_rfl))
  have h7_pair : 7 = q₁ ∨ 7 = q₂ := by
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h7_mem
    rcases h7_mem with h1 | h2 | h0
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h0 h7_ne_q₀
  -- Factorisation `P.s = s₁ * s₂` avec `s₂ := Nat.gcd P.s (q₀ * 7)` ⇒ `s₁ < q₀`
  set s₂ : ℕ := Nat.gcd P.s (q₀ * 7)
  set s₁ : ℕ := P.s / s₂
  have hs₂_dvd : s₂ ∣ P.s := Nat.gcd_dvd_left _ _
  have hs₂_pos : 0 < s₂ := Nat.gcd_pos_of_pos_left _ P.hs_pos
  have hs_eq : P.s = s₁ * s₂ := (Nat.div_mul_cancel hs₂_dvd).symm
  have hs₁_pos : 0 < s₁ := Nat.div_pos (Nat.le_of_dvd P.hs_pos hs₂_dvd) hs₂_pos
  have hs₂_sub : ∀ r ∈ s₂.primeFactors, r ∣ q₀ * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v := by
    intro r hr
    have hr_dvd : r ∣ q₀ * 7 := dvd_trans (Nat.dvd_of_mem_primeFactors hr) (Nat.gcd_dvd_right _ _)
    rw [hg7]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_dvd _) _
  have hs₁_sf : Squarefree s₁ := P.hs_squarefree.squarefree_of_dvd ⟨s₂, hs_eq⟩
  have hcop_s₁_q07 : Nat.Coprime s₁ (q₀ * 7) := by
    refine Nat.coprime_of_dvd fun r hr hr_s₁ hr_q07 ↦ ?_
    have hr_s₂ : r ∣ s₂ := Nat.dvd_gcd (dvd_trans hr_s₁ ⟨s₂, hs_eq⟩) hr_q07
    have hr2 : r * r ∣ P.s := by rw [hs_eq]; exact mul_dvd_mul hr_s₁ hr_s₂
    exact hr.not_isUnit (P.hs_squarefree r hr2)
  have hs₁_lt_q₀ : s₁ < q₀ := by
    -- Tous les facteurs premiers de `s₁` sont dans `{q₁, q₂, q₀} \ {q₀, 7}`, donc au plus 1 premier `< q₀`
    have hother : ∃ q_other : ℕ, q_other < q₀ ∧ ∀ r ∈ s₁.primeFactors, r = q_other := by
      rcases h7_pair with h71 | h72
      · refine ⟨q₂, hq₂₀, fun r hr ↦ ?_⟩
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_s₁ := Nat.dvd_of_mem_primeFactors hr
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, dvd_mul_of_dvd_left (dvd_trans hr_s₁ ⟨s₂, hs_eq⟩) (P.u ^ 2), hd_pos.ne'⟩
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with rfl | rfl | rfl
        · exfalso; exact hr_p.not_dvd_one (by
            rw [← hcop_s₁_q07.gcd_eq_one]; exact Nat.dvd_gcd hr_s₁ (by rw [← h71]; exact dvd_mul_left _ _))
        · rfl
        · exfalso; exact hr_p.not_dvd_one (by
            rw [← hcop_s₁_q07.gcd_eq_one]; exact Nat.dvd_gcd hr_s₁ (dvd_mul_right _ _))
      · refine ⟨q₁, lt_trans hq₁₂ hq₂₀, fun r hr ↦ ?_⟩
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_s₁ := Nat.dvd_of_mem_primeFactors hr
        have hr_d : r ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, dvd_mul_of_dvd_left (dvd_trans hr_s₁ ⟨s₂, hs_eq⟩) (P.u ^ 2), hd_pos.ne'⟩
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
        rcases hr_d with rfl | rfl | rfl
        · rfl
        · exfalso; exact hr_p.not_dvd_one (by
            rw [← hcop_s₁_q07.gcd_eq_one]; exact Nat.dvd_gcd hr_s₁ (by rw [← h72]; exact dvd_mul_left _ _))
        · exfalso; exact hr_p.not_dvd_one (by
            rw [← hcop_s₁_q07.gcd_eq_one]; exact Nat.dvd_gcd hr_s₁ (dvd_mul_right _ _))
    rcases hother with ⟨q_other, hqo_lt, hqo_all⟩
    have hs₁_eq : s₁ = ∏ r ∈ s₁.primeFactors, r := by
      have hprod := (Nat.prod_factorization_pow_eq_self hs₁_pos.ne').symm
      change s₁ = ∏ r ∈ s₁.factorization.support, r ^ s₁.factorization r at hprod
      rw [Nat.support_factorization] at hprod
      conv_lhs => rw [hprod]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_p := Nat.prime_of_mem_primeFactors hr
      have h1 : 1 ≤ s₁.factorization r :=
        (hr_p.dvd_iff_one_le_factorization hs₁_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      have hle1 : s₁.factorization r ≤ 1 := by
        by_contra h2
        have hr2 : r * r ∣ s₁ := by
          rw [← sq]; exact dvd_trans (pow_dvd_pow r (by omega)) (Nat.ordProj_dvd s₁ r)
        exact hr_p.not_isUnit (hs₁_sf r hr2)
      rw [show s₁.factorization r = 1 by omega, pow_one]
    have hsub : s₁.primeFactors ⊆ {q_other} := fun r hr ↦ Finset.mem_singleton.mpr (hqo_all r hr)
    rcases Finset.subset_singleton_iff.mp hsub with hempty | hsing
    · rw [hs₁_eq, hempty, Finset.prod_empty]; exact hq₀_p.one_lt
    · rw [hs₁_eq, hsing, Finset.prod_singleton]; exact hqo_lt
  have hrad_lt_7q02 : radical P.index < 7 * q₀ ^ 2 := by
    have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
      unfold radical
      rw [hpf_d,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton, mul_assoc]
    rw [hrad_eq]
    rcases h7_pair with h71 | h72
    · rw [← h71]
      have h1 : 7 * q₂ * q₀ < 7 * q₀ * q₀ :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq₂₀ (by decide)) hq₀_p.pos
      simpa only [sq, mul_assoc] using h1
    · rw [← h72]
      have h1 : q₁ * 7 * q₀ < q₀ * 7 * q₀ :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (lt_trans hq₁₂ hq₂₀) (by decide)) hq₀_p.pos
      calc
        q₁ * 7 * q₀ < q₀ * 7 * q₀ := h1
        _ = 7 * q₀ ^ 2 := by ring
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  -- Step générique pour `N ∈ {28, 96}`
  have hcore : ∀ (N E : ℕ), 14 ≤ N →
      1 + 2 * ((5 + 3 * (1 / (N : ℝ))) / (1 - 13 * (1 / (N : ℝ)))) ≤ (E : ℝ) →
      (radical P.index : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ E := by
    intro N E hN14 hE
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set ε : ℝ := 1 / (N : ℝ)
    have hε_pos : 0 < ε := one_div_pos.mpr hN_rpos
    have hN_ge14 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN14
    have hε_le : ε ≤ 1 / 14 := one_div_le_one_div_of_le (by norm_num) hN_ge14
    set M : ℝ := max (K ε) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hM_pos : (0 : ℝ) < M := by linarith
    have hKM : K ε ≤ M := le_max_left _ _
    have h7M : (7 : ℝ) < M := lt_of_lt_of_le (seven_lt_K_of_effective_abc K hABC (by omega)) hKM
    have h1 := (alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC).1
      n hodd hperf P hα1 q₀ hq₀ hp_dvd s₁ s₂ hs_eq hs₂_sub ε hε_pos
    rw [he3, hg7] at h1
    have hs₂_ge1 : (1 : ℝ) ≤ (s₂ : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hs₂_pos) (by linarith)
    have hq14 : (q₀ : ℝ) ^ 14 < M ^ 2 * (M ^ 3 * (q₀ : ℝ)) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) := by
      have hL : (q₀ : ℝ) ^ 14 ≤ (s₂ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (4 * 3 + 2) :=
        le_mul_of_one_le_left (by positivity) hs₂_ge1
      have hK2 : K ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hABC ε hε_pos).1.le hKM 2
      have h7s1 : ((7 ^ 3 * s₁ : ℕ) : ℝ) < M ^ 3 * (q₀ : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_lt_mul'' (pow_lt_pow_left₀ h7M (by norm_num) (by decide))
          (by exact_mod_cast hs₁_lt_q₀) (by positivity) (Nat.cast_nonneg _)
      have h7s1_rpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) h7s1 (by linarith : (0 : ℝ) < 1 + ε)
      have h12 : ((2 * 3 + 6 : ℕ) : ℝ) * (1 + ε) = 12 * (1 + ε) := by norm_num
      rw [h12] at h1
      calc
        (q₀ : ℝ) ^ 14 ≤ (s₂ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (4 * 3 + 2) := hL
        _ < K ε ^ 2 * ((7 ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) := h1
        _ ≤ M ^ 2 * ((7 ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity)
        _ < M ^ 2 * (M ^ 3 * (q₀ : ℝ)) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h7s1_rpow (by positivity)) (by positivity)
    rw [Real.mul_rpow (by positivity) hq₀_rpos.le, ← Real.rpow_natCast M 3,
      ← Real.rpow_mul hM_pos.le] at hq14
    have hnet_pos : 0 < 1 - 13 * ε := by linarith
    have hq_net : (q₀ : ℝ) ^ (1 - 13 * ε) < M ^ (5 + 3 * ε) := by
      have hL_eq : (q₀ : ℝ) ^ 14 = (q₀ : ℝ) ^ (1 - 13 * ε) * (q₀ : ℝ) ^ (13 * (1 + ε)) := by
        rw [← Real.rpow_add hq₀_rpos, ← Real.rpow_natCast (q₀ : ℝ) 14]; congr 1; ring
      have hR_eq : M ^ 2 * (M ^ ((3 : ℕ) * (1 + ε)) * (q₀ : ℝ) ^ (1 + ε)) *
          (q₀ : ℝ) ^ (12 * (1 + ε)) = M ^ (5 + 3 * ε) * (q₀ : ℝ) ^ (13 * (1 + ε)) := by
        have hM_c : M ^ 2 * M ^ ((3 : ℕ) * (1 + ε)) = M ^ (5 + 3 * ε) := by
          rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; congr 1; push_cast; ring
        have hq_c : (q₀ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) = (q₀ : ℝ) ^ (13 * (1 + ε)) := by
          rw [← Real.rpow_add hq₀_rpos]; congr 1; ring
        calc
          M ^ 2 * (M ^ ((3 : ℕ) * (1 + ε)) * (q₀ : ℝ) ^ (1 + ε)) * (q₀ : ℝ) ^ (12 * (1 + ε))
              = (M ^ 2 * M ^ ((3 : ℕ) * (1 + ε))) *
                  ((q₀ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε))) := by ring
          _ = M ^ (5 + 3 * ε) * (q₀ : ℝ) ^ (13 * (1 + ε)) := by rw [hM_c, hq_c]
      rw [hL_eq, hR_eq] at hq14
      exact lt_of_mul_lt_mul_right hq14 (by positivity)
    have hq0_lt : (q₀ : ℝ) < M ^ ((5 + 3 * ε) / (1 - 13 * ε)) := by
      have hinv := Real.rpow_lt_rpow (by positivity) hq_net (inv_pos.mpr hnet_pos)
      rw [← Real.rpow_mul hq₀_rpos.le, mul_inv_cancel₀ hnet_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hM_pos.le, ← div_eq_mul_inv] at hinv
      exact hinv
    have hrad_r : (radical P.index : ℝ) < M * (q₀ : ℝ) ^ 2 := by
      have h7q : (radical P.index : ℝ) < (7 : ℝ) * (q₀ : ℝ) ^ 2 := by exact_mod_cast hrad_lt_7q02
      exact lt_trans h7q (mul_lt_mul_of_pos_right h7M (by positivity))
    have hq0_sq : (q₀ : ℝ) ^ 2 < M ^ (2 * ((5 + 3 * ε) / (1 - 13 * ε))) := by
      have hsq := pow_lt_pow_left₀ hq0_lt hq₀_rpos.le (by decide : 2 ≠ 0)
      rw [← Real.rpow_natCast (M ^ _) 2, ← Real.rpow_mul hM_pos.le,
        mul_comm _ ((2 : ℕ) : ℝ), Nat.cast_ofNat] at hsq
      exact hsq
    have hprod : M * (q₀ : ℝ) ^ 2 < M ^ (1 + 2 * ((5 + 3 * ε) / (1 - 13 * ε))) := by
      have hmul := mul_lt_mul_of_pos_left hq0_sq hM_pos
      have hM_c : M * M ^ (2 * ((5 + 3 * ε) / (1 - 13 * ε))) =
          M ^ (1 + 2 * ((5 + 3 * ε) / (1 - 13 * ε))) := by
        conv_lhs => arg 1; rw [← Real.rpow_one M]
        rw [← Real.rpow_add hM_pos]
      rwa [hM_c] at hmul
    exact lt_of_lt_of_le (lt_trans hrad_r hprod) (by
      rw [← Real.rpow_natCast M E]
      exact Real.rpow_le_rpow_of_exponent_le hM1 hE)
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hcore 28 21 (by decide) (by norm_num)
  · simpa only [Nat.cast_ofNat] using hcore 96 13 (by decide) (by norm_num)

end

#print axioms alpha_one_omega_three_e0_three_g7_complete_abc
"""


SONDE_E = r"""module

public import Strategy.Proofs.LockCOmegaGeThreeTight
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

/-- Factorisation exacte `σ(q₀^8) = Φ₃(q₀) * Φ₉(q₀)` et fermeture *abc* directe du Cas A
(`P.p ∣ Φ₃(q₀) = q₀² + q₀ + 1`) pour tout `k = ω(d) ≤ 5` (dont `k = 3 : rad(d) < M₂₄ ^ 2`). -/
theorem e0_four_caseA_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n k : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hωk : omega P.index = k)
    (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (he4 : P.m.factorization q₀ = 4)
    (hp_phi3 : P.p ∣ q₀ ^ 2 + q₀ + 1)
    (hq₀_max : ∀ q ∈ P.index.primeFactors, q ≤ q₀) :
    σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) ∧
    (∀ ε : ℝ, 0 < ε → (q₀ : ℝ) ^ 9 < K ε * ((q₀ : ℝ) ^ (k + 3)) ^ (1 + ε)) ∧
    (k ≤ 5 → (q₀ : ℝ) ^ (216 - 25 * (k + 3)) < K (1 / 24) ^ 24) ∧
    (k = 3 → (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 2) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_ge2 : 2 ≤ q₀ := hq₀_p.two_le
  have hσ_fac : σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by
    rw [sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
    rw [he4, show 2 * 4 = 8 by decide, hσ_fac]
    exact dvd_mul_of_dvd_left hp_phi3 _
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hσ_eq_gp : σ 1 (q₀ ^ 8) = eulerGeneratorCofactor P q₀ * P.p := by
    have h := hstruct.2.1
    rw [he4, show 2 * 4 = 8 by decide, mul_comm] at h
    exact h.symm
  have hg_dvd_d : eulerGeneratorCofactor P q₀ ∣ P.index := hstruct.2.2.2.2.2.1
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hrad_le_qk : radical P.index ≤ q₀ ^ k := by
    unfold radical
    calc
      ∏ q ∈ P.index.primeFactors, q ≤ ∏ _q ∈ P.index.primeFactors, q₀ :=
        Finset.prod_le_prod fun q hq ↦ hq₀_max q hq
      _ = q₀ ^ P.index.primeFactors.card := Finset.prod_const q₀
      _ = q₀ ^ k := by rw [← hωk]; rfl
  have hp_le_phi3 : P.p ≤ q₀ ^ 2 + q₀ + 1 := Nat.le_of_dvd (by positivity) hp_phi3
  have hq₀_d : q₀ ∈ P.index.primeFactors := by
    -- `P.p ∣ σ(q₀^8)` et `P.α = 1` impliquent `q₀ ∈ d.primeFactors` (sinon `q₀^4 ∣ v` ⇒ `2 q₀^8 ≤ p+1`)
    by_contra hnot
    have hndvd : ¬ q₀ ∣ P.index := fun hd ↦ hnot (Nat.mem_primeFactors.mpr ⟨hq₀_p, hd, hd_pos.ne'⟩)
    have hq₀_m : q₀ ∣ P.m := Nat.dvd_of_mem_primeFactors hq₀
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hfs : P.s.factorization q₀ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hndvd (dvd_mul_of_dvd_left h _))
    have hfu : P.u.factorization q₀ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hndvd (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _))
    have hfm : P.m.factorization q₀ = P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
    have hfv : P.v.factorization q₀ = 4 := by omega
    have hq4_v : q₀ ^ 4 ∣ P.v := (hq₀_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr (by omega)
    have hq8_v2 : q₀ ^ 8 ≤ P.v ^ 2 := by
      have : (q₀ ^ 4) ^ 2 ≤ P.v ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hq4_v) 2
      simpa only [← pow_mul] using this
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        zero_add, add_comm] using h
    have h2q8 : 2 * q₀ ^ 8 ≤ P.p + 1 := by
      rw [hp1]
      have hs1 : 1 ≤ P.s := P.hs_pos
      calc
        2 * q₀ ^ 8 = 2 * 1 * q₀ ^ 8 := by ring
        _ ≤ 2 * P.s * P.v ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs1) hq8_v2
    have hq2_lt : q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 8 := by
      have h1 : q₀ ^ 3 ≤ q₀ ^ 8 := Nat.pow_le_pow_right hq₀_p.pos (by decide)
      nlinarith
    omega
  have hmain : ∀ ε : ℝ, 0 < ε → (q₀ : ℝ) ^ 9 < K ε * ((q₀ : ℝ) ^ (k + 3)) ^ (1 + ε) := by
    intro ε hε
    obtain ⟨hK_pos, hbound⟩ := hABC ε hε
    have hσ_pos : 0 < σ 1 (q₀ ^ 8) := by rw [hσ_fac]; positivity
    have heq : 1 + (q₀ - 1) * σ 1 (q₀ ^ 8) = q₀ ^ 9 := one_add_pred_mul_sigma_one_prime_pow hq₀_p 8
    have habc := hbound 1 ((q₀ - 1) * σ 1 (q₀ ^ 8)) (q₀ ^ 9)
      Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos) heq (Nat.coprime_one_left _)
    set R : ℕ := (q₀ - 1) * P.p * radical P.index
    have hrad_pos : 0 < radical P.index := by
      unfold radical; exact Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos
    have hR_pos : 0 < R := Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hrad_pos
    have hrad_dvd_of_d : ∀ {r : ℕ}, r.Prime → r ∣ P.index → r ∣ radical P.index := fun hr hrd ↦ by
      unfold radical
      exact Finset.dvd_prod_of_mem (fun x ↦ x) (Nat.mem_primeFactors.mpr ⟨hr, hrd, hd_pos.ne'⟩)
    have hrad_le : radical (1 * ((q₀ - 1) * σ 1 (q₀ ^ 8)) * q₀ ^ 9) ≤ R := by
      refine radical_le_of_primeFactors_dvd hR_pos fun r hr ↦ ?_
      have hr_p := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ ((q₀ - 1) * σ 1 (q₀ ^ 8)) * q₀ ^ 9 := by
        simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
      rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
      · rcases hr_p.dvd_mul.mp hrb with hr1 | hrσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 _) _
        · rw [hσ_eq_gp] at hrσ
          rcases hr_p.dvd_mul.mp hrσ with hrg | hrp
          · exact dvd_mul_of_dvd_right (hrad_dvd_of_d hr_p (dvd_trans hrg hg_dvd_d)) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrp _) _
      · exact dvd_mul_of_dvd_right (hrad_dvd_of_d hr_p (dvd_trans (hr_p.dvd_of_dvd_pow hrq)
          (Nat.dvd_of_mem_primeFactors hq₀_d))) _
    have hR_lt : R < q₀ ^ (k + 3) := by
      have h1 : (q₀ - 1) * P.p < q₀ ^ 3 := by
        have hmul : (q₀ - 1) * (q₀ ^ 2 + q₀ + 1) + 1 = q₀ ^ 3 := by
          zify [(by omega : 1 ≤ q₀)]; ring
        have hle := Nat.mul_le_mul_left (q₀ - 1) hp_le_phi3
        omega
      calc
        R = ((q₀ - 1) * P.p) * radical P.index := rfl
        _ < q₀ ^ 3 * q₀ ^ k := Nat.mul_lt_mul_of_lt_of_le' h1 hrad_le_qk hrad_pos
        _ = q₀ ^ (k + 3) := by rw [← pow_add, add_comm]
    have hrad_r : (radical (1 * ((q₀ - 1) * σ 1 (q₀ ^ 8)) * q₀ ^ 9) : ℝ) < (q₀ : ℝ) ^ (k + 3) := by
      exact_mod_cast lt_of_le_of_lt hrad_le hR_lt
    have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hrad_r (by linarith : (0 : ℝ) < 1 + ε)
    have hc_cast : ((q₀ ^ 9 : ℕ) : ℝ) = (q₀ : ℝ) ^ 9 := by push_cast; rfl
    rw [hc_cast] at habc
    exact lt_trans habc (mul_lt_mul_of_pos_left hrpow hK_pos)
  have hk5 : k ≤ 5 → (q₀ : ℝ) ^ (216 - 25 * (k + 3)) < K (1 / 24) ^ 24 := by
    intro hk_le
    have h := hmain (1 / 24) (by norm_num)
    have hpow24 := pow_lt_pow_left₀ h (by positivity) (by decide : 24 ≠ 0)
    have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    have hL : ((q₀ : ℝ) ^ 9) ^ 24 = (q₀ : ℝ) ^ (216 - 25 * (k + 3)) * (q₀ : ℝ) ^ (25 * (k + 3)) := by
      rw [← pow_mul, ← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    have hR : (K (1 / 24) * ((q₀ : ℝ) ^ (k + 3)) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
        K (1 / 24) ^ 24 * (q₀ : ℝ) ^ (25 * (k + 3)) := by
      rw [mul_pow, ← Real.rpow_natCast (((q₀ : ℝ) ^ (k + 3)) ^ _) 24,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (q₀ : ℝ) (k + 3),
        ← Real.rpow_mul hq₀_rpos.le]
      have hexp : ((k + 3 : ℕ) : ℝ) * ((1 + 1 / 24 : ℝ) * ((24 : ℕ) : ℝ)) =
          ((25 * (k + 3) : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [hL, hR] at hpow24
    exact lt_of_mul_lt_mul_right hpow24 (by positivity)
  have hk3 : k = 3 → (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 2 := by
    intro hk_eq
    have hq66 : (q₀ : ℝ) ^ 66 < K (1 / 24) ^ 24 := by
      have h := hk5 (by omega)
      rwa [hk_eq] at h
    set M : ℝ := max (K (1 / 24)) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    have hKM : K (1 / 24) ≤ M := le_max_left _ _
    have hq_lt_M : (q₀ : ℝ) ^ 66 < M ^ 24 :=
      lt_of_lt_of_le hq66 (pow_le_pow_left₀ hK24_pos.le hKM 24)
    have hrad_le_q3 : (radical P.index : ℝ) ≤ (q₀ : ℝ) ^ 3 := by
      rw [hk_eq] at hrad_le_qk; exact_mod_cast hrad_le_qk
    have hrad22 : (radical P.index : ℝ) ^ 22 < (M ^ 2) ^ 22 := by
      calc
        (radical P.index : ℝ) ^ 22 ≤ ((q₀ : ℝ) ^ 3) ^ 22 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_le_q3 22
        _ = (q₀ : ℝ) ^ 66 := by rw [← pow_mul]
        _ < M ^ 24 := hq_lt_M
        _ ≤ M ^ 44 := pow_le_pow_right₀ hM1 (by decide)
        _ = (M ^ 2) ^ 22 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 22 (by positivity) hrad22
  exact ⟨hσ_fac, hmain, hk5, hk3⟩

/-- **Cœur arithmétique 100 % `ℕ` du Cas B (`e₀ = 4, e₁ = 1`)** :
(1) Trichotomie : si tous les facteurs premiers de `q₁² + q₁ + 1` sont dans `{q₂, q₀}` avec
    `q₁ < q₂ < q₀`, alors `q₁² + q₁ + 1 ∈ {q₂, q₀}` ;
(2) Branche `q₀ = q₁² + q₁ + 1` avec `q₁ ∣ q₀² + q₀ + 1` et `supp(q₀² + q₀ + 1) ⊆ {q₁, q₂}` :
    impossible (`q₁ = 3, q₀ = 13, 183 = 3 * 61`, contredit `q₂ < q₀`). -/
theorem e0_four_caseB_e11_impossible
    {q₁ q₂ q₀ : ℕ} (hq₁ : q₁.Prime) (hq₁_odd : Odd q₁)
    (hq₂ : q₂.Prime) (hq₀ : q₀.Prime) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hsupp₁ : ∀ r : ℕ, r.Prime → r ∣ q₁ ^ 2 + q₁ + 1 → r = q₂ ∨ r = q₀) :
    (q₁ ^ 2 + q₁ + 1 = q₂ ∨ q₁ ^ 2 + q₁ + 1 = q₀) ∧
    (q₀ = q₁ ^ 2 + q₁ + 1 → q₁ ∣ q₀ ^ 2 + q₀ + 1 →
      (∀ r : ℕ, r.Prime → r ∣ q₀ ^ 2 + q₀ + 1 → r = q₁ ∨ r = q₂) → False) := by
  have htrich : q₁ ^ 2 + q₁ + 1 = q₂ ∨ q₁ ^ 2 + q₁ + 1 = q₀ := by
    have hne1 : q₁ ^ 2 + q₁ + 1 ≠ 1 := by have := hq₁.two_le; nlinarith
    set r := (q₁ ^ 2 + q₁ + 1).minFac
    have hr_p : r.Prime := Nat.minFac_prime hne1
    have hr_dvd : r ∣ q₁ ^ 2 + q₁ + 1 := Nat.minFac_dvd _
    have hr_pair : r = q₂ ∨ r = q₀ := hsupp₁ r hr_p hr_dvd
    have hq_div : (q₁ ^ 2 + q₁ + 1) / r = 1 := by
      by_contra hne
      set r' := ((q₁ ^ 2 + q₁ + 1) / r).minFac
      have hr'_p : r'.Prime := Nat.minFac_prime hne
      have hr'_dvd : r' ∣ q₁ ^ 2 + q₁ + 1 :=
        dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hr_dvd)
      have hr'_pair : r' = q₂ ∨ r' = q₀ := hsupp₁ r' hr'_p hr'_dvd
      have hr_gt : q₁ < r := by rcases hr_pair with rfl | rfl <;> omega
      have hr'_gt : q₁ < r' := by rcases hr'_pair with rfl | rfl <;> omega
      have hprod_le : r * r' ≤ q₁ ^ 2 + q₁ + 1 := by
        have h1 : r' ≤ (q₁ ^ 2 + q₁ + 1) / r :=
          Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by positivity) hr_dvd) hr_p.pos)
            (Nat.minFac_dvd _)
        calc
          r * r' ≤ r * ((q₁ ^ 2 + q₁ + 1) / r) := Nat.mul_le_mul_left r h1
          _ = q₁ ^ 2 + q₁ + 1 := Nat.mul_div_cancel' hr_dvd
      have hq1_pos : 1 ≤ q₁ := hq₁.one_le
      have hsq_le : (q₁ + 1) * (q₁ + 1) ≤ r * r' := Nat.mul_le_mul hr_gt hr'_gt
      nlinarith
    have hr_eq : r = q₁ ^ 2 + q₁ + 1 := by
      have := Nat.mul_div_cancel' hr_dvd
      rw [hq_div, mul_one] at this; exact this
    rcases hr_pair with rfl | rfl
    · exact Or.inl hr_eq.symm
    · exact Or.inr hr_eq.symm
  refine ⟨htrich, fun hq0_eq hq1_dvd hsupp0 ↦ ?_⟩
  have hid : q₀ ^ 2 + q₀ + 1 = q₁ * (q₁ ^ 3 + 2 * q₁ ^ 2 + 4 * q₁ + 3) + 3 := by
    rw [hq0_eq]; ring
  have hq1_dvd3 : q₁ ∣ 3 := by
    rw [hid] at hq1_dvd
    exact (Nat.dvd_add_right (dvd_mul_right q₁ _)).mp hq1_dvd
  have hq1_eq3 : q₁ = 3 := by
    have hle3 : q₁ ≤ 3 := Nat.le_of_dvd (by decide) hq1_dvd3
    have hge3 : 3 ≤ q₁ := by have := hq₁.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
    omega
  have hq0_eq13 : q₀ = 13 := by rw [hq0_eq, hq1_eq3]; decide
  have h61_dvd : 61 ∣ q₀ ^ 2 + q₀ + 1 := by rw [hq0_eq13]; decide
  have h61_pair : 61 = q₁ ∨ 61 = q₂ := hsupp0 61 (by decide) h61_dvd
  omega

end

#print axioms e0_four_caseA_abc
#print axioms e0_four_caseB_e11_impossible
"""


def main() -> None:
    t0 = time.monotonic()
    probes = [
        ("Sonde A — JRB → ABC & EffectiveABC", SONDE_A),
        ("Sonde B — drop_q0 Fin (k-1)", SONDE_B),
        ("Sonde C — 2e₀+1 = r*t composite JRB", SONDE_C),
        ("Sonde D — e₀=3, g=7 complete ABC", SONDE_D),
        ("Sonde E — e₀=4 Cas A + Cas B e₁=1 impossible", SONDE_E),
    ]
    results = []
    for name, code in probes:
        ok, dt, _, _ = run_lean_probe(name, code)
        results.append((name, ok, dt))

    print("\n" + "=" * 90)
    print(f"RÉSUMÉ 5 SONDES LEAN v4.37.0 (-DwarningAsError=true) — temps total : {time.monotonic() - t0:.2f}s")
    for name, ok, dt in results:
        print(f"  [{'OK' if ok else 'KO'}] {name:50s} ({dt:.2f}s)")
    print("=" * 90)
    sys.exit(0 if all(ok for _, ok, _ in results) else 1)


if __name__ == "__main__":
    main()
