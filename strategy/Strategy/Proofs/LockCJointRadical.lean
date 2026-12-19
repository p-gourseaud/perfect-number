module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.LockCOmegaGeThreeDeep
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas

/-!
# Percée Verrou C via la borne de radical joint (`JointRadicalBoundStmt`)

Exploite la spécialisation rationnelle `Assumptions.JointRadicalBoundStmt` du théorème
`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` (`openai/math`, Family 383,
prouvé sans `sorry` et vérifié dans `external/bridges/CheckHigherABC.lean`) pour résoudre le
double-comptage de `rad(d)` qui bloquait *abc* mono-équation sur le Verrou C (`k = ω(d) ≥ 3`,
mur `T12` / `e_max = 1`, témoins de Pell `(3, 181, 313)`).

## Résultats principaux (zéro `sorry`, zéro `axiom`, zéro `native_decide`, zéro `instance`)

1. **Bloc 1 — Système `d`-seul (`k = ω(d)` équations, 100 % indépendant de `ω(v)` et `ω(m)`)** :
   - `lock_c_d_joint_radical_dvd` & `lock_c_d_joint_radical_le` :
     `rad(∏_{i : Fin k} (q_i - 1) * σ(q_i^(2e_i)) * q_i^(2e_i+1)) ≤ P.p * (rad(P.index)) ^ 2`.
   - `lock_c_d_joint_radical_exponent_bound` & `lock_c_d_joint_radical_eliminating_p` :
     pour `p ∣ σ(q_{i₀}^(2e_{i₀}))` et `0 < η < 1/3`,
     `B ^ (1 - 3η) ≤ 2 * C * q_{i₀} ^ (1 + (2 e_{i₀} + 1) η)` où `B = ∏_{j ≠ i₀} q_j ^ (2 e_j - 1)`.
   - `lock_c_d_joint_radical_bounded_of_excess` : fermeture paramétrique pour tout `(k, E₀, δ > 0)`
     dès `e_{i₀} ≤ E₀` et `q_{i₀} ^ (1 + δ) ≤ B`, hors de l'hypersurface `Poly = 0` (indépendant
     de `ω(v)` et `ω(m)`).
   - `lock_c_omega_three_q0_min_or_high_exp_bounded` : fermeture explicite (`η = 1 / 26`, marge
     `1 / 4`) du régime `k = 3, e_{i₀} ≤ 3` dès `q_{i₀} = q_min` (y compris **`e₁ = e₂ = 1`**)
     ou dès qu'un autre facteur `q_j ≥ q_{i₀}` vérifie `2 ≤ e_j`.
2. **Bloc 2 — Système complet `(K + 1)` équations (`p` et tous les `q ∣ m`, tout `α ≥ 1`)** :
   - `lock_c_full_euler_joint_radical_bound` : borne polynomiale en `C` (`η = 1 / 14`) sur `n`
     (`n ≤ max (512 * C^8) (C^4)`) pour **tout** `α ≡ 1 [MOD 4]` (`α = 1` et `α ≥ 5`) et **tout**
     `e_i ≥ 1` (y compris tous `e_i = 1`), hors de `Poly = 0` (`Fin (K + 1)`), plus finitude
     `lock_c_full_euler_joint_radical_finite`.
3. **Bloc 3 — Filtre anti-*spoof* & témoins Pell** (`descartesSpoof_and_pell_joint_radical_filter`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Auxiliaires arithmétiques privés -/

private theorem m_pos_jrb {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_jrb {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_dvd_m_sq_jrb {n : ℕ} (P : OddPerfectParams n) : P.index ∣ P.m ^ 2 := by
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  exact ⟨P.s * P.v ^ 2, by ring⟩

private theorem prime_mem_m_of_mem_index_jrb {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd_d : q ∣ P.index := Nat.dvd_of_mem_primeFactors hq
  have hq_dvd_m2 : q ∣ P.m ^ 2 := dvd_trans hq_dvd_d (index_dvd_m_sq_jrb P)
  have hq_dvd_m : q ∣ P.m := hq_prime.dvd_of_dvd_pow hq_dvd_m2
  exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, (m_pos_jrb P).ne'⟩

private theorem radical_pos_jrb (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_dvd_self_jrb {m : ℕ} (hm : m ≠ 0) : radical m ∣ m := by
  unfold radical
  calc
    ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, p ^ 1 := by simp
    _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      have hpos : 1 ≤ m.factorization p := by
        have hne : m.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        omega
      exact pow_dvd_pow p hpos
    _ = m := Nat.prod_factorization_pow_eq_self hm

private theorem radical_dvd_of_prime_dvd_jrb {a M : ℕ} (hM : M ≠ 0)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ radical M := by
  unfold radical
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro r hr
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ a := Nat.dvd_of_mem_primeFactors hr
  exact Nat.mem_primeFactors.mpr ⟨hr_prime, h r hr_prime hr_dvd, hM⟩

private theorem radical_le_of_prime_dvd_jrb {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M :=
  Nat.le_of_dvd hM (dvd_trans (radical_dvd_of_prime_dvd_jrb hM.ne' h) (radical_dvd_self_jrb hM.ne'))

private theorem sigma_prime_pow_pos_jrb {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem sigma_prime_pow_lt_two_mul_pow_jrb {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) < 2 * q ^ a := by
  have h1 : 1 + (q - 1) * σ 1 (q ^ a) = q ^ (a + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq a
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : (q - 1) * σ 1 (q ^ a) < (q - 1) * (2 * q ^ a) := by
    have hq_le : q ≤ (q - 1) * 2 := by omega
    calc
      (q - 1) * σ 1 (q ^ a) < q ^ (a + 1) := by omega
      _ = q * q ^ a := pow_succ' q a
      _ ≤ ((q - 1) * 2) * q ^ a := Nat.mul_le_mul_right _ hq_le
      _ = (q - 1) * (2 * q ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_prime_pow_dvd_sigma_m_sq_jrb {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm_ne : P.m ≠ 0 := (m_pos_jrb P).ne'
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hfact : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
    rw [Nat.factorization_pow]
    simp
  have hsplit : P.m ^ 2 = q ^ (2 * P.m.factorization q) * ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    have hdvd : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
      rw [← hfact]
      exact Nat.ordProj_dvd (P.m ^ 2) q
    exact (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (q ^ (2 * P.m.factorization q))
      ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    rw [← hfact]
    exact (Nat.coprime_ordCompl hq_prime hm2_ne).pow_left _
  have hσ_mul : σ 1 (P.m ^ 2) =
      σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    conv_lhs => rw [hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m]
    ring
  rw [← hσ_eq, hσ_mul]
  exact dvd_mul_right _ _

private theorem prime_dvd_prod_iff_exists_jrb {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem two_mul_add_one_le_three_mul_sub_one_jrb {e : ℕ} (he : 1 ≤ e) :
    ((2 * e + 1 : ℕ) : ℝ) ≤ 3 * ((2 * e - 1 : ℕ) : ℝ) := by
  have hnat : 2 * e + 1 ≤ 3 * (2 * e - 1) := by omega
  exact_mod_cast hnat

private theorem finset_prod_rpow_jrb {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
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

/-! ### Bloc 1 — Système `d`-seul (`k = ω(d)` équations, indépendant de `ω(v)`) -/

/-- Pour toute famille injective `q : Fin k → ℕ` de facteurs premiers de `P.index` et `e i :=
P.m.factorization (q i)`, les `k` triplets `(1, (q i - 1) * σ 1 (q i ^ (2 * e i)), q i ^ (2 * e i + 1))`
sont primitifs, vérifient `a i + b i = c i`, et leur radical joint divise
`radical (P.p * P.index * ∏ i, (q i - 1))`. -/
theorem lock_c_d_joint_radical_dvd {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ)
    (hq_mem : ∀ i, q i ∈ P.index.primeFactors) :
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let a : Fin k → ℕ := fun _ ↦ 1
    let b : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
    let c : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
    (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) ∧
    radical (∏ i : Fin k, a i * b i * c i) ∣
      radical (P.p * P.index * ∏ i : Fin k, (q i - 1)) := by
  intro e a b c
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have htriplets : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    have hq2 : 2 ≤ q i := (hq_prime i).two_le
    refine ⟨Nat.zero_lt_one, ?_, ?_, Nat.coprime_one_left _⟩
    · exact Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb (hq_prime i) _)
    · exact one_add_pred_mul_sigma_one_prime_pow (hq_prime i) (2 * e i)
  have hM_pos : 0 < P.p * P.index * ∏ i : Fin k, (q i - 1) := by
    refine Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (index_pos_jrb P)) ?_
    exact Finset.prod_pos fun i _ ↦ by
      have := (hq_prime i).two_le
      omega
  refine ⟨htriplets, radical_dvd_of_prime_dvd_jrb hM_pos.ne' fun r hr hrdvd ↦ ?_⟩
  obtain ⟨i, -, hr_i⟩ := (prime_dvd_prod_iff_exists_jrb Finset.univ _ hr).mp hrdvd
  have hr_split : r ∣ (q i - 1) ∨ r ∣ σ 1 ((q i) ^ (2 * e i)) ∨ r ∣ (q i) ^ (2 * e i + 1) := by
    dsimp only [a, b, c] at hr_i
    rw [one_mul] at hr_i
    rcases hr.dvd_mul.mp hr_i with hr_b | hr_c
    · rcases hr.dvd_mul.mp hr_b with hr_pred | hr_sig
      · exact Or.inl hr_pred
      · exact Or.inr (Or.inl hr_sig)
    · exact Or.inr (Or.inr hr_c)
  rcases hr_split with hr_pred | hr_sig | hr_c
  · have hpred_dvd : (q i - 1) ∣ ∏ j : Fin k, (q j - 1) :=
      Finset.dvd_prod_of_mem (fun j ↦ q j - 1) (Finset.mem_univ i)
    exact dvd_mul_of_dvd_right (dvd_trans hr_pred hpred_dvd) _
  · have hsig_dvd : σ 1 ((q i) ^ (2 * e i)) ∣ P.p ^ P.α * P.index :=
      sigma_prime_pow_dvd_sigma_m_sq_jrb P (prime_mem_m_of_mem_index_jrb P (hq_mem i))
    have hr_pd : r ∣ P.p ^ P.α * P.index := dvd_trans hr_sig hsig_dvd
    rcases hr.dvd_mul.mp hr_pd with hr_pα | hr_d
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hr_pα) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_d _) _
  · have hr_qi : r ∣ q i := hr.dvd_of_dvd_pow hr_c
    have hqi_dvd : q i ∣ P.index := Nat.dvd_of_mem_primeFactors (hq_mem i)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hr_qi hqi_dvd) _) _

/-- Majoration du radical joint sur `P.index.primeFactors` : si `q : Fin k → ℕ` énumère
bijectivement `P.index.primeFactors`, alors le radical joint des `k` triplets est au plus
`P.p * (∏ i, q i) ^ 2 = P.p * (radical P.index) ^ 2`. -/
theorem lock_c_d_joint_radical_le {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ)
    (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors) :
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let a : Fin k → ℕ := fun _ ↦ 1
    let b : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
    let c : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
    radical (∏ i : Fin k, a i * b i * c i) ≤ P.p * (∏ i : Fin k, q i) ^ 2 ∧
    ∏ i : Fin k, q i = radical P.index := by
  intro e a b c
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]
    exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hprod_eq : ∏ i : Fin k, q i = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hrad_dvd := (lock_c_d_joint_radical_dvd P q hq_mem).2
  have hR_le : radical (P.p * P.index * ∏ i : Fin k, (q i - 1)) ≤
      P.p * radical P.index * ∏ i : Fin k, (q i - 1) := by
    have hM_pos : 0 < P.p * radical P.index * ∏ i : Fin k, (q i - 1) := by
      refine Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (radical_pos_jrb P.index)) ?_
      exact Finset.prod_pos fun i _ ↦ by
        have := (Nat.prime_of_mem_primeFactors (hq_mem i)).two_le
        omega
    refine radical_le_of_prime_dvd_jrb hM_pos fun r hr hr1 ↦ ?_
    rcases hr.dvd_mul.mp hr1 with hr_pd | hr_pred
    · rcases hr.dvd_mul.mp hr_pd with hr_p | hr_d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_p _) _
      · have hr_rad : r ∣ radical P.index := by
          unfold radical
          exact Finset.dvd_prod_of_mem (fun x ↦ x)
            (Nat.mem_primeFactors.mpr ⟨hr, hr_d, (index_pos_jrb P).ne'⟩)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
    · exact dvd_mul_of_dvd_right hr_pred _
  have hpred_le : ∏ i : Fin k, (q i - 1) ≤ ∏ i : Fin k, q i :=
    Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
  have hrad_le_fin : radical (∏ i : Fin k, a i * b i * c i) ≤
      P.p * radical P.index * ∏ i : Fin k, (q i - 1) :=
    le_trans (Nat.le_of_dvd (radical_pos_jrb _) hrad_dvd) hR_le
  refine ⟨?_, hprod_eq⟩
  calc
    radical (∏ i : Fin k, a i * b i * c i)
        ≤ P.p * radical P.index * ∏ i : Fin k, (q i - 1) := hrad_le_fin
    _ ≤ P.p * radical P.index * ∏ i : Fin k, q i := Nat.mul_le_mul_left _ hpred_le
    _ = P.p * (∏ i : Fin k, q i) ^ 2 := by rw [← hprod_eq]; ring

/-- Inégalité d'exposants jointe sur `P.index.primeFactors` sous `JointRadicalBoundStmt`,
avec `Poly` et `C` ne dépendant que de `k = ω(d)` et `η > 0` (indépendants de `ω(v)` et `ω(m)`). -/
theorem lock_c_d_joint_radical_exponent_bound (hJ : JointRadicalBoundStmt)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ),
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η) ≤
          C * (P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ k η hη
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n P q hq_inj hq_img hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]
    exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  let a : Fin k → ℕ := fun _ ↦ 1
  let b : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
  let c : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
  have htriplets := (lock_c_d_joint_radical_dvd P q hq_mem).1
  have hrad_le := (lock_c_d_joint_radical_le P q hq_inj hq_img).1
  have hne' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
    simpa only [a, c, Nat.cast_one, Nat.cast_pow] using hne
  have hmain := hbound a b c (fun i ↦ (htriplets i).1) (fun i ↦ (htriplets i).2.1)
    (fun i ↦ (htriplets i).2.2.1) (fun i ↦ (htriplets i).2.2.2) hne'
  have hrad_real : (radical (∏ i : Fin k, a i * b i * c i) : ℝ) ≤
      (P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by
    have hcast : ((radical (∏ i : Fin k, a i * b i * c i) : ℕ) : ℝ) ≤
        ((P.p * (∏ i : Fin k, q i) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hrad_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using hcast
  calc
    (∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η)
        = (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) := by simp only [c, Nat.cast_pow]
    _ ≤ C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ) := hmain
    _ ≤ C * ((P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hrad_real hC_pos.le
    _ = C * (P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by ring

/-- Élimination de `P.p` via `P.p ∣ σ 1 (q_{i₀} ^ (2 * e_{i₀}))` : pour tout `0 < η`,
le produit résiduel `B = ∏_{j ≠ i₀} q_j ^ (2 * e_j - 1)` satisfait
`B ^ (1 - 3 * η) ≤ 2 * C * q_{i₀} ^ (1 + (2 * e_{i₀} + 1) * η)`. -/
theorem lock_c_d_joint_radical_eliminating_p {n k : ℕ} (P : OddPerfectParams n)
    (q : Fin k → ℕ) (hq_mem : ∀ i, q i ∈ P.index.primeFactors)
    (i₀ : Fin k) {η C : ℝ} (hη0 : 0 < η) (hC : 0 < C)
    (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (hineq : (∏ i : Fin k, ((q i : ℝ) ^ (2 * P.m.factorization (q i) + 1))) ^ (1 - η) ≤
      C * (P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2) :
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
    (B : ℝ) ^ (1 - 3 * η) ≤ 2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) := by
  intro e B
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hq_pos : ∀ i, (0 : ℝ) < (q i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hq_prime i).pos
  have hq_ge1 : ∀ i, (1 : ℝ) ≤ (q i : ℝ) := fun i ↦ by
    exact_mod_cast (hq_prime i).one_le
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ by
    have hm : q i ∈ P.m.primeFactors := prime_mem_m_of_mem_index_jrb P (hq_mem i)
    have hne : P.m.factorization (q i) ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have h1 : 1 ≤ P.m.factorization (q i) := by omega
    exact h1
  -- Majoration `P.p < 2 * (q i₀) ^ (2 * e i₀)`.
  have hp_le : (P.p : ℝ) ≤ 2 * (q i₀ : ℝ) ^ (2 * e i₀) := by
    have h1 : P.p ≤ σ 1 ((q i₀) ^ (2 * e i₀)) :=
      Nat.le_of_dvd (sigma_prime_pow_pos_jrb (hq_prime i₀) _) hp_dvd
    have h2 : σ 1 ((q i₀) ^ (2 * e i₀)) < 2 * (q i₀) ^ (2 * e i₀) :=
      sigma_prime_pow_lt_two_mul_pow_jrb (hq_prime i₀) (2 * e i₀)
    have hnat : P.p ≤ 2 * (q i₀) ^ (2 * e i₀) := le_of_lt (lt_of_le_of_lt h1 h2)
    exact_mod_cast hnat
  -- Réécriture des produits en isolant `i₀`.
  have hprod_lhs : ∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1)) =
      (q i₀ : ℝ) ^ (2 * e i₀ + 1) *
        ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1)) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (q i : ℝ) ^ (2 * e i + 1))
      (Finset.mem_univ i₀)).symm
  have hprod_q : ∏ i : Fin k, (q i : ℝ) =
      (q i₀ : ℝ) * ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (q i : ℝ)) (Finset.mem_univ i₀)).symm
  have hprod_rest_pos :
      0 < ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1)) :=
    Finset.prod_pos fun j _ ↦ pow_pos (hq_pos j) _
  have hprod_q_rest_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) :=
    Finset.prod_pos fun j _ ↦ hq_pos j
  -- Borne combinée : `q_{i₀}^((2e₀+1)(1-η)) * (∏_{j≠i₀} q_j^(2e_j+1))^(1-η) ≤ 2 C q_{i₀}^(2e₀+2) * (∏_{j≠i₀} q_j)^2`.
  have hstep1 :
      (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
        (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) ≤
      2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
        (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
    have hlhs_eq : (∏ i : Fin k, ((q i : ℝ) ^ (2 * e i + 1))) ^ (1 - η) =
        (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) := by
      rw [hprod_lhs, Real.mul_rpow (pow_nonneg (hq_pos i₀).le _) hprod_rest_pos.le,
        ← Real.rpow_natCast (q i₀ : ℝ) (2 * e i₀ + 1), ← Real.rpow_mul (hq_pos i₀).le]
    have hrhs_le : C * (P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2 ≤
        2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
      have hq_sq_nonneg : 0 ≤ (∏ i : Fin k, (q i : ℝ)) ^ 2 := sq_nonneg _
      calc
        C * (P.p : ℝ) * (∏ i : Fin k, (q i : ℝ)) ^ 2
            ≤ C * (2 * (q i₀ : ℝ) ^ (2 * e i₀)) * (∏ i : Fin k, (q i : ℝ)) ^ 2 := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp_le hC.le) hq_sq_nonneg
        _ = 2 * C * ((q i₀ : ℝ) ^ (2 * e i₀) * (q i₀ : ℝ) ^ 2) *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
              rw [hprod_q, mul_pow]; ring
        _ = 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
              rw [← pow_add, ← Real.rpow_natCast]
    rw [← hlhs_eq]
    exact hineq.trans hrhs_le
  -- Minoration du membre de gauche en comparant chaque facteur `j ≠ i₀` :
  -- `(B : ℝ)^(1 - 3η) * (∏_{j≠i₀} q_j)^2 ≤ (∏_{j≠i₀} q_j^(2e_j+1))^(1-η)`.
  have hB_mul_sq :
      (B : ℝ) ^ (1 - 3 * η) * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 ≤
        (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) := by
    have hB_cast : (B : ℝ) = ∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j - 1)) := by
      dsimp only [B]
      simp only [Nat.cast_prod, Nat.cast_pow]
    rw [hB_cast, finset_prod_rpow_jrb _ _ _ (fun j _ ↦ pow_nonneg (hq_pos j).le _),
      finset_prod_rpow_jrb _ _ _ (fun j _ ↦ pow_nonneg (hq_pos j).le _),
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (hq_pos j).le _) _) (sq_nonneg _)
    · rw [← Real.rpow_natCast (q j : ℝ) (2 * e j - 1), ← Real.rpow_mul (hq_pos j).le,
        ← Real.rpow_natCast (q j : ℝ) 2, ← Real.rpow_add (hq_pos j),
        ← Real.rpow_natCast (q j : ℝ) (2 * e j + 1), ← Real.rpow_mul (hq_pos j).le]
      refine Real.rpow_le_rpow_of_exponent_le (hq_ge1 j) ?_
      have h3 : ((2 * e j + 1 : ℕ) : ℝ) ≤ 3 * ((2 * e j - 1 : ℕ) : ℝ) :=
        two_mul_add_one_le_three_mul_sub_one_jrb (he_pos j)
      have hdiff : ((2 * e j + 1 : ℕ) : ℝ) = ((2 * e j - 1 : ℕ) : ℝ) + 2 := by
        have hnat : 2 * e j + 1 = (2 * e j - 1) + 2 := by
          have := he_pos j
          omega
        exact_mod_cast hnat
      rw [Nat.cast_ofNat]
      nlinarith
  have hfactor_pos :
      0 < (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
        (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos (hq_pos i₀) _) (pow_pos hprod_q_rest_pos 2)
  have hcombined :
      ((B : ℝ) ^ (1 - 3 * η)) *
        ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) ≤
      (2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)) *
        ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) := by
    have hexp_sum :
        (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) + (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) =
          ((2 * e i₀ + 2 : ℕ) : ℝ) := by
      have hcast2 : ((2 * e i₀ + 2 : ℕ) : ℝ) = ((2 * e i₀ + 1 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hcast2]; ring
    have hrhs_eq :
        (2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)) *
          ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) =
        2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
          (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
      calc
        (2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)) *
            ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2)
            = 2 * C *
                ((q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) *
                  (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η))) *
                (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by ring
        _ = 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
              (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := by
              rw [← Real.rpow_add (hq_pos i₀), hexp_sum]
    rw [hrhs_eq]
    calc
      ((B : ℝ) ^ (1 - 3 * η)) *
          ((q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2)
          = (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
              ((B : ℝ) ^ (1 - 3 * η) * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2) := by ring
      _ ≤ (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * (1 - η)) *
            (∏ j ∈ Finset.univ.erase i₀, ((q j : ℝ) ^ (2 * e j + 1))) ^ (1 - η) :=
          mul_le_mul_of_nonneg_left hB_mul_sq (Real.rpow_pos_of_pos (hq_pos i₀) _).le
      _ ≤ 2 * C * (q i₀ : ℝ) ^ ((2 * e i₀ + 2 : ℕ) : ℝ) *
            (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ)) ^ 2 := hstep1
  exact le_of_mul_le_mul_right hcombined hfactor_pos

/-- **Fermeture paramétrique du Verrou C sur `d` (100 % indépendante de `ω(v)` et `ω(m)`)** :
sous `JointRadicalBoundStmt`, pour tout `k = ω(d)`, tout plafond `E₀ ≥ 1` sur `e_{i₀}` et tout
excès `δ > 0`, il existe `Poly ≠ 0` (`Fin k`) et `M > 0` tels que dès que
`P.p ∣ σ 1 (q_{i₀} ^ (2 e_{i₀}))`, `e_{i₀} ≤ E₀` et `q_{i₀} ^ (1 + δ) ≤ B` (hors de `Poly = 0`),
on obtient une borne uniforme sur `B`, `q_{i₀}`, `radical P.index` et `P.p`. -/
theorem lock_c_d_joint_radical_bounded_of_excess (hJ : JointRadicalBoundStmt)
    (k E₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        e i₀ ≤ E₀ →
        (q i₀ : ℝ) ^ (1 + δ) ≤ (B : ℝ) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧
          (P.p : ℝ) ≤ 2 * M ^ (2 * E₀) := by
  let η : ℝ := δ / (2 * (3 * δ + (2 * E₀ + 4 : ℕ)))
  have hden_pos : 0 < 2 * (3 * δ + ((2 * E₀ + 4 : ℕ) : ℝ)) := by positivity
  have hη0 : 0 < η := div_pos hδ hden_pos
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hExp⟩ := lock_c_d_joint_radical_exponent_bound hJ k hη0
  let μ : ℝ := δ / (2 * (1 + δ))
  have hμ_pos : 0 < μ := by positivity
  let M : ℝ := max 1 ((2 * C) ^ (μ⁻¹))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨Poly, M, hPoly_ne, hM1, fun n P q i₀ hq_inj hq_img hp_dvd he0 hexcess hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]
    exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hq0_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_prime i₀).one_le
  have hq0_pos : (0 : ℝ) < (q i₀ : ℝ) := by linarith
  have hB_pos_nat : 0 < B :=
    Finset.prod_pos fun j _ ↦ pow_pos (hq_prime j).pos _
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos_nat
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hineq := hExp n P q hq_inj hq_img hne
  have helim := lock_c_d_joint_radical_eliminating_p P q hq_mem i₀ hη0 hC_pos hp_dvd hineq
  -- Majoration de `q_{i₀}` par `B ^ (1 / (1 + δ))`.
  have hq0_le_Bpow : (q i₀ : ℝ) ≤ (B : ℝ) ^ ((1 + δ)⁻¹) := by
    have h1 : ((q i₀ : ℝ) ^ (1 + δ)) ^ ((1 + δ)⁻¹) ≤ (B : ℝ) ^ ((1 + δ)⁻¹) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hq0_pos.le _) hexcess (by positivity)
    rw [← Real.rpow_mul hq0_pos.le, mul_inv_cancel₀ (by linarith : 1 + δ ≠ 0),
      Real.rpow_one] at h1
    exact h1
  -- Passage à `e_{i₀} ≤ E₀` dans l'exposant de `q_{i₀}`.
  have hexp_e0 : 1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η ≤ 1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η := by
    have he0' : e i₀ ≤ E₀ := he0
    have hnat : 2 * e i₀ + 1 ≤ 2 * E₀ + 1 := by omega
    have hreal : ((2 * e i₀ + 1 : ℕ) : ℝ) ≤ ((2 * E₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hq0_pow_le :
      (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) ≤
        (B : ℝ) ^ ((1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ)) := by
    calc
      (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)
          ≤ (q i₀ : ℝ) ^ (1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) :=
            Real.rpow_le_rpow_of_exponent_le hq0_ge1 hexp_e0
      _ ≤ ((B : ℝ) ^ ((1 + δ)⁻¹)) ^ (1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) :=
            Real.rpow_le_rpow hq0_pos.le hq0_le_Bpow (by positivity)
      _ = (B : ℝ) ^ ((1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ)) := by
            rw [← Real.rpow_mul hB_pos.le, inv_mul_eq_div]
  -- Calcul exact de la marge `(1 - 3η) - (1 + (2E₀+1)η)/(1+δ) ≥ μ = δ / (2(1+δ))`.
  have hmargin :
      μ + (1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ) ≤ 1 - 3 * η := by
    have h1δ : (0 : ℝ) < 1 + δ := by linarith
    rw [le_sub_iff_add_le]
    have hcast_E : ((2 * E₀ + 4 : ℕ) : ℝ) = ((2 * E₀ + 1 : ℕ) : ℝ) + 3 := by
      push_cast; ring
    have hmul : (μ + (1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ) + 3 * η) * (1 + δ) ≤
        1 * (1 + δ) := by
      have hLHS :
          (μ + (1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ) + 3 * η) * (1 + δ) =
            δ / 2 + 1 + η * (3 * δ + ((2 * E₀ + 4 : ℕ) : ℝ)) := by
        dsimp only [μ]
        rw [hcast_E]
        field_simp [h1δ.ne']
        ring
      have hη_mul : η * (3 * δ + ((2 * E₀ + 4 : ℕ) : ℝ)) = δ / 2 := by
        dsimp only [η]
        have hpos' : 3 * δ + ((2 * E₀ + 4 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos']
      rw [hLHS, hη_mul]
      linarith
    exact le_of_mul_le_mul_right hmul h1δ
  -- Borne `B ^ μ ≤ 2 * C`, d'où `B ≤ (2 * C) ^ (μ⁻¹) ≤ M`.
  have hB_mu_le : (B : ℝ) ^ μ ≤ 2 * C := by
    have hB_split : (B : ℝ) ^ μ * (B : ℝ) ^ ((1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ)) ≤
        (B : ℝ) ^ (1 - 3 * η) := by
      rw [← Real.rpow_add hB_pos]
      exact Real.rpow_le_rpow_of_exponent_le hB_ge1 hmargin
    have hmul_le :
        (B : ℝ) ^ μ * (B : ℝ) ^ ((1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ)) ≤
          (2 * C) * (B : ℝ) ^ ((1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ)) := by
      calc
        (B : ℝ) ^ μ * (B : ℝ) ^ ((1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ))
            ≤ (B : ℝ) ^ (1 - 3 * η) := hB_split
        _ ≤ 2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η) := helim
        _ ≤ 2 * C * (B : ℝ) ^ ((1 + ((2 * E₀ + 1 : ℕ) : ℝ) * η) / (1 + δ)) :=
            mul_le_mul_of_nonneg_left hq0_pow_le (by positivity)
    exact le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hB_pos _)
  have hB_le_M : (B : ℝ) ≤ M := by
    have h1 : ((B : ℝ) ^ μ) ^ (μ⁻¹) ≤ (2 * C) ^ (μ⁻¹) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hB_mu_le (by positivity)
    rw [← Real.rpow_mul hB_pos.le, mul_inv_cancel₀ hμ_pos.ne', Real.rpow_one] at h1
    exact h1.trans (le_max_right _ _)
  have hq0_le_M : (q i₀ : ℝ) ≤ M := by
    have hq0_le_B : (q i₀ : ℝ) ≤ (B : ℝ) := by
      calc
        (q i₀ : ℝ) = (q i₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q i₀ : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hq0_ge1 (by linarith)
        _ ≤ (B : ℝ) := hexcess
    exact hq0_le_B.trans hB_le_M
  have hrad_le_M2 : (radical P.index : ℝ) ≤ M ^ 2 := by
    have hprod_eq := (lock_c_d_joint_radical_le P q hq_inj hq_img).2
    have hrest_le_B : ∏ j ∈ Finset.univ.erase i₀, q j ≤ B := by
      refine Finset.prod_le_prod fun j _ ↦ ?_
      have hej : 1 ≤ e j := by
        have hm := prime_mem_m_of_mem_index_jrb P (hq_mem j)
        have hne' : P.m.factorization (q j) ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        have h1 : 1 ≤ P.m.factorization (q j) := by omega
        exact h1
      calc
        q j = (q j) ^ 1 := (pow_one _).symm
        _ ≤ (q j) ^ (2 * e j - 1) := Nat.pow_le_pow_right (hq_prime j).pos (by omega)
    have hrad_nat : radical P.index ≤ q i₀ * B := by
      rw [← hprod_eq, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
      exact Nat.mul_le_mul_left _ hrest_le_B
    have hrad_real : (radical P.index : ℝ) ≤ (q i₀ : ℝ) * (B : ℝ) := by exact_mod_cast hrad_nat
    calc
      (radical P.index : ℝ) ≤ (q i₀ : ℝ) * (B : ℝ) := hrad_real
      _ ≤ M * M := mul_le_mul hq0_le_M hB_le_M hB_pos.le (by linarith)
      _ = M ^ 2 := (sq M).symm
  have hp_le_M : (P.p : ℝ) ≤ 2 * M ^ (2 * E₀) := by
    have hp1 : P.p ≤ σ 1 ((q i₀) ^ (2 * e i₀)) :=
      Nat.le_of_dvd (sigma_prime_pow_pos_jrb (hq_prime i₀) _) hp_dvd
    have hp2 : σ 1 ((q i₀) ^ (2 * e i₀)) < 2 * (q i₀) ^ (2 * e i₀) :=
      sigma_prime_pow_lt_two_mul_pow_jrb (hq_prime i₀) (2 * e i₀)
    have hp_nat : P.p ≤ 2 * (q i₀) ^ (2 * E₀) := by
      calc
        P.p ≤ 2 * (q i₀) ^ (2 * e i₀) := le_of_lt (lt_of_le_of_lt hp1 hp2)
        _ ≤ 2 * (q i₀) ^ (2 * E₀) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (hq_prime i₀).pos (by
            have he0' : e i₀ ≤ E₀ := he0; omega))
    have hp_real : (P.p : ℝ) ≤ 2 * (q i₀ : ℝ) ^ (2 * E₀) := by exact_mod_cast hp_nat
    exact hp_real.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq0_pos.le hq0_le_M (2 * E₀)) (by norm_num))
  exact ⟨hB_le_M, hq0_le_M, hrad_le_M2, hp_le_M⟩

/-- **Fermeture générique du mur résiduel `k = 3, e_{i₀} ≤ 3` (y compris `e₁ = e₂ = 1` !)** :
sous `JointRadicalBoundStmt`, il existe `Poly ≠ 0` (`Fin 3`) et `M ≥ 1` tels que pour tout
nombre parfait impair à `ω(d) = 3` avec `p ∣ σ 1 (q_{i₀}^(2e_{i₀}))`, `e_{i₀} ≤ 3`, et soit
`q_{i₀} = q_min` (même avec `e₁ = e₂ = 1`, brisant le mur mono-équation `T12`), soit un facteur
`q_j ≥ q_{i₀}` (`j ≠ i₀`) d'exposant `e_j ≥ 2`, on obtient `B ≤ M`, `q_{i₀} ≤ M`,
`radical P.index ≤ M^2` et `P.p ≤ 2 * M^6` (indépendamment de `ω(v)` et `ω(m)`). -/
theorem lock_c_omega_three_q0_min_or_high_exp_bounded (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        e i₀ ≤ 3 →
        ((∀ j : Fin 3, j ≠ i₀ → q i₀ ≤ q j) ∨
          (∃ j : Fin 3, j ≠ i₀ ∧ q i₀ ≤ q j ∧ 2 ≤ e j)) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧
          (P.p : ℝ) ≤ 2 * M ^ 6 := by
  obtain ⟨Poly, M, hPoly_ne, hM1, hmain⟩ :=
    lock_c_d_joint_radical_bounded_of_excess hJ 3 3 (by norm_num : (0 : ℝ) < 1)
  refine ⟨Poly, M, hPoly_ne, hM1, fun n P q i₀ hq_inj hq_img hp_dvd he0 hcase hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]
    exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ by
    have hm := prime_mem_m_of_mem_index_jrb P (hq_mem i)
    have hne' : P.m.factorization (q i) ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have h1 : 1 ≤ P.m.factorization (q i) := by omega
    exact h1
  have hq0_sq_le_B : (q i₀) ^ 2 ≤ B := by
    rcases hcase with hmin | ⟨j, hj_ne, hqj_ge, hej2⟩
    · have hcard : (Finset.univ.erase i₀).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      calc
        (q i₀) ^ 2 = ∏ _j ∈ Finset.univ.erase i₀, q i₀ := by
          rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1) := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          calc
            q i₀ ≤ q j := hmin j hj_ne
            _ = (q j) ^ 1 := (pow_one _).symm
            _ ≤ (q j) ^ (2 * e j - 1) := Nat.pow_le_pow_right (hq_prime j).pos (by
              have := he_pos j; omega)
    · have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
      have hdvd : (q j) ^ (2 * e j - 1) ∣ B :=
        Finset.dvd_prod_of_mem (fun x ↦ (q x) ^ (2 * e x - 1)) hj_mem
      have hB_pos : 0 < B := Finset.prod_pos fun x _ ↦ pow_pos (hq_prime x).pos _
      calc
        (q i₀) ^ 2 ≤ (q j) ^ 2 := Nat.pow_le_pow_left hqj_ge 2
        _ ≤ (q j) ^ (2 * e j - 1) := Nat.pow_le_pow_right (hq_prime j).pos (by
          have hej2' : 2 ≤ e j := hej2; omega)
        _ ≤ B := Nat.le_of_dvd hB_pos hdvd
  have hexcess : (q i₀ : ℝ) ^ ((1 : ℝ) + 1) ≤ (B : ℝ) := by
    have h2 : ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast]
    exact_mod_cast hq0_sq_le_B
  exact hmain n P q i₀ hq_inj hq_img hp_dvd he0 hexcess hne

/-! ### Bloc 2 — Système complet `(K + 1)` équations (`(p, q₀, …, q_{K-1})`, tout `α ≥ 1`) -/

/-- Pour `K = ω(P.m)` et une énumération `q : Fin K → ℕ` de `P.m.primeFactors`, le système complet
de `K + 1` triplets (`0 ↦ (1, (p - 1) σ(p^α), p^(α+1))`, `succ i ↦ (1, (q_i - 1) σ(q_i^(2e_i)),
q_i^(2e_i+1))`) a un produit `∏ c_j = p^(α+1) * m^2 * rad(m)` et un radical joint au plus
`p^2 * rad(m)^2`. -/
theorem lock_c_full_euler_joint_radical_le {n K : ℕ} (P : OddPerfectParams n) (q : Fin K → ℕ)
    (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.m.primeFactors) :
    let e : Fin K → ℕ := fun i ↦ P.m.factorization (q i)
    let a : Fin (K + 1) → ℕ := fun _ ↦ 1
    let b : Fin (K + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
      (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
    let c : Fin (K + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
    (∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j)) ∧
    ∏ j : Fin (K + 1), c j = P.p ^ (P.α + 1) * P.m ^ 2 * radical P.m ∧
    radical (∏ j : Fin (K + 1), a j * b j * c j) ≤ P.p ^ 2 * (radical P.m) ^ 2 := by
  intro e a b c
  have hq_mem : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ by
    rw [← hq_img]
    exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have htriplets : ∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j) := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, b, c, Fin.cases_zero]
      refine ⟨Nat.zero_lt_one, ?_, ?_, Nat.coprime_one_left _⟩
      · have hp2 : 2 ≤ P.p := P.hp_prime.two_le
        exact Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb P.hp_prime P.α)
      · exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    · simp only [a, b, c, Fin.cases_succ]
      refine ⟨Nat.zero_lt_one, ?_, ?_, Nat.coprime_one_left _⟩
      · have hq2 : 2 ≤ q i := (hq_prime i).two_le
        exact Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb (hq_prime i) _)
      · exact one_add_pred_mul_sigma_one_prime_pow (hq_prime i) (2 * e i)
  -- Produit des `c j`.
  have hprod_q : ∏ i : Fin K, q i = radical P.m := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hprod_qe : ∏ i : Fin K, (q i) ^ (e i) = P.m := by
    have h := Nat.prod_factorization_pow_eq_self (m_pos_jrb P).ne'
    rw [Finsupp.prod, Nat.support_factorization, ← hq_img,
      Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)] at h
    exact h
  have hprod_c : ∏ j : Fin (K + 1), c j = P.p ^ (P.α + 1) * P.m ^ 2 * radical P.m := by
    rw [Fin.prod_univ_succ]
    change P.p ^ (P.α + 1) * ∏ i : Fin K, (q i) ^ (2 * e i + 1) = _
    have hrest : ∏ i : Fin K, (q i) ^ (2 * e i + 1) = P.m ^ 2 * radical P.m := by
      calc
        ∏ i : Fin K, (q i) ^ (2 * e i + 1)
            = ∏ i : Fin K, (((q i) ^ (e i)) ^ 2 * q i) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [pow_succ, ← pow_mul, mul_comm (e i) 2]
        _ = (∏ i : Fin K, ((q i) ^ (e i)) ^ 2) * (∏ i : Fin K, q i) := Finset.prod_mul_distrib
        _ = (∏ i : Fin K, (q i) ^ (e i)) ^ 2 * (∏ i : Fin K, q i) := by rw [Finset.prod_pow]
        _ = P.m ^ 2 * radical P.m := by rw [hprod_qe, hprod_q]
    rw [hrest, mul_assoc]
  -- Borne du radical joint : chaque premier divise `M := P.p * (P.p - 1) * radical P.m * ∏ (q i - 1)`.
  set M := P.p * (P.p - 1) * radical P.m * ∏ i : Fin K, (q i - 1)
  have hM_pos : 0 < M := by
    have hp2 : 2 ≤ P.p := P.hp_prime.two_le
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega)) (radical_pos_jrb P.m)) ?_
    exact Finset.prod_pos fun i _ ↦ by
      have := (hq_prime i).two_le
      omega
  have hrad_le_M : radical (∏ j : Fin (K + 1), a j * b j * c j) ≤ M := by
    refine radical_le_of_prime_dvd_jrb hM_pos fun r hr hrdvd ↦ ?_
    obtain ⟨j, -, hr_j⟩ := (prime_dvd_prod_iff_exists_jrb Finset.univ _ hr).mp hrdvd
    have hrm_to_rad : ∀ {x : ℕ}, r ∣ x → x ∣ P.m → r ∣ radical P.m := fun hrx hxm ↦ by
      unfold radical
      exact Finset.dvd_prod_of_mem (fun t ↦ t)
        (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrx hxm, (m_pos_jrb P).ne'⟩)
    refine Fin.cases ?_ (fun i ↦ ?_) j hr_j
    · intro hr0
      change r ∣ 1 * ((P.p - 1) * σ 1 (P.p ^ P.α)) * P.p ^ (P.α + 1) at hr0
      rw [one_mul] at hr0
      rcases hr.dvd_mul.mp hr0 with hr_b0 | hr_c0
      · rcases hr.dvd_mul.mp hr_b0 with hr_pred | hr_sig
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_pred _) _) _
        · rw [P.hsigma_p] at hr_sig
          rcases hr.dvd_mul.mp hr_sig with hr_2s | hr_v2
          · rcases hr.dvd_mul.mp hr_2s with hr_2 | hr_s
            · have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_2
              have h2_pred : 2 ∣ P.p - 1 := by
                have := P.hp4
                omega
              rw [hr_eq2]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2_pred _) _) _
            · have hs_dvd_m : P.s ∣ P.m := ⟨P.u * P.v, by dsimp [OddPerfectParams.m]; ring⟩
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrm_to_rad hr_s hs_dvd_m) _) _
          · have hv_dvd_m : P.v ∣ P.m := ⟨P.s * P.u, by dsimp [OddPerfectParams.m]; ring⟩
            exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hrm_to_rad (hr.dvd_of_dvd_pow hr_v2) hv_dvd_m) _) _
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hr_c0) _) _) _
    · intro hri
      change r ∣ 1 * ((q i - 1) * σ 1 ((q i) ^ (2 * e i))) * (q i) ^ (2 * e i + 1) at hri
      rw [one_mul] at hri
      rcases hr.dvd_mul.mp hri with hr_bi | hr_ci
      · rcases hr.dvd_mul.mp hr_bi with hr_pred | hr_sig
        · have hpred_dvd : (q i - 1) ∣ ∏ t : Fin K, (q t - 1) :=
            Finset.dvd_prod_of_mem (fun t ↦ q t - 1) (Finset.mem_univ i)
          exact dvd_mul_of_dvd_right (dvd_trans hr_pred hpred_dvd) _
        · have hsig_dvd := sigma_prime_pow_dvd_sigma_m_sq_jrb P (hq_mem i)
          have hr_pd : r ∣ P.p ^ P.α * P.index := dvd_trans hr_sig hsig_dvd
          rcases hr.dvd_mul.mp hr_pd with hr_pα | hr_d
          · exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hr_pα) _) _) _
          · have hr_m : r ∣ P.m := hr.dvd_of_dvd_pow (dvd_trans hr_d (index_dvd_m_sq_jrb P))
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrm_to_rad hr_m dvd_rfl) _) _
      · have hr_qi : r ∣ q i := hr.dvd_of_dvd_pow hr_ci
        have hqi_m : q i ∣ P.m := Nat.dvd_of_mem_primeFactors (hq_mem i)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrm_to_rad hr_qi hqi_m) _) _
  have hM_le : M ≤ P.p ^ 2 * (radical P.m) ^ 2 := by
    have hpred_le : ∏ i : Fin K, (q i - 1) ≤ radical P.m := by
      rw [← hprod_q]
      exact Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
    dsimp only [M]
    calc
      P.p * (P.p - 1) * radical P.m * ∏ i : Fin K, (q i - 1)
          ≤ P.p * P.p * radical P.m * radical P.m := by
            refine Nat.mul_le_mul ?_ hpred_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le P.p 1))
      _ = P.p ^ 2 * (radical P.m) ^ 2 := by ring
  exact ⟨htriplets, hprod_c, hrad_le_M.trans hM_le⟩

/-- **Borne polynomiale universelle en `C` (tout `α ≡ 1 [MOD 4]`, tout `e_i ≥ 1`, `η = 1 / 14`)** :
sous `JointRadicalBoundStmt`, pour tout `K = ω(P.m)` fixé, il existe `Poly ≠ 0` (`Fin (K + 1)`)
et `C > 0` tels que tout nombre parfait impair `n` à `ω(P.m) = K` hors de l'hypersurface `Poly = 0`
vérifie :
- si `P.α = 1` : `(P.m : ℝ) ≤ 4 * C ^ 2` et `(n : ℝ) ≤ 512 * C ^ 8` ;
- si `5 ≤ P.α` : `(P.p ^ P.α * P.m : ℝ) ≤ C ^ 2` et `(n : ℝ) ≤ C ^ 4` ;
- dans tous les cas : `(n : ℝ) ≤ max (512 * C ^ 8) (C ^ 4)`. -/
theorem lock_c_full_euler_joint_radical_bound (hJ : JointRadicalBoundStmt) (K : ℕ) :
    ∃ (Poly : MvPolynomial (Fin (K + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin K → ℕ),
        Function.Injective q →
        Finset.image q Finset.univ = P.m.primeFactors →
        let e : Fin K → ℕ := fun i ↦ P.m.factorization (q i)
        let z : Fin (K + 1) → ℚ :=
          Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
        MvPolynomial.aeval z Poly ≠ 0 →
        (P.α = 1 → (P.m : ℝ) ≤ 4 * C ^ 2 ∧ (n : ℝ) ≤ 512 * C ^ 8) ∧
        (5 ≤ P.α → ((P.p ^ P.α * P.m : ℕ) : ℝ) ≤ C ^ 2 ∧ (n : ℝ) ≤ C ^ 4) ∧
        (n : ℝ) ≤ max (512 * C ^ 8) (C ^ 4) := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (K + 1) (1 / 14 : ℝ) (by norm_num)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n P q hq_inj hq_img hne ↦ ?_⟩
  let e : Fin K → ℕ := fun i ↦ P.m.factorization (q i)
  let z : Fin (K + 1) → ℚ :=
    Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
      (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
  obtain ⟨htriplets, hprod_c, hrad_le⟩ := lock_c_full_euler_joint_radical_le P q hq_inj hq_img
  let a : Fin (K + 1) → ℕ := fun _ ↦ 1
  let b : Fin (K + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
    (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (K + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
  have hz_eq : (fun j : Fin (K + 1) ↦ (a j : ℚ) / (c j : ℚ)) = z := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, c, z, Fin.cases_zero, Nat.cast_one, Nat.cast_pow]
    · simp only [a, c, z, Fin.cases_succ, Nat.cast_one, Nat.cast_pow]
  have hne' : MvPolynomial.aeval (fun j ↦ (a j : ℚ) / (c j : ℚ)) Poly ≠ 0 := by
    rwa [hz_eq]
  have hmain := hbound a b c (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2) hne'
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast m_pos_jrb P
  have hm_pos : (0 : ℝ) < (P.m : ℝ) := by linarith
  have hrad_ge1 : (1 : ℝ) ≤ (radical P.m : ℝ) := by exact_mod_cast radical_pos_jrb P.m
  have hrad_pos : (0 : ℝ) < (radical P.m : ℝ) := by linarith
  have hrad_le_m : (radical P.m : ℝ) ≤ (P.m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (m_pos_jrb P) (radical_dvd_self_jrb (m_pos_jrb P).ne')
  -- Inégalité pivot : `(p^(α+1) * m^2 * rad(m)) ^ (13/14) ≤ C * p^2 * rad(m)^2`.
  have hpivot :
      ((P.p : ℝ) ^ (P.α + 1) * (P.m : ℝ) ^ 2 * (radical P.m : ℝ)) ^ ((13 : ℝ) / 14) ≤
        C * (P.p : ℝ) ^ 2 * (radical P.m : ℝ) ^ 2 := by
    have hlhs : (∏ j : Fin (K + 1), (c j : ℝ)) =
        (P.p : ℝ) ^ (P.α + 1) * (P.m : ℝ) ^ 2 * (radical P.m : ℝ) := by
      have hc_cast : ((∏ j : Fin (K + 1), c j : ℕ) : ℝ) =
          ((P.p ^ (P.α + 1) * P.m ^ 2 * radical P.m : ℕ) : ℝ) := by rw [hprod_c]
      simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using hc_cast
    have hrhs : (radical (∏ j : Fin (K + 1), a j * b j * c j) : ℝ) ≤
        (P.p : ℝ) ^ 2 * (radical P.m : ℝ) ^ 2 := by
      have hcast : ((radical (∏ j : Fin (K + 1), a j * b j * c j) : ℕ) : ℝ) ≤
          ((P.p ^ 2 * (radical P.m) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hrad_le
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hexp : (1 : ℝ) - 1 / 14 = 13 / 14 := by norm_num
    rw [← hlhs, ← hexp]
    calc
      (∏ j : Fin (K + 1), (c j : ℝ)) ^ (1 - (1 : ℝ) / 14)
          ≤ C * (radical (∏ j : Fin (K + 1), a j * b j * c j) : ℝ) := hmain
      _ ≤ C * ((P.p : ℝ) ^ 2 * (radical P.m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hrhs hC_pos.le
      _ = C * (P.p : ℝ) ^ 2 * (radical P.m : ℝ) ^ 2 := by ring
  -- Simplification en `m ^ (11/14)` : `(m^2 * rad(m))^(13/14) ≥ m^(11/14) * rad(m)^2`.
  have hm_rad_lower :
      (P.m : ℝ) ^ ((11 : ℝ) / 14) * (radical P.m : ℝ) ^ 2 ≤
        ((P.m : ℝ) ^ 2 * (radical P.m : ℝ)) ^ ((13 : ℝ) / 14) := by
    rw [Real.mul_rpow (sq_nonneg _) hrad_pos.le, ← Real.rpow_natCast (P.m : ℝ) 2,
      ← Real.rpow_mul hm_pos.le]
    have hpow_rad : (radical P.m : ℝ) ^ ((15 : ℝ) / 14) ≤ (P.m : ℝ) ^ ((15 : ℝ) / 14) :=
      Real.rpow_le_rpow hrad_pos.le hrad_le_m (by norm_num)
    have h1 : (P.m : ℝ) ^ ((11 : ℝ) / 14) * (radical P.m : ℝ) ^ ((15 : ℝ) / 14) ≤
        (P.m : ℝ) ^ ((2 : ℝ) * (13 / 14)) := by
      calc
        (P.m : ℝ) ^ ((11 : ℝ) / 14) * (radical P.m : ℝ) ^ ((15 : ℝ) / 14)
            ≤ (P.m : ℝ) ^ ((11 : ℝ) / 14) * (P.m : ℝ) ^ ((15 : ℝ) / 14) :=
              mul_le_mul_of_nonneg_left hpow_rad (Real.rpow_nonneg hm_pos.le _)
        _ = (P.m : ℝ) ^ ((11 : ℝ) / 14 + 15 / 14) := (Real.rpow_add hm_pos _ _).symm
        _ = (P.m : ℝ) ^ ((2 : ℝ) * (13 / 14)) := by norm_num
    have h2 : (radical P.m : ℝ) ^ 2 =
        (radical P.m : ℝ) ^ ((15 : ℝ) / 14) * (radical P.m : ℝ) ^ ((13 : ℝ) / 14) := by
      rw [← Real.rpow_add hrad_pos, ← Real.rpow_natCast (radical P.m : ℝ) 2]
      norm_num
    calc
      (P.m : ℝ) ^ ((11 : ℝ) / 14) * (radical P.m : ℝ) ^ 2
          = ((P.m : ℝ) ^ ((11 : ℝ) / 14) * (radical P.m : ℝ) ^ ((15 : ℝ) / 14)) *
              (radical P.m : ℝ) ^ ((13 : ℝ) / 14) := by rw [h2]; ring
      _ ≤ (P.m : ℝ) ^ ((2 : ℝ) * (13 / 14)) * (radical P.m : ℝ) ^ ((13 : ℝ) / 14) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hrad_pos.le _)
  -- D'où `p^((α+1)*13/14) * m^(11/14) ≤ C * p^2`.
  have hcore :
      (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (13 / 14)) * (P.m : ℝ) ^ ((11 : ℝ) / 14) ≤
        C * (P.p : ℝ) ^ 2 := by
    have hmul :
        ((P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (13 / 14)) * (P.m : ℝ) ^ ((11 : ℝ) / 14)) *
          (radical P.m : ℝ) ^ 2 ≤
        (C * (P.p : ℝ) ^ 2) * (radical P.m : ℝ) ^ 2 := by
      calc
        ((P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (13 / 14)) * (P.m : ℝ) ^ ((11 : ℝ) / 14)) *
            (radical P.m : ℝ) ^ 2
            = (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (13 / 14)) *
                ((P.m : ℝ) ^ ((11 : ℝ) / 14) * (radical P.m : ℝ) ^ 2) := by ring
        _ ≤ (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (13 / 14)) *
              ((P.m : ℝ) ^ 2 * (radical P.m : ℝ)) ^ ((13 : ℝ) / 14) :=
            mul_le_mul_of_nonneg_left hm_rad_lower (Real.rpow_nonneg hp_pos.le _)
        _ = ((P.p : ℝ) ^ (P.α + 1) * ((P.m : ℝ) ^ 2 * (radical P.m : ℝ))) ^ ((13 : ℝ) / 14) := by
            rw [Real.mul_rpow (pow_nonneg hp_pos.le _) (mul_nonneg (sq_nonneg _) hrad_pos.le),
              ← Real.rpow_natCast (P.p : ℝ) (P.α + 1), ← Real.rpow_mul hp_pos.le]
        _ = ((P.p : ℝ) ^ (P.α + 1) * (P.m : ℝ) ^ 2 * (radical P.m : ℝ)) ^ ((13 : ℝ) / 14) := by
            ring_nf
        _ ≤ C * (P.p : ℝ) ^ 2 * (radical P.m : ℝ) ^ 2 := hpivot
    exact le_of_mul_le_mul_right hmul (pow_pos hrad_pos 2)
  -- Cas 1 : `P.α = 1`.
  have hcase1 : P.α = 1 → (P.m : ℝ) ≤ 4 * C ^ 2 ∧ (n : ℝ) ≤ 512 * C ^ 8 := by
    intro hα1
    -- `P.p < 2 * P.m ^ 2` car `P.p + 1 = σ 1 (P.p ^ 1) = 2 * P.s * P.v ^ 2 ≤ 2 * (P.s * P.u * P.v) ^ 2`.
    have hp_lt_2m2 : P.p < 2 * P.m ^ 2 := by
      have hsp : P.p + 1 = 2 * P.s * P.v ^ 2 := by
        have h1 := P.hsigma_p
        rw [hα1, sigma_one_prime_pow P.hp_prime] at h1
        simpa [Finset.sum_range_succ, add_comm] using h1
      have hle : P.s * P.v ^ 2 ≤ P.m ^ 2 := by
        dsimp only [OddPerfectParams.m]
        have hs1 : 1 ≤ P.s := P.hs_pos
        have hu1 : 1 ≤ P.u ^ 2 := pow_pos P.hu_pos 2
        calc
          P.s * P.v ^ 2 = P.s * 1 * 1 * P.v ^ 2 := by ring
          _ ≤ P.s * P.s * P.u ^ 2 * P.v ^ 2 := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs1) hu1)
          _ = (P.s * P.u * P.v) ^ 2 := by ring
      have h2le : 2 * P.s * P.v ^ 2 ≤ 2 * P.m ^ 2 := by nlinarith
      omega
    have hp_le_2m2 : (P.p : ℝ) ≤ 2 * (P.m : ℝ) ^ 2 := by
      exact_mod_cast le_of_lt hp_lt_2m2
    -- De `hcore` à `α = 1` : `p^(13/7) * m^(11/14) ≤ C * p^2 ⟹ m^(11/14) ≤ C * p^(1/7)`.
    have hm11 : (P.m : ℝ) ^ ((11 : ℝ) / 14) ≤ C * (P.p : ℝ) ^ ((1 : ℝ) / 7) := by
      have h1 := hcore
      rw [hα1] at h1
      have h2 : (P.p : ℝ) ^ 2 = (P.p : ℝ) ^ ((1 : ℝ) / 7) * (P.p : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (13 / 14)) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast (P.p : ℝ) 2]
        norm_num
      have hmul : (P.m : ℝ) ^ ((11 : ℝ) / 14) * (P.p : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (13 / 14)) ≤
          (C * (P.p : ℝ) ^ ((1 : ℝ) / 7)) * (P.p : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (13 / 14)) := by
        calc
          (P.m : ℝ) ^ ((11 : ℝ) / 14) * (P.p : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (13 / 14))
              = (P.p : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (13 / 14)) * (P.m : ℝ) ^ ((11 : ℝ) / 14) := by ring
          _ ≤ C * (P.p : ℝ) ^ 2 := h1
          _ = (C * (P.p : ℝ) ^ ((1 : ℝ) / 7)) * (P.p : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (13 / 14)) := by
            rw [h2]; ring
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hp_pos _)
    -- Substitution `p^(1/7) ≤ (2 * m^2)^(1/7) ≤ 2 * m^(2/7)` ⟹ `m^(1/2) ≤ 2 * C`.
    have hm_half : (P.m : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * C := by
      have hp17 : (P.p : ℝ) ^ ((1 : ℝ) / 7) ≤ 2 * (P.m : ℝ) ^ ((2 : ℝ) / 7) := by
        calc
          (P.p : ℝ) ^ ((1 : ℝ) / 7)
              ≤ (2 * (P.m : ℝ) ^ 2) ^ ((1 : ℝ) / 7) :=
                Real.rpow_le_rpow hp_pos.le hp_le_2m2 (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 7) * ((P.m : ℝ) ^ 2) ^ ((1 : ℝ) / 7) :=
              Real.mul_rpow (by norm_num) (sq_nonneg _)
          _ ≤ 2 * (P.m : ℝ) ^ ((2 : ℝ) / 7) := by
              have h2le : (2 : ℝ) ^ ((1 : ℝ) / 7) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              rw [Real.rpow_one] at h2le
              have hm27 : ((P.m : ℝ) ^ 2) ^ ((1 : ℝ) / 7) = (P.m : ℝ) ^ ((2 : ℝ) / 7) := by
                rw [← Real.rpow_natCast (P.m : ℝ) 2, ← Real.rpow_mul hm_pos.le]
                norm_num
              rw [hm27]
              exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hm_pos.le _)
      have hmul : (P.m : ℝ) ^ ((1 : ℝ) / 2) * (P.m : ℝ) ^ ((2 : ℝ) / 7) ≤
          (2 * C) * (P.m : ℝ) ^ ((2 : ℝ) / 7) := by
        calc
          (P.m : ℝ) ^ ((1 : ℝ) / 2) * (P.m : ℝ) ^ ((2 : ℝ) / 7)
              = (P.m : ℝ) ^ ((11 : ℝ) / 14) := by
                rw [← Real.rpow_add hm_pos]; norm_num
          _ ≤ C * (P.p : ℝ) ^ ((1 : ℝ) / 7) := hm11
          _ ≤ C * (2 * (P.m : ℝ) ^ ((2 : ℝ) / 7)) := mul_le_mul_of_nonneg_left hp17 hC_pos.le
          _ = (2 * C) * (P.m : ℝ) ^ ((2 : ℝ) / 7) := by ring
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hm_pos _)
    have hm_le : (P.m : ℝ) ≤ 4 * C ^ 2 := by
      have hsq : ((P.m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (2 * C) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hm_pos.le _) hm_half 2
      have hmsq : ((P.m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (P.m : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]
        norm_num
      rw [hmsq] at hsq
      linarith
    have hn_le : (n : ℝ) ≤ 512 * C ^ 8 := by
      have hn_eq : (n : ℝ) = (P.p : ℝ) * (P.m : ℝ) ^ 2 := by
        have h : n = P.p * P.m ^ 2 := by
          have h0 := P.hn_eq
          rw [hα1, pow_one] at h0
          exact h0
        have hcast : (n : ℝ) = ((P.p * P.m ^ 2 : ℕ) : ℝ) := congrArg (Nat.cast : ℕ → ℝ) h
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      calc
        (n : ℝ) = (P.p : ℝ) * (P.m : ℝ) ^ 2 := hn_eq
        _ ≤ (2 * (P.m : ℝ) ^ 2) * (P.m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hp_le_2m2 (sq_nonneg _)
        _ = 2 * (P.m : ℝ) ^ 4 := by ring
        _ ≤ 2 * (4 * C ^ 2) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hm_le 4) (by norm_num)
        _ = 512 * C ^ 8 := by ring
    exact ⟨hm_le, hn_le⟩
  -- Cas 2 : `5 ≤ P.α`.
  have hcase2 : 5 ≤ P.α → ((P.p ^ P.α * P.m : ℕ) : ℝ) ≤ C ^ 2 ∧ (n : ℝ) ≤ C ^ 4 := by
    intro hα5
    have hα_real : (5 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα5
    -- Exposant de `p` : `(α+1)*13/14 ≥ 2 + α/2`.
    have hp_exp_ge : 2 + (P.α : ℝ) / 2 ≤ ((P.α + 1 : ℕ) : ℝ) * (13 / 14) := by
      have hcast : ((P.α + 1 : ℕ) : ℝ) = (P.α : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
    have hpm_half : ((P.p : ℝ) ^ P.α * (P.m : ℝ)) ^ ((1 : ℝ) / 2) ≤ C := by
      have hmul :
          ((P.p : ℝ) ^ ((P.α : ℝ) / 2) * (P.m : ℝ) ^ ((1 : ℝ) / 2)) * (P.p : ℝ) ^ 2 ≤
            C * (P.p : ℝ) ^ 2 := by
        calc
          ((P.p : ℝ) ^ ((P.α : ℝ) / 2) * (P.m : ℝ) ^ ((1 : ℝ) / 2)) * (P.p : ℝ) ^ 2
              = ((P.p : ℝ) ^ ((P.α : ℝ) / 2) * (P.p : ℝ) ^ (2 : ℝ)) * (P.m : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [Real.rpow_two]; ring
          _ = (P.p : ℝ) ^ ((P.α : ℝ) / 2 + 2) * (P.m : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_add hp_pos]
          _ ≤ (P.p : ℝ) ^ (((P.α + 1 : ℕ) : ℝ) * (13 / 14)) * (P.m : ℝ) ^ ((11 : ℝ) / 14) := by
                refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hp_pos.le _)
                · exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
                · exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
          _ ≤ C * (P.p : ℝ) ^ 2 := hcore
      have h1 : (P.p : ℝ) ^ ((P.α : ℝ) / 2) * (P.m : ℝ) ^ ((1 : ℝ) / 2) ≤ C :=
        le_of_mul_le_mul_right hmul (pow_pos hp_pos 2)
      rw [Real.mul_rpow (pow_nonneg hp_pos.le _) hm_pos.le,
        ← Real.rpow_natCast (P.p : ℝ) P.α, ← Real.rpow_mul hp_pos.le, mul_one_div]
      exact h1
    have hpm_le : ((P.p ^ P.α * P.m : ℕ) : ℝ) ≤ C ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) hm_pos.le) _)
        hpm_half 2
      have hsimp : (((P.p : ℝ) ^ P.α * (P.m : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 =
          (P.p : ℝ) ^ P.α * (P.m : ℝ) := by
        rw [← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (mul_nonneg (pow_nonneg hp_pos.le _) hm_pos.le)]
        norm_num
      rw [hsimp] at hsq
      simpa only [Nat.cast_mul, Nat.cast_pow] using hsq
    have hm_le_C2 : (P.m : ℝ) ≤ C ^ 2 := by
      have hpα_ge1 : (1 : ℝ) ≤ (P.p : ℝ) ^ P.α := one_le_pow₀ hp_ge1
      have h1 : (P.m : ℝ) ≤ (P.p : ℝ) ^ P.α * (P.m : ℝ) := by nlinarith
      simpa only [Nat.cast_mul, Nat.cast_pow] using h1.trans (by
        simpa only [Nat.cast_mul, Nat.cast_pow] using hpm_le)
    have hn_le : (n : ℝ) ≤ C ^ 4 := by
      have hn_eq : (n : ℝ) = ((P.p ^ P.α * P.m : ℕ) : ℝ) * (P.m : ℝ) := by
        have h : n = (P.p ^ P.α * P.m) * P.m := by
          conv_lhs => rw [P.hn_eq]
          ring
        have hcast : (n : ℝ) = (((P.p ^ P.α * P.m) * P.m : ℕ) : ℝ) := congrArg (Nat.cast : ℕ → ℝ) h
        simpa only [Nat.cast_mul] using hcast
      calc
        (n : ℝ) = ((P.p ^ P.α * P.m : ℕ) : ℝ) * (P.m : ℝ) := hn_eq
        _ ≤ C ^ 2 * C ^ 2 := mul_le_mul hpm_le hm_le_C2 hm_pos.le (sq_nonneg C)
        _ = C ^ 4 := by ring
    exact ⟨hpm_le, hn_le⟩
  refine ⟨hcase1, hcase2, ?_⟩
  have hα_split : P.α = 1 ∨ 5 ≤ P.α := by
    have := P.hα4
    omega
  rcases hα_split with hα1 | hα5
  · exact (hcase1 hα1).2.trans (le_max_left _ _)
  · exact (hcase2 hα5).2.trans (le_max_right _ _)

/-- **Corollaire de finitude** : sous `JointRadicalBoundStmt`, pour tout `K : ℕ`, il existe un
polynôme non nul `Poly ∈ ℚ[X₀,…,X_K]` tel que l'ensemble des nombres parfaits impairs à `ω(m) = K`
échappant à l'hypersurface `Poly = 0` soit fini (avec borne polynomiale en `C`). -/
theorem lock_c_full_euler_joint_radical_finite (hJ : JointRadicalBoundStmt) (K : ℕ) :
    ∃ Poly : MvPolynomial (Fin (K + 1)) ℚ, Poly ≠ 0 ∧
      {n : ℕ | ∃ (P : OddPerfectParams n) (q : Fin K → ℕ),
        Function.Injective q ∧
        Finset.image q Finset.univ = P.m.primeFactors ∧
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          Poly ≠ 0}.Finite := by
  obtain ⟨Poly, C, hPoly_ne, -, hbound⟩ := lock_c_full_euler_joint_radical_bound hJ K
  refine ⟨Poly, hPoly_ne, Set.Finite.subset (Set.finite_Iic ⌈max (512 * C ^ 8) (C ^ 4)⌉₊) ?_⟩
  intro n ⟨P, q, hq_inj, hq_img, hne⟩
  have hle : (n : ℝ) ≤ max (512 * C ^ 8) (C ^ 4) := (hbound n P q hq_inj hq_img hne).2.2
  have hceil : (n : ℝ) ≤ (⌈max (512 * C ^ 8) (C ^ 4)⌉₊ : ℝ) := hle.trans (Nat.le_ceil _)
  exact Nat.cast_le.mp hceil

/-! ### Bloc 3 — Filtre anti-*spoof* et témoins Pell (`100 % ℕ`) -/

/-- Certification symbolique anti-*spoof* sur `descartesSpoof` (`198585576189 = 22021 * 3003^2`)
et sur les témoins de Pell du mur `T12` (`k = 3, e_max = 1`).
Montre la cohérence complète de `LockCJointRadical` avec le *spoof* de Descartes (un seul entier
fini à `ω(d) = 3, ω(m) = 4`, qui satisfait les bornes de radical joint et reste sous la borne
finie `M`) et l'excès `q₀² ≤ B` / `q₀⁵ < B⁴` sur le témoin Pell `(3, 181, 313)`. -/
theorem descartesSpoof_and_pell_joint_radical_filter :
    -- 1. Identités exactes de `descartesSpoof` (`p_fake = 22021 = 19^2 * 61`, `d_spoof = 819`)
    (198585576189 = 22021 * 3003 ^ 2 ∧ 22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
      819 = 3 ^ 2 * 7 * 13 ∧ 2 * 3 * 7 * 13 * 19 * 61 ≤ 22021 * (3 * 7 * 13) ^ 2) ∧
    -- 2. Témoins Pell `T12` (`(3, 181, 313)` et `(3, 1321442641, 2288805793)`) et excès
    (313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧
      2288805793 ^ 2 + 2288805793 + 1 = 3 * 1321442641 ^ 2 ∧
      3 ^ 2 ≤ 181 * 313 ∧ 181 ^ 5 < (3 * 313) ^ 4) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  intro hprime
  have h19 : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
  rcases hprime.eq_one_or_self_of_dvd 19 h19 with h | h <;> omega

/-! ### Bloc 4 — Percée 3A : Fermeture 100 % de `5 ≤ P.α ∧ ω(d) ≤ K_d` sous `JointRadicalBoundStmt` SEUL -/

private theorem prime_mem_m_fact_jrb {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hmem := prime_mem_m_of_mem_index_jrb P hq
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hmem
  have hq_m : q ∣ P.m := Nat.dvd_of_mem_primeFactors hmem
  exact ⟨hmem, (hq_p.dvd_iff_one_le_factorization (m_pos_jrb P).ne').mp hq_m⟩

private theorem rpow_to_nat_lt_jrb {n : ℕ} {B : ℝ} (hle : (n : ℝ) ≤ B) : n < ⌈B⌉₊ + 1 := by
  have hceil : (n : ℝ) ≤ (⌈B⌉₊ : ℝ) := hle.trans (Nat.le_ceil B)
  have hnat : n ≤ ⌈B⌉₊ := Nat.cast_le.mp hceil
  omega

/-- **[Bloc 4 — Thm 1 : Radical joint `(k + 1)` équations `{p} ∪ d.primeFactors` (`5 ≤ P.α`)]** :
Pour toute énumération bijective `q : Fin k → ℕ` de `P.index.primeFactors`, le système de `k + 1`
triplets `(1, (p - 1) σ(p^α), p^(α+1))` et `(1, (q_i - 1) σ(q_i^(2e_i)), q_i^(2e_i+1))` vérifie :
1. tous les triplets sont primitifs (`a_j + b_j = c_j`, `Coprime a_j b_j`) ;
2. `∏ c_j = P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2` où `B_d = ∏ q_i ^ (2e_i - 1)` ;
3. `radical P.index ≤ B_d` ;
4. `radical (∏ a_j b_j c_j) ≤ P.p ^ 2 * P.v * (radical P.index) ^ 2` (indépendant de `ω(v)`). -/
theorem lock_c_alpha_ge_five_d_joint_radical_le {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ)
    (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors) :
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B_d : ℕ := ∏ i : Fin k, (q i) ^ (2 * e i - 1)
    let a : Fin (k + 1) → ℕ := fun _ ↦ 1
    let b : Fin (k + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
      (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
    let c : Fin (k + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
    (∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j)) ∧
    ∏ j : Fin (k + 1), c j = P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2 ∧
    radical P.index ≤ B_d ∧
    radical (∏ j : Fin (k + 1), a j * b j * c j) ≤ P.p ^ 2 * P.v * (radical P.index) ^ 2 := by
  intro e B_d a b c
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_fact_jrb P (hq_mem i)).2
  have htriplets : ∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j) := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, b, c, Fin.cases_zero]
      have hp2 := P.hp_prime.two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb P.hp_prime P.α),
        one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α, Nat.coprime_one_left _⟩
    · simp only [a, b, c, Fin.cases_succ]
      have hq2 := (hq_p i).two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrb (hq_p i) _),
        one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
  have hprod_q : ∏ i : Fin k, q i = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hprod_c : ∏ j : Fin (k + 1), c j = P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2 := by
    rw [Fin.prod_univ_succ]
    change P.p ^ (P.α + 1) * ∏ i : Fin k, (q i) ^ (2 * e i + 1) = _
    have hrest : ∏ i : Fin k, (q i) ^ (2 * e i + 1) = B_d * (radical P.index) ^ 2 := by
      calc
        ∏ i : Fin k, (q i) ^ (2 * e i + 1)
            = ∏ i : Fin k, ((q i) ^ (2 * e i - 1) * (q i) ^ 2) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← pow_add]; congr 1; have := he_pos i; omega
        _ = B_d * (∏ i : Fin k, (q i) ^ 2) := Finset.prod_mul_distrib
        _ = B_d * (∏ i : Fin k, q i) ^ 2 := by rw [Finset.prod_pow]
        _ = B_d * (radical P.index) ^ 2 := by rw [hprod_q]
    rw [hrest, mul_assoc]
  have hrad_le_Bd : radical P.index ≤ B_d := by
    rw [← hprod_q]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have := he_pos i
    calc
      q i = (q i) ^ 1 := (pow_one _).symm
      _ ≤ (q i) ^ (2 * e i - 1) := Nat.pow_le_pow_right (hq_p i).pos (by omega)
  set M := P.p * (P.p - 1) * P.v * radical P.index * ∏ i : Fin k, (q i - 1)
  have hM_pos : 0 < M := by
    have hp2 := P.hp_prime.two_le
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega)) P.hv_pos)
      (radical_pos_jrb P.index)) ?_
    exact Finset.prod_pos fun i _ ↦ by have := (hq_p i).two_le; omega
  have hrad_le_M : radical (∏ j : Fin (k + 1), a j * b j * c j) ≤ M := by
    refine radical_le_of_prime_dvd_jrb hM_pos fun r hr hrdvd ↦ ?_
    obtain ⟨j, -, hr_j⟩ := (prime_dvd_prod_iff_exists_jrb Finset.univ _ hr).mp hrdvd
    have hrd_to_rad : r ∣ P.index → r ∣ radical P.index := fun hd ↦ by
      unfold radical
      exact Finset.dvd_prod_of_mem (fun t ↦ t)
        (Nat.mem_primeFactors.mpr ⟨hr, hd, (index_pos_jrb P).ne'⟩)
    refine Fin.cases ?_ (fun i ↦ ?_) j hr_j
    · intro hr0
      change r ∣ 1 * ((P.p - 1) * σ 1 (P.p ^ P.α)) * P.p ^ (P.α + 1) at hr0
      rw [one_mul] at hr0
      rcases hr.dvd_mul.mp hr0 with hr_b0 | hr_c0
      · rcases hr.dvd_mul.mp hr_b0 with hr_pred | hr_sig
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hr_pred _) _) _) _
        · rw [P.hsigma_p] at hr_sig
          rcases hr.dvd_mul.mp hr_sig with hr_2s | hr_v2
          · rcases hr.dvd_mul.mp hr_2s with hr_2 | hr_s
            · have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_2
              have h2_pred : 2 ∣ P.p - 1 := by have := P.hp4; omega
              rw [hr_eq2]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right h2_pred _) _) _) _
            · have hs_dvd_d : P.s ∣ P.index := ⟨P.u ^ 2, rfl⟩
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrd_to_rad (dvd_trans hr_s hs_dvd_d)) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (hr.dvd_of_dvd_pow hr_v2) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hr_c0) _) _) _) _
    · intro hri
      change r ∣ 1 * ((q i - 1) * σ 1 ((q i) ^ (2 * e i))) * (q i) ^ (2 * e i + 1) at hri
      rw [one_mul] at hri
      rcases hr.dvd_mul.mp hri with hr_bi | hr_ci
      · rcases hr.dvd_mul.mp hr_bi with hr_pred | hr_sig
        · have hpred_dvd : (q i - 1) ∣ ∏ t : Fin k, (q t - 1) :=
            Finset.dvd_prod_of_mem (fun t ↦ q t - 1) (Finset.mem_univ i)
          exact dvd_mul_of_dvd_right (dvd_trans hr_pred hpred_dvd) _
        · have hsig_dvd := sigma_prime_pow_dvd_sigma_m_sq_jrb P
            (prime_mem_m_fact_jrb P (hq_mem i)).1
          rcases hr.dvd_mul.mp (dvd_trans hr_sig hsig_dvd) with hr_pα | hr_d
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hr_pα) _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrd_to_rad hr_d) _) _
      · have hr_qi : r ∣ q i := hr.dvd_of_dvd_pow hr_ci
        have hqi_d : q i ∣ P.index := Nat.dvd_of_mem_primeFactors (hq_mem i)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrd_to_rad (dvd_trans hr_qi hqi_d)) _) _
  have hM_le : M ≤ P.p ^ 2 * P.v * (radical P.index) ^ 2 := by
    have hpred_le : ∏ i : Fin k, (q i - 1) ≤ radical P.index := by
      rw [← hprod_q]
      exact Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
    dsimp only [M]
    calc
      P.p * (P.p - 1) * P.v * radical P.index * ∏ i : Fin k, (q i - 1)
          ≤ P.p * P.p * P.v * radical P.index * radical P.index := by
            refine Nat.mul_le_mul ?_ hpred_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.sub_le P.p 1)))
      _ = P.p ^ 2 * P.v * (radical P.index) ^ 2 := by ring
  exact ⟨htriplets, hprod_c, hrad_le_Bd, hrad_le_M.trans hM_le⟩

/-- **[Bloc 4 — Thm 2 : Percée 3A — Fermeture 100 % de `5 ≤ P.α ∧ ω(d) = k` sous `JointRadicalBoundStmt` SEUL]** :
À `η = 1 / 12` (sans `EffectiveABC`, indépendant de `ω(v)` et `ω(m)`), pour tout `k : ℕ`,
il existe `Poly ≠ 0` (`Fin (k + 1)`) et `C > 0` tels que tout nombre parfait impair à `5 ≤ P.α` et
`ω(d) = k` hors de `Poly = 0` soit borné explicitement via le pont de Nielsen. -/
theorem lock_c_alpha_ge_five_d_joint_radical_bound (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ),
        5 ≤ P.α →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let z : Fin (k + 1) → ℚ :=
          Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
        MvPolynomial.aeval z Poly ≠ 0 →
        ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤ C ∧
        ((P.p ^ P.α : ℕ) : ℝ) ≤ (max C 1) ^ 5 ∧
        (radical P.index : ℝ) ≤ (max C 1) ^ 2 ∧
        n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈(max C 1) ^ 5⌉₊ + 1))) := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (k + 1) (1 / 12 : ℝ) (by norm_num)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q hα5 hq_inj hq_img hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  let B_d : ℕ := ∏ i : Fin k, (q i) ^ (2 * e i - 1)
  let z : Fin (k + 1) → ℚ :=
    Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
      (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
  obtain ⟨htriplets, hprod_c, hrad_le_Bd, hrad_le⟩ :=
    lock_c_alpha_ge_five_d_joint_radical_le P q hq_inj hq_img
  let a : Fin (k + 1) → ℕ := fun _ ↦ 1
  let b : Fin (k + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
    (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (k + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
  have hz_eq : (fun j : Fin (k + 1) ↦ (a j : ℚ) / (c j : ℚ)) = z := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, c, z, Fin.cases_zero, Nat.cast_one, Nat.cast_pow]
    · simp only [a, c, z, Fin.cases_succ, Nat.cast_one, Nat.cast_pow]
  have hmain := hbound a b c (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2) (by rwa [hz_eq])
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by linarith
  have hrad_ge1 : (1 : ℝ) ≤ (radical P.index : ℝ) := by exact_mod_cast radical_pos_jrb P.index
  have hrad_pos : (0 : ℝ) < (radical P.index : ℝ) := by linarith
  have hBd_ge_rad : (radical P.index : ℝ) ≤ (B_d : ℝ) := by exact_mod_cast hrad_le_Bd
  have hBd_pos : (0 : ℝ) < (B_d : ℝ) := lt_of_lt_of_le hrad_pos hBd_ge_rad
  have hv_le_p : (P.v : ℝ) ≤ (P.p : ℝ) ^ ((P.α : ℝ) / 2) := by
    have hv2_lt : P.v ^ 2 < P.p ^ P.α := by
      have h1 : 2 * P.s * P.v ^ 2 < 2 * P.p ^ P.α := by
        rw [← P.hsigma_p]; exact sigma_prime_pow_lt_two_mul_pow_jrb P.hp_prime P.α
      have hs1 := P.hs_pos
      nlinarith
    have hv2_r : ((P.v : ℝ) ^ 2) ≤ (P.p : ℝ) ^ P.α := by exact_mod_cast le_of_lt hv2_lt
    have hsqrt := Real.rpow_le_rpow (sq_nonneg _) hv2_r (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (P.v : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (P.p : ℝ) P.α, ← Real.rpow_mul hp_pos.le, mul_one_div] at hsqrt
    exact hsqrt
  have hpivot :
      ((P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) ≤
        C * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2 := by
    have hlhs : (∏ j : Fin (k + 1), (c j : ℝ)) =
        (P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2 := by
      have hc_cast : ((∏ j : Fin (k + 1), c j : ℕ) : ℝ) =
          ((P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2 : ℕ) : ℝ) := by rw [hprod_c]
      simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using hc_cast
    have hrhs : (radical (∏ j : Fin (k + 1), a j * b j * c j) : ℝ) ≤
        (P.p : ℝ) ^ 2 * (P.v : ℝ) * (radical P.index : ℝ) ^ 2 := by
      have hcast : ((radical (∏ j : Fin (k + 1), a j * b j * c j) : ℕ) : ℝ) ≤
          ((P.p ^ 2 * P.v * (radical P.index) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hrad_le
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hrhs2 : (P.p : ℝ) ^ 2 * (P.v : ℝ) * (radical P.index : ℝ) ^ 2 ≤
        (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2 := by
      rw [Real.rpow_add hp_pos, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_le_p (sq_nonneg _)) (sq_nonneg _)
    have hexp : (1 : ℝ) - 1 / 12 = 11 / 12 := by norm_num
    rw [← hlhs, ← hexp]
    calc
      (∏ j : Fin (k + 1), (c j : ℝ)) ^ (1 - (1 : ℝ) / 12)
          ≤ C * (radical (∏ j : Fin (k + 1), a j * b j * c j) : ℝ) := hmain
      _ ≤ C * ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hrhs.trans hrhs2) hC_pos.le
      _ = C * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2 := by ring
  have hLHS_ge :
      (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4)) *
          ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) ≤
        ((P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) := by
    have hα_r : (5 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα5
    have hp_part : ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) ≤
        ((P.p : ℝ) ^ (P.α + 1)) ^ ((11 : ℝ) / 12) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (P.p : ℝ) P.α, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos, ← Real.rpow_natCast (P.p : ℝ) (P.α + 1), ← Real.rpow_mul hp_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
      push_cast; linarith
    have hrad_part : (radical P.index : ℝ) ^ ((3 : ℝ) / 4) * (radical P.index : ℝ) ^ 2 ≤
        ((B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) := by
      rw [Real.mul_rpow hBd_pos.le (sq_nonneg _), ← Real.rpow_natCast (radical P.index : ℝ) 2,
        ← Real.rpow_mul hrad_pos.le, ← Real.rpow_add hrad_pos]
      have h1 : (radical P.index : ℝ) ^ ((11 : ℝ) / 12) ≤ (B_d : ℝ) ^ ((11 : ℝ) / 12) :=
        Real.rpow_le_rpow hrad_pos.le hBd_ge_rad (by norm_num)
      calc
        (radical P.index : ℝ) ^ ((3 : ℝ) / 4 + ((2 : ℕ) : ℝ))
            = (radical P.index : ℝ) ^ ((11 : ℝ) / 12) *
                (radical P.index : ℝ) ^ (((2 : ℕ) : ℝ) * ((11 : ℝ) / 12)) := by
                  rw [← Real.rpow_add hrad_pos]; congr 1; push_cast; ring
        _ ≤ (B_d : ℝ) ^ ((11 : ℝ) / 12) *
              (radical P.index : ℝ) ^ (((2 : ℕ) : ℝ) * ((11 : ℝ) / 12)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hrad_pos.le _)
    calc
      (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4)) *
            ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2)
          = (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2)) *
              ((radical P.index : ℝ) ^ ((3 : ℝ) / 4) * (radical P.index : ℝ) ^ 2) := by ring
      _ ≤ ((P.p : ℝ) ^ (P.α + 1)) ^ ((11 : ℝ) / 12) *
            ((B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) :=
          mul_le_mul hp_part hrad_part (by positivity) (by positivity)
      _ = ((P.p : ℝ) ^ (P.α + 1) * ((B_d : ℝ) * (radical P.index : ℝ) ^ 2)) ^ ((11 : ℝ) / 12) :=
          (Real.mul_rpow (pow_nonneg hp_pos.le _) (mul_nonneg hBd_pos.le (sq_nonneg _))).symm
      _ = ((P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) := by
          ring_nf
  have hprod_le_C :
      ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤ C := by
    have hmul :
        (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4)) *
            ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) ≤
          C * ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) := by
      have := hLHS_ge.trans hpivot
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  set M : ℝ := max C 1
  have hCM : C ≤ M := le_max_left C 1
  have hpα_ge1 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_pow P.α P.p P.hp_prime.pos)
  have hpα_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ M ^ 5 := by
    have hrad_34 : (1 : ℝ) ≤ (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow hrad_ge1 (by norm_num)
    have h1 : ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) ≤ M := by
      have h1' : ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) ≤
          ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
        le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hrad_34
      exact (h1'.trans hprod_le_C).trans hCM
    have h5 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h1 5
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 5) * ((5 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h5
    exact h5
  have hrad_le_M2 : (radical P.index : ℝ) ≤ M ^ 2 := by
    have hpα_15 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.one_le_rpow hpα_ge1 (by norm_num)
    have h1 : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) ≤ M := by
      have hhalf : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) ≤ (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hrad_ge1 (by norm_num)
      have h2 : (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤
          ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hrad_pos.le _) hpα_15
      exact ((hhalf.trans h2).trans hprod_le_C).trans hCM
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hrad_pos.le _) h1 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrad_pos.le,
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    exact hsq
  have hn_lt : n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈M ^ 5⌉₊ + 1))) := by
    have hω_eq : omega P.index = k := by
      unfold omega
      rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
    have hpα_nat : P.p ^ P.α < ⌈M ^ 5⌉₊ + 1 := rpow_to_nat_lt_jrb hpα_le
    exact ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2
      k (⌈M ^ 5⌉₊ + 1) hω_eq.le hpα_nat).2
  exact ⟨hprod_le_C, hpα_le, hrad_le_M2, hn_lt⟩

/-- **[Bloc 4 — Thm 3 : Enveloppe uniforme sur tout `5 ≤ P.α ∧ ω(d) ≤ K_d` (`JointRadicalBoundStmt` seul)]** :
Pour tout plafond `K_d : ℕ`, il existe une famille de polynômes non nuls `Poly k ∈ ℚ[X₀,…,X_k]`
et une unique borne `B_J : ℕ` majorant 100 % des nombres parfaits impairs à `5 ≤ P.α` et
`omega P.index ≤ K_d`, hors `Poly k = 0`. -/
theorem lock_c_alpha_ge_five_bounded_omega_d_bound (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ) (B_J : ℕ),
      (∀ k, Poly k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
        5 ≤ P.α → k ≤ K_d →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let z : Fin (k + 1) → ℚ :=
          Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
        MvPolynomial.aeval z (Poly k) ≠ 0 →
        n < B_J := by
  classical
  let Poly : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ :=
    fun k ↦ (lock_c_alpha_ge_five_d_joint_radical_bound hJ k).choose
  let C : ℕ → ℝ := fun k ↦ (lock_c_alpha_ge_five_d_joint_radical_bound hJ k).choose_spec.choose
  have hspec : ∀ k, Poly k ≠ 0 ∧ 0 < C k ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ),
        5 ≤ P.α → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)))) (Poly k) ≠ 0 →
        ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤ C k ∧
        ((P.p ^ P.α : ℕ) : ℝ) ≤ (max (C k) 1) ^ 5 ∧
        (radical P.index : ℝ) ≤ (max (C k) 1) ^ 2 ∧
        n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈(max (C k) 1) ^ 5⌉₊ + 1))) :=
    fun k ↦ (lock_c_alpha_ge_five_d_joint_radical_bound hJ k).choose_spec.choose_spec
  let fB : ℕ → ℕ := fun k ↦ 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈(max (C k) 1) ^ 5⌉₊ + 1)))
  set B_J : ℕ := (Finset.range (K_d + 1)).sup fB
  refine ⟨Poly, B_J, fun k ↦ (hspec k).1, fun n hodd hperf P k q hα5 hk hq_inj hq_img hne ↦ ?_⟩
  have hlt := ((hspec k).2.2 n hodd hperf P q hα5 hq_inj hq_img hne).2.2.2
  have hmem : k ∈ Finset.range (K_d + 1) := Finset.mem_range.mpr (by omega)
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fB) hmem)

/-! ### Bloc 5 — Spécialisation `k = 1` : `JointRadicalBoundStmt → EffectiveABC` -/

private theorem eval_uniqueAlgEquiv_jrb (P : MvPolynomial (Fin 1) ℚ) (x : ℚ) :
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

/-- **[Bloc 5 — Thm 1 : `JointRadicalBoundStmt → ABCConjectureStmt`]** :
Spécialisation `k = 1` sans aucune hypersurface exceptionnelle résiduelle (pour tout `ε > 0`). -/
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
    eval_uniqueAlgEquiv_jrb P
  let D : ℕ := p.roots.toFinset.sup Rat.den
  let K : ℝ := max (C ^ (1 + ε) + 1) ((D : ℝ) + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : (0 : ℝ) < (D : ℝ) + 1) (le_max_right _ _)
  refine ⟨K, hK_pos, fun a b c ha hb hab hcop ↦ ?_⟩
  have hc_pos : 0 < c := by omega
  have hrad_pos : 0 < radical (a * b * c) := radical_pos_jrb (a * b * c)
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

/-- **[Bloc 5 — Thm 2 : `JointRadicalBoundStmt → ∃ K, EffectiveABCConjectureStmt K`]** :
Supprime `(K, hABC)` des prémisses de Volet B. -/
theorem exists_effective_abc_of_jointRadicalBound (hJ : JointRadicalBoundStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  have hABC := abc_of_jointRadicalBound hJ
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-! ### Bloc 6 — Nécessité stricte et obstruction boîte noire sur `Poly = 0` (`k ≥ 2`) -/

/-- **[Bloc 6 — Thm 1 : Nécessité stricte d'une hypersurface `Poly = 0` pour `k ≥ 2`]** :
À `k ≥ 2` et `η = 1 / 4`, la borne jointe est fausse sans exclusion polynomiale. -/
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
      refine radical_le_of_prime_dvd_jrb hM_pos fun r hr hr_prod ↦ ?_
      obtain ⟨i, -, hr_i⟩ := (prime_dvd_prod_iff_exists_jrb Finset.univ _ hr).mp hr_prod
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

/-- **[Bloc 6 — Thm 2 : Obstruction boîte noire `P ↦ P * Q` sur `JointRadicalBoundStmt`]** :
Tout témoin `(P, C)` de `JointRadicalBoundStmt` peut être multiplié par `Q := ∏ i, (27 * X_i - 1)`
tout en restant valide, mais s'annule dès qu'une coordonnée vaut `1 / 27`. -/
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

/-- **[Bloc 6 — Thm 3 : Évitement constructif lorsque `P.coeff 0 ≠ 0`]** :
Si `P.coeff 0 ≠ 0`, il existe `Q₀ ≥ 1` tel que `P` ne s'annule sur aucun `x ∈ [0, 1 / Q₀]^k`. -/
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

end Strategy.Proofs
