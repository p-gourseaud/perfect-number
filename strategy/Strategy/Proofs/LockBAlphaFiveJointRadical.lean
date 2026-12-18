module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockBAlphaFiveAndPadicTight
public import Strategy.Proofs.LockCJointRadicalTight
public import Strategy.Proofs.EvenExponentsObstructions

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verrou B (`α = 5` & `5 ≤ α`) — Percée 3D (`JointRadicalBoundStmt`) & Candidat A complet (Volet A)

Formalisation intégrale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`,
zéro `instance` [`IMP-06`], strictement anti-`IMP-12`) des percées `T14a.1` sur l'ensemble des
préimages cyclotomiques du premier d'Euler
`eulerPreimages P := {q ∈ P.m.primeFactors | P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))}` :

- **Bloc 1 (`eulerPreimages_sum_factorization_and_card_bounds`,
  `eulerPreimages_joint_radical_dvd_and_bound`)** :
  structure exacte `∑ q ∈ S_p, v_p(σ(q^(2e_q))) = P.α`, `1 ≤ |S_p| ≤ P.α`, divisibilité du radical
  joint sur le `(r + 1)`-uplet primitif `{P.p} ∪ S_p`, et majoration `15 * 2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * P.m`.
- **Bloc 2 — Percée 3D (Volet B, `JointRadicalBoundStmt` SEUL à `η = 1 / 24`)** :
  - `lock_b_eulerPreimages_joint_radical_master` :
    `(30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < C ^ 48 * (P.m : ℝ) ^ 48` (indépendant de `ω(d)` !) ;
  - `lock_b_alpha_five_joint_radical_complete` : ferme **100 % de `P.α = 5 ∧ P.m < P.p ^ 5`**
    (supprimant intégralement `hResB_alpha5_J` en Volet B : **6 → 5 verrous résiduels !**) **ET**
    **100 % de `P.α = 5 ∧ P.m < P.p ^ 8`** (Verrou C1 à `α = 5`), sans `ω(d) ≤ K_d` ni `EffectiveABC` ;
  - `lock_b_alpha_ge_five_bounded_preimages_joint_radical_bound` : extension uniforme à tout `5 ≤ P.α`
    et `|S_p| ≤ K_p` pour `P.m < P.p ^ P.α` et `P.m ^ 5 < (P.p ^ P.α) ^ 8`.
- **Bloc 3 — Candidat A complet (Volet A, `EffectiveABC` seul à `ε = 1 / 24`, zéro `Poly = 0`)** :
  ferme **100 %** de `3 ≤ v_p(σ(q^(2e)))` (tous `e ≥ 1`, y compris `(a ∈ {3, 4}, e = 1)` via
  contradiction pure `ℕ` pour `q ∣ P.s * P.v` et `4 ^ 25 * P.p ^ 13 < K (1 / 24) ^ 48` pour
  `q ∣ P.u`), forçant `∀ q ∈ S_p, v_p ≤ 2`, **`3 ≤ |S_p| ≤ 5`**, `v_p = 2 → e ≤ 3` et
  `P.p % 3 = 2 → 2 ≤ e` dans la même enveloppe `hB_S` (sans augmenter `B`).
- **Bloc 4** : filtre anti-*spoof* `descartesSpoof` et témoins exacts (`p = 21, 25, 22021`, Pell `(181, 313)`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Définitions transparentes (`@[expose]`) et auxiliaires privés (`_lb3d`) -/

/-- Préimages cyclotomiques du premier d'Euler : ensemble `S_p` des premiers `q ∣ P.m` tels que
`P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))`. -/
@[expose] def eulerPreimages {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  P.m.primeFactors.filter (fun q ↦ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))

/-- Point canonique d'évaluation sur `Fin ((eulerPreimages P).card + 1) → ℚ` associé au
`(r + 1)`-uplet `{P.p} ∪ eulerPreimages P` (ordonné canoniquement par `Finset.orderEmbOfFin`). -/
@[expose] def eulerPreimagesPoint {n : ℕ} (P : OddPerfectParams n) :
    Fin ((eulerPreimages P).card + 1) → ℚ :=
  let emb := (eulerPreimages P).orderEmbOfFin rfl
  Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
    (fun i ↦ (1 : ℚ) / ((emb i : ℚ) ^ (2 * P.m.factorization (emb i) + 1)))

private theorem m_pos_lb3d {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_pp_pos_lb3d {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_of_dvd_odd_lb3d {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_dvd_prod_iff_lb3d {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem factorization_prod_apply_lb3d {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_empty]
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Nat.factorization_mul ha0 hprod0, add_apply,
      Finset.sum_insert ha, ih hs0]

private theorem sigma_prod_coprime_lb3d {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j))) :
    σ 1 (∏ i ∈ s, f i) = ∏ i ∈ s, σ 1 (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, ArithmeticFunction.isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hcop_s : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)) :=
      fun i hi j hj hij ↦ hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    rw [Finset.prod_insert ha,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a,
      Finset.prod_insert ha, ih hcop_s]

private theorem sigma_m_sq_eq_prod_lb3d {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm_ne : P.m ≠ 0 := (m_pos_lb3d P).ne'
  have hm2 : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
    have hm_self : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m := by
      have h := Nat.prod_factorization_pow_eq_self hm_ne
      simpa only [Finsupp.prod, Nat.support_factorization] using h
    calc
      P.m ^ 2 = (∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q) ^ 2 := by rw [hm_self]
      _ = ∏ q ∈ P.m.primeFactors, (q ^ P.m.factorization q) ^ 2 := (Finset.prod_pow _ 2 _).symm
      _ = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [← pow_mul, mul_comm]
  rw [hm2]
  refine sigma_prod_coprime_lb3d P.m.primeFactors (fun q ↦ q ^ (2 * P.m.factorization q)) ?_
  intro q₁ hq₁ q₂ hq₂ hne
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁)
    (Nat.prime_of_mem_primeFactors hq₂)).mpr hne).pow_left _).pow_right _

private theorem sigma_prime_pow_dvd_sigma_m_sq_lb3d {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq, sigma_m_sq_eq_prod_lb3d P]
  exact Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq

private theorem radical_dvd_of_prime_dvd_lb3d {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 := by
          exact Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
          have hne : M.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
          exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact dvd_trans hdvd hself

private theorem two_mul_sigma_le_three_mul_pow_lb3d {q e : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    2 * σ 1 (q ^ (2 * e)) ≤ 3 * q ^ (2 * e) := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hmul : (q - 1) * (2 * σ 1 (q ^ (2 * e))) ≤ (q - 1) * (3 * q ^ (2 * e)) := by
    have hL : (q - 1) * (2 * σ 1 (q ^ (2 * e))) = 2 * (q ^ (2 * e + 1) - 1) := by
      have : (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) - 1 := by omega
      calc
        (q - 1) * (2 * σ 1 (q ^ (2 * e))) = 2 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ = 2 * (q ^ (2 * e + 1) - 1) := by rw [this]
    rw [hL, pow_succ]
    have h2q : 2 * q ≤ 3 * (q - 1) := by omega
    calc
      2 * (q ^ (2 * e) * q - 1) ≤ 2 * (q ^ (2 * e) * q) := Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)
      _ = q ^ (2 * e) * (2 * q) := by ring
      _ ≤ q ^ (2 * e) * (3 * (q - 1)) := Nat.mul_le_mul_left _ h2q
      _ = (q - 1) * (3 * q ^ (2 * e)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-! ### Bloc 1 — Structure exacte de `S_p = eulerPreimages P` & radical joint `{P.p} ∪ S_p` -/

/-- **[Bloc 1 — Thm 1 : Structure exacte des préimages d'Euler `S_p`]** :
La somme des valuations `P.p`-adiques sur `eulerPreimages P` vaut exactement `P.α`, d'où
`1 ≤ (eulerPreimages P).card ≤ P.α` et `P.p ^ P.α ∣ ∏ q ∈ eulerPreimages P, σ 1 (q ^ (2 * e_q))`. -/
theorem eulerPreimages_sum_factorization_and_card_bounds {n : ℕ} (P : OddPerfectParams n) :
    (∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = P.α ∧
    1 ≤ (eulerPreimages P).card ∧
    (eulerPreimages P).card ≤ P.α ∧
    P.p ^ P.α ∣ ∏ q ∈ eulerPreimages P, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hcop_pd : Nat.Coprime P.p P.index := by
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 :=
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    exact (P.hcop.pow_right 2).coprime_dvd_right hd_dvd_m2
  have hfact_lhs : (σ 1 (P.m ^ 2)).factorization P.p = P.α := by
    rw [hσ_eq, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) hd_pos.ne', add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_same]
    have hndvd : ¬ P.p ∣ P.index := P.hp_prime.coprime_iff_not_dvd.mp hcop_pd
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have hsum_all :
      (∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = P.α := by
    rw [← hfact_lhs, sigma_m_sq_eq_prod_lb3d P]
    exact (factorization_prod_apply_lb3d P.m.primeFactors
      (fun q ↦ σ 1 (q ^ (2 * P.m.factorization q)))
      (fun q hq ↦ (sigma_pp_pos_lb3d (Nat.prime_of_mem_primeFactors hq) _).ne') P.p).symm
  have hsum_eq :
      (∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = P.α := by
    rw [← hsum_all]
    unfold eulerPreimages
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hq_not ↦ ?_
    have hndvd : ¬ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
      intro hd
      exact hq_not (Finset.mem_filter.mpr ⟨hq, hd⟩)
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  have hge1_mem : ∀ q ∈ eulerPreimages P,
      1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    intro q hq
    have hmem := Finset.mem_filter.mp hq
    exact (P.hp_prime.dvd_iff_one_le_factorization
      (sigma_pp_pos_lb3d (Nat.prime_of_mem_primeFactors hmem.1) _).ne').mp hmem.2
  have hcard_le : (eulerPreimages P).card ≤ P.α := by
    rw [← hsum_eq]
    calc
      (eulerPreimages P).card = ∑ _q ∈ eulerPreimages P, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p :=
          Finset.sum_le_sum hge1_mem
  have hcard_pos : 1 ≤ (eulerPreimages P).card := by
    by_contra h0
    have hempty : eulerPreimages P = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty] at hsum_eq
    have := P.hα4
    omega
  have hpα_dvd : P.p ^ P.α ∣ ∏ q ∈ eulerPreimages P, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← hsum_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦ ?_
    exact Nat.ordProj_dvd _ P.p
  exact ⟨hsum_eq, hcard_pos, hcard_le, hpα_dvd⟩

/-- **[Bloc 1 — Thm 2 : Borne serrée du radical joint sur `{P.p} ∪ S_p`]** :
Pour toute bijection `q : Fin r → ℕ` sur `eulerPreimages P`, le `(r + 1)`-uplet primitif
`a = 1`, `b = ((P.p-1)σ(P.p^α), (q_i-1)σ(q_i^(2e_i)))`, `c = (P.p^(α+1), q_i^(2e_i+1))` vérifie :
1. primitivité et positivité des `r + 1` triplets ;
2. `q_prod ^ 2 ≤ Q` et `2 ^ r * P.p ^ P.α ≤ 3 ^ r * Q` ;
3. divisibilité fine du radical joint et `15 * 2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * P.m`. -/
theorem eulerPreimages_joint_radical_dvd_and_bound
    {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (q : Fin r → ℕ)
    (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = eulerPreimages P) :
    let e : Fin r → ℕ := fun i ↦ P.m.factorization (q i)
    let a : Fin (r + 1) → ℕ := fun _ ↦ 1
    let b : Fin (r + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
      (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
    let c : Fin (r + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
    let q_prod : ℕ := ∏ i : Fin r, q i
    let Q : ℕ := ∏ i : Fin r, (q i) ^ (2 * e i)
    let R_joint : ℕ := radical (∏ j : Fin (r + 1), a j * b j * c j)
    (∀ j : Fin (r + 1), 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j)) ∧
    q_prod ^ 2 ≤ Q ∧
    2 ^ r * P.p ^ P.α ≤ 3 ^ r * Q ∧
    R_joint ∣ P.p * ((P.p - 1) / 2) * (∏ i : Fin r, (q i - 1) / 2) * radical P.m ∧
    2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * radical P.m ∧
    15 * 2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * P.m := by
  intro e a b c q_prod Q R_joint
  have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h2_dvd_halfp : 2 ∣ (P.p - 1) / 2 := by have := P.hp4; omega
  have hp1_eq : P.p - 1 = 2 * ((P.p - 1) / 2) := by have := P.hp4; omega
  have hq_mem_S : ∀ i : Fin r, q i ∈ eulerPreimages P := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_mem : ∀ i : Fin r, q i ∈ P.m.primeFactors := fun i ↦
    (Finset.mem_filter.mp (hq_mem_S i)).1
  have hq_p : ∀ i : Fin r, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hq_odd : ∀ i : Fin r, Odd (q i) := fun i ↦ by
    have hqn : q i ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors (hq_mem i)) (by decide)) _
    exact odd_of_dvd_odd_lb3d hodd hqn
  have hq_ge3 : ∀ i : Fin r, 3 ≤ q i := fun i ↦ by
    have := (hq_p i).two_le; have := Nat.odd_iff.mp (hq_odd i); omega
  have he_pos : ∀ i : Fin r, 1 ≤ e i := fun i ↦
    ((hq_p i).dvd_iff_one_le_factorization (m_pos_lb3d P).ne').mp
      (Nat.dvd_of_mem_primeFactors (hq_mem i))
  have htriplets : ∀ j : Fin (r + 1), 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j) := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [a, b, c, Fin.cases_zero]
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_lb3d P.hp_prime P.α),
        one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α, Nat.coprime_one_left _⟩
    · intro i
      simp only [a, b, c, Fin.cases_succ]
      have hqi3 := hq_ge3 i
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_lb3d (hq_p i) (2 * e i)),
        one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
  have hqp2_le_Q : q_prod ^ 2 ≤ Q := by
    dsimp only [q_prod, Q]
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod fun i _ ↦
      Nat.pow_le_pow_right (hq_p i).pos (by have := he_pos i; omega)
  have hpα_dvd_prod : P.p ^ P.α ∣ ∏ i : Fin r, σ 1 ((q i) ^ (2 * e i)) := by
    have h1 := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.2
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)] at h1
    exact h1
  have h2pα_le_3Q : 2 ^ r * P.p ^ P.α ≤ 3 ^ r * Q := by
    have hpα_le : P.p ^ P.α ≤ ∏ i : Fin r, σ 1 ((q i) ^ (2 * e i)) :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ sigma_pp_pos_lb3d (hq_p i) (2 * e i)) hpα_dvd_prod
    calc
      2 ^ r * P.p ^ P.α ≤ 2 ^ r * ∏ i : Fin r, σ 1 ((q i) ^ (2 * e i)) :=
          Nat.mul_le_mul_left _ hpα_le
      _ = ∏ i : Fin r, (2 * σ 1 ((q i) ^ (2 * e i))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin r, (3 * (q i) ^ (2 * e i)) :=
          Finset.prod_le_prod fun i _ ↦ two_mul_sigma_le_three_mul_pow_lb3d (hq_p i) (hq_ge3 i)
      _ = 3 ^ r * Q := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set M_tight : ℕ := P.p * ((P.p - 1) / 2) * (∏ i : Fin r, (q i - 1) / 2) * radical P.m
  have hrad_m_pos : 0 < radical P.m := by
    unfold radical; exact Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors hx).pos
  have hM_tight_pos : 0 < M_tight :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega))
      (Finset.prod_pos fun i _ ↦ by have := hq_ge3 i; omega)) hrad_m_pos
  have hr_radm : ∀ {x : ℕ}, x.Prime → x ∣ P.m → x ∣ radical P.m := fun hx hxm ↦ by
    unfold radical
    exact Finset.dvd_prod_of_mem (fun t ↦ t) (Nat.mem_primeFactors.mpr ⟨hx, hxm, (m_pos_lb3d P).ne'⟩)
  have hR_dvd_M : R_joint ∣ M_tight := by
    refine radical_dvd_of_prime_dvd_lb3d hM_tight_pos fun x hx hx_prod ↦ ?_
    obtain ⟨j, -, hx_j⟩ := (prime_dvd_prod_iff_lb3d Finset.univ _ hx).mp hx_prod
    dsimp only [a] at hx_j; rw [one_mul] at hx_j
    refine Fin.cases ?_ ?_ j hx_j
    · intro hx0
      simp only [b, c, Fin.cases_zero] at hx0
      rcases hx.dvd_mul.mp hx0 with hxb | hxc
      · rcases hx.dvd_mul.mp hxb with hxp1 | hxσ
        · rw [hp1_eq] at hxp1
          rcases hx.dvd_mul.mp hxp1 with hx2 | hx_half
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hx2 h2_dvd_halfp) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx_half _) _) _
        · rw [P.hsigma_p] at hxσ
          rcases hx.dvd_mul.mp hxσ with hx2s | hxv2
          · rcases hx.dvd_mul.mp hx2s with hx2 | hxs
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (dvd_trans hx2 h2_dvd_halfp) _) _) _
            · exact dvd_mul_of_dvd_right (hr_radm hx
                (dvd_trans hxs ⟨P.u * P.v, by dsimp [OddPerfectParams.m]; ring⟩)) _
          · exact dvd_mul_of_dvd_right (hr_radm hx (dvd_trans (hx.dvd_of_dvd_pow hxv2)
              ⟨P.s * P.u, by dsimp [OddPerfectParams.m]; ring⟩)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (hx.dvd_of_dvd_pow hxc) _) _) _
    · intro i hxi
      simp only [b, c, Fin.cases_succ] at hxi
      rcases hx.dvd_mul.mp hxi with hxb | hxc
      · rcases hx.dvd_mul.mp hxb with hxq1 | hxσ
        · have hqi_eq : q i - 1 = 2 * ((q i - 1) / 2) := by
            have := Nat.odd_iff.mp (hq_odd i); omega
          rw [hqi_eq] at hxq1
          rcases hx.dvd_mul.mp hxq1 with hx2 | hx_half
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hx2 h2_dvd_halfp) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hx_half (Finset.dvd_prod_of_mem (fun t ↦ (q t - 1) / 2) (Finset.mem_univ i))) _) _
        · have hσ_dvd := sigma_prime_pow_dvd_sigma_m_sq_lb3d P (hq_mem i)
          rcases hx.dvd_mul.mp (dvd_trans hxσ hσ_dvd) with hxp | hxd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (hx.dvd_of_dvd_pow hxp) _) _) _
          · have hd_m2 : P.index ∣ P.m ^ 2 :=
              ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            exact dvd_mul_of_dvd_right (hr_radm hx (hx.dvd_of_dvd_pow (dvd_trans hxd hd_m2))) _
      · exact dvd_mul_of_dvd_right (hr_radm hx (dvd_trans (hx.dvd_of_dvd_pow hxc)
          (Nat.dvd_of_mem_primeFactors (hq_mem i)))) _
  have h2R_rad_lt : 2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * radical P.m := by
    have hR_le : R_joint ≤ M_tight := Nat.le_of_dvd hM_tight_pos hR_dvd_M
    have h2_prod : 2 ^ r * ∏ i : Fin r, (q i - 1) / 2 ≤ q_prod := by
      have hcard : 2 ^ r = ∏ _i : Fin r, (2 : ℕ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      have := Nat.odd_iff.mp (hq_odd i); omega
    have h2_p : 2 * ((P.p - 1) / 2) < P.p := by omega
    calc
      2 ^ (r + 1) * R_joint ≤ 2 ^ (r + 1) * M_tight := Nat.mul_le_mul_left _ hR_le
      _ = P.p * (2 * ((P.p - 1) / 2)) * (2 ^ r * ∏ i : Fin r, (q i - 1) / 2) * radical P.m := by
          dsimp only [M_tight]; rw [pow_succ]; ring
      _ < P.p * P.p * (2 ^ r * ∏ i : Fin r, (q i - 1) / 2) * radical P.m := by
          refine Nat.mul_lt_mul_of_pos_right ?_ hrad_m_pos
          refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.mul_pos (pow_pos (by decide) r)
            (Finset.prod_pos fun i _ ↦ by have := hq_ge3 i; omega))
          exact Nat.mul_lt_mul_of_pos_left h2_p P.hp_prime.pos
      _ ≤ P.p ^ 2 * q_prod * radical P.m := by
          rw [sq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2_prod)
  have h15_lt : 15 * 2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * P.m := by
    have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
    calc
      15 * 2 ^ (r + 1) * R_joint = 15 * (2 ^ (r + 1) * R_joint) := by ring
      _ < 15 * (P.p ^ 2 * q_prod * radical P.m) := Nat.mul_lt_mul_of_pos_left h2R_rad_lt (by decide)
      _ = P.p ^ 2 * q_prod * (15 * radical P.m) := by ring
      _ ≤ P.p ^ 2 * q_prod * P.m := Nat.mul_le_mul_left _ h15
  exact ⟨htriplets, hqp2_le_Q, h2pα_le_3Q, hR_dvd_M, h2R_rad_lt, h15_lt⟩

/-! ### Bloc 2 — Percée 3D sous `JointRadicalBoundStmt` SEUL (`η = 1 / 24`, indépendant de `ω(d)`) -/

/-- **[Bloc 2 — Thm 3 : Borne maître Percée 3D à `η = 1 / 24` (exposants 100 % entiers)]** :
Sous `hJ : JointRadicalBoundStmt` seul, pour tout `r : ℕ`, il existe un polynôme non nul
`Poly ∈ ℚ[X₀,…,X_r]` et une constante `C > 0` tels que tout nombre parfait impair (quel que soit
`P.α` et quel que soit `ω(d)` !) ayant `|eulerPreimages P| = r` hors `Poly = 0` vérifie :
**`(30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < C ^ 48 * (P.m : ℝ) ^ 48`**. -/
theorem lock_b_eulerPreimages_joint_radical_master
    (hJ : JointRadicalBoundStmt) (r : ℕ) :
    ∃ (Poly : MvPolynomial (Fin (r + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin r → ℕ),
        Function.Injective q →
        Finset.image q Finset.univ = eulerPreimages P →
        let e : Fin r → ℕ := fun i ↦ P.m.factorization (q i)
        MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))) Poly ≠ 0 →
        (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < C ^ 48 * (P.m : ℝ) ^ 48 := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (r + 1) (1 / 24) (by norm_num)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q hq_inj hq_img hne ↦ ?_⟩
  let e : Fin r → ℕ := fun i ↦ P.m.factorization (q i)
  let a : Fin (r + 1) → ℕ := fun _ ↦ 1
  let b : Fin (r + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
    (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (r + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
  set q_prod : ℕ := ∏ i : Fin r, q i
  set Q : ℕ := ∏ i : Fin r, (q i) ^ (2 * e i)
  set R_joint : ℕ := radical (∏ j : Fin (r + 1), a j * b j * c j)
  have h1 := eulerPreimages_joint_radical_dvd_and_bound hodd hperf P q hq_inj hq_img
  dsimp only at h1
  obtain ⟨htriplets, hqp2_le_Q, h2pα_le_3Q, -, -, h15_lt⟩ := h1
  have hq_p : ∀ i : Fin r, (q i).Prime := fun i ↦ by
    have hmem : q i ∈ eulerPreimages P := hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
  have hq_prod_pos : 0 < q_prod := Finset.prod_pos fun i _ ↦ (hq_p i).pos
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ pow_pos (hq_p i).pos _
  have hne' : MvPolynomial.aeval (fun j ↦ (a j : ℚ) / (c j : ℚ)) Poly ≠ 0 := by
    have hfun : (fun j : Fin (r + 1) ↦ (a j : ℚ) / (c j : ℚ)) =
        Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp only [a, c, Fin.cases_zero, Nat.cast_one, Nat.cast_pow]
      · intro i; simp only [a, c, Fin.cases_succ, Nat.cast_one, Nat.cast_pow]
    rwa [hfun]
  have hmain := hbound a b c (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2) hne'
  have hc_prod : (∏ j : Fin (r + 1), (c j : ℝ)) = (P.p : ℝ) ^ (P.α + 1) * (Q : ℝ) * (q_prod : ℝ) := by
    rw [Fin.prod_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, Nat.cast_pow]
    have hsplit : (∏ i : Fin r, ((q i : ℝ) ^ (2 * e i + 1))) = (Q : ℝ) * (q_prod : ℝ) := by
      dsimp only [Q, q_prod]
      push_cast
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ pow_succ (q i : ℝ) (2 * e i)
    rw [hsplit]; ring
  rw [hc_prod] at hmain
  have h15_r : (15 : ℝ) * (2 : ℝ) ^ (r + 1) * (R_joint : ℝ) <
      (P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ) := by exact_mod_cast h15_lt
  have hstep1 : (15 : ℝ) * (2 : ℝ) ^ (r + 1) *
      ((P.p : ℝ) ^ (P.α + 1) * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 24) <
      C * ((P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ)) := by
    calc
      (15 : ℝ) * (2 : ℝ) ^ (r + 1) *
          ((P.p : ℝ) ^ (P.α + 1) * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 24)
          ≤ (15 : ℝ) * (2 : ℝ) ^ (r + 1) * (C * (R_joint : ℝ)) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = C * ((15 : ℝ) * (2 : ℝ) ^ (r + 1) * (R_joint : ℝ)) := by ring
      _ < C * ((P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ)) := mul_lt_mul_of_pos_left h15_r hC_pos
  have hpow48 := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 48 ≠ 0)
  have hL48 : ((15 : ℝ) * (2 : ℝ) ^ (r + 1) *
      ((P.p : ℝ) ^ (P.α + 1) * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 24)) ^ 48 =
      (30 : ℝ) ^ 48 * (2 : ℝ) ^ (48 * r) * (P.p : ℝ) ^ (46 * P.α + 46) *
        (Q : ℝ) ^ 46 * (q_prod : ℝ) ^ 46 := by
    have hcoeff : ((15 : ℝ) * (2 : ℝ) ^ (r + 1)) ^ 48 = (30 : ℝ) ^ 48 * (2 : ℝ) ^ (48 * r) := by
      rw [show (15 : ℝ) * (2 : ℝ) ^ (r + 1) = 30 * (2 : ℝ) ^ r by rw [pow_succ]; ring,
        mul_pow, ← pow_mul, mul_comm r 48]
    have hrpow : (((P.p : ℝ) ^ (P.α + 1) * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 24)) ^ (48 : ℕ) =
        (P.p : ℝ) ^ (46 * P.α + 46) * (Q : ℝ) ^ 46 * (q_prod : ℝ) ^ 46 := by
      rw [← Real.rpow_natCast (_ ^ _) 48, ← Real.rpow_mul (by positivity),
        show (1 - (1 : ℝ) / 24) * ((48 : ℕ) : ℝ) = ((46 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        mul_pow, mul_pow, ← pow_mul, show (P.α + 1) * 46 = 46 * P.α + 46 by ring]
    rw [mul_pow, hcoeff, hrpow]; ring
  have hR48 : (C * ((P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ))) ^ 48 =
      C ^ 48 * (P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48 * (P.m : ℝ) ^ 48 := by ring
  rw [hL48, hR48] at hpow48
  -- Combiner avec `q_prod ^ 2 ≤ Q` et `(2 ^ r * P.p ^ P.α) ^ 45 ≤ (3 ^ r * Q) ^ 45`
  have hqp2_r : (q_prod : ℝ) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast hqp2_le_Q
  have h3_le_2 : (3 : ℝ) ^ (45 * r) ≤ (2 : ℝ) ^ (93 * r) := by
    rw [show 45 * r = 45 * r from rfl, pow_mul, pow_mul]
    have hbase : (3 : ℝ) ^ 45 ≤ (2 : ℝ) ^ 93 := by norm_num
    exact pow_le_pow_left₀ (by positivity) hbase r
  have h2p_r : (2 : ℝ) ^ (45 * r) * (P.p : ℝ) ^ (45 * P.α) ≤ (3 : ℝ) ^ (45 * r) * (Q : ℝ) ^ 45 := by
    have hnat : (2 ^ r * P.p ^ P.α) ^ 45 ≤ (3 ^ r * Q) ^ 45 := Nat.pow_le_pow_left h2pα_le_3Q 45
    have hreal : ((2 : ℝ) ^ r * (P.p : ℝ) ^ P.α) ^ 45 ≤ ((3 : ℝ) ^ r * (Q : ℝ)) ^ 45 := by
      exact_mod_cast hnat
    simpa only [mul_pow, ← pow_mul, mul_comm r 45, mul_comm P.α 45] using hreal
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hexp_split : (P.p : ℝ) ^ (91 * P.α - 50) * (P.p : ℝ) ^ 96 =
      (P.p : ℝ) ^ (46 * P.α + 46) * (P.p : ℝ) ^ (45 * P.α) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hA : (3 : ℝ) ^ (45 * r) * ((30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50)) *
      ((P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48) ≤
      (3 : ℝ) ^ (45 * r) * ((30 : ℝ) ^ 48 * (2 : ℝ) ^ (48 * r) * (P.p : ℝ) ^ (46 * P.α + 46) *
        (Q : ℝ) ^ 46 * (q_prod : ℝ) ^ 46) := by
    have hstep_qp : (q_prod : ℝ) ^ 48 ≤ (Q : ℝ) * (q_prod : ℝ) ^ 46 := by
      calc
        (q_prod : ℝ) ^ 48 = (q_prod : ℝ) ^ 2 * (q_prod : ℝ) ^ 46 := by ring
        _ ≤ (Q : ℝ) * (q_prod : ℝ) ^ 46 := mul_le_mul_of_nonneg_right hqp2_r (by positivity)
    have hstep_23 : (3 : ℝ) ^ (45 * r) * (P.p : ℝ) ^ (45 * P.α) ≤
        (2 : ℝ) ^ (48 * r) * (3 : ℝ) ^ (45 * r) * (Q : ℝ) ^ 45 := by
      have h2eq : (2 : ℝ) ^ (48 * r) * (2 : ℝ) ^ (45 * r) = (2 : ℝ) ^ (93 * r) := by
        rw [← pow_add, show 48 * r + 45 * r = 93 * r by ring]
      calc
        (3 : ℝ) ^ (45 * r) * (P.p : ℝ) ^ (45 * P.α)
            ≤ (2 : ℝ) ^ (93 * r) * (P.p : ℝ) ^ (45 * P.α) :=
              mul_le_mul_of_nonneg_right h3_le_2 (by positivity)
        _ = (2 : ℝ) ^ (48 * r) * ((2 : ℝ) ^ (45 * r) * (P.p : ℝ) ^ (45 * P.α)) := by
              rw [← h2eq]; ring
        _ ≤ (2 : ℝ) ^ (48 * r) * ((3 : ℝ) ^ (45 * r) * (Q : ℝ) ^ 45) :=
              mul_le_mul_of_nonneg_left h2p_r (by positivity)
        _ = (2 : ℝ) ^ (48 * r) * (3 : ℝ) ^ (45 * r) * (Q : ℝ) ^ 45 := by ring
    calc
      (3 : ℝ) ^ (45 * r) * ((30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50)) *
          ((P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48)
          = (30 : ℝ) ^ 48 * ((3 : ℝ) ^ (45 * r) * ((P.p : ℝ) ^ (91 * P.α - 50) * (P.p : ℝ) ^ 96)) *
              (q_prod : ℝ) ^ 48 := by ring
      _ = ((30 : ℝ) ^ 48 * (P.p : ℝ) ^ (46 * P.α + 46)) *
            ((3 : ℝ) ^ (45 * r) * (P.p : ℝ) ^ (45 * P.α)) * (q_prod : ℝ) ^ 48 := by
            rw [hexp_split]; ring
      _ ≤ ((30 : ℝ) ^ 48 * (P.p : ℝ) ^ (46 * P.α + 46)) *
            ((2 : ℝ) ^ (48 * r) * (3 : ℝ) ^ (45 * r) * (Q : ℝ) ^ 45) *
              ((Q : ℝ) * (q_prod : ℝ) ^ 46) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hstep_23 (by positivity)) hstep_qp
              (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (45 * r) * ((30 : ℝ) ^ 48 * (2 : ℝ) ^ (48 * r) * (P.p : ℝ) ^ (46 * P.α + 46) *
            (Q : ℝ) ^ 46 * (q_prod : ℝ) ^ 46) := by ring
  have hlt_all : (3 : ℝ) ^ (45 * r) * ((30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50)) *
      ((P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48) <
      (3 : ℝ) ^ (45 * r) * (C ^ 48 * (P.m : ℝ) ^ 48) * ((P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48) := by
    calc
      (3 : ℝ) ^ (45 * r) * ((30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50)) *
          ((P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48)
          ≤ (3 : ℝ) ^ (45 * r) * ((30 : ℝ) ^ 48 * (2 : ℝ) ^ (48 * r) * (P.p : ℝ) ^ (46 * P.α + 46) *
              (Q : ℝ) ^ 46 * (q_prod : ℝ) ^ 46) := hA
      _ < (3 : ℝ) ^ (45 * r) * (C ^ 48 * (P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48 * (P.m : ℝ) ^ 48) :=
            mul_lt_mul_of_pos_left hpow48 (by positivity)
      _ = (3 : ℝ) ^ (45 * r) * (C ^ 48 * (P.m : ℝ) ^ 48) * ((P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48) := by
            ring
  have hpos_r : (0 : ℝ) < (P.p : ℝ) ^ 96 * (q_prod : ℝ) ^ 48 := by
    have : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have : (0 : ℝ) < (q_prod : ℝ) := Nat.cast_pos.mpr hq_prod_pos
    positivity
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right hlt_all hpos_r.le)
    (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (45 * r))

/-- **[Bloc 2 — Thm 4 : Percée 3D unifiée `5 ≤ P.α ∧ |S_p| ≤ K_p` sous `hJ` SEUL]** :
Pour tout plafond `K_p : ℕ` sur `|eulerPreimages P|` (sans aucune borne sur `ω(d)` ni `EffectiveABC` !),
il existe `Poly : ∀ r, MvPolynomial (Fin (r + 1)) ℚ` et `B_B, B_C1 : ℕ` tels que tout nombre parfait
impair à `5 ≤ P.α` et `(eulerPreimages P).card ≤ K_p` hors `Poly = 0` vérifie :
- `P.m < P.p ^ P.α → n < B_B` ;
- `P.m ^ 5 < (P.p ^ P.α) ^ 8 → n < B_C1`. -/
theorem lock_b_alpha_ge_five_bounded_preimages_joint_radical_bound
    (hJ : JointRadicalBoundStmt) (K_p : ℕ) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B_B B_C1 : ℕ),
      (∀ r, Poly r ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α →
        (eulerPreimages P).card ≤ K_p →
        MvPolynomial.aeval (eulerPreimagesPoint P) (Poly (eulerPreimages P).card) ≠ 0 →
        (P.m < P.p ^ P.α → n < B_B) ∧ (P.m ^ 5 < (P.p ^ P.α) ^ 8 → n < B_C1) := by
  classical
  let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦
    (lock_b_eulerPreimages_joint_radical_master hJ r).choose
  let C : ℕ → ℝ := fun r ↦
    (lock_b_eulerPreimages_joint_radical_master hJ r).choose_spec.choose
  have hspec : ∀ r, Poly r ≠ 0 ∧ 0 < C r ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin r → ℕ),
        Function.Injective q →
        Finset.image q Finset.univ = eulerPreimages P →
        MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)))) (Poly r) ≠ 0 →
        (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < C r ^ 48 * (P.m : ℝ) ^ 48 :=
    fun r ↦ (lock_b_eulerPreimages_joint_radical_master hJ r).choose_spec.choose_spec
  let fB_B : ℕ → ℕ := fun r ↦ Nat.ceil ((max (C r / 30) 1) ^ 5) + 1
  let fB_C1 : ℕ → ℕ := fun r ↦ Nat.ceil ((max (C r / 30) 1) ^ 48) + 1
  set B_B : ℕ := (Finset.range (K_p + 1)).sup fB_B
  set B_C1 : ℕ := (Finset.range (K_p + 1)).sup fB_C1
  refine ⟨Poly, B_B, B_C1, fun r ↦ (hspec r).1, fun n hodd hperf P hα5 hr_le hne ↦ ?_⟩
  set r : ℕ := (eulerPreimages P).card
  set emb : Fin r ↪o ℕ := (eulerPreimages P).orderEmbOfFin rfl
  have hemb_inj : Function.Injective emb := emb.injective
  have hemb_img : Finset.image emb Finset.univ = eulerPreimages P :=
    Finset.image_orderEmbOfFin_univ (eulerPreimages P) rfl
  have hmaster : (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < C r ^ 48 * (P.m : ℝ) ^ 48 :=
    (hspec r).2.2 n hodd hperf P emb hemb_inj hemb_img hne
  have hC_pos : 0 < C r := (hspec r).2.1
  set M : ℝ := max (C r / 30) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C r ≤ 30 * M := by
    have : C r / 30 ≤ M := le_max_left _ _
    linarith
  have hmaster_M : (P.p : ℝ) ^ (91 * P.α - 50) < M ^ 48 * (P.m : ℝ) ^ 48 := by
    have hC48 : C r ^ 48 ≤ (30 : ℝ) ^ 48 * M ^ 48 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hC_pos.le hCM 48
    have hlt : (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) <
        (30 : ℝ) ^ 48 * (M ^ 48 * (P.m : ℝ) ^ 48) := by
      calc
        (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < C r ^ 48 * (P.m : ℝ) ^ 48 := hmaster
        _ ≤ ((30 : ℝ) ^ 48 * M ^ 48) * (P.m : ℝ) ^ 48 :=
            mul_le_mul_of_nonneg_right hC48 (by positivity)
        _ = (30 : ℝ) ^ 48 * (M ^ 48 * (P.m : ℝ) ^ 48) := by ring
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hr_mem : r ∈ Finset.range (K_p + 1) := Finset.mem_range.mpr (by omega)
  refine ⟨fun hm_lt ↦ ?_, fun hm5_lt ↦ ?_⟩
  · -- Branche `P.m < P.p ^ P.α` : `n < P.p ^ (3 * P.α)` et `33 * P.α + 48 * P.α ≤ 91 * P.α - 50`
    have hn_lt_p3 : n < P.p ^ (3 * P.α) := by
      have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc
        n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hm48_lt : (P.m : ℝ) ^ 48 < (P.p : ℝ) ^ (48 * P.α) := by
      have h1 : (P.m : ℝ) < (P.p : ℝ) ^ P.α := by exact_mod_cast hm_lt
      have h2 := pow_lt_pow_left₀ h1 (Nat.cast_nonneg _) (by decide : 48 ≠ 0)
      rwa [← pow_mul, mul_comm P.α 48] at h2
    have hp33_lt : (P.p : ℝ) ^ (33 * P.α) < M ^ 48 := by
      have hL : (P.p : ℝ) ^ (33 * P.α) * (P.p : ℝ) ^ (48 * P.α) ≤ (P.p : ℝ) ^ (91 * P.α - 50) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR : (P.p : ℝ) ^ (91 * P.α - 50) < M ^ 48 * (P.p : ℝ) ^ (48 * P.α) :=
        lt_trans hmaster_M (mul_lt_mul_of_pos_left hm48_lt (by positivity))
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)
    have hn11_lt : (n : ℝ) ^ 11 < (M ^ 5) ^ 11 := by
      have hn_r : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by exact_mod_cast hn_lt_p3
      have h1 : (n : ℝ) ^ 11 < ((P.p : ℝ) ^ (3 * P.α)) ^ 11 :=
        pow_lt_pow_left₀ hn_r (Nat.cast_nonneg _) (by decide)
      have h2 : ((P.p : ℝ) ^ (3 * P.α)) ^ 11 = (P.p : ℝ) ^ (33 * P.α) := by
        rw [← pow_mul]; congr 1; ring
      have hM48_55 : M ^ 48 ≤ (M ^ 5) ^ 11 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      exact lt_of_lt_of_le (h2 ▸ h1) (le_trans hp33_lt.le hM48_55)
    have hn_lt_M5 : (n : ℝ) < M ^ 5 := lt_of_pow_lt_pow_left₀ 11 (by positivity) hn11_lt
    have hn_le_ceil : n ≤ Nat.ceil (M ^ 5) := Nat.cast_le.mp (le_trans hn_lt_M5.le (Nat.le_ceil _))
    exact lt_of_le_of_lt hn_le_ceil
      (lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fB_B) hr_mem))
  · -- Branche `P.m ^ 5 < (P.p ^ P.α) ^ 8` : `n ^ 5 < P.p ^ (21 * P.α)` et `21*α + 384*α ≤ 5*(91*α - 50)`
    have hn5_lt : n ^ 5 < P.p ^ (21 * P.α) := by
      have hm10 : (P.m ^ 5) ^ 2 < ((P.p ^ P.α) ^ 8) ^ 2 := Nat.pow_lt_pow_left hm5_lt (by decide)
      calc
        n ^ 5 = (P.p ^ P.α * P.m ^ 2) ^ 5 := congrArg (· ^ 5) P.hn_eq
        _ = P.p ^ (5 * P.α) * (P.m ^ 5) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
        _ < P.p ^ (5 * P.α) * ((P.p ^ P.α) ^ 8) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hm10 (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (21 * P.α) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have hm240_lt : (P.m : ℝ) ^ 240 < (P.p : ℝ) ^ (384 * P.α) := by
      have h1 : (P.m : ℝ) ^ 5 < (P.p : ℝ) ^ (8 * P.α) := by
        have hnat : P.m ^ 5 < P.p ^ (8 * P.α) := by
          simpa only [← pow_mul, mul_comm P.α 8] using hm5_lt
        exact_mod_cast hnat
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 48 ≠ 0)
      simpa only [← pow_mul, show 5 * 48 = 240 by decide, show 8 * P.α * 48 = 384 * P.α by ring] using h2
    have hmaster5 : (P.p : ℝ) ^ (5 * (91 * P.α - 50)) < (M ^ 48) ^ 5 * (P.m : ℝ) ^ 240 := by
      have h5 := pow_lt_pow_left₀ hmaster_M (by positivity) (by decide : 5 ≠ 0)
      simpa only [mul_pow, ← pow_mul, mul_comm (91 * P.α - 50) 5, show 48 * 5 = 240 by decide] using h5
    have hp21_lt : (P.p : ℝ) ^ (21 * P.α) < (M ^ 48) ^ 5 := by
      have hL : (P.p : ℝ) ^ (21 * P.α) * (P.p : ℝ) ^ (384 * P.α) ≤
          (P.p : ℝ) ^ (5 * (91 * P.α - 50)) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR : (P.p : ℝ) ^ (5 * (91 * P.α - 50)) < (M ^ 48) ^ 5 * (P.p : ℝ) ^ (384 * P.α) :=
        lt_trans hmaster5 (mul_lt_mul_of_pos_left hm240_lt (by positivity))
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)
    have hn5_r : (n : ℝ) ^ 5 < (M ^ 48) ^ 5 := lt_trans (by exact_mod_cast hn5_lt) hp21_lt
    have hn_lt_M48 : (n : ℝ) < M ^ 48 := lt_of_pow_lt_pow_left₀ 5 (by positivity) hn5_r
    have hn_le_ceil : n ≤ Nat.ceil (M ^ 48) := Nat.cast_le.mp (le_trans hn_lt_M48.le (Nat.le_ceil _))
    exact lt_of_le_of_lt hn_le_ceil
      (lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fB_C1) hr_mem))

/-- **[Bloc 2 — Thm 5 : Fermeture 100 % `ResLockBAlpha5V5` & `P.m < P.p ^ 8` sous `hJ` SEUL]** :
À `P.α = 5`, `(eulerPreimages P).card ≤ 5` est automatique (Thm 1) : `JointRadicalBoundStmt` seul
(sans `ω(d) ≤ K_d` ni `EffectiveABC` !) ferme intégralement **`P.α = 5 ∧ P.m < P.p ^ 5`**
(supprimant `hResB_alpha5_J` en Volet B : **6 → 5 verrous**) **et** **`P.α = 5 ∧ P.m < P.p ^ 8`**. -/
theorem lock_b_alpha_five_joint_radical_complete
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B_B B_C1 : ℕ),
      (∀ r, Poly r ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 5 →
        MvPolynomial.aeval (eulerPreimagesPoint P) (Poly (eulerPreimages P).card) ≠ 0 →
        (P.m < P.p ^ 5 → n < B_B) ∧ (P.m < P.p ^ 8 → n < B_C1) := by
  obtain ⟨Poly, B_B, B_C1, hPoly_ne, hbound⟩ :=
    lock_b_alpha_ge_five_bounded_preimages_joint_radical_bound hJ 5
  refine ⟨Poly, B_B, B_C1, hPoly_ne, fun n hodd hperf P hα5 hne ↦ ?_⟩
  have hcard_le5 : (eulerPreimages P).card ≤ 5 := by
    have := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.1
    omega
  have hres := hbound n hodd hperf P (by omega) hcard_le5 hne
  refine ⟨fun hm5 ↦ hres.1 (by rwa [hα5]), fun hm8 ↦ hres.2 ?_⟩
  have hpow5 : P.m ^ 5 < (P.p ^ 8) ^ 5 := Nat.pow_lt_pow_left hm8 (by decide)
  rw [hα5]
  simpa only [← pow_mul, show 8 * 5 = 5 * 8 by decide] using hpow5

/-! ### Bloc 3 — Candidat A complet (Volet A, `EffectiveABC` seul à `ε = 1 / 24`, zéro `Poly = 0`) -/

private theorem one_lt_K_one_twentyfourth_lb3d
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : 1 < K (1 / 24) := by
  obtain ⟨_, hbound⟩ := hABC (1 / 24) (by norm_num)
  have hrad_le : radical (1 * 8 * 9) ≤ 6 := by
    refine Nat.le_of_dvd (by decide) (radical_dvd_of_prime_dvd_lb3d (by decide : 0 < 6) fun r hr hd ↦ ?_)
    have h72 : 1 * 8 * 9 = 2 ^ 3 * 3 ^ 2 := by decide
    rw [h72] at hd
    rcases hr.dvd_mul.mp hd with h2 | h3
    · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h2) 3
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h3) 2
  have habc := hbound 1 8 9 (by decide) (by decide) (by decide) (by decide)
  have h1 : (9 : ℝ) < K (1 / 24) * (6 : ℝ) ^ (1 + (1 : ℝ) / 24) := by
    have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    exact lt_of_lt_of_le (by simpa using habc)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)) hK_pos.le)
  have h24 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
  have hR : (K (1 / 24) * (6 : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 24 = K (1 / 24) ^ 24 * (6 : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ _) 24, ← Real.rpow_mul (by norm_num),
      show (1 + (1 : ℝ) / 24) * ((24 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hR] at h24
  have h69 : (6 : ℝ) ^ 25 < (9 : ℝ) ^ 24 := by norm_num
  have hK24_gt1 : (1 : ℝ) ^ 24 < K (1 / 24) ^ 24 := by
    have hlt : (1 : ℝ) * (6 : ℝ) ^ 25 < K (1 / 24) ^ 24 * (6 : ℝ) ^ 25 := by
      rw [one_mul]; exact lt_trans h69 h24
    have := lt_of_mul_lt_mul_right hlt (by positivity)
    simpa only [one_pow] using this
  exact lt_of_pow_lt_pow_left₀ 24 (hABC (1 / 24) (by norm_num)).1.le hK24_gt1

private theorem prime_mod_three_ne_two_of_dvd_phi3_lb3d {p q : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ q ^ 2 + q + 1) : p % 3 ≠ 2 := by
  intro hp32
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((q : ZMod p) ^ 2 + (q : ZMod p) + 1) = 0 := by
    have hcast : ((q ^ 2 + q + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (q ^ 2 + q + 1) p).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hcast
  have hq3 : (q : ZMod p) ^ 3 = 1 := by
    have hdiff : (q : ZMod p) ^ 3 - 1 = ((q : ZMod p) - 1) * ((q : ZMod p) ^ 2 + (q : ZMod p) + 1) := by
      ring
    rw [h0, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro hqz
    rw [hqz] at h0
    norm_num at h0
  have hq_ne1 : (q : ZMod p) ≠ 1 := by
    intro hq1
    rw [hq1] at h0
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      simpa only [one_pow, show (1 : ZMod p) + 1 + 1 = ((3 : ℕ) : ZMod p) by norm_num] using h0
    have hp_dvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have := Nat.le_of_dvd (by decide) hp_dvd3
    omega
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne0
  have hsplit : p - 1 = 3 * ((p - 1) / 3) + 1 := by omega
  rw [hsplit, pow_add, pow_mul, hq3, one_pow, one_mul, pow_one] at hfermat
  exact hq_ne1 hfermat

/-- **[Bloc 3 — Thm 6 : Contradiction pure `ℕ` pour `q ∣ P.s * P.v` et `P.p ^ 3 ∣ q ^ 2 + q + 1`]** :
À `P.α = 5` (zéro *abc*, zéro hypothèse `P.m < P.p ^ 5` !), aucun diviseur premier `q` de
`P.s * P.v` ne peut vérifier `P.p ^ 3 ∣ q ^ 2 + q + 1`. -/
theorem alpha_five_sigma_p_divisors_not_cube_dvd_phi3
    {n q : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq : q.Prime) (hq_sv : q ∣ P.s * P.v) :
    ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1) := by
  intro hp3_dvd
  have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h2sv2 : 2 * P.s * P.v ^ 2 = (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := by
    have h1 : 2 * P.s * P.v ^ 2 = σ 1 (P.p ^ 5) := by rw [← hα5, P.hsigma_p]
    rw [h1, sigma_one_prime_pow P.hp_prime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have hple : P.p ≤ P.p ^ 2 := by nlinarith
    zify [hple]; ring
  have hq_dvd_sv2 : q ∣ P.s * P.v ^ 2 := by
    rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v
  have h2_pp1 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  have hsv2_eq : P.s * P.v ^ 2 = ((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := by
    have h2 : 2 * (P.s * P.v ^ 2) = 2 * (((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1)) := by
      calc
        2 * (P.s * P.v ^ 2) = 2 * P.s * P.v ^ 2 := by ring
        _ = (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := h2sv2
        _ = (2 * ((P.p + 1) / 2)) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := by rw [h2_pp1]
        _ = 2 * (((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hp3_le : P.p ^ 3 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hp3_dvd
  -- Cas `P.p = 5` (vérification finie exacte) vs `7 ≤ P.p` (identités exactes `R₁, R₂ < p³`)
  by_cases hp5 : P.p = 5
  · rw [hp5] at hsv2_eq hp3_dvd
    have hq_dvd_1953 : q ∣ 3 ^ 2 * 7 * 31 := by
      have : ((5 + 1) / 2) * (5 ^ 2 - 5 + 1) * (5 ^ 2 + 5 + 1) = 3 ^ 2 * 7 * 31 := by decide
      rw [← this, ← hsv2_eq]; exact hq_dvd_sv2
    rcases hq.dvd_mul.mp hq_dvd_1953 with h37 | h31
    · rcases hq.dvd_mul.mp h37 with h3 | h7
      · have hq3 : q = 3 :=
          ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h3)).resolve_left hq.ne_one
        rw [hq3] at hp3_dvd; revert hp3_dvd; decide
      · have hq7 : q = 7 := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd q h7).resolve_left hq.ne_one
        rw [hq7] at hp3_dvd; revert hp3_dvd; decide
    · have hq31 : q = 31 := ((by decide : Nat.Prime 31).eq_one_or_self_of_dvd q h31).resolve_left hq.ne_one
      rw [hq31] at hp3_dvd; revert hp3_dvd; decide
  · have hp7 : 7 ≤ P.p := by have := P.hp4; omega
    have hq_cases : q ∣ (P.p + 1) / 2 ∨ q ∣ P.p ^ 2 - P.p + 1 ∨ q ∣ P.p ^ 2 + P.p + 1 := by
      rw [hsv2_eq] at hq_dvd_sv2
      rcases hq.dvd_mul.mp hq_dvd_sv2 with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hq_cases with hq_half | hq_m | hq_p
    · have hq_le : q ≤ (P.p + 1) / 2 := Nat.le_of_dvd (by omega) hq_half
      have h2q : 2 * q ≤ P.p + 1 := by omega
      have h2q2 : (2 * q) ^ 2 ≤ (P.p + 1) ^ 2 := Nat.pow_le_pow_left h2q 2
      have h4_lt : 4 * (q ^ 2 + q + 1) < 4 * P.p ^ 2 := by nlinarith
      have h2_le_3 : P.p ^ 2 ≤ P.p ^ 3 := Nat.pow_le_pow_right P.hp_prime.pos (by decide)
      omega
    · rcases hq_m with ⟨M, hMq⟩
      have hM_pos : 1 ≤ M := by
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · rw [mul_zero] at hMq; nlinarith
        · exact hM
      have hMq' : M * q = P.p ^ 2 - P.p + 1 := by rw [mul_comm, ← hMq]
      by_cases h2M : P.p ≤ 2 * M
      · have hpq_le : P.p * q ≤ 2 * (P.p ^ 2 + P.p + 1) := by
          have h1 : P.p * q ≤ (2 * M) * q := Nat.mul_le_mul_right q h2M
          have h2 : M * q ≤ P.p ^ 2 + P.p + 1 := by omega
          calc
            P.p * q ≤ 2 * (M * q) := by simpa only [mul_assoc] using h1
            _ ≤ 2 * (P.p ^ 2 + P.p + 1) := Nat.mul_le_mul_left 2 h2
        have hlt : P.p ^ 2 * (q ^ 2 + q + 1) < P.p ^ 2 * P.p ^ 3 := by
          have hlhs : P.p ^ 2 * (q ^ 2 + q + 1) = (P.p * q) ^ 2 + P.p * (P.p * q) + P.p ^ 2 := by ring
          rw [hlhs]
          have h1 : (P.p * q) ^ 2 ≤ (2 * (P.p ^ 2 + P.p + 1)) ^ 2 := Nat.pow_le_pow_left hpq_le 2
          have h2 : P.p * (P.p * q) ≤ P.p * (2 * (P.p ^ 2 + P.p + 1)) := Nat.mul_le_mul_left _ hpq_le
          have h3 : (2 * (P.p ^ 2 + P.p + 1)) ^ 2 + P.p * (2 * (P.p ^ 2 + P.p + 1)) + P.p ^ 2 <
              P.p ^ 2 * P.p ^ 3 := by
            have hstep : 4 * P.p ^ 4 + 10 * P.p ^ 3 + 15 * P.p ^ 2 + 10 * P.p + 4 < P.p ^ 5 := by
              have hp2 : 7 * P.p ≤ P.p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp7
              have hp3 : 7 * P.p ^ 2 ≤ P.p ^ 3 := by
                rw [show P.p ^ 3 = P.p * P.p ^ 2 by ring]; exact Nat.mul_le_mul_right _ hp7
              have hp4 : 7 * P.p ^ 3 ≤ P.p ^ 4 := by
                rw [show P.p ^ 4 = P.p * P.p ^ 3 by ring]; exact Nat.mul_le_mul_right _ hp7
              have h5 : 7 * P.p ^ 4 ≤ P.p ^ 5 := by
                rw [show P.p ^ 5 = P.p * P.p ^ 4 by ring]; exact Nat.mul_le_mul_right _ hp7
              omega
            linarith [show (2 * (P.p ^ 2 + P.p + 1)) ^ 2 + P.p * (2 * (P.p ^ 2 + P.p + 1)) + P.p ^ 2 =
              4 * P.p ^ 4 + 10 * P.p ^ 3 + 15 * P.p ^ 2 + 10 * P.p + 4 by ring,
              show P.p ^ 2 * P.p ^ 3 = P.p ^ 5 by ring]
          omega
        have : q ^ 2 + q + 1 < P.p ^ 3 := Nat.lt_of_mul_lt_mul_left hlt
        omega
      · have h2M_le : 2 * M ≤ P.p - 1 := by omega
        set R₁ : ℕ := (M + 3) * P.p ^ 2 - (M + 2) * P.p + (M ^ 2 + M + 1)
        have hR1_pos : 0 < R₁ := by
          have : (M + 2) * P.p < (M + 3) * P.p ^ 2 := by nlinarith
          dsimp only [R₁]; omega
        have hR1_lt : R₁ < P.p ^ 3 := by
          have hsub : (M + 2) * P.p ≤ (M + 3) * P.p ^ 2 := by nlinarith
          have h4M2 : 4 * M ^ 2 ≤ P.p ^ 2 := by
            have : (2 * M) ^ 2 ≤ P.p ^ 2 := Nat.pow_le_pow_left (by omega) 2
            linarith
          have h4R : 4 * R₁ ≤ (2 * P.p + 10) * P.p ^ 2 + (P.p ^ 2 + 2 * P.p + 4) := by
            have hR_le : R₁ ≤ (M + 3) * P.p ^ 2 + (M ^ 2 + M + 1) := by dsimp only [R₁]; omega
            have h4Mp2 : 4 * M * P.p ^ 2 ≤ (2 * P.p - 2) * P.p ^ 2 :=
              Nat.mul_le_mul_right _ (by omega)
            have hlin : 4 * ((M + 3) * P.p ^ 2) ≤ (2 * P.p + 10) * P.p ^ 2 := by
              have hsubp : 2 ≤ 2 * P.p := by omega
              zify [hsubp] at h4Mp2 ⊢; linarith
            omega
          have hcub : (2 * P.p + 10) * P.p ^ 2 + (P.p ^ 2 + 2 * P.p + 4) < 4 * P.p ^ 3 := by
            have h7p2 : 7 * P.p ^ 2 ≤ P.p ^ 3 := by rw [show P.p ^ 3 = P.p * P.p ^ 2 by ring]; exact Nat.mul_le_mul_right _ hp7
            have : 11 * P.p ^ 2 + 2 * P.p + 4 < 2 * P.p ^ 3 := by nlinarith
            linarith [show (2 * P.p + 10) * P.p ^ 2 + (P.p ^ 2 + 2 * P.p + 4) =
              2 * P.p ^ 3 + 11 * P.p ^ 2 + 2 * P.p + 4 by ring]
          omega
        have hid : M ^ 2 * (q ^ 2 + q + 1) = P.p ^ 3 * (P.p - 2) + R₁ := by
          have hsub1 : P.p ≤ P.p ^ 2 := by nlinarith
          have hsub2 : (M + 2) * P.p ≤ (M + 3) * P.p ^ 2 := by nlinarith
          have h1 : M ^ 2 * (q ^ 2 + q + 1) = (M * q) ^ 2 + M * (M * q) + M ^ 2 := by ring
          rw [h1, hMq']
          dsimp only [R₁]
          zify [hsub1, hsub2, (by omega : 2 ≤ P.p)]
          ring
        have hp3_dvd_R1 : P.p ^ 3 ∣ R₁ := by
          have hd : P.p ^ 3 ∣ P.p ^ 3 * (P.p - 2) + R₁ :=
            hid ▸ dvd_mul_of_dvd_right hp3_dvd (M ^ 2)
          exact (Nat.dvd_add_right (dvd_mul_right (P.p ^ 3) _)).mp hd
        have := Nat.le_of_dvd hR1_pos hp3_dvd_R1
        omega
    · rcases hq_p with ⟨M, hMq⟩
      have hM_pos : 1 ≤ M := by
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · rw [mul_zero] at hMq; nlinarith
        · exact hM
      have hMq' : M * q = P.p ^ 2 + P.p + 1 := by rw [mul_comm, ← hMq]
      by_cases h2M : P.p ≤ 2 * M
      · have hpq_le : P.p * q ≤ 2 * (P.p ^ 2 + P.p + 1) := by
          have h1 : P.p * q ≤ (2 * M) * q := Nat.mul_le_mul_right q h2M
          calc
            P.p * q ≤ 2 * (M * q) := by simpa only [mul_assoc] using h1
            _ = 2 * (P.p ^ 2 + P.p + 1) := by rw [hMq']
        have hlt : P.p ^ 2 * (q ^ 2 + q + 1) < P.p ^ 2 * P.p ^ 3 := by
          have hlhs : P.p ^ 2 * (q ^ 2 + q + 1) = (P.p * q) ^ 2 + P.p * (P.p * q) + P.p ^ 2 := by ring
          rw [hlhs]
          have h1 : (P.p * q) ^ 2 ≤ (2 * (P.p ^ 2 + P.p + 1)) ^ 2 := Nat.pow_le_pow_left hpq_le 2
          have h2 : P.p * (P.p * q) ≤ P.p * (2 * (P.p ^ 2 + P.p + 1)) := Nat.mul_le_mul_left _ hpq_le
          have h3 : (2 * (P.p ^ 2 + P.p + 1)) ^ 2 + P.p * (2 * (P.p ^ 2 + P.p + 1)) + P.p ^ 2 <
              P.p ^ 2 * P.p ^ 3 := by
            have hstep : 4 * P.p ^ 4 + 10 * P.p ^ 3 + 15 * P.p ^ 2 + 10 * P.p + 4 < P.p ^ 5 := by
              have hp2 : 7 * P.p ≤ P.p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp7
              have hp3 : 7 * P.p ^ 2 ≤ P.p ^ 3 := by
                rw [show P.p ^ 3 = P.p * P.p ^ 2 by ring]; exact Nat.mul_le_mul_right _ hp7
              have hp4 : 7 * P.p ^ 3 ≤ P.p ^ 4 := by
                rw [show P.p ^ 4 = P.p * P.p ^ 3 by ring]; exact Nat.mul_le_mul_right _ hp7
              have h5 : 7 * P.p ^ 4 ≤ P.p ^ 5 := by
                rw [show P.p ^ 5 = P.p * P.p ^ 4 by ring]; exact Nat.mul_le_mul_right _ hp7
              omega
            linarith [show (2 * (P.p ^ 2 + P.p + 1)) ^ 2 + P.p * (2 * (P.p ^ 2 + P.p + 1)) + P.p ^ 2 =
              4 * P.p ^ 4 + 10 * P.p ^ 3 + 15 * P.p ^ 2 + 10 * P.p + 4 by ring,
              show P.p ^ 2 * P.p ^ 3 = P.p ^ 5 by ring]
          omega
        have : q ^ 2 + q + 1 < P.p ^ 3 := Nat.lt_of_mul_lt_mul_left hlt
        omega
      · have h2M_le : 2 * M ≤ P.p - 1 := by omega
        set R₂ : ℕ := (M + 3) * P.p ^ 2 + (M + 2) * P.p + (M ^ 2 + M + 1)
        have hR2_pos : 0 < R₂ := by positivity
        have hR2_lt : R₂ < P.p ^ 3 := by
          have h4M2 : 4 * M ^ 2 ≤ (P.p - 1) ^ 2 := by
            have := Nat.pow_le_pow_left h2M_le 2; linarith
          have h4Mp2 : 4 * M * P.p ^ 2 ≤ (2 * P.p - 2) * P.p ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
          have h4Mp : 4 * M * P.p ≤ (2 * P.p - 2) * P.p :=
            Nat.mul_le_mul_right _ (by omega)
          have h7p2 : 7 * P.p ^ 2 ≤ P.p ^ 3 := by
            rw [show P.p ^ 3 = P.p * P.p ^ 2 by ring]; exact Nat.mul_le_mul_right _ hp7
          have h7p : 7 * P.p ≤ P.p ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_right _ hp7
          have h4R : 4 * R₂ < 4 * P.p ^ 3 := by
            have hsub1 : 1 ≤ P.p := by omega
            have hsub2 : 2 ≤ 2 * P.p := by omega
            have hpoly : 4 * (R₂ : ℤ) =
                4 * (M : ℤ) * (P.p : ℤ) ^ 2 + 12 * (P.p : ℤ) ^ 2 +
                4 * (M : ℤ) * (P.p : ℤ) + 8 * (P.p : ℤ) +
                4 * (M : ℤ) ^ 2 + 4 * (M : ℤ) + 4 := by dsimp only [R₂]; push_cast; ring
            have h1 : 4 * (M : ℤ) * (P.p : ℤ) ^ 2 ≤ (2 * (P.p : ℤ) - 2) * (P.p : ℤ) ^ 2 := by
              zify [hsub2] at h4Mp2; exact h4Mp2
            have h2 : 4 * (M : ℤ) * (P.p : ℤ) ≤ (2 * (P.p : ℤ) - 2) * (P.p : ℤ) := by
              zify [hsub2] at h4Mp; exact h4Mp
            have h3 : 4 * (M : ℤ) ^ 2 ≤ ((P.p : ℤ) - 1) ^ 2 := by
              zify [hsub1] at h4M2; exact h4M2
            have h4 : 4 * (M : ℤ) ≤ 2 * (P.p : ℤ) - 2 := by omega
            have h5 : 7 * (P.p : ℤ) ^ 2 ≤ (P.p : ℤ) ^ 3 := by exact_mod_cast h7p2
            have h6 : 7 * (P.p : ℤ) ≤ (P.p : ℤ) ^ 2 := by exact_mod_cast h7p
            have h7 : (7 : ℤ) ≤ (P.p : ℤ) := by exact_mod_cast hp7
            have hbound : 4 * (R₂ : ℤ) ≤ 2 * (P.p : ℤ) ^ 3 + 13 * (P.p : ℤ) ^ 2 + 6 * (P.p : ℤ) + 3 := by
              linarith [show (2 * (P.p : ℤ) - 2) * (P.p : ℤ) ^ 2 + 12 * (P.p : ℤ) ^ 2 +
                (2 * (P.p : ℤ) - 2) * (P.p : ℤ) + 8 * (P.p : ℤ) +
                ((P.p : ℤ) - 1) ^ 2 + (2 * (P.p : ℤ) - 2) + 4 =
                2 * (P.p : ℤ) ^ 3 + 13 * (P.p : ℤ) ^ 2 + 6 * (P.p : ℤ) + 3 by ring]
            have hstrict : 2 * (P.p : ℤ) ^ 3 + 13 * (P.p : ℤ) ^ 2 + 6 * (P.p : ℤ) + 3 < 4 * (P.p : ℤ) ^ 3 := by
              linarith
            exact_mod_cast lt_of_le_of_lt hbound hstrict
          omega
        have hid : M ^ 2 * (q ^ 2 + q + 1) = P.p ^ 3 * (P.p + 2) + R₂ := by
          have h1 : M ^ 2 * (q ^ 2 + q + 1) = (M * q) ^ 2 + M * (M * q) + M ^ 2 := by ring
          rw [h1, hMq']
          dsimp only [R₂]
          ring
        have hp3_dvd_R2 : P.p ^ 3 ∣ R₂ := by
          have hd : P.p ^ 3 ∣ P.p ^ 3 * (P.p + 2) + R₂ :=
            hid ▸ dvd_mul_of_dvd_right hp3_dvd (M ^ 2)
          exact (Nat.dvd_add_right (dvd_mul_right (P.p ^ 3) _)).mp hd
        have := Nat.le_of_dvd hR2_pos hp3_dvd_R2
        omega

/-- **[Bloc 3 — Thm 7 : Borne `EffectiveABC` sur `4 * P.v` à `P.α = 5`]** :
`(4 * P.v : ℝ) ^ 25 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ 31`. -/
theorem alpha_five_euler_abc_four_v_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) :
    (4 * (P.v : ℝ)) ^ 25 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ 31 := by
  have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h2_half : 2 ∣ (P.p - 1) / 2 := by have := P.hp4; omega
  have hp1_eq : P.p - 1 = 2 * ((P.p - 1) / 2) := by have := P.hp4; omega
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 24) (by norm_num)
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ 6 := by
    rw [← P.hsigma_p, hα5]
    exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime 5
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have habc := hbound 1 ((P.p - 1) * (2 * P.s * P.v ^ 2)) (P.p ^ 6)
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ 6)
  set R_bd : ℕ := ((P.p - 1) / 2) * P.s * P.v * P.p
  have hR_bd_pos : 0 < R_bd :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hs_pos) P.hv_pos) P.hp_prime.pos
  have hR_le : R ≤ R_bd := by
    refine Nat.le_of_dvd hR_bd_pos (radical_dvd_of_prime_dvd_lb3d hR_bd_pos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrp6
    · rcases hr.dvd_mul.mp hrb with hrp1 | hrsv
      · rw [hp1_eq] at hrp1
        rcases hr.dvd_mul.mp hrp1 with hr2 | hrh
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hr2 h2_half) P.s) P.v) P.p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrh P.s) P.v) P.p
      · rcases hr.dvd_mul.mp hrsv with hr2s | hrv2
        · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_trans hr2 h2_half) P.s) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) P.v) P.p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrv2) _) P.p
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp6) _
  have h4vR_lt : 4 * P.v * R < P.p ^ 7 := by
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ 6 := by omega
    calc
      4 * P.v * R ≤ 4 * P.v * R_bd := Nat.mul_le_mul_left _ hR_le
      _ = (2 * ((P.p - 1) / 2)) * (2 * P.s * P.v ^ 2) * P.p := by dsimp only [R_bd]; ring
      _ = (P.p - 1) * (2 * P.s * P.v ^ 2) * P.p := by rw [← hp1_eq]
      _ < P.p ^ 6 * P.p := Nat.mul_lt_mul_of_pos_right hsub P.hp_prime.pos
      _ = P.p ^ 7 := by ring
  have habc24 : (P.p : ℝ) ^ 144 < K (1 / 24) ^ 24 * (R : ℝ) ^ 25 := by
    have h1 : (P.p : ℝ) ^ 6 < K (1 / 24) * (R : ℝ) ^ (1 + (1 : ℝ) / 24) := by
      simpa only [Nat.cast_pow] using habc
    have h24 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
    have hL : ((P.p : ℝ) ^ 6) ^ 24 = (P.p : ℝ) ^ 144 := by rw [← pow_mul]
    have hR : (K (1 / 24) * (R : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 24 = K (1 / 24) ^ 24 * (R : ℝ) ^ 25 := by
      rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg R),
        show (1 + (1 : ℝ) / 24) * ((24 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [hL, hR] at h24
  have h4vR_25 : ((4 * (P.v : ℝ)) * (R : ℝ)) ^ 25 < ((P.p : ℝ) ^ 7) ^ 25 := by
    have h1 : 4 * (P.v : ℝ) * (R : ℝ) < (P.p : ℝ) ^ 7 := by exact_mod_cast h4vR_lt
    exact pow_lt_pow_left₀ h1 (by positivity) (by decide)
  have hv_rpos : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  have hcomb : (4 * (P.v : ℝ)) ^ 25 * (P.p : ℝ) ^ 144 <
      (K (1 / 24) ^ 24 * (P.p : ℝ) ^ 31) * (P.p : ℝ) ^ 144 := by
    calc
      (4 * (P.v : ℝ)) ^ 25 * (P.p : ℝ) ^ 144
          < (4 * (P.v : ℝ)) ^ 25 * (K (1 / 24) ^ 24 * (R : ℝ) ^ 25) :=
            mul_lt_mul_of_pos_left habc24 (by positivity)
      _ = K (1 / 24) ^ 24 * ((4 * (P.v : ℝ)) * (R : ℝ)) ^ 25 := by ring
      _ < K (1 / 24) ^ 24 * ((P.p : ℝ) ^ 7) ^ 25 := mul_lt_mul_of_pos_left h4vR_25 (by positivity)
      _ = (K (1 / 24) ^ 24 * (P.p : ℝ) ^ 31) * (P.p : ℝ) ^ 144 := by ring
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

/-- **[Bloc 3 — Thm 8 : Bornes uniformes `(E1)` à `ε = 1 / 24` (Volet A, 0 `Poly = 0`)]** :
Pour tout `q ∈ P.m.primeFactors`, `e = P.m.factorization q`, `P.p ^ a ∣ σ 1 (q ^ (2 * e))`
à `P.α = 5 ∧ P.m < P.p ^ 5` :
- `a = 5 → (P.p : ℝ) ^ 5 < K (1 / 24) ^ 18 ∧ (n : ℝ) < K (1 / 24) ^ 54` ;
- `3 ≤ a → 2 ≤ e → (P.p : ℝ) ^ 5 < K (1 / 24) ^ 12 ∧ (n : ℝ) < K (1 / 24) ^ 36` ;
- `2 ≤ a → 4 ≤ e → (P.p : ℝ) ^ 5 < K (1 / 24) ^ 24 ∧ (n : ℝ) < K (1 / 24) ^ 72`. -/
theorem alpha_five_preimage_eq1_abc_uniform_bounds
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q a : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5)
    (hq : q ∈ P.m.primeFactors)
    (ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    (a = 5 → (P.p : ℝ) ^ 5 < K (1 / 24) ^ 18 ∧ (n : ℝ) < K (1 / 24) ^ 54) ∧
    (3 ≤ a → 2 ≤ e → (P.p : ℝ) ^ 5 < K (1 / 24) ^ 12 ∧ (n : ℝ) < K (1 / 24) ^ 36) ∧
    (2 ≤ a → 4 ≤ e → (P.p : ℝ) ^ 5 < K (1 / 24) ^ 24 ∧ (n : ℝ) < K (1 / 24) ^ 72) := by
  intro e
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : 2 ≤ q := hq_p.two_le
  have he_pos : 1 ≤ e :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_lb3d P).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_pp_pos_lb3d hq_p (2 * e)
  obtain ⟨D, hD_eq⟩ := ha_dvd
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [mul_zero] at hD_eq; exact (hσ_pos.ne' hD_eq).elim
    · exact hD
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 24) (by norm_num)
  have hK_gt1 : 1 < K (1 / 24) := one_lt_K_one_twentyfourth_lb3d K hABC
  have heq : 1 + (q - 1) * (P.p ^ a * D) = q ^ (2 * e + 1) := by
    rw [← hD_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_p (2 * e)
  have hb_pos : 0 < (q - 1) * (P.p ^ a * D) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos P.hp_prime.pos a) hD_pos)
  have habc := hbound 1 ((q - 1) * (P.p ^ a * D)) (q ^ (2 * e + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((q - 1) * (P.p ^ a * D)) * q ^ (2 * e + 1))
  have hR_le_1 : R ≤ (q - 1) * P.p * D * q := by
    have hMpos : 0 < (q - 1) * P.p * D * q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hD_pos) hq_p.pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lb3d hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) D) q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) D) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrD ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  set M' : ℕ := P.m / q ^ e
  have hqe_dvd_m : q ^ e ∣ P.m := Nat.ordProj_dvd P.m q
  have hm_split : q ^ e * M' = P.m := Nat.mul_div_cancel' hqe_dvd_m
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd (m_pos_lb3d P) hqe_dvd_m) (pow_pos hq_p.pos e)
  have hR_le_2 : R ≤ (q - 1) * P.p * M' * q := by
    have hMpos : 0 < (q - 1) * P.p * M' * q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hM'_pos) hq_p.pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lb3d hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) M') q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
        · have hr_σ : r ∣ σ 1 (q ^ (2 * e)) := by rw [hD_eq]; exact dvd_mul_of_dvd_right hrD _
          rcases hr.dvd_mul.mp (dvd_trans hr_σ (sigma_prime_pow_dvd_sigma_m_sq_lb3d P hq)) with hrp | hrd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
          · have hd_m2 : P.index ∣ P.m ^ 2 :=
              ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            have hr_m : r ∣ P.m := hr.dvd_of_dvd_pow (dvd_trans hrd hd_m2)
            have hr_ne_q : r ≠ q := fun heq_rq ↦ by
              have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * e)
              exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (heq_rq ▸ dvd_rfl) hr_σ)
            have hr_M' : r ∣ M' :=
              (((Nat.coprime_primes hr hq_p).mpr hr_ne_q).pow_right e).dvd_of_dvd_mul_left (hm_split.symm ▸ hr_m)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_M' ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  have habc24 : (q : ℝ) ^ (48 * e + 24) < K (1 / 24) ^ 24 * (R : ℝ) ^ 25 := by
    have h1 : (q : ℝ) ^ (2 * e + 1) < K (1 / 24) * (R : ℝ) ^ (1 + (1 : ℝ) / 24) := by
      simpa only [Nat.cast_pow] using habc
    have h24 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
    have hL : ((q : ℝ) ^ (2 * e + 1)) ^ 24 = (q : ℝ) ^ (48 * e + 24) := by rw [← pow_mul]; congr 1; ring
    have hR : (K (1 / 24) * (R : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 24 = K (1 / 24) ^ 24 * (R : ℝ) ^ 25 := by
      rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg R),
        show (1 + (1 : ℝ) / 24) * ((24 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [hL, hR] at h24
  have hB2 : (q : ℝ) ^ (73 * e - 26) < K (1 / 24) ^ 24 * (P.p : ℝ) ^ 150 := by
    have hqR_nat : q ^ e * R < q ^ 2 * P.p ^ 6 := by
      have hq1_lt : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq_p.pos
      calc
        q ^ e * R ≤ q ^ e * ((q - 1) * P.p * M' * q) := Nat.mul_le_mul_left _ hR_le_2
        _ = ((q - 1) * q) * (P.p * (q ^ e * M')) := by ring
        _ = ((q - 1) * q) * (P.p * P.m) := by rw [hm_split]
        _ < q ^ 2 * (P.p * P.p ^ 5) :=
            Nat.mul_lt_mul_of_lt_of_lt hq1_lt (Nat.mul_lt_mul_of_pos_left hm_lt P.hp_prime.pos)
        _ = q ^ 2 * P.p ^ 6 := by ring
    have hqR_r : ((q : ℝ) ^ e * (R : ℝ)) ^ 25 < ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 :=
      pow_lt_pow_left₀ (by exact_mod_cast hqR_nat) (by positivity) (by decide)
    have hcomb : ((q : ℝ) ^ e) ^ 25 * (q : ℝ) ^ (48 * e + 24) <
        K (1 / 24) ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 := by
      calc
        ((q : ℝ) ^ e) ^ 25 * (q : ℝ) ^ (48 * e + 24)
            < ((q : ℝ) ^ e) ^ 25 * (K (1 / 24) ^ 24 * (R : ℝ) ^ 25) :=
              mul_lt_mul_of_pos_left habc24 (by positivity)
        _ = K (1 / 24) ^ 24 * ((q : ℝ) ^ e * (R : ℝ)) ^ 25 := by ring
        _ < K (1 / 24) ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 :=
            mul_lt_mul_of_pos_left hqR_r (by positivity)
    have hL_eq : ((q : ℝ) ^ e) ^ 25 * (q : ℝ) ^ (48 * e + 24) = (q : ℝ) ^ (73 * e - 26) * (q : ℝ) ^ 50 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hR_eq : K (1 / 24) ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 =
        (K (1 / 24) ^ 24 * (P.p : ℝ) ^ 150) * (q : ℝ) ^ 50 := by ring
    rw [hL_eq, hR_eq] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hcombine : 1 ≤ a →
      (P.p : ℝ) ^ (25 * (a - 1) * (73 * e - 26)) <
        K (1 / 24) ^ (1800 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26)) := by
    intro ha1
    have hpR_nat : P.p ^ (a - 1) * R < q ^ (2 * e + 2) := by
      have hpa_eq : P.p ^ (a - 1) * P.p = P.p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha1]
      have hsub_lt : (q - 1) * (P.p ^ a * D) < q ^ (2 * e + 1) := by omega
      calc
        P.p ^ (a - 1) * R ≤ P.p ^ (a - 1) * ((q - 1) * P.p * D * q) := Nat.mul_le_mul_left _ hR_le_1
        _ = (q - 1) * ((P.p ^ (a - 1) * P.p) * D) * q := by ring
        _ = (q - 1) * (P.p ^ a * D) * q := by rw [hpa_eq]
        _ < q ^ (2 * e + 1) * q := Nat.mul_lt_mul_of_pos_right hsub_lt hq_p.pos
        _ = q ^ (2 * e + 2) := by rw [← pow_succ]
    have hpR_r : ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ 25 < ((q : ℝ) ^ (2 * e + 2)) ^ 25 :=
      pow_lt_pow_left₀ (by exact_mod_cast hpR_nat) (by positivity) (by decide)
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hB1 : (P.p : ℝ) ^ (25 * (a - 1)) < K (1 / 24) ^ 24 * (q : ℝ) ^ (2 * e + 26) := by
      have hcomb : ((P.p : ℝ) ^ (a - 1)) ^ 25 * (q : ℝ) ^ (48 * e + 24) <
          K (1 / 24) ^ 24 * ((q : ℝ) ^ (2 * e + 2)) ^ 25 := by
        calc
          ((P.p : ℝ) ^ (a - 1)) ^ 25 * (q : ℝ) ^ (48 * e + 24)
              < ((P.p : ℝ) ^ (a - 1)) ^ 25 * (K (1 / 24) ^ 24 * (R : ℝ) ^ 25) :=
                mul_lt_mul_of_pos_left habc24 (by positivity)
          _ = K (1 / 24) ^ 24 * ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ 25 := by ring
          _ < K (1 / 24) ^ 24 * ((q : ℝ) ^ (2 * e + 2)) ^ 25 :=
              mul_lt_mul_of_pos_left hpR_r (by positivity)
      have hL_eq : ((P.p : ℝ) ^ (a - 1)) ^ 25 * (q : ℝ) ^ (48 * e + 24) =
          (P.p : ℝ) ^ (25 * (a - 1)) * (q : ℝ) ^ (48 * e + 24) := by
        rw [← pow_mul, mul_comm (a - 1) 25]
      have hR_eq : K (1 / 24) ^ 24 * ((q : ℝ) ^ (2 * e + 2)) ^ 25 =
          (K (1 / 24) ^ 24 * (q : ℝ) ^ (2 * e + 26)) * (q : ℝ) ^ (48 * e + 24) := by
        rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
      rw [hL_eq, hR_eq] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hB1_pow := pow_lt_pow_left₀ hB1 (by positivity) (by omega : 73 * e - 26 ≠ 0)
    have hB2_pow := pow_lt_pow_left₀ hB2 (by positivity) (by omega : 2 * e + 26 ≠ 0)
    have hprod := mul_lt_mul'' hB1_pow hB2_pow (by positivity) (by positivity)
    have hL : ((P.p : ℝ) ^ (25 * (a - 1))) ^ (73 * e - 26) * ((q : ℝ) ^ (73 * e - 26)) ^ (2 * e + 26) =
        (P.p : ℝ) ^ (25 * (a - 1) * (73 * e - 26)) * (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by
      rw [← pow_mul, ← pow_mul]
    have hR : (K (1 / 24) ^ 24 * (q : ℝ) ^ (2 * e + 26)) ^ (73 * e - 26) *
        (K (1 / 24) ^ 24 * (P.p : ℝ) ^ 150) ^ (2 * e + 26) =
        (K (1 / 24) ^ (1800 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26))) *
          (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have hK_exp : K (1 / 24) ^ (24 * (73 * e - 26)) * K (1 / 24) ^ (24 * (2 * e + 26)) =
          K (1 / 24) ^ (1800 * e) := by rw [← pow_add]; congr 1; omega
      have hq_exp : (q : ℝ) ^ ((2 * e + 26) * (73 * e - 26)) =
          (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by rw [mul_comm]
      calc
        K (1 / 24) ^ (24 * (73 * e - 26)) * (q : ℝ) ^ ((2 * e + 26) * (73 * e - 26)) *
            (K (1 / 24) ^ (24 * (2 * e + 26)) * (P.p : ℝ) ^ (150 * (2 * e + 26)))
            = (K (1 / 24) ^ (24 * (73 * e - 26)) * K (1 / 24) ^ (24 * (2 * e + 26))) *
                (P.p : ℝ) ^ (150 * (2 * e + 26)) *
                (q : ℝ) ^ ((2 * e + 26) * (73 * e - 26)) := by ring
        _ = (K (1 / 24) ^ (1800 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26))) *
              (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by rw [hK_exp, hq_exp]
    rw [hL, hR] at hprod
    exact lt_of_mul_lt_mul_right hprod (by positivity)
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hn_lt_p15 : (n : ℝ) < ((P.p : ℝ) ^ 5) ^ 3 := by
    have hn_nat : n < (P.p ^ 5) ^ 3 := by
      have hm2 : P.m ^ 2 < (P.p ^ 5) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc
        n = P.p ^ 5 * P.m ^ 2 := P.hn_eq.trans (by rw [hα5])
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos 5)
        _ = (P.p ^ 5) ^ 3 := by ring
    exact_mod_cast hn_nat
  have hof_p5 : ∀ E : ℕ, (P.p : ℝ) ^ 5 < K (1 / 24) ^ E → (n : ℝ) < K (1 / 24) ^ (3 * E) := by
    intro E hp5_lt
    have h3 : ((P.p : ℝ) ^ 5) ^ 3 < K (1 / 24) ^ (3 * E) := by
      calc
        ((P.p : ℝ) ^ 5) ^ 3 < (K (1 / 24) ^ E) ^ 3 := pow_lt_pow_left₀ hp5_lt (by positivity) (by decide)
        _ = K (1 / 24) ^ (3 * E) := by rw [← pow_mul, mul_comm E 3]
    exact lt_trans hn_lt_p15 h3
  refine ⟨fun ha5 ↦ ?_, fun ha3 he2 ↦ ?_, fun ha2 he4 ↦ ?_⟩
  · have hc := hcombine (by omega)
    rw [ha5] at hc
    have hL : (P.p : ℝ) ^ (500 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26)) ≤
        (P.p : ℝ) ^ (25 * (5 - 1) * (73 * e - 26)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by omega)
    have hp500 : (P.p : ℝ) ^ (500 * e) < K (1 / 24) ^ (1800 * e) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hc) (by positivity)
    have hpow : ((P.p : ℝ) ^ 5) ^ (100 * e) < (K (1 / 24) ^ 18) ^ (100 * e) := by
      rw [← pow_mul, ← pow_mul]
      simpa only [show 5 * (100 * e) = 500 * e by ring, show 18 * (100 * e) = 1800 * e by ring] using hp500
    have hp5_lt : (P.p : ℝ) ^ 5 < K (1 / 24) ^ 18 := lt_of_pow_lt_pow_left₀ (100 * e) (by positivity) hpow
    exact ⟨hp5_lt, hof_p5 18 hp5_lt⟩
  · have hc := hcombine (by omega)
    have hexp_ge : 750 * e + 150 * (2 * e + 26) ≤ 25 * (a - 1) * (73 * e - 26) := by
      have hmul : 25 * 2 * (73 * e - 26) ≤ 25 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 (by omega))
      omega
    have hL : (P.p : ℝ) ^ (750 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26)) ≤
        (P.p : ℝ) ^ (25 * (a - 1) * (73 * e - 26)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r hexp_ge
    have hp750 : (P.p : ℝ) ^ (750 * e) < K (1 / 24) ^ (1800 * e) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hc) (by positivity)
    have hpow : ((P.p : ℝ) ^ 5) ^ (150 * e) < (K (1 / 24) ^ 12) ^ (150 * e) := by
      rw [← pow_mul, ← pow_mul]
      simpa only [show 5 * (150 * e) = 750 * e by ring, show 12 * (150 * e) = 1800 * e by ring] using hp750
    have hp5_lt : (P.p : ℝ) ^ 5 < K (1 / 24) ^ 12 := lt_of_pow_lt_pow_left₀ (150 * e) (by positivity) hpow
    exact ⟨hp5_lt, hof_p5 12 hp5_lt⟩
  · have hc := hcombine (by omega)
    have hexp_ge : 375 * e + 150 * (2 * e + 26) ≤ 25 * (a - 1) * (73 * e - 26) := by
      have hmul : 25 * 1 * (73 * e - 26) ≤ 25 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 (by omega))
      omega
    have hL : (P.p : ℝ) ^ (375 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26)) ≤
        (P.p : ℝ) ^ (25 * (a - 1) * (73 * e - 26)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r hexp_ge
    have hp375 : (P.p : ℝ) ^ (375 * e) < K (1 / 24) ^ (1800 * e) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hc) (by positivity)
    have hpow : ((P.p : ℝ) ^ 5) ^ (75 * e) < (K (1 / 24) ^ 24) ^ (75 * e) := by
      rw [← pow_mul, ← pow_mul]
      simpa only [show 5 * (75 * e) = 375 * e by ring, show 24 * (75 * e) = 1800 * e by ring] using hp375
    have hp5_lt : (P.p : ℝ) ^ 5 < K (1 / 24) ^ 24 := lt_of_pow_lt_pow_left₀ (75 * e) (by positivity) hpow
    exact ⟨hp5_lt, hof_p5 24 hp5_lt⟩

/-- **[Bloc 3 — Thm 9 : Fermeture `(3 ≤ a, e = 1)` sous `EffectiveABC` seul (Volet A, 0 `Poly = 0`)]** :
Couplant Thm 6 (`q ∣ P.s * P.v` impossible en pur `ℕ`), `P.u < 2 * P.v` et Thm 7
(`(4 * P.v)^25 < K(1/24)^24 * P.p^31`), on obtient `4 ^ 25 * P.p ^ 13 < K (1 / 24) ^ 48`
et `(n : ℝ) < K (1 / 24) ^ 56`. -/
theorem alpha_five_preimage_e_one_a_ge_three_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q a : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5)
    (hq : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1) (ha3 : 3 ≤ a)
    (ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    (4 : ℝ) ^ 25 * (P.p : ℝ) ^ 13 < K (1 / 24) ^ 48 ∧ (n : ℝ) < K (1 / 24) ^ 56 := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hσ2 : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
    rw [he1, mul_one, sigma_one_prime_pow hq_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hp3_dvd : P.p ^ 3 ∣ q ^ 2 + q + 1 :=
    dvd_trans (pow_dvd_pow P.p ha3) (hσ2 ▸ ha_dvd)
  have hq_dvd_m : q ∣ P.s * P.v * P.u := by
    have : P.m = P.s * P.v * P.u := by dsimp only [OddPerfectParams.m]; ring
    exact this ▸ Nat.dvd_of_mem_primeFactors hq
  have hq_dvd_u : q ∣ P.u := by
    rcases hq_p.dvd_mul.mp hq_dvd_m with hq_sv | hq_u
    · exact False.elim (alpha_five_sigma_p_divisors_not_cube_dvd_phi3 P hα5 hq_p hq_sv hp3_dvd)
    · exact hq_u
  have hu_lt_2v : P.u < 2 * P.v := by
    have hp5_lt_σ : P.p ^ 5 < σ 1 (P.p ^ 5) := by
      rw [sigma_one_prime_pow P.hp_prime]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have := P.hp_prime.pos
      omega
    have hmul : P.s * P.v * P.u < P.s * P.v * (2 * P.v) := by
      calc
        P.s * P.v * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
        _ < P.p ^ 5 := hm_lt
        _ < σ 1 (P.p ^ 5) := hp5_lt_σ
        _ = 2 * P.s * P.v ^ 2 := by rw [← hα5, P.hsigma_p]
        _ = P.s * P.v * (2 * P.v) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq_lt_2v : q < 2 * P.v := lt_of_le_of_lt (Nat.le_of_dvd P.hu_pos hq_dvd_u) hu_lt_2v
  have hp3_lt_4v2 : 4 * P.p ^ 3 < (4 * P.v) ^ 2 := by
    have h1 : P.p ^ 3 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hp3_dvd
    have h2 : q ^ 2 + q + 1 < 4 * P.v ^ 2 := by nlinarith [P.hv_pos]
    nlinarith
  have h4v_abc := alpha_five_euler_abc_four_v_bound K hABC P hα5
  have h4v_50 : ((4 * (P.v : ℝ)) ^ 2) ^ 25 < K (1 / 24) ^ 48 * (P.p : ℝ) ^ 62 := by
    have h2 := pow_lt_pow_left₀ h4v_abc (by positivity) (by decide : 2 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 25 * 2 = 2 * 25 by decide,
      show 24 * 2 = 48 by decide, show 31 * 2 = 62 by decide] using h2
  have h4p3_25 : (4 * (P.p : ℝ) ^ 3) ^ 25 < ((4 * (P.v : ℝ)) ^ 2) ^ 25 :=
    pow_lt_pow_left₀ (by exact_mod_cast hp3_lt_4v2) (by positivity) (by decide)
  have hp13 : (4 : ℝ) ^ 25 * (P.p : ℝ) ^ 13 < K (1 / 24) ^ 48 := by
    have hcomb : ((4 : ℝ) ^ 25 * (P.p : ℝ) ^ 13) * (P.p : ℝ) ^ 62 <
        K (1 / 24) ^ 48 * (P.p : ℝ) ^ 62 := by
      have hL : ((4 : ℝ) ^ 25 * (P.p : ℝ) ^ 13) * (P.p : ℝ) ^ 62 = (4 * (P.p : ℝ) ^ 3) ^ 25 := by ring
      rw [hL]
      exact lt_trans h4p3_25 h4v_50
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hn_lt_p15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have hn_nat : n < P.p ^ 15 := by
      have hm2 : P.m ^ 2 < (P.p ^ 5) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc
        n = P.p ^ 5 * P.m ^ 2 := P.hn_eq.trans (by rw [hα5])
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by ring
    exact_mod_cast hn_nat
  have hK_gt1 : 1 < K (1 / 24) := one_lt_K_one_twentyfourth_lb3d K hABC
  have hn13 : (n : ℝ) ^ 13 < (K (1 / 24) ^ 56) ^ 13 := by
    have hp13_lt : (P.p : ℝ) ^ 13 < K (1 / 24) ^ 48 := by
      have h1le4 : (1 : ℝ) * (P.p : ℝ) ^ 13 ≤ (4 : ℝ) ^ 25 * (P.p : ℝ) ^ 13 :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) (by positivity)
      rw [one_mul] at h1le4
      exact lt_of_le_of_lt h1le4 hp13
    have h1 : (n : ℝ) ^ 13 < ((P.p : ℝ) ^ 13) ^ 15 := by
      have := pow_lt_pow_left₀ hn_lt_p15 (Nat.cast_nonneg _) (by decide : 13 ≠ 0)
      simpa only [← pow_mul, show 15 * 13 = 13 * 15 by decide] using this
    have h2 : ((P.p : ℝ) ^ 13) ^ 15 < (K (1 / 24) ^ 48) ^ 15 :=
      pow_lt_pow_left₀ hp13_lt (by positivity) (by decide)
    have h3 : (K (1 / 24) ^ 48) ^ 15 ≤ (K (1 / 24) ^ 56) ^ 13 := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hK_gt1.le (by decide)
    exact lt_of_lt_of_le (lt_trans h1 h2) h3
  exact ⟨hp13, lt_of_pow_lt_pow_left₀ 13 (by positivity) hn13⟩

/-- **[Bloc 3 — Thm 10 : Corollaire maître Candidat A (Volet A, 0 `Poly = 0`, absorbé dans `hB_S`)]** :
Sous `EffectiveABCConjectureStmt K`, tout nombre parfait impair à `P.α = 5 ∧ P.m < P.p ^ 5` vérifie :
- soit `(n : ℝ) < K (1 / 24) ^ 72` (strictement absorbé dans `hB_S` sans augmenter `B`),
- soit simultanément :
  1. `∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2`,
  2. `3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5`,
  3. `∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → P.m.factorization q ≤ 3`,
  4. `P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q`. -/
theorem alpha_five_lock_b_preimages_volet_a_tight
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) :
    (n : ℝ) < K (1 / 24) ^ 72 ∨
    ((∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2) ∧
     (3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5) ∧
     (∀ q ∈ eulerPreimages P,
       (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → P.m.factorization q ≤ 3) ∧
     (P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q)) := by
  have hK_gt1 : 1 < K (1 / 24) := one_lt_K_one_twentyfourth_lb3d K hABC
  have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hS := eulerPreimages_sum_factorization_and_card_bounds P
  by_cases hbig : ∃ q ∈ eulerPreimages P,
      3 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∨
      ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧ 4 ≤ P.m.factorization q)
  · left
    obtain ⟨q, hq_S, hcase⟩ := hbig
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    set a : ℕ := (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
    set e : ℕ := P.m.factorization q
    have ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * e)) := Nat.ordProj_dvd _ P.p
    have he_pos : 1 ≤ e :=
      (hq_p.dvd_iff_one_le_factorization (m_pos_lb3d P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
    have huni := alpha_five_preimage_eq1_abc_uniform_bounds K hABC P hα5 hm_lt hq_m ha_dvd
    rcases hcase with ha3 | ⟨ha2, he4⟩
    · rcases (by omega : e = 1 ∨ 2 ≤ e) with he1 | he2
      · have hn56 := (alpha_five_preimage_e_one_a_ge_three_abc_bound K hABC P hα5 hm_lt
            hq_m he1 ha3 ha_dvd).2
        exact lt_of_lt_of_le hn56 (pow_le_pow_right₀ hK_gt1.le (by decide))
      · have hn36 := (huni.2.1 ha3 he2).2
        exact lt_of_lt_of_le hn36 (pow_le_pow_right₀ hK_gt1.le (by decide))
    · exact (huni.2.2 (by omega) he4).2
  · right
    have hle2 : ∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2 := fun q hq ↦ by
      by_contra hgt
      exact hbig ⟨q, hq, Or.inl (by omega)⟩
    have hcard_ge3 : 3 ≤ (eulerPreimages P).card := by
      have hsum_le : P.α ≤ 2 * (eulerPreimages P).card := by
        rw [← hS.1]
        calc
          ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
              ≤ ∑ _q ∈ eulerPreimages P, 2 := Finset.sum_le_sum hle2
          _ = 2 * (eulerPreimages P).card := by
              simp only [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hcard_le5 : (eulerPreimages P).card ≤ 5 := by have := hS.2.2.1; omega
    have hle3 : ∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → P.m.factorization q ≤ 3 :=
      fun q hq ha2 ↦ by
        by_contra hgt
        exact hbig ⟨q, hq, Or.inr ⟨ha2, by omega⟩⟩
    have hmod3 : P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
      intro hp32 q hq_S
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
      have he_pos : 1 ≤ P.m.factorization q :=
        (hq_p.dvd_iff_one_le_factorization (m_pos_lb3d P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
      by_contra hlt2
      have he1 : P.m.factorization q = 1 := by omega
      have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
        have h := (Finset.mem_filter.mp hq_S).2
        rw [he1, mul_one, sigma_one_prime_pow hq_p] at h
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          add_comm, add_left_comm, add_assoc] using h
      exact prime_mod_three_ne_two_of_dvd_phi3_lb3d P.hp_prime hp_ge5 hp_dvd hp32
    exact ⟨hle2, ⟨hcard_ge3, hcard_le5⟩, hle3, hmod3⟩

/-- **[Bloc 3 — Thm 11 : Finitude 4-variantes *abc* des strates Candidat A (zéro `Poly = 0`)]** :
L'ensemble des nombres parfaits impairs à `P.α = 5 ∧ P.m < P.p ^ 5` possédant une préimage `q ∈ S_p`
telle que `3 ≤ v_p(σ(q^(2e)))` ou `(v_p = 2 ∧ 4 ≤ e)` est fini sous `EffectiveABC`, `ABC`,
`NTermABC` et `BakerExplicitABC`. -/
theorem alpha_five_lock_b_preimages_finite_of_abc :
    let CandidatA : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 5 ∧ P.m < P.p ^ 5 ∧
        ∃ q ∈ eulerPreimages P,
          3 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∨
          ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧ 4 ≤ P.m.factorization q)}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CandidatA.Finite) ∧
    (ABCConjectureStmt → CandidatA.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CandidatA.Finite) ∧
    (BakerExplicitABCStmt → CandidatA.Finite) := by
  intro CandidatA
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CandidatA.Finite := by
    intro K hABC
    obtain ⟨B, hB⟩ := exists_nat_gt (K (1 / 24) ^ 72)
    refine (Set.finite_lt_nat B).subset ?_
    rintro n ⟨_, _, P, hα5, hm_lt, q, hq_S, hcase⟩
    rcases alpha_five_lock_b_preimages_volet_a_tight K hABC P hα5 hm_lt with hlt | htight
    · exact Nat.cast_lt.mp (lt_trans hlt hB)
    · exfalso
      rcases hcase with h3 | ⟨h2, h4⟩
      · have := htight.1 q hq_S; omega
      · have := htight.2.2.1 q hq_S h2; omega
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · classical
    exact heff (fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1)
      (fun ε hε ↦ by simp only [dite_eq_left, hε]; exact (hABC ε hε).choose_spec)
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-! ### Bloc 4 — Filtre anti-*spoof* & témoins frontières (`100 % ℕ`) -/

/-- **[Bloc 4 — Thm 12 : Filtre anti-*spoof* `descartesSpoof`, `p = 21 / 25`, `IMP-13` & Pell `(181, 313)`]** :
Certifie symboliquement en `100 % ℕ` :
1. `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`, `¬ Nat.Prime 22021`, `S_p = ∅`) ;
2. spoofs synthétiques `p = 21` et `p = 25` (`¬ Nat.Prime`, `5 ∤ q ^ 2 + q + 1`, `σ(11^4) = 5 * 3221`) ;
3. témoin frontière sharp Pell `(a = 2, e = 1)` : `4 * 181 ^ 2 - 3 * 209 ^ 2 = 1`, `313 ^ 2 + 313 + 1 = 3 * 181 ^ 2`. -/
theorem descartesSpoof_and_lock_b_alpha5_joint_radical_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ q ^ 2 + q + 1))) ∧
    (¬ Nat.Prime 21 ∧ ¬ Nat.Prime 25 ∧
      (∀ q ∈ Finset.range 5, ¬ (5 ∣ q ^ 2 + q + 1)) ∧
      11 ^ 4 + 11 ^ 3 + 11 ^ 2 + 11 + 1 = 5 * 3221 ∧ Nat.Prime 3221) ∧
    (Nat.Prime 181 ∧ Nat.Prime 313 ∧
      4 * 181 ^ 2 = 3 * 209 ^ 2 + 1 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) := by
  refine ⟨⟨by decide, ?_, by decide⟩, ⟨?_, ?_, by decide, by decide, by norm_num⟩,
    ⟨by norm_num, by norm_num, by decide, by decide⟩⟩
  · intro hp
    have h19 : 19 ∣ 22021 := by decide
    have := (hp.eq_one_or_self_of_dvd 19 h19).resolve_left (by decide)
    omega
  · intro hp
    have h3 : 3 ∣ 21 := by decide
    have := (hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)
    omega
  · intro hp
    have h5 : 5 ∣ 25 := by decide
    have := (hp.eq_one_or_self_of_dvd 5 h5).resolve_left (by decide)
    omega

end Strategy.Proofs
