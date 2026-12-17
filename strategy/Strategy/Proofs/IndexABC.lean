module

public import Strategy.Proofs.IndexBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Couplage Axe 5.1 — Indice `d`, excès puissant `E(n)`, *abc* multi-composantes et *abc* de Baker

Couplage des bornes sur les degrés entrants de `Strategy.Proofs.IndexBounds` avec les inégalités
*abc* multi-composantes de `Strategy.Proofs.MultiComponentABC` et la forme explicite de Baker
(`BakerExplicitABCStmt`) :

1. **Bloc 1 — Structure inconditionnelle sur `ℕ`** :
   - `sigmaPowerfulExcess` (`E(n) = ∏_{q ∣ m} σ(q ^ (2 * v_q(m))) / rad(σ(q ^ (2 * v_q(m))))`)
     et `nonGeneratorPart` (`m / q₀ ^ v_{q₀}(m)`) ;
   - `sigma_m_sq_lt_two_mul_m_sq`, `primeFactorInDegreeFromM_le_omega_bounds`,
     `prod_primeFactorInDegreeFromM_split_and_dvd`, `sigmaPowerfulExcess_spec`,
     `radical_sigma_component_dvd_index`, `alpha_one_non_generator_part_spec`.
2. **Bloc 2 — Couplages sous `EffectiveABCConjectureStmt K`** :
   - `global_multicomponent_abc_bound_elim_indeg`, `global_sigma_excess_abc_bound`,
     `per_component_abc_bound_index_and_excess`, `alpha_one_non_generator_abc_bound`.
3. **Bloc 3 — Variantes `BakerExplicitABCStmt`, optimisation explicite de `ε` et filtre
   anti-*spoof*** :
   - `componentBakerOmega`, `globalBakerOmega`, `componentBakerOmega_bounds`,
     `globalBakerOmega_bounds` ;
   - `baker_per_component_abc_bound`, `baker_global_multicomponent_abc_bound` ;
   - `descartesSpoof_violates_index_abc_structure`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés -/

private theorem m_pos_ia {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_ia {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem euler_prime_not_dvd_index_ia {n : ℕ} (P : OddPerfectParams n) :
    ¬ (P.p ∣ P.index) := by
  intro hpd
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hp_dvd_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow (dvd_trans hpd hd_dvd_m2)
  exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)

private theorem sigma_m_sq_eq_pow_mul_index_ia {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h]
  dsimp only [OddPerfectParams.index]
  ring

private theorem two_mul_m_sq_eq_index_mul_sigma_p_ia {n : ℕ} (P : OddPerfectParams n) :
    2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
  rw [P.hsigma_p]
  dsimp only [OddPerfectParams.m, OddPerfectParams.index]
  ring

private theorem sigma_m_sq_eq_prod_components_ia {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_ia P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_pos_ia {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_ia {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem odd_of_mem_m_primeFactors_ia {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  rcases Nat.even_or_odd q with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
  · exact hod

private theorem prod_lt_prod_pos_real_ia {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hfa_lt : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs' : s.Nonempty
    · have hprod_f_pos : 0 < ∏ i ∈ s, f i :=
        Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hprod_lt : ∏ i ∈ s, f i < ∏ i ∈ s, g i :=
        ih hs' (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
      have hga_pos : 0 < g a := lt_trans hfa_pos hfa_lt
      calc
        f a * ∏ i ∈ s, f i < g a * ∏ i ∈ s, f i := mul_lt_mul_of_pos_right hfa_lt hprod_f_pos
        _ < g a * ∏ i ∈ s, g i := mul_lt_mul_of_pos_left hprod_lt hga_pos
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs', Finset.prod_empty, Finset.prod_empty,
        mul_one, mul_one]
      exact hfa_lt

private theorem prod_rpow_nonneg_ia {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow hfa hfs, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem prod_zpow_neg_nat_ia {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∏ i ∈ s, ε ^ (-(f i : ℤ)) = ε ^ (-((∑ i ∈ s, f i : ℕ) : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, neg_zero, zpow_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ hε.ne']
    congr 1
    push_cast
    ring

private theorem baker_optimize_eps_mul {C A L B : ℝ} {w : ℕ} (hw : 1 ≤ w) (hB : 1 < B)
    (hbound : ∀ ε : ℝ, 0 < ε → L < C * ε ^ (-(w : ℤ)) * A * B ^ ε) :
    L < C * (Real.exp 1 * Real.log B / (w : ℝ)) ^ w * A := by
  have hlog_pos : 0 < Real.log B := Real.log_pos hB
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  set ε : ℝ := (w : ℝ) / Real.log B
  have hε_pos : 0 < ε := div_pos hw_pos hlog_pos
  have hstep : L < C * ε ^ (-(w : ℤ)) * A * B ^ ε := hbound ε hε_pos
  have hB_pow : B ^ ε = (Real.exp 1) ^ w := by
    rw [Real.rpow_def_of_pos hB_pos]
    have hmul : Real.log B * ε = (w : ℝ) * 1 := by
      dsimp only [ε]
      rw [mul_div_cancel₀ _ hlog_pos.ne', mul_one]
    rw [hmul, ← Real.exp_natCast_mul]
  have hε_pow : ε ^ (-(w : ℤ)) = (Real.log B / (w : ℝ)) ^ w := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    dsimp only [ε]
    exact inv_div (w : ℝ) (Real.log B)
  have hrhs : C * (Real.log B / (w : ℝ)) ^ w * A * (Real.exp 1) ^ w =
      C * (Real.exp 1 * Real.log B / (w : ℝ)) ^ w * A := by
    have hmp : (Real.exp 1 * Real.log B / (w : ℝ)) ^ w =
        (Real.exp 1) ^ w * (Real.log B / (w : ℝ)) ^ w := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hmp]
    ring
  rw [hB_pow, hε_pow, hrhs] at hstep
  exact hstep

/-! ### Bloc 1 — Inconditionnel sur `ℕ` : divisibilités, excès puissant et séparation hors `q₀` -/

/-- Excès puissant global des composantes primaires de `σ 1 (P.m ^ 2)` :
`E(n) = ∏_{q ∈ P.m.primeFactors} σ(q ^ (2 * v_q(m))) / rad(σ(q ^ (2 * v_q(m))))`. -/
@[expose] def sigmaPowerfulExcess {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∏ q ∈ P.m.primeFactors,
    σ 1 (q ^ (2 * P.m.factorization q)) / radical (σ 1 (q ^ (2 * P.m.factorization q)))

/-- Partie de `P.m` privée de la composante `q₀`-primaire (`P.m / q₀ ^ v_{q₀}(P.m)`). -/
@[expose] def nonGeneratorPart {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : ℕ :=
  P.m / q₀ ^ P.m.factorization q₀

/-- **[Bloc 1 — Théorème 1]** Majoration stricte inconditionnelle `σ 1 (P.m ^ 2) < 2 * P.m ^ 2`
et `P.p ^ P.α * P.index < 2 * P.m ^ 2`. -/
theorem sigma_m_sq_lt_two_mul_m_sq (n : ℕ) (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 ∧ P.p ^ P.α * P.index < 2 * P.m ^ 2 := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_ia P.hp_prime hα1
  have hprod_lt : P.p ^ P.α * P.index < 2 * P.m ^ 2 := by
    rw [two_mul_m_sq_eq_index_mul_sigma_p_ia P, mul_comm (P.p ^ P.α) P.index]
    exact Nat.mul_lt_mul_of_pos_left hp_lt (index_pos_ia P)
  exact ⟨by rw [sigma_m_sq_eq_pow_mul_index_ia P]; exact hprod_lt, hprod_lt⟩

/-- **[Bloc 1 — Théorème 2]** Majorations combinées des degrés entrants dans `G(n)` :
`inDeg_m(p) ≤ min α ω(m)` et, pour tout `r ∈ P.m.primeFactors`,
`inDeg_m(r) ≤ min (v_r(d)) (ω(m) - 1)`. -/
theorem primeFactorInDegreeFromM_le_omega_bounds (n : ℕ) (P : OddPerfectParams n) :
    primeFactorInDegreeFromM P P.p ≤ min P.α (omega P.m) ∧
    ∀ r ∈ P.m.primeFactors,
      primeFactorInDegreeFromM P r ≤ min (P.index.factorization r) (omega P.m - 1) := by
  refine ⟨le_min (primeFactorInDegreeFromM_euler_prime_bounds n P).2 ?_, fun r hr ↦ ?_⟩
  · unfold primeFactorInDegreeFromM omega
    exact Finset.card_filter_le _ _
  · have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrp : r ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hr)
    refine le_min (primeFactorInDegreeFromM_le_index_factorization n P r hr_prime hrp).1 ?_
    have hr_ndvd : ¬ (r ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun hdvd ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hr_prime (2 * P.m.factorization r)
      exact hr_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
    have hsub : P.m.primeFactors.filter (fun q ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))) ⊆
        P.m.primeFactors.erase r := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hr_dvd_q⟩
      refine Finset.mem_erase.mpr ⟨?_, hq_mem⟩
      rintro rfl
      exact hr_ndvd hr_dvd_q
    calc
      primeFactorInDegreeFromM P r
        ≤ (P.m.primeFactors.erase r).card := Finset.card_le_card hsub
      _ = omega P.m - 1 := Finset.card_erase_of_mem hr

/-- **[Bloc 1 — Théorème 3]** Décomposition du produit pondéré des degrés entrants sur
`n.primeFactors` et divisibilités par `P.p ^ min α ω(m) * d`, `σ 1 (P.m ^ 2)` et `P.p ^ α * d`
(ainsi que la spécialisation `α = 1`). -/
theorem prod_primeFactorInDegreeFromM_split_and_dvd (n : ℕ) (P : OddPerfectParams n) :
    (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r =
      P.p ^ primeFactorInDegreeFromM P P.p *
        ∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) ∧
    (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣
      P.p ^ min P.α (omega P.m) * P.index ∧
    (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ σ 1 (P.m ^ 2) ∧
    (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ P.p ^ P.α * P.index ∧
    (P.α = 1 →
      (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r =
        P.p * ∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) ∧
      (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ P.p * P.index) := by
  have ⟨hpf, hp_not_mem, _, _⟩ := omega_and_radical_eq_of_params n P
  have hsplit : ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r =
      P.p ^ primeFactorInDegreeFromM P P.p *
        ∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r := by
    rw [hpf, Finset.prod_insert hp_not_mem]
  have hdvd_min : (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣
      P.p ^ min P.α (omega P.m) * P.index := by
    rw [hsplit]
    exact mul_dvd_mul
      (pow_dvd_pow P.p (primeFactorInDegreeFromM_le_omega_bounds n P).1)
      (prod_primeFactorInDegreeFromM_dvd_index n P)
  have hdvd_pαd : (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣
      P.p ^ P.α * P.index :=
    dvd_trans hdvd_min (mul_dvd_mul_right (pow_dvd_pow P.p (min_le_left _ _)) P.index)
  have hdvd_σm : (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ σ 1 (P.m ^ 2) := by
    rwa [sigma_m_sq_eq_pow_mul_index_ia P]
  refine ⟨hsplit, hdvd_min, hdvd_σm, hdvd_pαd, fun hα1 ↦ ?_⟩
  have hp_indeg : primeFactorInDegreeFromM P P.p = 1 :=
    alpha_one_primeFactorInDegreeFromM_euler_prime n P hα1
  refine ⟨?_, ?_⟩
  · rw [hsplit, hp_indeg, pow_one]
  · rwa [hα1, pow_one] at hdvd_pαd

/-- **[Bloc 1 — Théorème 4]** Spécification exacte de l'excès puissant `sigmaPowerfulExcess P` :
positivité, factorisation exacte de `σ 1 (P.m ^ 2) = P.p ^ P.α * P.index`, et divisibilité par
`P.p ^ (P.α - inDeg_m(p))` et `P.p ^ (P.α - ω(m))`. -/
theorem sigmaPowerfulExcess_spec (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    0 < sigmaPowerfulExcess P ∧
    (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) * sigmaPowerfulExcess P =
      σ 1 (P.m ^ 2) ∧
    (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) * sigmaPowerfulExcess P =
      P.p ^ P.α * P.index ∧
    P.p ^ (P.α - primeFactorInDegreeFromM P P.p) ∣ sigmaPowerfulExcess P ∧
    P.p ^ (P.α - omega P.m) ∣ sigmaPowerfulExcess P := by
  have hpos : 0 < sigmaPowerfulExcess P := by
    unfold sigmaPowerfulExcess
    refine Finset.prod_pos fun q hq ↦ ?_
    have hσ_pos := sigma_prime_pow_pos_ia (Nat.prime_of_mem_primeFactors hq) (2 * P.m.factorization q)
    have ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hσ_pos.ne'
    exact Nat.div_pos (Nat.le_of_dvd hσ_pos hrad_dvd) hrad_pos
  have hprod_σm :
      (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) * sigmaPowerfulExcess P =
        σ 1 (P.m ^ 2) := by
    rw [← graph_indegree_radical_identity n hodd hperf P]
    unfold sigmaPowerfulExcess
    rw [← Finset.prod_mul_distrib, sigma_m_sq_eq_prod_components_ia P]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hσ_pos := sigma_prime_pow_pos_ia (Nat.prime_of_mem_primeFactors hq) (2 * P.m.factorization q)
    exact Nat.mul_div_cancel' (radical_dvd_self hσ_pos.ne').1
  have hprod_pαd :
      (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) * sigmaPowerfulExcess P =
        P.p ^ P.α * P.index := by
    rw [hprod_σm, sigma_m_sq_eq_pow_mul_index_ia P]
  have hdvd_indeg : P.p ^ (P.α - primeFactorInDegreeFromM P P.p) ∣ sigmaPowerfulExcess P := by
    set k : ℕ := primeFactorInDegreeFromM P P.p
    have hk_le : k ≤ P.α := (primeFactorInDegreeFromM_euler_prime_bounds n P).2
    have hsplit := (prod_primeFactorInDegreeFromM_split_and_dvd n P).1
    have hmul_eq :
        P.p ^ k * ((∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) *
          sigmaPowerfulExcess P) =
        P.p ^ k * (P.p ^ (P.α - k) * P.index) := by
      calc
        P.p ^ k * ((∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) *
            sigmaPowerfulExcess P)
          = (P.p ^ k * ∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) *
              sigmaPowerfulExcess P := by ring
        _ = (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) *
              sigmaPowerfulExcess P := by rw [← hsplit]
        _ = P.p ^ P.α * P.index := hprod_pαd
        _ = (P.p ^ k * P.p ^ (P.α - k)) * P.index := by
            rw [← pow_add, Nat.add_sub_cancel' hk_le]
        _ = P.p ^ k * (P.p ^ (P.α - k) * P.index) := by ring
    have hcancel :
        (∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) * sigmaPowerfulExcess P =
          P.p ^ (P.α - k) * P.index :=
      Nat.mul_left_cancel (pow_pos P.hp_prime.pos k) hmul_eq
    have hcop_pd : Nat.Coprime P.p P.index :=
      P.hp_prime.coprime_iff_not_dvd.mpr (euler_prime_not_dvd_index_ia P)
    have hcop : Nat.Coprime (P.p ^ (P.α - k))
        (∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) :=
      (hcop_pd.pow_left (P.α - k)).coprime_dvd_right (prod_primeFactorInDegreeFromM_dvd_index n P)
    exact hcop.dvd_of_dvd_mul_left ⟨P.index, hcancel⟩
  have hdvd_ω : P.p ^ (P.α - omega P.m) ∣ sigmaPowerfulExcess P := by
    have hk_le_ω : primeFactorInDegreeFromM P P.p ≤ omega P.m := by
      unfold primeFactorInDegreeFromM omega
      exact Finset.card_filter_le _ _
    exact dvd_trans (pow_dvd_pow P.p (by omega)) hdvd_indeg
  exact ⟨hpos, hprod_σm, hprod_pαd, hdvd_indeg, hdvd_ω⟩

/-- **[Bloc 1 — Théorème 5]** Pour toute composante primaire `q ∈ P.m.primeFactors`,
`rad(σ(q ^ (2 * v_q(m)))) ∣ P.p * rad(P.index)`, et si `P.p ∤ σ(q ^ (2 * v_q(m)))` alors
`σ(q ^ (2 * v_q(m))) ∣ P.index` et `rad(σ(q ^ (2 * v_q(m)))) ∣ rad(P.index)`. -/
theorem radical_sigma_component_dvd_index (n : ℕ) (P : OddPerfectParams n)
    (q : ℕ) (hq : q ∈ P.m.primeFactors) :
    radical (σ 1 (q ^ (2 * P.m.factorization q))) ∣ P.p * radical P.index ∧
    (¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
      σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index ∧
      radical (σ 1 (q ^ (2 * P.m.factorization q))) ∣ radical P.index) := by
  set S : ℕ := σ 1 (q ^ (2 * P.m.factorization q))
  have hS_dvd : S ∣ P.p ^ P.α * P.index := by
    rw [← sigma_m_sq_eq_pow_mul_index_ia P, sigma_m_sq_eq_prod_components_ia P]
    exact Finset.dvd_prod_of_mem _ hq
  have hp_not_in_d : P.p ∉ P.index.primeFactors := fun hmem ↦
    euler_prime_not_dvd_index_ia P (Nat.dvd_of_mem_primeFactors hmem)
  have hrad_dvd_pd : radical S ∣ P.p * radical P.index := by
    have hsub : S.primeFactors ⊆ insert P.p P.index.primeFactors := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ P.p ^ P.α * P.index := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hS_dvd
      rcases hr_prime.dvd_mul.mp hr_dvd with h1 | h2
      · have hr_eq : r = P.p :=
          (Nat.prime_dvd_prime_iff_eq hr_prime P.hp_prime).mp (hr_prime.dvd_of_dvd_pow h1)
        exact Finset.mem_insert.mpr (Or.inl hr_eq)
      · exact Finset.mem_insert.mpr
          (Or.inr (Nat.mem_primeFactors.mpr ⟨hr_prime, h2, (index_pos_ia P).ne'⟩))
    unfold radical
    rw [← Finset.prod_insert (f := fun p ↦ p) hp_not_in_d]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  refine ⟨hrad_dvd_pd, fun hp_ndvd ↦ ?_⟩
  have hcop : Nat.Coprime S (P.p ^ P.α) :=
    ((P.hp_prime.coprime_iff_not_dvd.mpr hp_ndvd).pow_left P.α).symm
  have hS_dvd_d : S ∣ P.index := hcop.dvd_of_dvd_mul_left hS_dvd
  have hrad_dvd_d : radical S ∣ radical P.index := by
    have hsub : S.primeFactors ⊆ P.index.primeFactors := by
      intro r hr
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hr,
          dvd_trans (Nat.dvd_of_mem_primeFactors hr) hS_dvd_d, (index_pos_ia P).ne'⟩
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact ⟨hS_dvd_d, hrad_dvd_d⟩

/-- **[Bloc 1 — Théorème 6]** Spécification complète de la partie hors générateur
`nonGeneratorPart P q₀` lorsque `P.α = 1` et `P.p ∣ σ 1 (q₀ ^ (2 * v_{q₀}(P.m)))`. -/
theorem alpha_one_non_generator_part_spec (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    0 < nonGeneratorPart P q₀ ∧
    nonGeneratorPart P q₀ * q₀ ^ P.m.factorization q₀ = P.m ∧
    Nat.Coprime q₀ (nonGeneratorPart P q₀) ∧
    (nonGeneratorPart P q₀).primeFactors = P.m.primeFactors.erase q₀ ∧
    omega (nonGeneratorPart P q₀) = omega P.m - 1 ∧
    3 ≤ omega (nonGeneratorPart P q₀) ∧
    (∀ q ∈ (nonGeneratorPart P q₀).primeFactors,
      (nonGeneratorPart P q₀).factorization q = P.m.factorization q) ∧
    σ 1 ((nonGeneratorPart P q₀) ^ 2) ∣ P.index ∧
    (nonGeneratorPart P q₀) ^ 2 < σ 1 ((nonGeneratorPart P q₀) ^ 2) ∧
    σ 1 ((nonGeneratorPart P q₀) ^ 2) < 2 * (nonGeneratorPart P q₀) ^ 2 ∧
    (∏ q ∈ (nonGeneratorPart P q₀).primeFactors,
      radical (σ 1 (q ^ (2 * (nonGeneratorPart P q₀).factorization q)))) ∣
      σ 1 ((nonGeneratorPart P q₀) ^ 2) := by
  set e₀ : ℕ := P.m.factorization q₀
  set m' : ℕ := nonGeneratorPart P q₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hm_pos : 0 < P.m := m_pos_ia P
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_pow_dvd : q₀ ^ e₀ ∣ P.m := Nat.ordProj_dvd P.m q₀
  have hm'_mul : m' * q₀ ^ e₀ = P.m := Nat.div_mul_cancel hq₀_pow_dvd
  have hm'_pos : 0 < m' := by
    by_contra h0
    have hm'0 : m' = 0 := by omega
    rw [hm'0, zero_mul] at hm'_mul
    omega
  have hcop : Nat.Coprime q₀ m' := by
    refine hq₀_prime.coprime_iff_not_dvd.mpr fun hq₀_dvd ↦ ?_
    have hdvd_succ : q₀ ^ (e₀ + 1) ∣ P.m := by
      rw [← hm'_mul, pow_succ']
      exact mul_dvd_mul_right hq₀_dvd (q₀ ^ e₀)
    have hle := (hq₀_prime.pow_dvd_iff_le_factorization hm_pos.ne').mp hdvd_succ
    omega
  have hq₀_not_in_m' : q₀ ∉ m'.primeFactors := fun hmem ↦
    hq₀_prime.not_dvd_one
      (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hm'_pf : m'.primeFactors = P.m.primeFactors.erase q₀ := by
    have hpf_m : P.m.primeFactors = m'.primeFactors ∪ {q₀} := by
      rw [← hm'_mul, Nat.primeFactors_mul hm'_pos.ne' (pow_ne_zero e₀ hq₀_prime.ne_zero),
        Nat.primeFactors_prime_pow (by omega : e₀ ≠ 0) hq₀_prime]
    ext q
    rw [Finset.mem_erase, hpf_m, Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro hq_m'
      exact ⟨fun heq ↦ hq₀_not_in_m' (heq ▸ hq_m'), Or.inl hq_m'⟩
    · rintro ⟨hne, hq_m' | rfl⟩
      · exact hq_m'
      · exact absurd rfl hne
  have hm'_ω : omega m' = omega P.m - 1 := by
    unfold omega
    rw [hm'_pf, Finset.card_erase_of_mem hq₀]
  have hm'_ω3 : 3 ≤ omega m' := by
    have h5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    omega
  have hm'_fact : ∀ q ∈ m'.primeFactors, m'.factorization q = P.m.factorization q := by
    intro q hq_m'
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m'
    have hq_ne : q ≠ q₀ := by
      rw [hm'_pf] at hq_m'
      exact (Finset.mem_erase.mp hq_m').1
    have hq_ndvd : ¬ (q ∣ q₀ ^ e₀) := fun hd ↦
      hq_ne ((Nat.prime_dvd_prime_iff_eq hq_prime hq₀_prime).mp (hq_prime.dvd_of_dvd_pow hd))
    have hfact_m : P.m.factorization q = m'.factorization q + (q₀ ^ e₀).factorization q := by
      rw [← hm'_mul, Nat.factorization_mul hm'_pos.ne' (pow_ne_zero e₀ hq₀_prime.ne_zero), add_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd hq_ndvd, add_zero] at hfact_m
    exact hfact_m.symm
  have hσm_split : σ 1 (P.m ^ 2) = σ 1 (m' ^ 2) * σ 1 (q₀ ^ (2 * e₀)) := by
    have hm2_eq : P.m ^ 2 = m' ^ 2 * q₀ ^ (2 * e₀) := by
      rw [← hm'_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]
    have hcop2 : Nat.Coprime (m' ^ 2) (q₀ ^ (2 * e₀)) :=
      (hcop.symm.pow_right (2 * e₀)).pow_left 2
    rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  have hσm'_dvd_d : σ 1 (m' ^ 2) ∣ P.index := by
    rcases hp_dvd with ⟨t, ht⟩
    have hmul : P.p * (σ 1 (m' ^ 2) * t) = P.p * P.index := by
      calc
        P.p * (σ 1 (m' ^ 2) * t) = σ 1 (m' ^ 2) * (P.p * t) := by ring
        _ = σ 1 (m' ^ 2) * σ 1 (q₀ ^ (2 * e₀)) := by rw [← ht]
        _ = σ 1 (P.m ^ 2) := hσm_split.symm
        _ = P.p * P.index := by rw [sigma_m_sq_eq_pow_mul_index_ia P, hα1, pow_one]
    exact ⟨t, (Nat.mul_left_cancel P.hp_prime.pos hmul).symm⟩
  have hm'_sq_lt_σ : m' ^ 2 < σ 1 (m' ^ 2) := by
    have hne : m'.primeFactors.Nonempty := Finset.card_pos.mp (by change 0 < omega m'; omega)
    obtain ⟨q, hq_m'⟩ := hne
    have hq_le : 2 ≤ m' :=
      le_trans (Nat.prime_of_mem_primeFactors hq_m').two_le
        (Nat.le_of_dvd hm'_pos (Nat.dvd_of_mem_primeFactors hq_m'))
    have h1_lt : 1 < m' ^ 2 := by
      have : 4 ≤ m' ^ 2 := by
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ m' ^ 2 := Nat.pow_le_pow_left hq_le 2
      omega
    have hsub : ({1, m' ^ 2} : Finset ℕ) ⊆ (m' ^ 2).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')
      · exact Nat.mem_divisors_self _ (pow_ne_zero 2 hm'_pos.ne')
    have hsum_le : ∑ x ∈ ({1, m' ^ 2} : Finset ℕ), x ≤ σ 1 (m' ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (by omega : 1 ≠ m' ^ 2)] at hsum_le
    omega
  have hσm'_lt_2 : σ 1 (m' ^ 2) < 2 * m' ^ 2 := by
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := (sigma_m_sq_lt_two_mul_m_sq n P).1
    have hq₀_lt : q₀ ^ (2 * e₀) < σ 1 (q₀ ^ (2 * e₀)) :=
      prime_pow_lt_sigma_ia hq₀_prime (by omega)
    have hσm'_pos : 0 < σ 1 (m' ^ 2) := lt_of_le_of_lt (Nat.zero_le _) hm'_sq_lt_σ
    have hmul_lt : σ 1 (m' ^ 2) * q₀ ^ (2 * e₀) < (2 * m' ^ 2) * q₀ ^ (2 * e₀) := by
      calc
        σ 1 (m' ^ 2) * q₀ ^ (2 * e₀)
          < σ 1 (m' ^ 2) * σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_lt_mul_of_pos_left hq₀_lt hσm'_pos
        _ = σ 1 (P.m ^ 2) := hσm_split.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = (2 * m' ^ 2) * q₀ ^ (2 * e₀) := by
            rw [← hm'_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]
            ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hrad_prod_dvd :
      (∏ q ∈ m'.primeFactors, radical (σ 1 (q ^ (2 * m'.factorization q)))) ∣ σ 1 (m' ^ 2) := by
    have hσm'_prod :
        σ 1 (m' ^ 2) = ∏ q ∈ m'.primeFactors, σ 1 (q ^ (2 * m'.factorization q)) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm'_pos.ne'),
        Nat.primeFactors_pow m' (by decide)]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [hσm'_prod]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq_m' ↦ ?_
    have hσ_pos := sigma_prime_pow_pos_ia (Nat.prime_of_mem_primeFactors hq_m')
      (2 * m'.factorization q)
    exact (radical_dvd_self hσ_pos.ne').1
  exact ⟨hm'_pos, hm'_mul, hcop, hm'_pf, hm'_ω, hm'_ω3, hm'_fact,
    hσm'_dvd_d, hm'_sq_lt_σ, hσm'_lt_2, hrad_prod_dvd⟩

/-! ### Bloc 2 — Couplages sous `EffectiveABCConjectureStmt K` -/

private theorem excess_cancel_rpow_ia {C₀ ε : ℝ} {X T E M : ℕ}
    (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hX : 0 < X)
    (hM_le : M ≤ 2 * X * T)
    (hbound : (X : ℝ) * (E : ℝ) ^ (1 + ε) < C₀ * (M : ℝ) ^ (1 + ε)) :
    (E : ℝ) ^ (1 + ε) < C₀ * (2 : ℝ) ^ (1 + ε) * (X : ℝ) ^ ε * (T : ℝ) ^ (1 + ε) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hM_rpow : (M : ℝ) ^ (1 + ε) ≤ ((2 * X * T : ℕ) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM_le) (by linarith)
  have hsplit : ((2 * X * T : ℕ) : ℝ) ^ (1 + ε) =
      (X : ℝ) * ((2 : ℝ) ^ (1 + ε) * (X : ℝ) ^ ε * (T : ℝ) ^ (1 + ε)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg T),
      Real.mul_rpow (by positivity) (Nat.cast_nonneg X),
      Real.rpow_add hX_pos, Real.rpow_one]
    ring
  have hcomb : (X : ℝ) * (E : ℝ) ^ (1 + ε) <
      (X : ℝ) * (C₀ * (2 : ℝ) ^ (1 + ε) * (X : ℝ) ^ ε * (T : ℝ) ^ (1 + ε)) := by
    calc
      (X : ℝ) * (E : ℝ) ^ (1 + ε) < C₀ * (M : ℝ) ^ (1 + ε) := hbound
      _ ≤ C₀ * ((2 * X * T : ℕ) : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hM_rpow hC₀
      _ = (X : ℝ) * (C₀ * (2 : ℝ) ^ (1 + ε) * (X : ℝ) ^ ε * (T : ℝ) ^ (1 + ε)) := by
          rw [hsplit]
          ring
  exact lt_of_mul_lt_mul_left hcomb hX_pos.le

private theorem comp_excess_cancel_rpow_ia {C₀ ε : ℝ} {q e : ℕ}
    (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hq : q.Prime)
    (hbound : (q : ℝ) ^ (2 * e + 1) <
      C₀ * ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε)) :
    ((σ 1 (q ^ (2 * e)) / radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε) <
      C₀ * (q : ℝ) * ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ ε := by
  set S : ℕ := σ 1 (q ^ (2 * e))
  set E : ℕ := S / radical S
  have hS_pos : 0 < S := sigma_prime_pow_pos_ia hq (2 * e)
  have ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hS_pos.ne'
  have hE_pos : 0 < E := Nat.div_pos (Nat.le_of_dvd hS_pos hrad_dvd) hrad_pos
  have hE_rpow_pos : (0 : ℝ) < (E : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hE_pos) _
  have hmul : (q : ℝ) ^ (2 * e + 1) * (E : ℝ) ^ (1 + ε) <
      C₀ * ((q * (q - 1) * S : ℕ) : ℝ) ^ (1 + ε) := by
    have hstep := mul_lt_mul_of_pos_right hbound hE_rpow_pos
    have hrhs : C₀ * ((q * (q - 1) * radical S : ℕ) : ℝ) ^ (1 + ε) * (E : ℝ) ^ (1 + ε) =
        C₀ * ((q * (q - 1) * S : ℕ) : ℝ) ^ (1 + ε) := by
      rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
      congr 2
      have hnat : q * (q - 1) * radical S * E = q * (q - 1) * S := by
        rw [mul_assoc (q * (q - 1)), Nat.mul_div_cancel' hrad_dvd]
      rw [hnat]
    rwa [hrhs] at hstep
  have hnat_le : q * (q - 1) * S ≤ q ^ (2 * e + 2) := by
    have hpred : (q - 1) * S < q * q ^ (2 * e) := pred_mul_sigma_one_prime_pow_lt hq (2 * e)
    calc
      q * (q - 1) * S = q * ((q - 1) * S) := by ring
      _ ≤ q * (q * q ^ (2 * e)) := Nat.mul_le_mul_left q hpred.le
      _ = q ^ (2 * e + 2) := by rw [pow_succ, pow_succ]; ring
  have hq2e2_pos : (0 : ℝ) < ((q ^ (2 * e + 2) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hq.pos (2 * e + 2)
  have hpow_le : ((q * (q - 1) * S : ℕ) : ℝ) ^ (1 + ε) ≤
      (q : ℝ) ^ (2 * e + 1) * ((q : ℝ) * ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ ε) := by
    have h1 : ((q * (q - 1) * S : ℕ) : ℝ) ^ (1 + ε) ≤ ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnat_le) (by linarith)
    have h2 : ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ (1 + ε) =
        (q : ℝ) ^ (2 * e + 1) * ((q : ℝ) * ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ ε) := by
      rw [Real.rpow_add hq2e2_pos, Real.rpow_one, Nat.cast_pow, pow_succ]
      ring
    exact h2 ▸ h1
  have hcomb : (q : ℝ) ^ (2 * e + 1) * (E : ℝ) ^ (1 + ε) <
      (q : ℝ) ^ (2 * e + 1) * (C₀ * (q : ℝ) * ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ ε) := by
    calc
      (q : ℝ) ^ (2 * e + 1) * (E : ℝ) ^ (1 + ε)
        < C₀ * ((q * (q - 1) * S : ℕ) : ℝ) ^ (1 + ε) := hmul
      _ ≤ C₀ * ((q : ℝ) ^ (2 * e + 1) * ((q : ℝ) * ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hpow_le hC₀
      _ = (q : ℝ) ^ (2 * e + 1) * (C₀ * (q : ℝ) * ((q ^ (2 * e + 2) : ℕ) : ℝ) ^ ε) := by ring
  exact lt_of_mul_lt_mul_left hcomb (pow_nonneg (Nat.cast_nonneg q) _)

/-- **[Bloc 2 — Théorème 7]** Élimination du produit pondéré des degrés entrants dans
`global_multicomponent_abc_bound` : couplage avec `P.p ^ min α ω(m) * P.index`,
`P.p ^ P.α * P.index`, et spécialisation `α = 1`. -/
theorem global_multicomponent_abc_bound_elim_indeg (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (ε : ℝ) (hε : 0 < ε) :
    ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
      K ε ^ omega P.m *
        ((radical P.m * (radical P.m).totient *
          P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) ∧
    ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
      K ε ^ omega P.m *
        ((radical P.m * (radical P.m).totient *
          P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) ∧
    (P.α = 1 →
      ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
        K ε ^ omega P.m *
          ((radical P.m * (radical P.m).totient *
            P.p * P.index : ℕ) : ℝ) ^ (1 + ε)) := by
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have hglob := global_multicomponent_abc_bound K hABC n hodd hperf P ε hε
  have hdvd_min := (prod_primeFactorInDegreeFromM_split_and_dvd n P).2.1
  have hpos_min : 0 < P.p ^ min P.α (omega P.m) * P.index :=
    Nat.mul_pos (pow_pos P.hp_prime.pos _) (index_pos_ia P)
  have hle_min :
      radical P.m * (radical P.m).totient *
          ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r ≤
        radical P.m * (radical P.m).totient * P.p ^ min P.α (omega P.m) * P.index := by
    rw [mul_assoc (radical P.m * (radical P.m).totient)]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos_min hdvd_min)
  have h1 : ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
      K ε ^ omega P.m *
        ((radical P.m * (radical P.m).totient *
          P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) := by
    have hrpow :
        ((radical P.m * (radical P.m).totient *
            ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε) ≤
          ((radical P.m * (radical P.m).totient *
            P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle_min) (by linarith)
    exact lt_of_lt_of_le hglob (mul_le_mul_of_nonneg_left hrpow (pow_nonneg hK_pos.le _))
  have h2 : ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
      K ε ^ omega P.m *
        ((radical P.m * (radical P.m).totient * P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) := by
    have hle_α :
        radical P.m * (radical P.m).totient * P.p ^ min P.α (omega P.m) * P.index ≤
          radical P.m * (radical P.m).totient * P.p ^ P.α * P.index :=
      Nat.mul_le_mul_right P.index
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right P.hp_prime.pos (min_le_left _ _)))
    have hrpow :
        ((radical P.m * (radical P.m).totient *
            P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) ≤
          ((radical P.m * (radical P.m).totient * P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle_α) (by linarith)
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hrpow (pow_nonneg hK_pos.le _))
  refine ⟨h1, h2, fun hα1 ↦ ?_⟩
  rwa [hα1, pow_one] at h2

/-- **[Bloc 2 — Théorème 8]** Bornes *abc* multi-composantes sur l'excès puissant global
`sigmaPowerfulExcess P` et sur la partie excédentaire `P.p ^ (P.α - omega P.m)` de l'exposant
d'Euler. -/
theorem global_sigma_excess_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (ε : ℝ) (hε : 0 < ε) :
    ((P.m ^ 2 * radical P.m : ℕ) : ℝ) * (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
      K ε ^ omega P.m *
        ((radical P.m * (radical P.m).totient * P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) ∧
    (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
      K ε ^ omega P.m * (2 : ℝ) ^ (1 + ε) *
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
        ((radical P.m).totient : ℝ) ^ (1 + ε) ∧
    ((P.p ^ (P.α - omega P.m) : ℕ) : ℝ) ^ (1 + ε) <
      K ε ^ omega P.m * (2 : ℝ) ^ (1 + ε) *
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
        ((radical P.m).totient : ℝ) ^ (1 + ε) := by
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have ⟨hE_pos, _, hE_prod, _, hp_dvd_E⟩ := sigmaPowerfulExcess_spec n hodd hperf P
  have hglob := global_multicomponent_abc_bound K hABC n hodd hperf P ε hε
  have hE_rpow_pos : (0 : ℝ) < (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hE_pos) _
  have h1 : ((P.m ^ 2 * radical P.m : ℕ) : ℝ) * (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
      K ε ^ omega P.m *
        ((radical P.m * (radical P.m).totient * P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) := by
    have hstep := mul_lt_mul_of_pos_right hglob hE_rpow_pos
    have hrhs :
        K ε ^ omega P.m *
            ((radical P.m * (radical P.m).totient *
              ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε) *
            (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) =
          K ε ^ omega P.m *
            ((radical P.m * (radical P.m).totient * P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) := by
      rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
      congr 2
      have hnat :
          radical P.m * (radical P.m).totient *
              (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) * sigmaPowerfulExcess P =
            radical P.m * (radical P.m).totient * P.p ^ P.α * P.index := by
        rw [mul_assoc (radical P.m * (radical P.m).totient), hE_prod]
        ring
      rw [hnat]
    rwa [hrhs] at hstep
  have hX_pos : 0 < P.m ^ 2 * radical P.m :=
    Nat.mul_pos (pow_pos (m_pos_ia P) 2) (radical_dvd_self (m_pos_ia P).ne').2
  have hM_le : radical P.m * (radical P.m).totient * P.p ^ P.α * P.index ≤
      2 * (P.m ^ 2 * radical P.m) * (radical P.m).totient := by
    have hlt := (sigma_m_sq_lt_two_mul_m_sq n P).2
    calc
      radical P.m * (radical P.m).totient * P.p ^ P.α * P.index
        = (radical P.m * (radical P.m).totient) * (P.p ^ P.α * P.index) := by ring
      _ ≤ (radical P.m * (radical P.m).totient) * (2 * P.m ^ 2) :=
          Nat.mul_le_mul_left _ hlt.le
      _ = 2 * (P.m ^ 2 * radical P.m) * (radical P.m).totient := by ring
  have h2 : (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
      K ε ^ omega P.m * (2 : ℝ) ^ (1 + ε) *
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
        ((radical P.m).totient : ℝ) ^ (1 + ε) :=
    excess_cancel_rpow_ia (pow_nonneg hK_pos.le _) hε hX_pos hM_le h1
  have h3 : ((P.p ^ (P.α - omega P.m) : ℕ) : ℝ) ^ (1 + ε) <
      K ε ^ omega P.m * (2 : ℝ) ^ (1 + ε) *
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
        ((radical P.m).totient : ℝ) ^ (1 + ε) := by
    have hle : P.p ^ (P.α - omega P.m) ≤ sigmaPowerfulExcess P := Nat.le_of_dvd hE_pos hp_dvd_E
    have hrpow : ((P.p ^ (P.α - omega P.m) : ℕ) : ℝ) ^ (1 + ε) ≤
        (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by linarith)
    exact lt_of_le_of_lt hrpow h2
  exact ⟨h1, h2, h3⟩

/-- **[Bloc 2 — Théorème 9]** Couplage *abc* par composante primaire avec `radical P.index` et
borne sur l'excès puissant local `σ(q ^ (2 * e_q)) / rad(σ(q ^ (2 * e_q)))`. -/
theorem per_component_abc_bound_index_and_excess (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (q : ℕ) (hq : q ∈ P.m.primeFactors) (ε : ℝ) (hε : 0 < ε) :
    (q : ℝ) ^ (2 * P.m.factorization q + 1) <
      K ε * ((q * (q - 1) * P.p * radical P.index : ℕ) : ℝ) ^ (1 + ε) ∧
    (¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
      (q : ℝ) ^ (2 * P.m.factorization q + 1) <
        K ε * ((q * (q - 1) * radical P.index : ℕ) : ℝ) ^ (1 + ε)) ∧
    ((σ 1 (q ^ (2 * P.m.factorization q)) /
        radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε) <
      K ε * (q : ℝ) * ((q ^ (2 * P.m.factorization q + 2) : ℕ) : ℝ) ^ ε := by
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hcomp := (per_component_abc_bound K hABC n hodd hperf P q hq ε hε).1
  have ⟨hdvd_pd, hnot_p⟩ := radical_sigma_component_dvd_index n P q hq
  have hrad_d_pos : 0 < radical P.index := (radical_dvd_self (index_pos_ia P).ne').2
  have h1 : (q : ℝ) ^ (2 * P.m.factorization q + 1) <
      K ε * ((q * (q - 1) * P.p * radical P.index : ℕ) : ℝ) ^ (1 + ε) := by
    have hle : q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) ≤
        q * (q - 1) * P.p * radical P.index := by
      rw [mul_assoc (q * (q - 1))]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos P.hp_prime.pos hrad_d_pos) hdvd_pd)
    have hrpow :
        ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε) ≤
          ((q * (q - 1) * P.p * radical P.index : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by linarith)
    exact lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
  have h2 : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
      (q : ℝ) ^ (2 * P.m.factorization q + 1) <
        K ε * ((q * (q - 1) * radical P.index : ℕ) : ℝ) ^ (1 + ε) := by
    intro hp_ndvd
    have hle : q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) ≤
        q * (q - 1) * radical P.index :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hrad_d_pos (hnot_p hp_ndvd).2)
    have hrpow :
        ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε) ≤
          ((q * (q - 1) * radical P.index : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by linarith)
    exact lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
  have h3 : ((σ 1 (q ^ (2 * P.m.factorization q)) /
      radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε) <
        K ε * (q : ℝ) * ((q ^ (2 * P.m.factorization q + 2) : ℕ) : ℝ) ^ ε :=
    comp_excess_cancel_rpow_ia hK_pos.le hε hq_prime hcomp
  exact ⟨h1, h2, h3⟩

/-- **[Bloc 2 — Théorème 10]** Couplage *abc* sur la partie hors générateur `nonGeneratorPart P q₀`
lorsque `P.α = 1` : élimination totale de `P.p` au profit de l'indice `P.index` et contrôle de
l'excès puissant hors `q₀`. -/
theorem alpha_one_non_generator_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ q₀ ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
      ((nonGeneratorPart P q₀ ^ 2 * radical (nonGeneratorPart P q₀) : ℕ) : ℝ) <
        K ε ^ (omega P.m - 1) *
          ((radical (nonGeneratorPart P q₀) *
            (radical (nonGeneratorPart P q₀)).totient * P.index : ℕ) : ℝ) ^ (1 + ε) ∧
      ((σ 1 (nonGeneratorPart P q₀ ^ 2) /
          ∏ q ∈ (nonGeneratorPart P q₀).primeFactors,
            radical (σ 1 (q ^ (2 * (nonGeneratorPart P q₀).factorization q))) : ℕ) : ℝ) ^ (1 + ε) <
        K ε ^ (omega P.m - 1) * (2 : ℝ) ^ (1 + ε) *
          ((nonGeneratorPart P q₀ ^ 2 * radical (nonGeneratorPart P q₀) : ℕ) : ℝ) ^ ε *
          ((radical (nonGeneratorPart P q₀)).totient : ℝ) ^ (1 + ε) := by
  obtain ⟨q₀, hq₀_mem, hp_dvd, _, _, _, _, _⟩ :=
    alpha_one_unique_euler_generator n hodd hperf P hα1
  set m' : ℕ := nonGeneratorPart P q₀
  have ⟨hm'_pos, _, _, hm'_pf, hm'_ω, hm'_ω3, hm'_fact,
      hσm'_dvd_d, hm'_sq_lt_σ, hσm'_lt_2, hR_dvd⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_mem hp_dvd
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have hm'_ne0 : m' ≠ 0 := hm'_pos.ne'
  have hne : m'.primeFactors.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hm'_ω3)
  set R : ℕ := ∏ q ∈ m'.primeFactors, radical (σ 1 (q ^ (2 * m'.factorization q)))
  have hprod_lt :
      ∏ q ∈ m'.primeFactors, (q : ℝ) ^ (2 * m'.factorization q + 1) <
        ∏ q ∈ m'.primeFactors,
          (K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * m'.factorization q))) : ℕ) : ℝ) ^ (1 + ε)) := by
    refine prod_lt_prod_pos_real_ia m'.primeFactors _ _ hne
      (fun q hq ↦ pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) _)
      (fun q hq ↦ ?_)
    have hq_m : q ∈ P.m.primeFactors := by
      rw [hm'_pf] at hq
      exact Finset.mem_of_mem_erase hq
    have hcomp := (per_component_abc_bound K hABC n hodd hperf P q hq_m ε hε).1
    rwa [← hm'_fact q hq] at hcomp
  have hLHS : ∏ q ∈ m'.primeFactors, (q : ℝ) ^ (2 * m'.factorization q + 1) =
      ((m' ^ 2 * radical m' : ℕ) : ℝ) := by
    have hnat : ∏ q ∈ m'.primeFactors, q ^ (2 * m'.factorization q + 1) = m' ^ 2 * radical m' := by
      have hm2_prod : ∏ q ∈ m'.primeFactors, q ^ (2 * m'.factorization q) = m' ^ 2 := by
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm'_ne0]
        rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← pow_mul, mul_comm]
      calc
        ∏ q ∈ m'.primeFactors, q ^ (2 * m'.factorization q + 1)
          = ∏ q ∈ m'.primeFactors, (q ^ (2 * m'.factorization q) * q) :=
              Finset.prod_congr rfl fun q _ ↦ pow_succ q _
        _ = (∏ q ∈ m'.primeFactors, q ^ (2 * m'.factorization q)) * ∏ q ∈ m'.primeFactors, q :=
              Finset.prod_mul_distrib
        _ = m' ^ 2 * radical m' := by rw [hm2_prod]; rfl
    rw [← hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    push_cast
    rfl
  have hRHS :
      ∏ q ∈ m'.primeFactors,
          (K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * m'.factorization q))) : ℕ) : ℝ) ^ (1 + ε)) =
        K ε ^ (omega P.m - 1) *
          ((radical m' * (radical m').totient * R : ℕ) : ℝ) ^ (1 + ε) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : m'.primeFactors.card = omega P.m - 1 := hm'_ω
    rw [hcard]
    congr 1
    rw [← prod_rpow_nonneg_ia m'.primeFactors _ (1 + ε) (fun _ _ ↦ Nat.cast_nonneg _)]
    congr 1
    rw [← Nat.cast_prod]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← totient_radical_eq_prod_sub_one m']
    rfl
  have hbase : ((m' ^ 2 * radical m' : ℕ) : ℝ) <
      K ε ^ (omega P.m - 1) * ((radical m' * (radical m').totient * R : ℕ) : ℝ) ^ (1 + ε) := by
    rwa [hLHS, hRHS] at hprod_lt
  have hbound1 : ((m' ^ 2 * radical m' : ℕ) : ℝ) <
      K ε ^ (omega P.m - 1) * ((radical m' * (radical m').totient * P.index : ℕ) : ℝ) ^ (1 + ε) := by
    have hR_le_d : R ≤ P.index := Nat.le_of_dvd (index_pos_ia P) (dvd_trans hR_dvd hσm'_dvd_d)
    have hle : radical m' * (radical m').totient * R ≤
        radical m' * (radical m').totient * P.index :=
      Nat.mul_le_mul_left _ hR_le_d
    have hrpow :
        ((radical m' * (radical m').totient * R : ℕ) : ℝ) ^ (1 + ε) ≤
          ((radical m' * (radical m').totient * P.index : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by linarith)
    exact lt_of_lt_of_le hbase (mul_le_mul_of_nonneg_left hrpow (pow_nonneg hK_pos.le _))
  have hbound2 :
      ((σ 1 (m' ^ 2) / R : ℕ) : ℝ) ^ (1 + ε) <
        K ε ^ (omega P.m - 1) * (2 : ℝ) ^ (1 + ε) *
          ((m' ^ 2 * radical m' : ℕ) : ℝ) ^ ε *
          ((radical m').totient : ℝ) ^ (1 + ε) := by
    have hR_pos : 0 < R := by
      refine Finset.prod_pos fun q hq ↦ ?_
      have hσ_pos := sigma_prime_pow_pos_ia (Nat.prime_of_mem_primeFactors hq)
        (2 * m'.factorization q)
      exact (radical_dvd_self hσ_pos.ne').2
    have hσm'_pos : 0 < σ 1 (m' ^ 2) := lt_of_le_of_lt (Nat.zero_le _) hm'_sq_lt_σ
    have hE'_pos : 0 < σ 1 (m' ^ 2) / R := Nat.div_pos (Nat.le_of_dvd hσm'_pos hR_dvd) hR_pos
    have hE'_rpow_pos : (0 : ℝ) < ((σ 1 (m' ^ 2) / R : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hE'_pos) _
    have hmul : ((m' ^ 2 * radical m' : ℕ) : ℝ) * ((σ 1 (m' ^ 2) / R : ℕ) : ℝ) ^ (1 + ε) <
        K ε ^ (omega P.m - 1) *
          ((radical m' * (radical m').totient * σ 1 (m' ^ 2) : ℕ) : ℝ) ^ (1 + ε) := by
      have hstep := mul_lt_mul_of_pos_right hbase hE'_rpow_pos
      have hrhs :
          K ε ^ (omega P.m - 1) * ((radical m' * (radical m').totient * R : ℕ) : ℝ) ^ (1 + ε) *
              ((σ 1 (m' ^ 2) / R : ℕ) : ℝ) ^ (1 + ε) =
            K ε ^ (omega P.m - 1) *
              ((radical m' * (radical m').totient * σ 1 (m' ^ 2) : ℕ) : ℝ) ^ (1 + ε) := by
        rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
        congr 2
        have hnat : radical m' * (radical m').totient * R * (σ 1 (m' ^ 2) / R) =
            radical m' * (radical m').totient * σ 1 (m' ^ 2) := by
          rw [mul_assoc (radical m' * (radical m').totient), Nat.mul_div_cancel' hR_dvd]
        rw [hnat]
      rwa [hrhs] at hstep
    have hX_pos : 0 < m' ^ 2 * radical m' :=
      Nat.mul_pos (pow_pos hm'_pos 2) (radical_dvd_self hm'_pos.ne').2
    have hM_le : radical m' * (radical m').totient * σ 1 (m' ^ 2) ≤
        2 * (m' ^ 2 * radical m') * (radical m').totient := by
      calc
        radical m' * (radical m').totient * σ 1 (m' ^ 2)
          ≤ radical m' * (radical m').totient * (2 * m' ^ 2) :=
            Nat.mul_le_mul_left _ hσm'_lt_2.le
        _ = 2 * (m' ^ 2 * radical m') * (radical m').totient := by ring
    exact excess_cancel_rpow_ia (pow_nonneg hK_pos.le _) hε hX_pos hM_le hmul
  exact ⟨q₀, hq₀_mem, hp_dvd, hbound1, hbound2⟩

/-! ### Bloc 3 — Variantes `BakerExplicitABCStmt`, optimisation explicite de `ε` et filtre anti-*spoof* -/

/-- Nombre de facteurs premiers distincts `ω((q - 1) * σ(q ^ (2 * v_q(m))) * q ^ (2 * v_q(m) + 1))`
intervenant dans l'exposant de `ε⁻¹` de la borne *abc* explicite de Baker sur la composante `q`. -/
@[expose] def componentBakerOmega {n : ℕ} (P : OddPerfectParams n) (q : ℕ) : ℕ :=
  omega ((q - 1) * σ 1 (q ^ (2 * P.m.factorization q)) * q ^ (2 * P.m.factorization q + 1))

/-- Somme globale des exposants de Baker sur toutes les composantes primaires de `P.m`. -/
@[expose] def globalBakerOmega {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∑ q ∈ P.m.primeFactors, componentBakerOmega P q

/-- **[Bloc 3 — Théorème 11a]** Encadrement de `componentBakerOmega P q` pour toute composante
primaire `q ∈ P.m.primeFactors` : `3 ≤ componentBakerOmega P q ≤ 1 + ω(q - 1) + ω(σ(q ^ (2 * e_q)))`. -/
theorem componentBakerOmega_bounds (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (q : ℕ) (hq : q ∈ P.m.primeFactors) :
    3 ≤ componentBakerOmega P q ∧
    componentBakerOmega P q ≤
      1 + omega (q - 1) + omega (σ 1 (q ^ (2 * P.m.factorization q))) := by
  let _ := hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_ia hodd P hq
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  set e : ℕ := P.m.factorization q
  set S : ℕ := σ 1 (q ^ (2 * e))
  set M : ℕ := (q - 1) * S * q ^ (2 * e + 1)
  have he1 : 1 ≤ e :=
    (hq_prime.dvd_iff_one_le_factorization (m_pos_ia P).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have hS_pos : 0 < S := sigma_prime_pow_pos_ia hq_prime (2 * e)
  have hM_ne0 : M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) hS_pos.ne') (pow_ne_zero (2 * e + 1) hq_prime.ne_zero)
  have hS_gt1 : 1 < S := by
    have hlt : q ^ (2 * e) < S := prime_pow_lt_sigma_ia hq_prime (by omega)
    have hge1 : 1 ≤ q ^ (2 * e) := Nat.one_le_pow (2 * e) q hq_prime.pos
    omega
  have hS_odd : Odd S := by
    rw [← Nat.not_even_iff_odd]
    dsimp only [S]
    rw [even_sigma_one_prime_pow_iff hq_prime hq_odd]
    exact Nat.not_odd_iff_even.mpr (even_two_mul e)
  obtain ⟨r, hr_mem⟩ := Nat.nonempty_primeFactors.mpr hS_gt1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_S : r ∣ S := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_ne2 : r ≠ 2 := by
    intro h2
    have h2_dvd : 2 ∣ S := h2 ▸ hr_dvd_S
    exact (Nat.not_even_iff_odd.mpr hS_odd) (even_iff_two_dvd.mpr h2_dvd)
  have hr_neq : r ≠ q := by
    intro hq_eq
    have hq_dvd_S : q ∣ S := hq_eq ▸ hr_dvd_S
    have hcop := coprime_prime_sigma_one_prime_pow hq_prime (2 * e)
    exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hq_dvd_S)
  have h2_dvd_M : 2 ∣ M := by
    have h2_sub : 2 ∣ q - 1 := by
      have := Nat.odd_iff.mp hq_odd
      omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2_sub S) _
  have hq_dvd_M : q ∣ M :=
    dvd_mul_of_dvd_right (dvd_pow_self q (by omega : 2 * e + 1 ≠ 0)) _
  have hr_dvd_M : r ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_dvd_S (q - 1)) _
  have hsub : ({2, q, r} : Finset ℕ) ⊆ M.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_M, hM_ne0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_M, hM_ne0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_M, hM_ne0⟩
  have hcard3 : ({2, q, r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_pair hr_neq.symm]
  have hlb : 3 ≤ componentBakerOmega P q := by
    change 3 ≤ M.primeFactors.card
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have hub : componentBakerOmega P q ≤ 1 + omega (q - 1) + omega S := by
    change M.primeFactors.card ≤ 1 + (q - 1).primeFactors.card + S.primeFactors.card
    have hpf_M : M.primeFactors = ((q - 1).primeFactors ∪ S.primeFactors) ∪ {q} := by
      dsimp only [M]
      rw [Nat.primeFactors_mul (mul_ne_zero (by omega) hS_pos.ne')
          (pow_ne_zero (2 * e + 1) hq_prime.ne_zero),
        Nat.primeFactors_mul (by omega) hS_pos.ne',
        Nat.primeFactors_prime_pow (by omega : 2 * e + 1 ≠ 0) hq_prime]
    rw [hpf_M]
    have h1 := Finset.card_union_le ((q - 1).primeFactors ∪ S.primeFactors) {q}
    have h2 := Finset.card_union_le (q - 1).primeFactors S.primeFactors
    have h3 : ({q} : Finset ℕ).card = 1 := Finset.card_singleton q
    omega
  exact ⟨hlb, hub⟩

/-- **[Bloc 3 — Théorème 11b]** Encadrement global de `globalBakerOmega P` et identité de double
comptage `∑_{q ∣ m} ω(σ(q ^ (2 * e_q))) = ∑_{r ∣ n} inDeg_m(r)`. -/
theorem globalBakerOmega_bounds (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    3 * omega P.m ≤ globalBakerOmega P ∧
    12 ≤ globalBakerOmega P ∧
    ∑ q ∈ P.m.primeFactors, omega (σ 1 (q ^ (2 * P.m.factorization q))) =
      ∑ r ∈ n.primeFactors, primeFactorInDegreeFromM P r ∧
    globalBakerOmega P ≤
      omega P.m + (∑ q ∈ P.m.primeFactors, omega (q - 1)) +
        ∑ r ∈ n.primeFactors, primeFactorInDegreeFromM P r := by
  have h3ω : 3 * omega P.m ≤ globalBakerOmega P := by
    unfold globalBakerOmega
    have hsum : ∑ _q ∈ P.m.primeFactors, 3 ≤
        ∑ q ∈ P.m.primeFactors, componentBakerOmega P q :=
      Finset.sum_le_sum fun q hq ↦ (componentBakerOmega_bounds n hodd hperf P q hq).1
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have h12 : 12 ≤ globalBakerOmega P := by
    have h5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    omega
  have hdouble :
      ∑ q ∈ P.m.primeFactors, omega (σ 1 (q ^ (2 * P.m.factorization q))) =
        ∑ r ∈ n.primeFactors, primeFactorInDegreeFromM P r := by
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    have hσm_dvd_n : σ 1 (P.m ^ 2) ∣ n := by
      rw [sigma_m_sq_eq_pow_mul_index_ia P]
      conv_rhs => rw [P.hn_eq]
      exact mul_dvd_mul_left (P.p ^ P.α) hd_dvd_m2
    have hrewrite : ∀ q ∈ P.m.primeFactors,
        omega (σ 1 (q ^ (2 * P.m.factorization q))) =
          ∑ r ∈ n.primeFactors,
            if r ∣ σ 1 (q ^ (2 * P.m.factorization q)) then 1 else 0 := by
      intro q hq
      have hσ_pos := sigma_prime_pow_pos_ia (Nat.prime_of_mem_primeFactors hq)
        (2 * P.m.factorization q)
      have hσ_dvd_n : σ 1 (q ^ (2 * P.m.factorization q)) ∣ n := by
        refine dvd_trans ?_ hσm_dvd_n
        rw [sigma_m_sq_eq_prod_components_ia P]
        exact Finset.dvd_prod_of_mem _ hq
      have hfilt : n.primeFactors.filter (fun r ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))) =
          (σ 1 (q ^ (2 * P.m.factorization q))).primeFactors := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hr_p, _, _⟩, hr_dvd⟩
          exact ⟨hr_p, hr_dvd, hσ_pos.ne'⟩
        · rintro ⟨hr_p, hr_dvd, _⟩
          exact ⟨⟨hr_p, dvd_trans hr_dvd hσ_dvd_n, hperf.2.ne'⟩, hr_dvd⟩
      unfold omega
      rw [← hfilt, Finset.card_filter]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.card_filter]
    rfl
  have hub : globalBakerOmega P ≤
      omega P.m + (∑ q ∈ P.m.primeFactors, omega (q - 1)) +
        ∑ r ∈ n.primeFactors, primeFactorInDegreeFromM P r := by
    unfold globalBakerOmega
    calc
      ∑ q ∈ P.m.primeFactors, componentBakerOmega P q
        ≤ ∑ q ∈ P.m.primeFactors,
            (1 + omega (q - 1) + omega (σ 1 (q ^ (2 * P.m.factorization q)))) :=
          Finset.sum_le_sum fun q hq ↦ (componentBakerOmega_bounds n hodd hperf P q hq).2
      _ = (∑ _q ∈ P.m.primeFactors, 1) + (∑ q ∈ P.m.primeFactors, omega (q - 1)) +
            ∑ q ∈ P.m.primeFactors, omega (σ 1 (q ^ (2 * P.m.factorization q))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = omega P.m + (∑ q ∈ P.m.primeFactors, omega (q - 1)) +
            ∑ r ∈ n.primeFactors, primeFactorInDegreeFromM P r := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hdouble]
          rfl
  exact ⟨h3ω, h12, hdouble, hub⟩

/-- **[Bloc 3 — Théorème 12]** Bornes *abc* explicites de Baker par composante primaire (en `ε`
libre, après optimisation explicite de `ε`, et sur l'excès puissant local). -/
theorem baker_per_component_abc_bound (hBaker : BakerExplicitABCStmt) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        ∀ q ∈ P.m.primeFactors,
          (∀ ε : ℝ, 0 < ε →
            (q : ℝ) ^ (2 * P.m.factorization q + 1) <
              C * ε ^ (-(componentBakerOmega P q : ℤ)) *
                ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε)) ∧
          (q : ℝ) ^ (2 * P.m.factorization q + 1) <
            C * (Real.exp 1 *
              Real.log ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) /
              (componentBakerOmega P q : ℝ)) ^ componentBakerOmega P q *
              ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ∧
          ((σ 1 (q ^ (2 * P.m.factorization q)) /
              radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) <
            C * (Real.exp 1 * ((2 * P.m.factorization q + 2 : ℕ) : ℝ) *
              Real.log (q : ℝ) / (componentBakerOmega P q : ℝ)) ^ componentBakerOmega P q *
              (q : ℝ) := by
  obtain ⟨C, hC_pos, hBaker_all⟩ := hBaker
  refine ⟨C, hC_pos, fun n hodd hperf P q hq ↦ ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_ia hodd P hq
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  set e : ℕ := P.m.factorization q
  set S : ℕ := σ 1 (q ^ (2 * e))
  set w : ℕ := componentBakerOmega P q
  have hS_pos : 0 < S := sigma_prime_pow_pos_ia hq_prime (2 * e)
  have hb_pos : 0 < (q - 1) * S := Nat.mul_pos (by omega) hS_pos
  have heq : 1 + (q - 1) * S = q ^ (2 * e + 1) := one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
  have hrad_le : radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) ≤ q * (q - 1) * radical S := by
    rw [one_mul]
    have h1 := radical_mul_le hb_pos.ne' (pow_ne_zero (2 * e + 1) hq_prime.ne_zero)
    have h2 := radical_mul_le (by omega : q - 1 ≠ 0) hS_pos.ne'
    have hq1_le : radical (q - 1) ≤ q - 1 :=
      Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1
    have hqp_le : radical (q ^ (2 * e + 1)) ≤ q :=
      le_trans (radical_pow_le (2 * e + 1))
        (Nat.le_of_dvd hq_prime.pos (radical_dvd_self hq_prime.ne_zero).1)
    calc
      radical ((q - 1) * S * q ^ (2 * e + 1))
        ≤ radical ((q - 1) * S) * radical (q ^ (2 * e + 1)) := h1
      _ ≤ (radical (q - 1) * radical S) * q := Nat.mul_le_mul h2 hqp_le
      _ ≤ ((q - 1) * radical S) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ hq1_le)
      _ = q * (q - 1) * radical S := by ring
  have hw_ge3 : 3 ≤ w := (componentBakerOmega_bounds n hodd hperf P q hq).1
  have h1 : ∀ ε : ℝ, 0 < ε →
      (q : ℝ) ^ (2 * e + 1) <
        C * ε ^ (-(w : ℤ)) * ((q * (q - 1) * radical S : ℕ) : ℝ) ^ (1 + ε) := by
    intro ε hε
    have habc_raw := hBaker_all ε hε 1 ((q - 1) * S) (q ^ (2 * e + 1))
      Nat.one_pos hb_pos heq (Nat.coprime_one_left _)
    have hω_eq : omega (1 * ((q - 1) * S) * q ^ (2 * e + 1)) = w := by
      rw [one_mul]
      rfl
    rw [hω_eq] at habc_raw
    have hcoef_pos : 0 < C * ε ^ (-(w : ℤ)) := mul_pos hC_pos (zpow_pos hε _)
    have hpow_le :
        ((radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) : ℕ) : ℝ) ^ (1 + ε) ≤
          ((q * (q - 1) * radical S : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by linarith)
    calc
      (q : ℝ) ^ (2 * e + 1) = ((q ^ (2 * e + 1) : ℕ) : ℝ) := by push_cast; rfl
      _ < C * ε ^ (-(w : ℤ)) *
            ((radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) : ℕ) : ℝ) ^ (1 + ε) := habc_raw
      _ ≤ C * ε ^ (-(w : ℤ)) * ((q * (q - 1) * radical S : ℕ) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hpow_le hcoef_pos.le
  have h2 : (q : ℝ) ^ (2 * e + 1) <
      C * (Real.exp 1 * Real.log ((q * (q - 1) * radical S : ℕ) : ℝ) / (w : ℝ)) ^ w *
        ((q * (q - 1) * radical S : ℕ) : ℝ) := by
    have hradS_pos : 0 < radical S := (radical_dvd_self hS_pos.ne').2
    have hB_gt1_nat : 1 < q * (q - 1) * radical S := by
      have h6 : 6 ≤ q * (q - 1) := Nat.mul_le_mul hq3 (by omega : 2 ≤ q - 1)
      have hmul : 6 * 1 ≤ q * (q - 1) * radical S := Nat.mul_le_mul h6 hradS_pos
      omega
    have hB_gt1 : (1 : ℝ) < ((q * (q - 1) * radical S : ℕ) : ℝ) := by exact_mod_cast hB_gt1_nat
    have hB_pos : (0 : ℝ) < ((q * (q - 1) * radical S : ℕ) : ℝ) := lt_trans zero_lt_one hB_gt1
    refine baker_optimize_eps_mul (by omega : 1 ≤ w) hB_gt1 fun ε hε ↦ ?_
    have hstep := h1 ε hε
    rwa [Real.rpow_add hB_pos, Real.rpow_one, ← mul_assoc] at hstep
  have h3 : ((S / radical S : ℕ) : ℝ) <
      C * (Real.exp 1 * ((2 * e + 2 : ℕ) : ℝ) * Real.log (q : ℝ) / (w : ℝ)) ^ w * (q : ℝ) := by
    have ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hS_pos.ne'
    have hE_pos : 0 < S / radical S := Nat.div_pos (Nat.le_of_dvd hS_pos hrad_dvd) hrad_pos
    have hE_ge1 : (1 : ℝ) ≤ ((S / radical S : ℕ) : ℝ) := by exact_mod_cast hE_pos
    have hB2_gt1_nat : 1 < q ^ (2 * e + 2) := by
      have h1_lt : 1 < q := by omega
      exact one_lt_pow₀ h1_lt (by omega)
    have hB2_gt1 : (1 : ℝ) < ((q ^ (2 * e + 2) : ℕ) : ℝ) := by exact_mod_cast hB2_gt1_nat
    have hopt : ((S / radical S : ℕ) : ℝ) <
        C * (Real.exp 1 * Real.log ((q ^ (2 * e + 2) : ℕ) : ℝ) / (w : ℝ)) ^ w * (q : ℝ) := by
      refine baker_optimize_eps_mul (by omega : 1 ≤ w) hB2_gt1 fun ε hε ↦ ?_
      have hcoef_pos : 0 < C * ε ^ (-(w : ℤ)) := mul_pos hC_pos (zpow_pos hε _)
      have hexcess := comp_excess_cancel_rpow_ia hcoef_pos.le hε hq_prime (h1 ε hε)
      have hle_lhs : ((S / radical S : ℕ) : ℝ) ≤ ((S / radical S : ℕ) : ℝ) ^ (1 + ε) := by
        conv_lhs => rw [← Real.rpow_one ((S / radical S : ℕ) : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hE_ge1 (by linarith)
      exact lt_of_le_of_lt hle_lhs hexcess
    have hlog_eq : Real.log ((q ^ (2 * e + 2) : ℕ) : ℝ) =
        ((2 * e + 2 : ℕ) : ℝ) * Real.log (q : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    rwa [hlog_eq, ← mul_assoc] at hopt
  exact ⟨h1, h2, h3⟩

/-- **[Bloc 3 — Théorème 13]** Couplage global multi-composantes sous `BakerExplicitABCStmt`,
avec optimisation explicite de `ε` sur `m ^ 2 * rad(m)`, l'excès puissant global
`sigmaPowerfulExcess P`, et `P.p ^ (P.α - omega P.m)`. -/
theorem baker_global_multicomponent_abc_bound (hBaker : BakerExplicitABCStmt) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        (∀ ε : ℝ, 0 < ε →
          ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
            C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
              ((radical P.m * (radical P.m).totient *
                P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) ∧
          (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
            C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) * (2 : ℝ) ^ (1 + ε) *
              ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
              ((radical P.m).totient : ℝ) ^ (1 + ε)) ∧
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
          C ^ omega P.m *
            (Real.exp 1 *
              Real.log ((radical P.m * (radical P.m).totient *
                P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) /
              (globalBakerOmega P : ℝ)) ^ globalBakerOmega P *
            ((radical P.m * (radical P.m).totient *
              P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ∧
        (sigmaPowerfulExcess P : ℝ) <
          C ^ omega P.m *
            (Real.exp 1 *
              Real.log ((2 * P.m ^ 2 * radical P.m * (radical P.m).totient : ℕ) : ℝ) /
              (globalBakerOmega P : ℝ)) ^ globalBakerOmega P *
            ((2 * (radical P.m).totient : ℕ) : ℝ) ∧
        ((P.p ^ (P.α - omega P.m) : ℕ) : ℝ) <
          C ^ omega P.m *
            (Real.exp 1 *
              Real.log ((2 * P.m ^ 2 * radical P.m * (radical P.m).totient : ℕ) : ℝ) /
              (globalBakerOmega P : ℝ)) ^ globalBakerOmega P *
            ((2 * (radical P.m).totient : ℕ) : ℝ) := by
  obtain ⟨C, hC_pos, hcomp⟩ := baker_per_component_abc_bound hBaker
  refine ⟨C, hC_pos, fun n hodd hperf P ↦ ?_⟩
  have hm_pos : 0 < P.m := m_pos_ia P
  have hW_ge12 : 12 ≤ globalBakerOmega P := (globalBakerOmega_bounds n hodd hperf P).2.1
  have ⟨hE_pos, _, hE_prod, _, hp_dvd_E⟩ := sigmaPowerfulExcess_spec n hodd hperf P
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  have htot_pos : 0 < (radical P.m).totient := Nat.totient_pos.mpr hrad_m_pos
  have hX_pos : 0 < P.m ^ 2 * radical P.m := Nat.mul_pos (pow_pos hm_pos 2) hrad_m_pos
  have hm_card_pos : 0 < P.m.primeFactors.card := by
    have h4 := four_le_omega n hodd hperf
    have hω_eq := (omega_and_radical_eq_of_params n P).2.2.1
    change 0 < omega P.m
    omega
  have hne : P.m.primeFactors.Nonempty := Finset.card_pos.mp hm_card_pos
  have hbase : ∀ ε : ℝ, 0 < ε →
      ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
        C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
          ((radical P.m * (radical P.m).totient *
            ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε) := by
    intro ε hε
    have hprod_lt :
        ∏ q ∈ P.m.primeFactors, (q : ℝ) ^ (2 * P.m.factorization q + 1) <
          ∏ q ∈ P.m.primeFactors,
            (C * ε ^ (-(componentBakerOmega P q : ℤ)) *
              ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε)) := by
      refine prod_lt_prod_pos_real_ia P.m.primeFactors _ _ hne
        (fun q hq ↦ pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) _)
        (fun q hq ↦ (hcomp n hodd hperf P q hq).1 ε hε)
    have hLHS : ∏ q ∈ P.m.primeFactors, (q : ℝ) ^ (2 * P.m.factorization q + 1) =
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) := by
      have hnat : ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q + 1) = P.m ^ 2 * radical P.m := by
        have hm2_prod : ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) = P.m ^ 2 := by
          conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
          rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [← pow_mul, mul_comm]
        calc
          ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q + 1)
            = ∏ q ∈ P.m.primeFactors, (q ^ (2 * P.m.factorization q) * q) :=
                Finset.prod_congr rfl fun q _ ↦ pow_succ q _
          _ = (∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q)) * ∏ q ∈ P.m.primeFactors, q :=
                Finset.prod_mul_distrib
          _ = P.m ^ 2 * radical P.m := by rw [hm2_prod]; rfl
      rw [← hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      push_cast
      rfl
    have hRHS :
        ∏ q ∈ P.m.primeFactors,
            (C * ε ^ (-(componentBakerOmega P q : ℤ)) *
              ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε)) =
          C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
            ((radical P.m * (radical P.m).totient *
              ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        prod_zpow_neg_nat_ia P.m.primeFactors (componentBakerOmega P) hε]
      congr 1
      rw [← prod_rpow_nonneg_ia P.m.primeFactors _ (1 + ε) (fun _ _ ↦ Nat.cast_nonneg _)]
      congr 1
      rw [← Nat.cast_prod]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← totient_radical_eq_prod_sub_one P.m,
        graph_indegree_radical_identity n hodd hperf P]
      rfl
    rwa [hLHS, hRHS] at hprod_lt
  have hfree : ∀ ε : ℝ, 0 < ε →
      ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
        C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
          ((radical P.m * (radical P.m).totient *
            P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) ∧
      (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
        C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) * (2 : ℝ) ^ (1 + ε) *
          ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
          ((radical P.m).totient : ℝ) ^ (1 + ε) := by
    intro ε hε
    have hcoef_pos : 0 < C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) :=
      mul_pos (pow_pos hC_pos _) (zpow_pos hε _)
    have hfa : ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
        C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
          ((radical P.m * (radical P.m).totient *
            P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) := by
      have hdvd_min := (prod_primeFactorInDegreeFromM_split_and_dvd n P).2.1
      have hpos_min : 0 < P.p ^ min P.α (omega P.m) * P.index :=
        Nat.mul_pos (pow_pos P.hp_prime.pos _) (index_pos_ia P)
      have hle_min :
          radical P.m * (radical P.m).totient *
              ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r ≤
            radical P.m * (radical P.m).totient * P.p ^ min P.α (omega P.m) * P.index := by
        rw [mul_assoc (radical P.m * (radical P.m).totient)]
        exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos_min hdvd_min)
      have hrpow :
          ((radical P.m * (radical P.m).totient *
              ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε) ≤
            ((radical P.m * (radical P.m).totient *
              P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle_min) (by linarith)
      exact lt_of_lt_of_le (hbase ε hε) (mul_le_mul_of_nonneg_left hrpow hcoef_pos.le)
    have hfb : (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
        C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) * (2 : ℝ) ^ (1 + ε) *
          ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
          ((radical P.m).totient : ℝ) ^ (1 + ε) := by
      have hE_rpow_pos : (0 : ℝ) < (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hE_pos) _
      have hmul : ((P.m ^ 2 * radical P.m : ℕ) : ℝ) * (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) <
          (C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ))) *
            ((radical P.m * (radical P.m).totient * P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) := by
        have hstep := mul_lt_mul_of_pos_right (hbase ε hε) hE_rpow_pos
        have hrhs :
            C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
                ((radical P.m * (radical P.m).totient *
                  ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε) *
                (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) =
              C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
                ((radical P.m * (radical P.m).totient * P.p ^ P.α * P.index : ℕ) : ℝ) ^ (1 + ε) := by
          rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
          congr 2
          have hnat :
              radical P.m * (radical P.m).totient *
                  (∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) *
                  sigmaPowerfulExcess P =
                radical P.m * (radical P.m).totient * P.p ^ P.α * P.index := by
            rw [mul_assoc (radical P.m * (radical P.m).totient), hE_prod]
            ring
          rw [hnat]
        rwa [hrhs] at hstep
      have hM_le : radical P.m * (radical P.m).totient * P.p ^ P.α * P.index ≤
          2 * (P.m ^ 2 * radical P.m) * (radical P.m).totient := by
        have hlt := (sigma_m_sq_lt_two_mul_m_sq n P).2
        calc
          radical P.m * (radical P.m).totient * P.p ^ P.α * P.index
            = (radical P.m * (radical P.m).totient) * (P.p ^ P.α * P.index) := by ring
          _ ≤ (radical P.m * (radical P.m).totient) * (2 * P.m ^ 2) :=
              Nat.mul_le_mul_left _ hlt.le
          _ = 2 * (P.m ^ 2 * radical P.m) * (radical P.m).totient := by ring
      exact excess_cancel_rpow_ia hcoef_pos.le hε hX_pos hM_le hmul
    exact ⟨hfa, hfb⟩
  have hopt1 : ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
      C ^ omega P.m *
        (Real.exp 1 *
          Real.log ((radical P.m * (radical P.m).totient *
            P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) /
          (globalBakerOmega P : ℝ)) ^ globalBakerOmega P *
        ((radical P.m * (radical P.m).totient *
          P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) := by
    have hd15 : 15 ≤ P.index := fifteen_le_index n hodd hperf P
    have hB1_nat : 1 < radical P.m * (radical P.m).totient *
        P.p ^ min P.α (omega P.m) * P.index := by
      have h1 : 1 ≤ radical P.m * (radical P.m).totient * P.p ^ min P.α (omega P.m) :=
        Nat.mul_pos (Nat.mul_pos hrad_m_pos htot_pos) (pow_pos P.hp_prime.pos _)
      have hmul := Nat.mul_le_mul h1 hd15
      omega
    have hB1_gt1 : (1 : ℝ) < ((radical P.m * (radical P.m).totient *
        P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) := by exact_mod_cast hB1_nat
    have hB1_pos : (0 : ℝ) < ((radical P.m * (radical P.m).totient *
        P.p ^ min P.α (omega P.m) * P.index : ℕ) : ℝ) := lt_trans zero_lt_one hB1_gt1
    refine baker_optimize_eps_mul (by omega : 1 ≤ globalBakerOmega P) hB1_gt1 fun ε hε ↦ ?_
    have hstep := (hfree ε hε).1
    rwa [Real.rpow_add hB1_pos, Real.rpow_one, ← mul_assoc] at hstep
  have hopt2 : (sigmaPowerfulExcess P : ℝ) <
      C ^ omega P.m *
        (Real.exp 1 *
          Real.log ((2 * P.m ^ 2 * radical P.m * (radical P.m).totient : ℕ) : ℝ) /
          (globalBakerOmega P : ℝ)) ^ globalBakerOmega P *
        ((2 * (radical P.m).totient : ℕ) : ℝ) := by
    have hB2_nat : 1 < 2 * P.m ^ 2 * radical P.m * (radical P.m).totient := by
      have h1 : 1 ≤ P.m ^ 2 * radical P.m * (radical P.m).totient :=
        Nat.mul_pos hX_pos htot_pos
      have heq : 2 * P.m ^ 2 * radical P.m * (radical P.m).totient =
          2 * (P.m ^ 2 * radical P.m * (radical P.m).totient) := by ring
      omega
    have hB2_gt1 : (1 : ℝ) < ((2 * P.m ^ 2 * radical P.m * (radical P.m).totient : ℕ) : ℝ) := by
      exact_mod_cast hB2_nat
    have hE_ge1 : (1 : ℝ) ≤ (sigmaPowerfulExcess P : ℝ) := by exact_mod_cast hE_pos
    have htot_pos_r : (0 : ℝ) < ((radical P.m).totient : ℝ) := by exact_mod_cast htot_pos
    refine baker_optimize_eps_mul (by omega : 1 ≤ globalBakerOmega P) hB2_gt1 fun ε hε ↦ ?_
    have hstep := (hfree ε hε).2
    have hle_lhs : (sigmaPowerfulExcess P : ℝ) ≤ (sigmaPowerfulExcess P : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (sigmaPowerfulExcess P : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hE_ge1 (by linarith)
    have hrhs :
        C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) * (2 : ℝ) ^ (1 + ε) *
            ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε * ((radical P.m).totient : ℝ) ^ (1 + ε) =
          C ^ omega P.m * ε ^ (-(globalBakerOmega P : ℤ)) *
            ((2 * (radical P.m).totient : ℕ) : ℝ) *
            ((2 * P.m ^ 2 * radical P.m * (radical P.m).totient : ℕ) : ℝ) ^ ε := by
      have hB2_rpow :
          ((2 * P.m ^ 2 * radical P.m * (radical P.m).totient : ℕ) : ℝ) ^ ε =
            (2 : ℝ) ^ ε * ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ε *
              ((radical P.m).totient : ℝ) ^ ε := by
        have hnat_eq : 2 * P.m ^ 2 * radical P.m * (radical P.m).totient =
            2 * (P.m ^ 2 * radical P.m) * (radical P.m).totient := by ring
        rw [hnat_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
          Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      rw [hB2_rpow, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_add htot_pos_r, Real.rpow_one, Nat.cast_mul 2 (radical P.m).totient,
        Nat.cast_ofNat]
      ring
    rw [hrhs] at hstep
    exact lt_of_le_of_lt hle_lhs hstep
  have hopt3 : ((P.p ^ (P.α - omega P.m) : ℕ) : ℝ) <
      C ^ omega P.m *
        (Real.exp 1 *
          Real.log ((2 * P.m ^ 2 * radical P.m * (radical P.m).totient : ℕ) : ℝ) /
          (globalBakerOmega P : ℝ)) ^ globalBakerOmega P *
        ((2 * (radical P.m).totient : ℕ) : ℝ) := by
    have hle : P.p ^ (P.α - omega P.m) ≤ sigmaPowerfulExcess P := Nat.le_of_dvd hE_pos hp_dvd_E
    exact lt_of_le_of_lt (by exact_mod_cast hle) hopt2
  exact ⟨hfree, hopt1, hopt2, hopt3⟩

private theorem radical_prime_ia {p : ℕ} (hp : p.Prime) : radical p = p := by
  unfold radical
  rw [hp.primeFactors, Finset.prod_singleton]

private theorem radical_mul_primes_ia {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    radical (p * q) = p * q := by
  unfold radical
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    Finset.singleton_union, Finset.prod_pair hne]

/-- **[Bloc 3 — Théorème 14 (Filtre anti-*spoof* sur `descartesSpoof`)]** :
La base formelle `22021` du *spoof* de Descartes viole la structure indice/*abc* des vrais nombres
parfaits impairs : `inDeg_m(22021) = 0`, `∏ rad(σ(q ^ 2)) = 22021 * 819` tandis que le produit
pondéré sur les bases formelles `{3, 7, 11, 13, 22021}` ne vaut que `819`, le facteur caché `19`
a degré entrant `2` sans diviser `819`, aucune suppression d'un unique `q₀` ne fait diviser les
autres composantes par `819`, et l'excès puissant formel vaut `1`. -/
theorem descartesSpoof_violates_index_abc_structure :
    let S : Finset ℕ := {3, 7, 11, 13}
    (S.filter fun q ↦ 22021 ∣ σ 1 (q ^ 2)).card = 0 ∧
    ∏ q ∈ S, radical (σ 1 (q ^ 2)) = 22021 * 819 ∧
    ∏ r ∈ ({3, 7, 11, 13, 22021} : Finset ℕ),
      r ^ (S.filter fun q ↦ r ∣ σ 1 (q ^ 2)).card = 819 ∧
    (S.filter fun q ↦ 19 ∣ σ 1 (q ^ 2)).card = 2 ∧ ¬ (19 ∣ 819) ∧
    (∀ q₀ ∈ S, ∃ q ∈ S, q ≠ q₀ ∧ ¬ (σ 1 (q ^ 2) ∣ 819)) ∧
    ∏ q ∈ S, σ 1 (q ^ 2) / radical (σ 1 (q ^ 2)) = 1 := by
  intro S
  have hσ3 : σ 1 (3 ^ 2) = 13 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  have hσ7 : σ 1 (7 ^ 2) = 57 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  have hσ11 : σ 1 (11 ^ 2) = 133 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  have hσ13 : σ 1 (13 ^ 2) = 183 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  have hrad13 : radical 13 = 13 := radical_prime_ia (by norm_num)
  have hrad57 : radical 57 = 57 := by
    rw [show (57 : ℕ) = 3 * 19 by norm_num]
    exact radical_mul_primes_ia (by norm_num) (by norm_num) (by decide)
  have hrad133 : radical 133 = 133 := by
    rw [show (133 : ℕ) = 7 * 19 by norm_num]
    exact radical_mul_primes_ia (by norm_num) (by norm_num) (by decide)
  have hrad183 : radical 183 = 183 := by
    rw [show (183 : ℕ) = 3 * 61 by norm_num]
    exact radical_mul_primes_ia (by norm_num) (by norm_num) (by decide)
  have hf22021 : S.filter (fun q ↦ 22021 ∣ σ 1 (q ^ 2)) = ∅ := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl | rfl)
    · rw [hσ3]; omega
    · rw [hσ7]; omega
    · rw [hσ11]; omega
    · rw [hσ13]; omega
  have hf3 : S.filter (fun q ↦ 3 ∣ σ 1 (q ^ 2)) = {7, 13} := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · rw [hσ3] at hd; omega
      · exact Or.inl rfl
      · rw [hσ11] at hd; omega
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by rw [hσ7]; omega⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rw [hσ13]; omega⟩
  have hf7 : S.filter (fun q ↦ 7 ∣ σ 1 (q ^ 2)) = {11} := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · rw [hσ3] at hd; omega
      · rw [hσ7] at hd; omega
      · rfl
      · rw [hσ13] at hd; omega
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rw [hσ11]; omega⟩
  have hf11 : S.filter (fun q ↦ 11 ∣ σ 1 (q ^ 2)) = ∅ := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl | rfl)
    · rw [hσ3]; omega
    · rw [hσ7]; omega
    · rw [hσ11]; omega
    · rw [hσ13]; omega
  have hf13 : S.filter (fun q ↦ 13 ∣ σ 1 (q ^ 2)) = {3} := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · rfl
      · rw [hσ7] at hd; omega
      · rw [hσ11] at hd; omega
      · rw [hσ13] at hd; omega
    · rintro rfl
      exact ⟨Or.inl rfl, by rw [hσ3]⟩
  have hf19 : S.filter (fun q ↦ 19 ∣ σ 1 (q ^ 2)) = {7, 11} := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · rw [hσ3] at hd; omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hσ13] at hd; omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by rw [hσ7]; omega⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rw [hσ11]; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf22021, Finset.card_empty]
  · dsimp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      hσ3, hσ7, hσ11, hσ13, hrad13, hrad57, hrad133, hrad183]
    norm_num
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      hf3, hf7, hf11, hf13, hf22021,
      Finset.card_pair (by decide), Finset.card_singleton, Finset.card_empty]
    norm_num
  · rw [hf19, Finset.card_pair (by decide)]
  · omega
  · intro q₀ hq₀
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq₀
    rcases hq₀ with rfl | rfl | rfl | rfl
    · refine ⟨7, by decide, by decide, ?_⟩
      rw [hσ7]; omega
    · refine ⟨11, by decide, by decide, ?_⟩
      rw [hσ11]; omega
    · refine ⟨7, by decide, by decide, ?_⟩
      rw [hσ7]; omega
    · refine ⟨7, by decide, by decide, ?_⟩
      rw [hσ7]; omega
  · dsimp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      hσ3, hσ7, hσ11, hσ13, hrad13, hrad57, hrad133, hrad183]
    norm_num

end Strategy.Proofs
