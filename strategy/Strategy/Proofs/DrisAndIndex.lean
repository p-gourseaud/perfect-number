module

public import Mathlib.Data.ZMod.Basic
public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.DrisAndIndexTrack
public import Strategy.Proofs.EulerExponent

/-!
# Preuves de l'Axe 2 (`Strategy.DrisAndIndexTrack`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) :
1. `large_euler_power_forces_small_u` (`GoalLargeEulerPowerForcesSmallUStmt`, inconditionnel) ;
2. `euler_prime_cube_bound` (`GoalEulerPrimeCubeBoundStmt`, sous Acquaah–Konyagin) ;
3. `dris_abundancy_inequality` : inégalité fondamentale de Dris (2012) `I(p ^ α) < I(m)` ;
4. `dris_two_thirds_equivalences` : `3 * p ^ α < 2 * m ^ 2 ↔ 3 ≤ d ↔ d ≠ 1 ↔ p ^ α < m ^ 2` ;
5. `dris_two_thirds_of_alpha_eq_one` : preuve inconditionnelle de `3 * p < 2 * m ^ 2` pour `α = 1` ;
6. `dris_two_thirds_of_no_sf_one` : pont exact `GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt → GoalDrisTwoThirdsBoundStmt` ;
7. `index_one_forces_square_sigma_component` : obstruction inconditionnelle sur `d = 1`
   (existence d'un premier impair `q ∣ m` tel que `σ 1 (q ^ (2 * e)) = p ^ (2 * t)` avec `2 ≤ e`) ;
8. `alpha_one_euler_prime_sq_lt_three_m_sq` : couplage Axe 1 + Axe 2 + Acquaah–Konyagin donnant
   `p ^ 2 < 3 * m ^ 2` (et donc `p < 2 * m`) pour tout nombre parfait impair avec `α = 1`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

private theorem two_mul_m_sq_eq_index_mul_sigma_p {n : ℕ} (P : OddPerfectParams n) :
    2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
  rw [P.hsigma_p]
  dsimp only [OddPerfectParams.m, OddPerfectParams.index]
  ring

private theorem prime_pow_lt_sigma_one_prime_pow {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : 1 ≤ α) :
    p ^ α < σ 1 (p ^ α) := by
  rw [sigma_one_prime_pow hp, sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ range α, p ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr hα⟩
  omega

/-- **[Axe 2 — Théorème 1 (inconditionnel)]** Si `m < p ^ α`, alors `u < 2 * v`. -/
theorem large_euler_power_forces_small_u : GoalLargeEulerPowerForcesSmallUStmt := by
  intro n _ _ P hm_lt
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_one_prime_pow P.hp_prime hα1
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have h1 : P.index * P.m < 2 * P.m ^ 2 := by
    calc
      P.index * P.m < P.index * P.p ^ P.α := Nat.mul_lt_mul_of_pos_left hm_lt hd_pos
      _ < P.index * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hσ_gt hd_pos
      _ = 2 * P.m ^ 2 := (two_mul_m_sq_eq_index_mul_sigma_p P).symm
  have h2 : P.index < 2 * P.m := by
    have h1' : P.index * P.m < (2 * P.m) * P.m := by
      calc
        P.index * P.m < 2 * P.m ^ 2 := h1
        _ = (2 * P.m) * P.m := by ring
    exact Nat.lt_of_mul_lt_mul_right h1'
  have hsu_pos : 0 < P.s * P.u := Nat.mul_pos P.hs_pos P.hu_pos
  have h3 : (P.s * P.u) * P.u < (P.s * P.u) * (2 * P.v) := by
    calc
      (P.s * P.u) * P.u = P.index := by dsimp only [OddPerfectParams.index]; ring
      _ < 2 * P.m := h2
      _ = (P.s * P.u) * (2 * P.v) := by dsimp only [OddPerfectParams.m]; ring
  exact Nat.lt_of_mul_lt_mul_left h3

instance : GoalLargeEulerPowerForcesSmallU := ⟨large_euler_power_forces_small_u⟩

/-- **[Axe 2 — Théorème 2]** Sous `AcquaahKonyaginUpperBoundStmt`, si `p = P₁(n)`, alors
`p ^ 3 < 3 * n`. -/
theorem euler_prime_cube_bound : GoalEulerPrimeCubeBoundStmt := by
  intro hAK n hodd hperf P hp_max
  rw [hp_max]
  exact hAK n hodd hperf

instance : GoalEulerPrimeCubeBound := ⟨euler_prime_cube_bound⟩

/-- Borne stricte d'abondance sur une puissance de premier : `(q - 1) * σ 1 (q ^ e) < q * q ^ e`. -/
theorem pred_mul_sigma_one_prime_pow_lt {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q - 1) * σ 1 (q ^ e) < q * q ^ e := by
  have h := one_add_pred_mul_sigma_one_prime_pow hq e
  rw [pow_succ'] at h
  omega

/-- Pour tout nombre premier `q` et `1 ≤ e`, `σ 1 (q ^ (2 * e)) < (σ 1 (q ^ e)) ^ 2`. -/
theorem sigma_one_prime_pow_two_mul_lt_sq {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    σ 1 (q ^ (2 * e)) < (σ 1 (q ^ e)) ^ 2 := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have h2 := one_add_pred_mul_sigma_one_prime_pow hq e
  have hq2 : 2 ≤ q := hq.two_le
  have hq_sub_pos : 0 < q - 1 := by omega
  have hqe_ge : q ≤ q ^ e := by
    calc
      q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he
  have hmul_lt : (q - 1) ^ 2 * σ 1 (q ^ (2 * e)) < (q - 1) ^ 2 * (σ 1 (q ^ e)) ^ 2 := by
    have hz : ((q - 1 : ℕ) : ℤ) ^ 2 * (σ 1 (q ^ (2 * e)) : ℤ) <
        ((q - 1 : ℕ) : ℤ) ^ 2 * ((σ 1 (q ^ e) : ℕ) : ℤ) ^ 2 := by
      have hz1 : (1 : ℤ) + ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e)) : ℤ) = (q : ℤ) ^ (2 * e + 1) := by
        exact_mod_cast h1
      have hz2 : (1 : ℤ) + ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ e) : ℤ) = (q : ℤ) ^ (e + 1) := by
        exact_mod_cast h2
      have hLHS : ((q - 1 : ℕ) : ℤ) ^ 2 * (σ 1 (q ^ (2 * e)) : ℤ) =
          ((q - 1 : ℕ) : ℤ) * ((q : ℤ) ^ (2 * e + 1) - 1) := by
        have : ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e)) : ℤ) = (q : ℤ) ^ (2 * e + 1) - 1 := by
          linarith
        calc
          ((q - 1 : ℕ) : ℤ) ^ 2 * (σ 1 (q ^ (2 * e)) : ℤ)
            = ((q - 1 : ℕ) : ℤ) * (((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ (2 * e)) : ℤ)) := by ring
          _ = ((q - 1 : ℕ) : ℤ) * ((q : ℤ) ^ (2 * e + 1) - 1) := by rw [this]
      have hRHS : ((q - 1 : ℕ) : ℤ) ^ 2 * ((σ 1 (q ^ e) : ℕ) : ℤ) ^ 2 =
          ((q : ℤ) ^ (e + 1) - 1) ^ 2 := by
        have : ((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ e) : ℤ) = (q : ℤ) ^ (e + 1) - 1 := by linarith
        calc
          ((q - 1 : ℕ) : ℤ) ^ 2 * ((σ 1 (q ^ e) : ℕ) : ℤ) ^ 2
            = (((q - 1 : ℕ) : ℤ) * (σ 1 (q ^ e) : ℤ)) ^ 2 := by ring
          _ = ((q : ℤ) ^ (e + 1) - 1) ^ 2 := by rw [this]
      rw [hLHS, hRHS]
      have hq_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      rw [hq_cast]
      have hpow : (q : ℤ) ^ (2 * e + 1) = (q : ℤ) * ((q : ℤ) ^ e) ^ 2 := by
        rw [pow_succ', ← pow_mul, mul_comm 2 e]
      have hpow2 : (q : ℤ) ^ (e + 1) = (q : ℤ) * (q : ℤ) ^ e := by
        rw [pow_succ']
      rw [hpow, hpow2]
      have hqe_z : (2 : ℤ) ≤ (q : ℤ) ^ e := by
        have : 2 ≤ q ^ e := le_trans hq2 hqe_ge
        exact_mod_cast this
      have hq_z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
      nlinarith
    exact_mod_cast hz
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private theorem prod_lt_prod_nat_of_nonempty {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hs : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs' : s.Nonempty
    · exact Nat.mul_lt_mul_of_lt_of_lt hfa
        (ih hs' fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
      simpa using hfa

private theorem sigma_one_sq_lt_sq_sigma_one {m : ℕ} (hm : 1 < m) :
    σ 1 (m ^ 2) < (σ 1 m) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  have hm2_0 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [sigma_one_eq_prod_primeFactors hm2_0, sigma_one_eq_prod_primeFactors hm0, ← Finset.prod_pow]
  have hpf : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by decide)
  rw [hpf]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  refine prod_lt_prod_nat_of_nonempty m.primeFactors _ _ hne fun q hq ↦ ?_
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hf : (m ^ 2).factorization q = 2 * m.factorization q := by
    rw [Nat.factorization_pow]
    simp
  have he1 : 1 ≤ m.factorization q := by
    have hne0 : m.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq
    omega
  rw [hf]
  exact sigma_one_prime_pow_two_mul_lt_sq hq_prime he1

private theorem one_lt_m_of_params {n : ℕ} (P : OddPerfectParams n) : 1 < P.m := by
  by_contra h
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm1 : P.m = 1 := by omega
  have hσm : σ 1 (P.m ^ 2) = 1 := by rw [hm1]; decide
  have h1 := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h1
  rw [hσm] at h1
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hpα : 5 ≤ P.p ^ P.α := le_trans hp5 (by
    calc P.p = P.p ^ 1 := (pow_one P.p).symm
    _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα1)
  have hsu : 1 ≤ P.s * P.u ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hge5 : 5 ≤ P.p ^ P.α * P.s * P.u ^ 2 := by
    calc
      5 ≤ P.p ^ P.α * 1 := by omega
      _ ≤ P.p ^ P.α * (P.s * P.u ^ 2) := Nat.mul_le_mul_left _ hsu
      _ = P.p ^ P.α * P.s * P.u ^ 2 := by ring
  omega

/-- **[Axe 2 — Théorème 3 (Inégalité fondamentale de Dris 2012, inconditionnelle)]** :
Pour tout nombre parfait impair de paramétrisation canonique `P` :
- `I(p ^ α) < 5 / 4` (`4 * σ 1 (p ^ α) < 5 * p ^ α`) ;
- `8 / 5 < I(m ^ 2)` (`8 * m ^ 2 < 5 * σ 1 (m ^ 2)`) ;
- `I(m ^ 2) < I(m) ^ 2` (`σ 1 (m ^ 2) < (σ 1 m) ^ 2`) ;
- `I(p ^ α) < I(m)` (`σ 1 (p ^ α) * m < p ^ α * σ 1 m`). -/
theorem dris_abundancy_inequality (n : ℕ) (P : OddPerfectParams n) :
    4 * σ 1 (P.p ^ P.α) < 5 * P.p ^ P.α ∧
    8 * P.m ^ 2 < 5 * σ 1 (P.m ^ 2) ∧
    σ 1 (P.m ^ 2) < (σ 1 P.m) ^ 2 ∧
    σ 1 (P.p ^ P.α) * P.m < P.p ^ P.α * σ 1 P.m := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hIp : 4 * σ 1 (P.p ^ P.α) < 5 * P.p ^ P.α := by
    have h := pred_mul_sigma_one_prime_pow_lt P.hp_prime P.α
    have hmul : 4 * (P.p - 1) * σ 1 (P.p ^ P.α) < 4 * P.p * P.p ^ P.α := by
      calc
        4 * (P.p - 1) * σ 1 (P.p ^ P.α) = 4 * ((P.p - 1) * σ 1 (P.p ^ P.α)) := by ring
        _ < 4 * (P.p * P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left h (by decide)
        _ = 4 * P.p * P.p ^ P.α := by ring
    have hle : 4 * P.p ≤ 5 * (P.p - 1) := by omega
    have h2 : (P.p - 1) * (4 * σ 1 (P.p ^ P.α)) < (P.p - 1) * (5 * P.p ^ P.α) := by
      calc
        (P.p - 1) * (4 * σ 1 (P.p ^ P.α)) = 4 * (P.p - 1) * σ 1 (P.p ^ P.α) := by ring
        _ < 4 * P.p * P.p ^ P.α := hmul
        _ ≤ 5 * (P.p - 1) * P.p ^ P.α := Nat.mul_le_mul_right _ hle
        _ = (P.p - 1) * (5 * P.p ^ P.α) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  have hIm2 : 8 * P.m ^ 2 < 5 * σ 1 (P.m ^ 2) := by
    have heq : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * P.p ^ P.α * P.m ^ 2 := by
      rw [P.hsigma_p, P.hsigma_m]
      dsimp only [OddPerfectParams.m]
      ring
    have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
      rw [P.hsigma_m]
      exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)
    have h1 : P.p ^ P.α * (8 * P.m ^ 2) < P.p ^ P.α * (5 * σ 1 (P.m ^ 2)) := by
      calc
        P.p ^ P.α * (8 * P.m ^ 2) = 4 * (2 * P.p ^ P.α * P.m ^ 2) := by ring
        _ = 4 * (σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2)) := by rw [← heq]
        _ = (4 * σ 1 (P.p ^ P.α)) * σ 1 (P.m ^ 2) := by ring
        _ < (5 * P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hIp hσm_pos
        _ = P.p ^ P.α * (5 * σ 1 (P.m ^ 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hsq : σ 1 (P.m ^ 2) < (σ 1 P.m) ^ 2 := sigma_one_sq_lt_sq_sigma_one (one_lt_m_of_params P)
  have hDris : σ 1 (P.p ^ P.α) * P.m < P.p ^ P.α * σ 1 P.m := by
    have hsq_lt : (σ 1 (P.p ^ P.α) * P.m) ^ 2 < (P.p ^ P.α * σ 1 P.m) ^ 2 := by
      have h1 : 16 * (σ 1 (P.p ^ P.α)) ^ 2 < 25 * (P.p ^ P.α) ^ 2 := by
        have h := Nat.mul_lt_mul_of_lt_of_lt hIp hIp
        calc
          16 * (σ 1 (P.p ^ P.α)) ^ 2 = (4 * σ 1 (P.p ^ P.α)) * (4 * σ 1 (P.p ^ P.α)) := by ring
          _ < (5 * P.p ^ P.α) * (5 * P.p ^ P.α) := h
          _ = 25 * (P.p ^ P.α) ^ 2 := by ring
      have h2 : 8 * P.m ^ 2 < 5 * (σ 1 P.m) ^ 2 :=
        lt_trans hIm2 (Nat.mul_lt_mul_of_pos_left hsq (by decide))
      have hmul := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      have h128 : 128 * (σ 1 (P.p ^ P.α) * P.m) ^ 2 < 125 * (P.p ^ P.α * σ 1 P.m) ^ 2 := by
        calc
          128 * (σ 1 (P.p ^ P.α) * P.m) ^ 2
            = (16 * (σ 1 (P.p ^ P.α)) ^ 2) * (8 * P.m ^ 2) := by ring
          _ < (25 * (P.p ^ P.α) ^ 2) * (5 * (σ 1 P.m) ^ 2) := hmul
          _ = 125 * (P.p ^ P.α * σ 1 P.m) ^ 2 := by ring
      omega
    by_contra hle
    have hge : P.p ^ P.α * σ 1 P.m ≤ σ 1 (P.p ^ P.α) * P.m := Nat.le_of_not_lt hle
    have : (P.p ^ P.α * σ 1 P.m) ^ 2 ≤ (σ 1 (P.p ^ P.α) * P.m) ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  exact ⟨hIp, hIm2, hsq, hDris⟩

private theorem index_odd_of_odd {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    Odd P.index := by
  have hd_dvd : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_m2 _
  rcases Nat.even_or_odd P.index with hev | hod
  · exfalso
    have h2n : 2 ∣ n := dvd_trans (even_iff_two_dvd.mp hev) hd_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
  · exact hod

/-- **[Axe 2 — Théorème 4 (Équivalences exactes de la borne de Dris `3 * p ^ α < 2 * m ^ 2`)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P`, les quatre conditions
`3 * p ^ α < 2 * m ^ 2`, `3 ≤ d`, `d ≠ 1` et `p ^ α < m ^ 2` sont équivalentes. -/
theorem dris_two_thirds_equivalences (n : ℕ) (hodd : Odd n) (P : OddPerfectParams n) :
    (3 * P.p ^ P.α < 2 * P.m ^ 2 ↔ 3 ≤ P.index) ∧
    (3 ≤ P.index ↔ P.index ≠ 1) ∧
    (3 * P.p ^ P.α < 2 * P.m ^ 2 ↔ P.p ^ P.α < P.m ^ 2) := by
  have hodd_d : Odd P.index := index_odd_of_odd hodd P
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_one_prime_pow P.hp_prime hα1
  have hIp : 4 * σ 1 (P.p ^ P.α) < 5 * P.p ^ P.α := (dris_abundancy_inequality n P).1
  have h2m2 : 2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := two_mul_m_sq_eq_index_mul_sigma_p P
  have h_ge3_iff_ne1 : 3 ≤ P.index ↔ P.index ≠ 1 := by
    have hm2 : P.index % 2 = 1 := Nat.odd_iff.mp hodd_d
    omega
  have h_lt_of_ge3 : 3 ≤ P.index → 3 * P.p ^ P.α < 2 * P.m ^ 2 := by
    intro h3
    rw [h2m2]
    calc
      3 * P.p ^ P.α < 3 * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hσ_gt (by decide)
      _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ h3
  have h_d1_implies_m2_lt : P.index = 1 → P.m ^ 2 < P.p ^ P.α := by
    intro hd1
    rw [hd1, one_mul] at h2m2
    omega
  refine ⟨⟨?_, h_lt_of_ge3⟩, h_ge3_iff_ne1, ⟨?_, ?_⟩⟩
  · intro hlt
    rw [h_ge3_iff_ne1]
    intro hd1
    have := h_d1_implies_m2_lt hd1
    omega
  · intro hlt
    omega
  · intro hlt
    apply h_lt_of_ge3
    rw [h_ge3_iff_ne1]
    intro hd1
    have := h_d1_implies_m2_lt hd1
    omega

/-- **[Axe 2 — Théorème 5 (Preuve inconditionnelle de `3 * p < 2 * m ^ 2` pour `α = 1`)]** :
Lorsque `α = 1`, l'indice `d` ne peut valoir `1`, donc `3 ≤ d` et `3 * p < 2 * m ^ 2`. -/
theorem dris_two_thirds_of_alpha_eq_one (n : ℕ) (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) : P.index ≠ 1 ∧ 3 * P.p < 2 * P.m ^ 2 := by
  have hd_ne1 : P.index ≠ 1 := by
    intro hd1
    have hσm : σ 1 (P.m ^ 2) = P.p := by
      have h := P.hsigma_m
      change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
      have hd_eq : P.s * P.u ^ 2 = 1 := hd1
      calc
        σ 1 (P.m ^ 2) = P.p ^ P.α * (P.s * P.u ^ 2) := by rw [h]; ring
        _ = P.p ^ 1 * 1 := by rw [hα1, hd_eq]
        _ = P.p := by simp
    have hm_gt1 : 1 < P.m := one_lt_m_of_params P
    have hm0 : P.m ≠ 0 := by omega
    have hcard_le1 : P.m.primeFactors.card ≤ 1 := by
      by_contra hgt1
      have h2 : 1 < P.m.primeFactors.card := by omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp h2
      have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
      have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂
      have hm2_0 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
      have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
      have hsub : ({q₁, q₂} : Finset ℕ) ⊆ (P.m ^ 2).primeFactors := by
        rw [hpf]
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd_prod :
          σ 1 (q₁ ^ (P.m ^ 2).factorization q₁) * σ 1 (q₂ ^ (P.m ^ 2).factorization q₂) ∣ P.p := by
        rw [← hσm, sigma_one_eq_prod_primeFactors hm2_0]
        have hpair :
            ∏ x ∈ ({q₁, q₂} : Finset ℕ), σ 1 (x ^ (P.m ^ 2).factorization x) =
              σ 1 (q₁ ^ (P.m ^ 2).factorization q₁) * σ 1 (q₂ ^ (P.m ^ 2).factorization q₂) :=
          Finset.prod_pair hne
        rw [← hpair]
        exact Finset.prod_dvd_prod_of_subset {q₁, q₂} (P.m ^ 2).primeFactors _ hsub
      have hgt1_1 : 1 < σ 1 (q₁ ^ (P.m ^ 2).factorization q₁) := by
        have he1 : 1 ≤ (P.m ^ 2).factorization q₁ := by
          have hne0 : (P.m ^ 2).factorization q₁ ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization, hpf]
            exact hq₁
          omega
        have := prime_pow_lt_sigma_one_prime_pow hq₁_p he1
        have := Nat.one_le_pow ((P.m ^ 2).factorization q₁) q₁ hq₁_p.pos
        omega
      have hgt1_2 : 1 < σ 1 (q₂ ^ (P.m ^ 2).factorization q₂) := by
        have he2 : 1 ≤ (P.m ^ 2).factorization q₂ := by
          have hne0 : (P.m ^ 2).factorization q₂ ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization, hpf]
            exact hq₂
          omega
        have := prime_pow_lt_sigma_one_prime_pow hq₂_p he2
        have := Nat.one_le_pow ((P.m ^ 2).factorization q₂) q₂ hq₂_p.pos
        omega
      have hnot_prime : ¬ P.p.Prime := by
        rcases hdvd_prod with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk
          exact P.hp_prime.ne_zero hk
        have h_dvd1 : σ 1 (q₁ ^ (P.m ^ 2).factorization q₁) ∣ P.p :=
          ⟨σ 1 (q₂ ^ (P.m ^ 2).factorization q₂) * k, by rw [hk]; ring⟩
        rcases P.hp_prime.eq_one_or_self_of_dvd _ h_dvd1 with h1 | hself
        · omega
        · rw [hself] at hk
          have h1' : P.p * (σ 1 (q₂ ^ (P.m ^ 2).factorization q₂) * k) = P.p * 1 := by
            rw [mul_one, ← mul_assoc, ← hk]
          have hmul1 := Nat.mul_left_cancel P.hp_prime.pos h1'
          have : 2 ≤ σ 1 (q₂ ^ (P.m ^ 2).factorization q₂) * k :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ hk_pos)
          omega
      exact hnot_prime P.hp_prime
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hm_gt1
    have hpf_eq : P.m.primeFactors = {q} := by
      have hcard1 : P.m.primeFactors.card = 1 := by
        have hpos : 0 < P.m.primeFactors.card := Finset.card_pos.mpr ⟨q, hq⟩
        omega
      obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hcard1
      have : q = q' := by
        rw [hq', Finset.mem_singleton] at hq
        exact hq
      rwa [← this] at hq'
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := by
      have hqdvd : q ∣ n := by
        rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
      rcases Nat.even_or_odd q with hqev | hqod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hqev) hqdvd))
      · exact hqod
    have hq3 : 3 ≤ q := by
      have := hq_prime.two_le
      have := Nat.odd_iff.mp hq_odd
      omega
    have hm_pow : P.m ^ 2 = q ^ (2 * P.m.factorization q) := by
      have hm_eq : P.m = q ^ P.m.factorization q := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]
      conv_lhs => rw [hm_eq]
      rw [← pow_mul, mul_comm]
    have hσ_lt : 2 * σ 1 (P.m ^ 2) < 3 * P.m ^ 2 := by
      rw [hm_pow]
      have h := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * P.m.factorization q)
      have hle : 2 * q ≤ 3 * (q - 1) := by omega
      have h1 : (q - 1) * (2 * σ 1 (q ^ (2 * P.m.factorization q))) <
          (q - 1) * (3 * q ^ (2 * P.m.factorization q)) := by
        calc
          (q - 1) * (2 * σ 1 (q ^ (2 * P.m.factorization q)))
            = 2 * ((q - 1) * σ 1 (q ^ (2 * P.m.factorization q))) := by ring
          _ < 2 * (q * q ^ (2 * P.m.factorization q)) := Nat.mul_lt_mul_of_pos_left h (by decide)
          _ = (2 * q) * q ^ (2 * P.m.factorization q) := by ring
          _ ≤ (3 * (q - 1)) * q ^ (2 * P.m.factorization q) := Nat.mul_le_mul_right _ hle
          _ = (q - 1) * (3 * q ^ (2 * P.m.factorization q)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hIm2 : 8 * P.m ^ 2 < 5 * σ 1 (P.m ^ 2) := (dris_abundancy_inequality n P).2.1
    omega
  have heq := dris_two_thirds_equivalences n hodd P
  have h3p : 3 * P.p ^ P.α < 2 * P.m ^ 2 := heq.1.mpr (heq.2.1.mpr hd_ne1)
  rw [hα1, pow_one] at h3p
  exact ⟨hd_ne1, h3p⟩

/-- **[Axe 2 — Théorème 6 (Pont exact Axe 1 → Axe 2)]** :
La résolution du cas Nagell–Ljunggren `GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt`
entraîne immédiatement la borne complète de Dris `GoalDrisTwoThirdsBoundStmt` (`3 * p ^ α < 2 * m ^ 2`). -/
theorem dris_two_thirds_of_no_sf_one (hNL : GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt) :
    GoalDrisTwoThirdsBoundStmt := by
  intro n hodd _ P
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hcases with h1 | h5
  · rw [h1, pow_one]
    exact (dris_two_thirds_of_alpha_eq_one n hodd P h1).2
  · have heq := dris_two_thirds_equivalences n hodd P
    apply heq.1.mpr
    apply heq.2.1.mpr
    intro hd1
    have hs1 : P.s = 1 := by
      have : P.s * P.u ^ 2 = 1 := hd1
      exact Nat.eq_one_of_mul_eq_one_right this
    exact hNL n P h5 hs1

private theorem sigma_one_prime_pow_mod_self {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    σ 1 (q ^ e) % q = 1 := by
  rw [sigma_one_prime_pow hq]
  have hsplit : e + 1 = (e - 1) + 1 + 1 := by omega
  rw [hsplit, sum_range_succ', pow_zero]
  have hdvd : q ∣ ∑ i ∈ range (e - 1 + 1), q ^ (i + 1) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [pow_succ']
    exact dvd_mul_right q _
  rcases hdvd with ⟨c, hc⟩
  rw [hc, add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hq.one_lt

/-- **[Axe 2 — Théorème 7 (Obstruction inconditionnelle sur `d = 1`)]** :
Si `P.index = 1`, alors nécessairement `17 ≤ P.α`, `P.p % 8 = 1`, et il existe un premier
impair `q ∈ P.m.primeFactors` tel que `2 ≤ P.m.factorization q` (soit `q ^ 4 ∣ m ^ 2`) et
`σ 1 (q ^ (2 * P.m.factorization q)) = P.p ^ (2 * t)` (un **carré parfait**) avec `1 ≤ t`. -/
theorem index_one_forces_square_sigma_component (n : ℕ) (hodd : Odd n) (P : OddPerfectParams n)
    (hd1 : P.index = 1) :
    17 ≤ P.α ∧ P.p % 8 = 1 ∧
      ∃ q ∈ P.m.primeFactors, Odd q ∧ 2 ≤ P.m.factorization q ∧
        ∃ t : ℕ, 1 ≤ t ∧ σ 1 (q ^ (2 * P.m.factorization q)) = P.p ^ (2 * t) := by
  have hs1 : P.s = 1 := Nat.eq_one_of_mul_eq_one_right hd1
  have hu1 : P.u = 1 := by
    have : P.u ^ 2 = 1 := by simpa [OddPerfectParams.index, hs1] using hd1
    exact Nat.pow_eq_one.mp this |>.resolve_right (by decide)
  have hm_eq_v : P.m = P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs1, hu1, one_mul, one_mul]
  have hα_ne1 : P.α ≠ 1 := fun h1 ↦ (dris_two_thirds_of_alpha_eq_one n hodd P h1).1 hd1
  have hα5 : 5 ≤ P.α := by have := P.hα4; omega
  have hmod16 := squarefree_one_alpha_mod_16 n P hs1
  have hp8 : P.p % 8 = 1 := hmod16.1
  have hα17 : 17 ≤ P.α := hmod16.2.2 hα5
  refine ⟨hα17, hp8, ?_⟩
  obtain ⟨_, x, y, _, hy, hv_xy⟩ := squarefree_one_two_squares n P hs1
  set k : ℕ := (P.α + 1) / 2
  have hk_ge9 : 9 ≤ k := by omega
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hy_ge2 : 2 ≤ y := by
    have hpk : 5 ≤ P.p ^ k := le_trans hp5 (by
      calc P.p = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega))
    have h2y2 : 6 ≤ 2 * y ^ 2 := by omega
    by_contra hy_lt
    have : y ≤ 1 := by omega
    have : y ^ 2 ≤ 1 := by nlinarith
    omega
  obtain ⟨q, hq_prime, hq_dvd_y⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
  have hq_dvd_m : q ∣ P.m := by
    rw [hm_eq_v, hv_xy]
    exact dvd_mul_of_dvd_right hq_dvd_y x
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm_pos.ne'⟩
  have hq_odd : Odd q := by
    have hqdvd_n : q ∣ n := by
      rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hq_dvd_m (by decide)) _
    rcases Nat.even_or_odd q with hqev | hqod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hqev) hqdvd_n))
    · exact hqod
  have hσm_eq : σ 1 (P.m ^ 2) = P.p ^ P.α := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hs1, hu1]
    ring
  have he_ge1 : 1 ≤ P.m.factorization q := by
    have hne : P.m.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq_mem
    omega
  have hσq_dvd : σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α := by
    have hm2_0 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
    have hf : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
      rw [Nat.factorization_pow]
      simp
    rw [← hσm_eq, sigma_one_eq_prod_primeFactors hm2_0, ← hf]
    exact Finset.dvd_prod_of_mem _ (by rwa [hpf])
  obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow P.hp_prime).mp hσq_dvd
  have hr_ge1 : 1 ≤ r := by
    by_contra hr0
    have hr_z : r = 0 := by omega
    rw [hr_z, pow_zero] at hr_eq
    have hlt := prime_pow_lt_sigma_one_prime_pow hq_prime (by omega : 1 ≤ 2 * P.m.factorization q)
    have hge1 := Nat.one_le_pow (2 * P.m.factorization q) q hq_prime.pos
    omega
  have hr_even : Even r := by
    by_contra hr_not_ev
    have hr_odd : Odd r := Nat.not_even_iff_odd.mp hr_not_ev
    have : Fact q.Prime := ⟨hq_prime⟩
    have hpk_zmod : (P.p : ZMod q) ^ k = -1 := by
      have hdvd_pk1 : q ∣ P.p ^ k + 1 := by
        rw [hy]
        exact dvd_mul_of_dvd_right (dvd_pow hq_dvd_y (by decide)) 2
      have h0 : ((P.p ^ k + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd_pk1
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hpr_zmod : (P.p : ZMod q) ^ r = 1 := by
      have hmod : P.p ^ r % q = 1 := by
        rw [← hr_eq]
        exact sigma_one_prime_pow_mod_self hq_prime (by omega)
      have hdvd : q ∣ P.p ^ r - 1 := by
        refine ⟨P.p ^ r / q, ?_⟩
        have hdiv := Nat.div_add_mod (P.p ^ r) q
        omega
      have h0 : ((P.p ^ r - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
      have h1 : 1 ≤ P.p ^ r := Nat.one_le_pow r P.p P.hp_prime.pos
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hneg1_eq1 : (-1 : ZMod q) = 1 := by
      calc
        (-1 : ZMod q) = (-1 : ZMod q) ^ r := hr_odd.neg_one_pow.symm
        _ = ((P.p : ZMod q) ^ k) ^ r := by rw [hpk_zmod]
        _ = ((P.p : ZMod q) ^ r) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = (1 : ZMod q) ^ k := by rw [hpr_zmod]
        _ = 1 := one_pow k
    have h2_zero : ((2 : ℕ) : ZMod q) = 0 := by
      calc
        ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by norm_num
        _ = 1 + (-1) := by rw [hneg1_eq1]
        _ = 0 := add_neg_cancel 1
    have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2_zero
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hq_dvd2
    rw [hq_eq2] at hq_odd
    exact (Nat.not_odd_iff_even.mpr even_two) hq_odd
  rcases hr_even with ⟨t, ht_eq⟩
  have hr2t : r = 2 * t := by omega
  have ht_ge1 : 1 ≤ t := by omega
  have he_ge2 : 2 ≤ P.m.factorization q := by
    by_contra he_lt
    have he1 : P.m.factorization q = 1 := by omega
    rw [he1, mul_one, hr2t, pow_mul] at hr_eq
    have hσq2 : σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
      rw [sigma_one_prime_pow hq_prime]
      simp [sum_range_succ]
    set z : ℕ := P.p ^ t
    have hz_eq : z ^ 2 = 1 + q + q ^ 2 := by
      have : (P.p ^ 2) ^ t = z ^ 2 := by
        dsimp only [z]
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [← this, ← hr_eq, hσq2]
    have hgt : q ^ 2 < z ^ 2 := by
      have := hq_prime.pos
      omega
    have hlt : z ^ 2 < (q + 1) ^ 2 := by
      have := hq_prime.pos
      have hexp : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      omega
    have h1 : q < z := by nlinarith
    have h2 : z < q + 1 := by nlinarith
    omega
  refine ⟨q, hq_mem, hq_odd, he_ge2, t, ht_ge1, ?_⟩
  rwa [← hr2t]

private theorem nthLargestPrimeFactor_one_eq_of_gt_all {n p : ℕ}
    (hp_mem : p ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ p) :
    nthLargestPrimeFactor n 1 = p := by
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  set L := n.primeFactors.sort (· ≥ ·)
  have hpL : p ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hp_mem
  cases hL : L with
  | nil =>
    rw [hL] at hpL
    simp at hpL
  | cons a rest =>
    simp only [List.getD_cons_zero]
    have ha_mem : a ∈ n.primeFactors := (Finset.mem_sort (· ≥ ·)).mp (by
      change a ∈ L
      rw [hL]
      exact List.mem_cons_self)
    have ha_le : a ≤ p := hmax a ha_mem
    have hp_le : p ≤ a := by
      rw [hL] at hpL
      rcases List.mem_cons.mp hpL with rfl | hp_rest
      · exact le_rfl
      · have hpair : List.Pairwise (· ≥ ·) (a :: rest) := by
          rw [← hL]
          exact Finset.pairwise_sort n.primeFactors (· ≥ ·)
        exact (List.pairwise_cons.mp hpair).1 p hp_rest
    exact le_antisymm ha_le hp_le

/-- **[Axe 2 — Théorème 8 (Couplage Axe 1 + Axe 2 + Acquaah–Konyagin)]** :
Sous `AcquaahKonyaginUpperBoundStmt`, pour tout nombre parfait impair avec `α = 1`,
on a toujours `p ^ 2 < 3 * m ^ 2` (et donc `p < 2 * m`). -/
theorem alpha_one_euler_prime_sq_lt_three_m_sq (hAK : AcquaahKonyaginUpperBoundStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p ^ 2 < 3 * P.m ^ 2 ∧ P.p < 2 * P.m := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hsq : P.p ^ 2 < 3 * P.m ^ 2 := by
    by_cases hle : P.p ≤ P.m
    · have : P.p ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hle 2
      have : 0 < P.m ^ 2 := pow_pos hm_pos 2
      omega
    · have hm_lt_p : P.m < P.p := by omega
      have hn0 : n ≠ 0 := hperf.2.ne'
      have hp_dvd : P.p ∣ n := by
        conv_rhs => rw [P.hn_eq]
        rw [hα1, pow_one]
        exact dvd_mul_right P.p _
      have hp_mem : P.p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨P.hp_prime, hp_dvd, hn0⟩
      have hmax : ∀ q ∈ n.primeFactors, q ≤ P.p := by
        intro q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd : q ∣ P.p * P.m ^ 2 := by
          have := Nat.dvd_of_mem_primeFactors hq
          rwa [P.hn_eq, hα1, pow_one] at this
        rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqm2
        · have : q = P.p := (Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hqp
          omega
        · have hqm : q ∣ P.m := hq_prime.dvd_of_dvd_pow hqm2
          have hq_le_m : q ≤ P.m := Nat.le_of_dvd hm_pos hqm
          omega
      have hp_eq_max : P.p = nthLargestPrimeFactor n 1 :=
        (nthLargestPrimeFactor_one_eq_of_gt_all hp_mem hmax).symm
      have hcube : P.p ^ 3 < 3 * n := euler_prime_cube_bound hAK n hodd hperf P hp_eq_max
      have hmul : P.p * P.p ^ 2 < P.p * (3 * P.m ^ 2) := by
        calc
          P.p * P.p ^ 2 = P.p ^ 3 := by ring
          _ < 3 * n := hcube
          _ = 3 * (P.p ^ 1 * P.m ^ 2) := by
            have hn_eq := P.hn_eq
            rw [hα1] at hn_eq
            exact congrArg (3 * ·) hn_eq
          _ = P.p * (3 * P.m ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  have hlin : P.p < 2 * P.m := by nlinarith
  exact ⟨hsq, hlin⟩

/-- **[Axe 2 — Corollaire inconditionnel de B2]** Pour tout nombre parfait impair `n` et toute
paramétrisation canonique `P`, on a inconditionnellement `P.p ^ 3 < 3 * n`
(déchargé via `Assumptions.Proofs.prime_factor_cube_lt_three_mul`). -/
theorem euler_prime_cube_bound_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hperf.2.ne'⟩
    conv_rhs => rw [P.hn_eq]
    have hα_pos : 1 ≤ P.α := by have := P.hα4; omega
    exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) (P.m ^ 2)
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

/-- **[Axe 2 — Corollaire inconditionnel de B2]** Pour tout nombre parfait impair avec `α = 1`,
on a inconditionnellement `P.p ^ 2 < 3 * P.m ^ 2` et `P.p < 2 * P.m`
(déchargé via `Assumptions.Proofs.acquaah_konyagin_upper_bound`). -/
theorem alpha_one_euler_prime_sq_lt_three_m_sq_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p ^ 2 < 3 * P.m ^ 2 ∧ P.p < 2 * P.m :=
  alpha_one_euler_prime_sq_lt_three_m_sq acquaah_konyagin_upper_bound n hodd hperf P hα1

end Strategy.Proofs
