module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Squarefree
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm

/-!
# Proofs of the Founding Milestones (`Strategy.CanonicalForm`)

Fully proves in Lean 4 (zero `sorry`, zero `axiom`) the three founding milestones:
- `canonical_decomposition` (`GoalCanonicalDecompositionStmt`);
- `euler_abc_equation` (`GoalEulerABCEquationStmt`);
- `euler_power_ne_square_root` (`GoalEulerPowerNeSquareRootStmt`);
and automatically discharges their three typeclasses via `instance`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions.Proofs Finset
open scoped sigma

/-- Exact geometric identity over `ℕ` for `1 ≤ p`:
`1 + (p - 1) * ∑_{i=0}^α p ^ i = p ^ (α + 1)`. -/
theorem one_add_pred_mul_geom_sum {p : ℕ} (hp : 1 ≤ p) (α : ℕ) :
    1 + (p - 1) * ∑ i ∈ range (α + 1), p ^ i = p ^ (α + 1) := by
  induction α with
  | zero =>
    simp
    omega
  | succ α ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih]
    have hmul : (p - 1) * p ^ (α + 1) + p ^ (α + 1) = p * p ^ (α + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel hp]
    rw [add_comm (p ^ (α + 1)), hmul, ← pow_succ']

/-- For every prime `p` and every `α`, `1 + (p - 1) * σ 1 (p ^ α) = p ^ (α + 1)`. -/
theorem one_add_pred_mul_sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (α : ℕ) :
    1 + (p - 1) * σ 1 (p ^ α) = p ^ (α + 1) := by
  rw [sigma_one_prime_pow hp]
  exact one_add_pred_mul_geom_sum hp.one_le α

/-- For every prime `p` and every `α`, `Nat.Coprime p (σ 1 (p ^ α))`. -/
theorem coprime_prime_sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (α : ℕ) :
    Nat.Coprime p (σ 1 (p ^ α)) := by
  refine Nat.coprime_of_dvd fun q hq hqp hqσ ↦ ?_
  have h1 : 1 + (p - 1) * σ 1 (p ^ α) = p ^ (α + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hp α
  have hq_lhs : q ∣ (p - 1) * σ 1 (p ^ α) := dvd_mul_of_dvd_right hqσ (p - 1)
  have hq_rhs : q ∣ p ^ (α + 1) := dvd_pow hqp (Nat.succ_ne_zero α)
  have hq_one : q ∣ 1 := by
    rw [← h1] at hq_rhs
    exact (Nat.dvd_add_left hq_lhs).mp hq_rhs
  exact hq.not_dvd_one hq_one

private theorem factorization_le_one_of_squarefree {s q : ℕ} (hs : Squarefree s) (hq : q.Prime) :
    s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem eq_of_squarefree_mul_sq_eq_sq {s₁ s₂ w m : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw : 0 < w)
    (heq : s₁ * s₂ * w ^ 2 = m ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hpos : 0 < s₁ * s₂ * w ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hs₁_ne) (Nat.pos_of_ne_zero hs₂_ne))
        (pow_pos hw 2)
    rw [heq, hm0] at hpos
    omega
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 : s₁.factorization q ≤ 1 := factorization_le_one_of_squarefree hs₁ hq
      have h2 : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree hs₂ hq
      have hLHS : (s₁ * s₂ * w ^ 2).factorization q =
          s₁.factorization q + s₂.factorization q + 2 * w.factorization q := by
        rw [Nat.factorization_mul (mul_ne_zero hs₁_ne hs₂_ne) (pow_ne_zero 2 hw.ne'),
          Nat.factorization_mul hs₁_ne hs₂_ne, Nat.factorization_pow]
        simp
      have hRHS : (m ^ 2).factorization q = 2 * m.factorization q := by
        rw [Nat.factorization_pow]
        simp
      have heq_q : (s₁ * s₂ * w ^ 2).factorization q = (m ^ 2).factorization q := by rw [heq]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁_ne, ← Nat.prod_factorization_pow_eq_self hs₂_ne,
    hfact]

/-- **[Founding Milestone 1]** Every odd perfect number admits a canonical parameterization
`OddPerfectParams n`. -/
theorem canonical_decomposition : GoalCanonicalDecompositionStmt := by
  intro n hodd hperf
  obtain ⟨p, α, m, hp_prime, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hpos : 0 < n := hperf.2
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this] at hn_eq
    simp at hn_eq
    omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hα_odd : Odd α := Nat.odd_iff.mpr (by omega)
  have hσp_even : Even (σ 1 (p ^ α)) :=
    (even_sigma_one_prime_pow_iff hp_prime hp_odd α).mpr hα_odd
  obtain ⟨t, ht_eq⟩ := even_iff_two_dvd.mp hσp_even
  have ht_pos : 0 < t := by
    have hσp_pos : 0 < σ 1 (p ^ α) := by
      rw [sigma_one_prime_pow hp_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hp_prime.pos i) ⟨0, by simp⟩
    omega
  have hsigma : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hsigma_mul : σ 1 n = σ 1 (p ^ α) * σ 1 (m ^ 2) := by
    rw [hn_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow α 2)
  have hmain : t * σ 1 (m ^ 2) = p ^ α * m ^ 2 := by
    have h2 : 2 * (t * σ 1 (m ^ 2)) = 2 * (p ^ α * m ^ 2) := by
      calc
        2 * (t * σ 1 (m ^ 2)) = (2 * t) * σ 1 (m ^ 2) := by ring
        _ = σ 1 (p ^ α) * σ 1 (m ^ 2) := by rw [← ht_eq]
        _ = σ 1 n := hsigma_mul.symm
        _ = 2 * n := hsigma
        _ = 2 * (p ^ α * m ^ 2) := by rw [hn_eq]
    omega
  have hcop_p_t : Nat.Coprime (p ^ α) t := by
    have hcop_p_σ : Nat.Coprime p (σ 1 (p ^ α)) := coprime_prime_sigma_one_prime_pow hp_prime α
    have htdvd : t ∣ σ 1 (p ^ α) := ⟨2, by rw [ht_eq, mul_comm]⟩
    exact (hcop_p_σ.coprime_dvd_right htdvd).pow_left α
  have hpα_dvd : p ^ α ∣ σ 1 (m ^ 2) := by
    have h1 : p ^ α ∣ t * σ 1 (m ^ 2) := ⟨m ^ 2, hmain⟩
    exact hcop_p_t.dvd_of_dvd_mul_left h1
  obtain ⟨d, hd_eq⟩ := hpα_dvd
  have hpα_pos : 0 < p ^ α := pow_pos hp_prime.pos α
  have hm2_eq : m ^ 2 = d * t := by
    have h1 : p ^ α * (d * t) = p ^ α * m ^ 2 := by
      calc
        p ^ α * (d * t) = t * (p ^ α * d) := by ring
        _ = t * σ 1 (m ^ 2) := by rw [← hd_eq]
        _ = p ^ α * m ^ 2 := hmain
    exact (Nat.mul_left_cancel hpα_pos h1).symm
  have hd_pos : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    rw [this, zero_mul] at hm2_eq
    have : 0 < m ^ 2 := pow_pos hm_pos 2
    omega
  have hgcd_d : Nat.gcd (m ^ 2) (σ 1 (m ^ 2)) = d := by
    rw [hd_eq, hm2_eq, mul_comm (p ^ α) d, Nat.gcd_mul_left, hcop_p_t.symm.gcd_eq_one, mul_one]
  obtain ⟨s, u, hs_pos, hu_pos, hu2s_eq, hs_sf⟩ := Nat.sq_mul_squarefree_of_pos hd_pos
  obtain ⟨s', v, hs'_pos, hv_pos, hv2s'_eq, hs'_sf⟩ := Nat.sq_mul_squarefree_of_pos ht_pos
  have hss'_sq : s * s' * (u * v) ^ 2 = m ^ 2 := by
    calc
      s * s' * (u * v) ^ 2 = (u ^ 2 * s) * (v ^ 2 * s') := by ring
      _ = d * t := by rw [hu2s_eq, hv2s'_eq]
      _ = m ^ 2 := hm2_eq.symm
  have hs_eq_s' : s = s' :=
    eq_of_squarefree_mul_sq_eq_sq hs_sf hs'_sf (Nat.mul_pos hu_pos hv_pos) hss'_sq
  subst hs_eq_s'
  have hm_eq : m = s * u * v := by
    have hsq : (s * u * v) ^ 2 = m ^ 2 := by
      calc
        (s * u * v) ^ 2 = s * s * (u * v) ^ 2 := by ring
        _ = m ^ 2 := hss'_sq
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0) hsq).symm
  have hd_val : d = s * u ^ 2 := by rw [← hu2s_eq, mul_comm]
  have ht_val : t = s * v ^ 2 := by rw [← hv2s'_eq, mul_comm]
  refine ⟨{
    p := p
    α := α
    s := s
    u := u
    v := v
    hp_prime := hp_prime
    hs_squarefree := hs_sf
    hs_pos := hs_pos
    hu_pos := hu_pos
    hv_pos := hv_pos
    hcop := by rwa [← hm_eq]
    hp4 := hp4
    hα4 := hα4
    hn_eq := by rwa [← hm_eq]
    hsigma_p := by rw [ht_eq, ht_val]; ring
    hsigma_m := by rw [← hm_eq, hd_eq, hd_val]; ring
    hgcd_eq := by rw [← hm_eq, hgcd_d, hd_val]
  }⟩

instance : GoalCanonicalDecomposition := ⟨canonical_decomposition⟩

/-- **[Founding Milestone 2]** Diophantine identity (*abc* triple) on the Euler component:
`1 + 2 * (p - 1) * s * v ^ 2 = p ^ (α + 1)` and `Nat.Coprime 1 (2 * (p - 1) * s * v ^ 2)`. -/
theorem euler_abc_equation : GoalEulerABCEquationStmt := by
  intro n P
  constructor
  · have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    rw [P.hsigma_p] at h1
    calc
      1 + 2 * (P.p - 1) * P.s * P.v ^ 2 = 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) := by ring
      _ = P.p ^ (P.α + 1) := h1
  · exact Nat.coprime_one_left _

instance : GoalEulerABCEquation := ⟨euler_abc_equation⟩

/-- **[Founding Milestone 3]** For every canonical parameterization, `p ^ α ≠ m`. -/
theorem euler_power_ne_square_root : GoalEulerPowerNeSquareRootStmt := by
  intro n P heq
  have hα_ne : P.α ≠ 0 := by
    have := P.hα4
    omega
  have hp_dvd_m : P.p ∣ P.m := by
    rw [← heq]
    exact dvd_pow_self P.p hα_ne
  have hp_dvd_one : P.p ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl P.p) hp_dvd_m
    rwa [P.hcop.gcd_eq_one] at this
  exact P.hp_prime.not_dvd_one hp_dvd_one

instance : GoalEulerPowerNeSquareRoot := ⟨euler_power_ne_square_root⟩

/-- No perfect number (even or odd) is a prime power. -/
theorem perfect_not_prime_pow {n : ℕ} (hperf : Nat.Perfect n) : ¬ IsPrimePow n := by
  rintro ⟨q, k, hq, hk, rfl⟩
  have hq_nat : q.Prime := Nat.prime_iff.mpr hq
  have hσ : σ 1 (q ^ k) = 2 * q ^ k := by
    rw [sigma_one_apply, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf]
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq_nat k
  rw [hσ] at hgeom
  have hq2 : 2 ≤ q := hq_nat.two_le
  have hqk_pos : 0 < q ^ k := pow_pos hq_nat.pos k
  have hpow : q ^ (k + 1) = q * q ^ k := pow_succ' q k
  have hge : q * q ^ k ≤ (q - 1) * (2 * q ^ k) := by
    have hcoeff : q ≤ 2 * (q - 1) := by omega
    calc q * q ^ k ≤ (2 * (q - 1)) * q ^ k := Nat.mul_le_mul_right _ hcoeff
      _ = (q - 1) * (2 * q ^ k) := by ring
  omega

/-- Elementary abundancy bounds for every odd perfect number `n = p ^ α * m ^ 2`:
`I(p ^ α) < 5 / 4` (`4 * σ(p ^ α) < 5 * p ^ α`) and `I(m ^ 2) > 8 / 5`
(`8 * m ^ 2 < 5 * σ(m ^ 2)`). -/
theorem odd_perfect_abundancy_bounds {n : ℕ} (P : OddPerfectParams n) :
    4 * σ 1 (P.p ^ P.α) < 5 * P.p ^ P.α ∧ 8 * P.m ^ 2 < 5 * σ 1 (P.m ^ 2) := by
  have hp5 : 5 ≤ P.p := by
    have := P.hp4
    have := P.hp_prime.two_le
    omega
  have hp_sub_pos : 0 < P.p - 1 := by omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hlt_geom : (P.p - 1) * σ 1 (P.p ^ P.α) < P.p * P.p ^ P.α := by
    rw [pow_succ'] at hgeom
    omega
  have hbound_p : 4 * σ 1 (P.p ^ P.α) < 5 * P.p ^ P.α := by
    have hmul : (P.p - 1) * (4 * σ 1 (P.p ^ P.α)) < (P.p - 1) * (5 * P.p ^ P.α) := by
      have h45 : 4 * P.p ≤ 5 * (P.p - 1) := by omega
      calc (P.p - 1) * (4 * σ 1 (P.p ^ P.α))
          = 4 * ((P.p - 1) * σ 1 (P.p ^ P.α)) := by ring
        _ < 4 * (P.p * P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hlt_geom (by decide)
        _ = (4 * P.p) * P.p ^ P.α := by ring
        _ ≤ (5 * (P.p - 1)) * P.p ^ P.α := Nat.mul_le_mul_right _ h45
        _ = (P.p - 1) * (5 * P.p ^ P.α) := by ring
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  have hσ_mul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * P.p ^ P.α * P.m ^ 2 := by
    rw [P.hsigma_p, P.hsigma_m]
    dsimp only [OddPerfectParams.m]
    ring
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [P.hsigma_m]
    have hp_pos : 0 < P.p ^ P.α := pow_pos P.hp_prime.pos P.α
    have hs_pos : 0 < P.s := P.hs_pos
    have hu_pos : 0 < P.u := P.hu_pos
    positivity
  have hbound_m : 8 * P.m ^ 2 < 5 * σ 1 (P.m ^ 2) := by
    have hmul : P.p ^ P.α * (8 * P.m ^ 2) < P.p ^ P.α * (5 * σ 1 (P.m ^ 2)) := by
      calc P.p ^ P.α * (8 * P.m ^ 2)
          = 4 * (2 * P.p ^ P.α * P.m ^ 2) := by ring
        _ = (4 * σ 1 (P.p ^ P.α)) * σ 1 (P.m ^ 2) := by rw [← hσ_mul]; ring
        _ < (5 * P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hbound_p hσm_pos
        _ = P.p ^ P.α * (5 * σ 1 (P.m ^ 2)) := by ring
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  exact ⟨hbound_p, hbound_m⟩

end Strategy.Proofs
