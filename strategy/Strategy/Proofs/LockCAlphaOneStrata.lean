module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.ResidualLocksTight
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.OmegaSixLowerBoundTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Residual Lock C (`α = 1 ∧ p < m`): Stratum `ω(d) = 2`, regime `g = 1`, and finiteness (`R9`)

Fully proves in Lean 4 (zero `sorry`, zero `axiom`, zero `native_decide`):

## Block 0 — Private helpers (`_lc1`)
- Positivity/parity (`m_pos_lc1`, `index_pos_lc1`, `odd_of_dvd_odd_lc1`, `index_odd_lc1`,
  `u_odd_lc1`, `v_odd_lc1`, `s_odd_lc1`);
- `alpha_one_gen_dvd_s_forces_two_le_e0_lc1` (`q₀ ∣ P.s → 2 ≤ v_{q₀}(m)`);
- `alpha_one_non_generator_zsigmondy_dvd_index_lc1` (Bang–Zsigmondy outside `q₀`);
- `two_primes_factorization_lc1` (`omega D = 2`).

## Block 1 — Unconditional structure (`100% ℕ/ℤ`)
- `alpha_one_omega_index_eq_two_classification` (complete classification of `P.α = 1 ∧ ω(d) = 2`
  and of the 4 parity cases `P.s ∈ {1, q₁, q₂, q₁ * q₂}`);
- `alpha_one_large_m_cofactor_one_structure` (pivotal regime `g = 1`, `n < m₀ ^ 6`,
  `P.p * q₀ ^ (2 * e₀) < m₀ ^ 4`, `139 ≤ m₀`, `P.s = 1`, `10 ^ 250 < m₀` under Ochem–Rao).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private helpers (`_lc1`) -/

private theorem m_pos_lc1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_lc1 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_lc1 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_lc1 hodd hd_dvd_n

private theorem m_odd_lc1 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm_dvd_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
  exact odd_of_dvd_odd_lc1 hodd hm_dvd_n

private theorem u_odd_lc1 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.u := by
  apply odd_of_dvd_odd_lc1 (m_odd_lc1 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.v, by ring⟩

private theorem v_odd_lc1 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.v := by
  apply odd_of_dvd_odd_lc1 (m_odd_lc1 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.u, by ring⟩

private theorem s_odd_lc1 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.s := by
  apply odd_of_dvd_odd_lc1 (m_odd_lc1 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.u * P.v, by ring⟩

private theorem alpha_one_gen_dvd_s_forces_two_le_e0_lc1
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_dvd_s : q₀ ∣ P.s) :
    2 ≤ P.m.factorization q₀ := by
  set e₀ : ℕ := P.m.factorization q₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₀_ge1 : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization (m_pos_lc1 P).ne').mp
      (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lc1 (s_odd_lc1 hodd P) hq₀_dvd_s
  have hq₀_ge3 : 3 ≤ q₀ := by
    have := hq₀_prime.two_le
    have := Nat.odd_iff.mp hq₀_odd
    omega
  by_contra hlt2
  have he₀_eq1 : e₀ = 1 := by omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hpg : P.p * g = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    change P.p * g = σ 1 (q₀ ^ (2 * e₀)) at h
    rw [he₀_eq1, mul_one, sigma_one_prime_pow hq₀_prime, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h
    linarith [h]
  have h2q₀_dvd_g1 : 2 * q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hq₀_dvd_s)
  obtain ⟨t, ht⟩ := h2q₀_dvd_g1
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have htz : t = 0 := by omega
    rw [htz, mul_zero] at ht
    omega
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  obtain ⟨s₀, hs₀⟩ := hq₀_dvd_s
  have hs₀_pos : 1 ≤ s₀ := by
    by_contra h0
    have hs0z : s₀ = 0 := by omega
    rw [hs0z, mul_zero] at hs₀
    have := P.hs_pos
    omega
  set c : ℕ := s₀ * P.v ^ 2
  have hc_pos : 1 ≤ c := Nat.mul_pos hs₀_pos (pow_pos P.hv_pos 2)
  have hp1_c : P.p + 1 = 2 * c * q₀ := by
    rw [hp1_eq, hs₀]
    dsimp only [c]
    ring
  have halg : (P.p + 1) * (g + 1) + 1 = q₀ ^ 2 + (1 + 2 * c + 2 * t) * q₀ + 1 := by
    calc
      (P.p + 1) * (g + 1) + 1 = P.p * g + (P.p + 1) + (g + 1) := by ring
      _ = (q₀ ^ 2 + q₀ + 1) + 2 * c * q₀ + 2 * t * q₀ := by
          rw [hpg, hp1_c]; linarith [ht]
      _ = q₀ ^ 2 + (1 + 2 * c + 2 * t) * q₀ + 1 := by ring
  have hmul_q : 4 * c * t * q₀ ^ 2 = q₀ ^ 2 + (1 + 2 * c + 2 * t) * q₀ := by
    have h1 : (P.p + 1) * (g + 1) = q₀ ^ 2 + (1 + 2 * c + 2 * t) * q₀ := by omega
    calc
      4 * c * t * q₀ ^ 2 = (2 * c * q₀) * (2 * q₀ * t) := by ring
      _ = (P.p + 1) * (g + 1) := by rw [← hp1_c, ← ht]
      _ = q₀ ^ 2 + (1 + 2 * c + 2 * t) * q₀ := h1
  have hcancel : 4 * (c * t * q₀) = q₀ + (1 + 2 * c + 2 * t) := by
    have h1 : q₀ * (4 * (c * t * q₀)) = q₀ * (q₀ + (1 + 2 * c + 2 * t)) := by
      calc
        q₀ * (4 * (c * t * q₀)) = 4 * c * t * q₀ ^ 2 := by ring
        _ = q₀ ^ 2 + (1 + 2 * c + 2 * t) * q₀ := hmul_q
        _ = q₀ * (q₀ + (1 + 2 * c + 2 * t)) := by ring
    exact Nat.mul_left_cancel hq₀_prime.pos h1
  have hct_ge_c : c ≤ c * t := Nat.le_mul_of_pos_right c ht_pos
  have hct_ge_t : t ≤ c * t := Nat.le_mul_of_pos_left t hc_pos
  have hct_ge1 : 1 ≤ c * t := Nat.mul_pos hc_pos ht_pos
  have hq_le_ctq : q₀ ≤ c * t * q₀ := by
    calc
      q₀ = 1 * q₀ := (one_mul q₀).symm
      _ ≤ (c * t) * q₀ := Nat.mul_le_mul_right q₀ hct_ge1
  have hct_le_ctq : 3 * (c * t) ≤ c * t * q₀ := by
    rw [mul_comm 3]
    exact Nat.mul_le_mul_left (c * t) hq₀_ge3
  omega

private theorem alpha_one_non_generator_zsigmondy_dvd_index_lc1
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hr : r ∈ P.m.primeFactors) (hr_ne : r ≠ q₀) :
    ∃ t : ℕ, t.Prime ∧ Odd t ∧ t ∣ P.index ∧ 7 ≤ t := by
  have hm_pos := m_pos_lc1 P
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_odd : Odd r := odd_of_dvd_odd_lc1 (m_odd_lc1 hodd P) (Nat.dvd_of_mem_primeFactors hr)
  have he_r_ge1 : 1 ≤ P.m.factorization r :=
    (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hr_ndvd : ¬ (P.p ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun h ↦
    hr_ne ((huniq r hr h).trans (huniq q₀ hq₀ hp_dvd).symm)
  have hS_dvd_d : σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.index :=
    ((radical_sigma_component_dvd_index n P r hr).2 hr_ndvd).1
  set d₀ : ℕ := 2 * P.m.factorization r + 1
  have hd₀_ge3 : 3 ≤ d₀ := by omega
  have hd₀_odd : Odd d₀ := ⟨P.m.factorization r, rfl⟩
  set ℓ : ℕ := d₀.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ d₀ := Nat.minFac_dvd d₀
  have hℓ_odd : Odd ℓ := odd_of_dvd_odd_lc1 hd₀_odd hℓ_dvd
  have hℓ_ge3 : 3 ≤ ℓ := by
    have := hℓ_prime.two_le
    have := Nat.odd_iff.mp hℓ_odd
    omega
  obtain ⟨t, ht_prime, ht_dvd_cyc, ht_mod⟩ :=
    zsigmondy_primitive_divisor r ℓ hr_prime hr_odd hℓ_ge3
  have hcyc_dvd_sig :
      (Polynomial.cyclotomic ℓ ℤ).eval (r : ℤ) ∣
        (σ 1 (r ^ (2 * P.m.factorization r)) : ℤ) := by
    rw [cyclotomic_sigma_factorization r (2 * P.m.factorization r) hr_prime]
    refine Finset.dvd_prod_of_mem _ ?_
    exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hℓ_dvd, by omega⟩⟩
  have ht_dvd_sig : t ∣ σ 1 (r ^ (2 * P.m.factorization r)) :=
    Int.natCast_dvd.mp (dvd_trans ht_dvd_cyc hcyc_dvd_sig)
  have ht_dvd_d : t ∣ P.index := dvd_trans ht_dvd_sig hS_dvd_d
  have ht_odd : Odd t := odd_of_dvd_odd_lc1 (index_odd_lc1 hodd P) ht_dvd_d
  have ht_ge7 : 7 ≤ t := by
    set k : ℕ := t / ℓ
    have ht_eq : t = ℓ * k + t % ℓ := (Nat.div_add_mod t ℓ).symm
    rw [ht_mod] at ht_eq
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero, zero_add] at ht_eq
      exact ht_prime.ne_one ht_eq
    have hk_even : Even k := by
      by_contra hk_odd
      have hprod_odd : Odd (ℓ * k) := hℓ_odd.mul (Nat.not_even_iff_odd.mp hk_odd)
      exact (Nat.not_even_iff_odd.mpr ht_odd) (ht_eq ▸ hprod_odd.add_one)
    have hk_ge2 : 2 ≤ k := by rcases hk_even with ⟨m, hm⟩; omega
    have hmul : 3 * 2 ≤ ℓ * k := Nat.mul_le_mul hℓ_ge3 hk_ge2
    omega
  exact ⟨t, ht_prime, ht_odd, ht_dvd_d, ht_ge7⟩

private theorem two_primes_factorization_lc1 {D : ℕ} (hD : 0 < D) (hω : omega D = 2) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧
      D.primeFactors = {q₁, q₂} ∧
      radical D = q₁ * q₂ ∧
      D = q₁ ^ D.factorization q₁ * q₂ ^ D.factorization q₂ ∧
      1 ≤ D.factorization q₁ ∧ 1 ≤ D.factorization q₂ := by
  obtain ⟨a, b, hab, hpf⟩ := Finset.card_eq_two.mp hω
  have hpair : ∀ x y : ℕ, x < y → D.primeFactors = {x, y} →
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧
        D.primeFactors = {q₁, q₂} ∧
        radical D = q₁ * q₂ ∧
        D = q₁ ^ D.factorization q₁ * q₂ ^ D.factorization q₂ ∧
        1 ≤ D.factorization q₁ ∧ 1 ≤ D.factorization q₂ := by
    intro q₁ q₂ hlt hpf_eq
    have hq₁_mem : q₁ ∈ D.primeFactors := by rw [hpf_eq]; exact Finset.mem_insert_self q₁ {q₂}
    have hq₂_mem : q₂ ∈ D.primeFactors := by
      rw [hpf_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    have hq₁_prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_mem
    have hq₂_prime : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_mem
    have hrad : radical D = q₁ * q₂ := by
      unfold radical
      rw [hpf_eq, Finset.prod_pair hlt.ne]
    have hfac : D = q₁ ^ D.factorization q₁ * q₂ ^ D.factorization q₂ := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hD.ne']
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_pair hlt.ne]
    have he₁ : 1 ≤ D.factorization q₁ :=
      (hq₁_prime.dvd_iff_one_le_factorization hD.ne').mp (Nat.dvd_of_mem_primeFactors hq₁_mem)
    have he₂ : 1 ≤ D.factorization q₂ :=
      (hq₂_prime.dvd_iff_one_le_factorization hD.ne').mp (Nat.dvd_of_mem_primeFactors hq₂_mem)
    exact ⟨q₁, q₂, hq₁_prime, hq₂_prime, hlt, hpf_eq, hrad, hfac, he₁, he₂⟩
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact hpair a b hlt hpf
  · exact absurd heq hab
  · exact hpair b a hgt (by rw [hpf, Finset.pair_comm])

/-! ### Block 1 — Unconditional structure (`100% ℕ/ℤ`) -/

/-- **[Block 1 — Thm 1]** Complete structural classification of the regime `P.α = 1 ∧ omega P.index = 2`:
characterization of the large band `P.p < P.m`, exact factorization `P.index = q₁ ^ a₁ * q₂ ^ a₂`,
location of the generator `q₀ ∈ {q₁, q₂}`, lower bounds `7 ≤ q₂`, `21 ≤ q₁ * q₂`, upper bound `n < m₀ ^ 12`,
complete classification of the 4 parity cases `P.s ∈ {1, q₁, q₂, q₁ * q₂}`, and exclusion of `q₀ ∣ P.s`
when `eulerGeneratorCofactor P q₀ = 1`. -/
theorem alpha_one_omega_index_eq_two_classification
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) :
    (P.p < P.m ∧ 2 * P.v ≤ P.u ∧ 2 * P.m ≤ P.index ∧
      38611 ≤ P.index ∧ 38611 * P.p < 2 * P.m ^ 2 ∧ 8 * n < P.index ^ 3 ∧ 7 ≤ P.u) ∧
    ∃ q₁ q₂ : ℕ,
      (q₁.Prime ∧ q₂.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ q₁ < q₂ ∧ 3 ≤ q₁ ∧ 7 ≤ q₂ ∧
        q₁ * q₂ ≠ 15 ∧ 21 ≤ q₁ * q₂ ∧
        P.index.primeFactors = {q₁, q₂} ∧
        radical P.index = q₁ * q₂ ∧
        P.index = q₁ ^ P.index.factorization q₁ * q₂ ^ P.index.factorization q₂ ∧
        1 ≤ P.index.factorization q₁ ∧ 1 ≤ P.index.factorization q₂) ∧
      (∃ q₀ ∈ P.m.primeFactors,
        let m₀ := nonGeneratorPart P q₀
        let g := eulerGeneratorCofactor P q₀
        let e₀ := P.m.factorization q₀
        let a₁ := P.index.factorization q₁
        let a₂ := P.index.factorization q₂
        P.p ∣ σ 1 (q₀ ^ (2 * e₀)) ∧ (q₀ = q₁ ∨ q₀ = q₂) ∧
        q₀ ∣ σ 1 (m₀ ^ 2) ∧ P.index ∣ m₀ ^ 2 * σ 1 (m₀ ^ 2) ∧
        3 ≤ omega m₀ ∧ m₀ ^ 2 < P.index ∧ P.index < 2 * m₀ ^ 4 ∧ n < m₀ ^ 12 ∧
        (P.s = 1 ∨ P.s = q₁ ∨ P.s = q₂ ∨ P.s = q₁ * q₂) ∧
        ((P.s = 1 ↔ Even a₁ ∧ Even a₂) ∧
          (P.s = 1 →
            P.p % 16 = 1 ∧ 17 ≤ P.p ∧ 3 ≤ P.v ∧ 197 ≤ P.u ∧ 2 ≤ omega P.u ∧
            P.index = P.u ^ 2 ∧ ¬ (q₀ ∣ P.s) ∧ (P.p % 48 = 1 ∨ P.p % 144 = 17))) ∧
        ((P.s = q₁ ↔ Odd a₁ ∧ Even a₂) ∧
          (P.s = q₁ →
            (q₀ = q₁ → 2 * q₁ ∣ g + 1 ∧ g ≠ 1 ∧ 5 ≤ g ∧ 2 ≤ e₀) ∧
            (q₀ = q₂ → q₁ ∈ m₀.primeFactors))) ∧
        ((P.s = q₂ ↔ Even a₁ ∧ Odd a₂) ∧
          (P.s = q₂ →
            (q₀ = q₂ → 2 * q₂ ∣ g + 1 ∧ g ≠ 1 ∧ 13 ≤ g ∧ 2 ≤ e₀) ∧
            (q₀ = q₁ → q₂ ∈ m₀.primeFactors))) ∧
        ((P.s = q₁ * q₂ ↔ Odd a₁ ∧ Odd a₂) ∧
          (P.s = q₁ * q₂ →
            2 * q₀ ∣ g + 1 ∧ g ≠ 1 ∧ 5 ≤ g ∧ 2 ≤ e₀ ∧
            (q₀ = q₂ → 13 ≤ g) ∧ P.index = q₁ * q₂ * P.u ^ 2)) ∧
        (g = 1 → P.s ≠ q₁ * q₂ ∧ ¬ (q₀ ∣ P.s) ∧
          (P.s = q₁ → q₀ = q₂) ∧ (P.s = q₂ → q₀ = q₁))) := by
  have hd_pos := index_pos_lc1 P
  have hd_odd := index_odd_lc1 hodd P
  have hchar := alpha_one_small_euler_power_characterization n hodd hperf P hα1
  have hp_lt : P.p < P.m := hchar.2.2.2.1.mpr (by omega)
  have h2v_u : 2 * P.v ≤ P.u := hchar.1.mp hp_lt
  have h2m_d : 2 * P.m ≤ P.index := hchar.2.1.mp hp_lt
  obtain ⟨hd38, hprod38, h8n⟩ := hchar.2.2.2.2.1 hp_lt
  have h7u : 7 ≤ P.u :=
    (m_div_radical_dvd_uv_and_lower_bounds n hodd hperf P).2.2.2.2.2.2.2.2.1 hα1 hp_lt |>.1
  have hpart1 :
      P.p < P.m ∧ 2 * P.v ≤ P.u ∧ 2 * P.m ≤ P.index ∧
        38611 ≤ P.index ∧ 38611 * P.p < 2 * P.m ^ 2 ∧ 8 * n < P.index ^ 3 ∧ 7 ≤ P.u :=
    ⟨hp_lt, h2v_u, h2m_d, hd38, hprod38, h8n, h7u⟩
  obtain ⟨q₁, q₂, hq₁_prime, hq₂_prime, hq₁_lt_q₂, hpf_d, hrad_d, hd_fac, ha₁_ge1, ha₂_ge1⟩ :=
    two_primes_factorization_lc1 hd_pos hω2
  have hq₁_odd : Odd q₁ :=
    odd_of_dvd_odd_lc1 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert,
      Finset.mem_singleton, true_or]))
  have hq₂_odd : Odd q₂ :=
    odd_of_dvd_odd_lc1 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert,
      Finset.mem_singleton, or_true]))
  have hq₁_ge3 : 3 ≤ q₁ := by
    have := hq₁_prime.two_le
    have := Nat.odd_iff.mp hq₁_odd
    omega
  obtain ⟨q₀, hq₀_mem, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  set m₀ : ℕ := nonGeneratorPart P q₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set e₀ : ℕ := P.m.factorization q₀
  set a₁ : ℕ := P.index.factorization q₁
  set a₂ : ℕ := P.index.factorization q₂
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_mem hp_dvd
  have hm₀_ω3 : 3 ≤ omega m₀ := hm₀_spec.2.2.2.2.2.1
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  have hq₂_ge7 : 7 ≤ q₂ := by
    have hm₀_ne : m₀.primeFactors.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hm₀_ω3)
    obtain ⟨r, hr_m₀⟩ := hm₀_ne
    have hr_erase : r ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hr_m₀
    rcases Finset.mem_erase.mp hr_erase with ⟨hr_ne, hr_m⟩
    obtain ⟨t, ht_prime, _, ht_dvd_d, ht_ge7⟩ :=
      alpha_one_non_generator_zsigmondy_dvd_index_lc1 hodd hperf P hα1 hq₀_mem hp_dvd hr_m hr_ne
    have ht_mem : t ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨ht_prime, ht_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_singleton] at ht_mem
    rcases ht_mem with rfl | rfl
    · omega
    · exact ht_ge7
  have hq₁q₂_ge21 : 21 ≤ q₁ * q₂ := Nat.mul_le_mul hq₁_ge3 hq₂_ge7
  have hq₁q₂_ne15 : q₁ * q₂ ≠ 15 := by omega
  have hidx_ctrl :=
    alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_mem hp_dvd
  have hq₀_dvd_d : q₀ ∣ P.index := hidx_ctrl.2.2.1
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_mem_d : q₀ ∈ P.index.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq₀_prime, hq₀_dvd_d, hd_pos.ne'⟩
  have hq₀_cases : q₀ = q₁ ∨ q₀ = q₂ := by
    rwa [hpf_d, Finset.mem_insert, Finset.mem_singleton] at hq₀_mem_d
  have hq₀_ge3 : 3 ≤ q₀ := by
    rcases hq₀_cases with rfl | rfl <;> omega
  have hn_lt_m₀12 : n < m₀ ^ 12 := (hidx_ctrl.2.2.2.2.2.2.2.2.2 hp_lt).1
  have hs_pf_sub : P.s.primeFactors ⊆ {q₁, q₂} := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_d : q ∣ P.index := dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨P.u ^ 2, rfl⟩
    rw [← hpf_d]
    exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_d, hd_pos.ne'⟩
  have hs_fact_le1 : ∀ q : ℕ, P.s.factorization q ≤ 1 := by
    intro q
    by_contra hgt1
    have hq2 : 2 ≤ P.s.factorization q := by omega
    by_cases hq_mem : q ∈ P.s.primeFactors
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hsq_dvd : q * q ∣ P.s := by
        rw [← sq]
        exact (hq_prime.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr hq2
      exact hq_prime.not_isUnit (P.hs_squarefree q hsq_dvd)
    · have h0 : P.s.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hq_mem
      omega
  have ha_eq_sfact : ∀ q : ℕ, P.index.factorization q = P.s.factorization q + 2 * P.u.factorization q := by
    intro q
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hodd_iff_dvd_s : ∀ q : ℕ, q.Prime → (Odd (P.index.factorization q) ↔ q ∣ P.s) := by
    intro q hq_prime
    have hle1 := hs_fact_le1 q
    have ha := ha_eq_sfact q
    have hdvd_iff := hq_prime.dvd_iff_one_le_factorization P.hs_pos.ne'
    constructor
    · intro hodd_a
      apply hdvd_iff.mpr
      have hmod := Nat.odd_iff.mp hodd_a
      omega
    · intro hqdvd
      have h1 := hdvd_iff.mp hqdvd
      have hsf1 : P.s.factorization q = 1 := by omega
      rw [ha, hsf1]
      exact ⟨P.u.factorization q, by ring⟩
  have heven_iff_ndvd_s : ∀ q : ℕ, q.Prime → (Even (P.index.factorization q) ↔ ¬ (q ∣ P.s)) := by
    intro q hq_prime
    rw [← Nat.not_odd_iff_even, hodd_iff_dvd_s q hq_prime]
  have hs_eq_prod : P.s = ∏ q ∈ P.s.primeFactors, q :=
    (Nat.prod_primeFactors_of_squarefree P.hs_squarefree).symm
  have hs_cases_dvd :
      (¬ (q₁ ∣ P.s) ∧ ¬ (q₂ ∣ P.s) ↔ P.s = 1) ∧
      ((q₁ ∣ P.s) ∧ ¬ (q₂ ∣ P.s) ↔ P.s = q₁) ∧
      (¬ (q₁ ∣ P.s) ∧ (q₂ ∣ P.s) ↔ P.s = q₂) ∧
      ((q₁ ∣ P.s) ∧ (q₂ ∣ P.s) ↔ P.s = q₁ * q₂) := by
    have hmem1 : q₁ ∈ P.s.primeFactors ↔ q₁ ∣ P.s :=
      ⟨fun h ↦ Nat.dvd_of_mem_primeFactors h,
        fun h ↦ Nat.mem_primeFactors.mpr ⟨hq₁_prime, h, P.hs_pos.ne'⟩⟩
    have hmem2 : q₂ ∈ P.s.primeFactors ↔ q₂ ∣ P.s :=
      ⟨fun h ↦ Nat.dvd_of_mem_primeFactors h,
        fun h ↦ Nat.mem_primeFactors.mpr ⟨hq₂_prime, h, P.hs_pos.ne'⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      have hpf : P.s.primeFactors = ∅ := by
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        have hq' := hs_pf_sub hq
        rw [Finset.mem_insert, Finset.mem_singleton] at hq'
        rcases hq' with rfl | rfl
        · exact h1 (hmem1.mp hq)
        · exact h2 (hmem2.mp hq)
      rw [hs_eq_prod, hpf, Finset.prod_empty]
    · intro hs1
      rw [hs1]
      exact ⟨fun h ↦ hq₁_prime.not_dvd_one h, fun h ↦ hq₂_prime.not_dvd_one h⟩
    · rintro ⟨h1, h2⟩
      have hpf : P.s.primeFactors = {q₁} := by
        ext q
        rw [Finset.mem_singleton]
        constructor
        · intro hq
          have hq' := hs_pf_sub hq
          rw [Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl
          · rfl
          · exact absurd (hmem2.mp hq) h2
        · rintro rfl; exact hmem1.mpr h1
      rw [hs_eq_prod, hpf, Finset.prod_singleton]
    · intro hs_q1
      rw [hs_q1]
      refine ⟨dvd_rfl, fun h2 ↦ ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hq₂_prime hq₁_prime).mp h2
      omega
    · rintro ⟨h1, h2⟩
      have hpf : P.s.primeFactors = {q₂} := by
        ext q
        rw [Finset.mem_singleton]
        constructor
        · intro hq
          have hq' := hs_pf_sub hq
          rw [Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl
          · exact absurd (hmem1.mp hq) h1
          · rfl
        · rintro rfl; exact hmem2.mpr h2
      rw [hs_eq_prod, hpf, Finset.prod_singleton]
    · intro hs_q2
      rw [hs_q2]
      refine ⟨fun h1 ↦ ?_, dvd_rfl⟩
      have := (Nat.prime_dvd_prime_iff_eq hq₁_prime hq₂_prime).mp h1
      omega
    · rintro ⟨h1, h2⟩
      have hpf : P.s.primeFactors = {q₁, q₂} := by
        ext q
        rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hq
          have hq' := hs_pf_sub hq
          rwa [Finset.mem_insert, Finset.mem_singleton] at hq'
        · rintro (rfl | rfl)
          · exact hmem1.mpr h1
          · exact hmem2.mpr h2
      rw [hs_eq_prod, hpf, Finset.prod_pair hq₁_lt_q₂.ne]
    · intro hs_q12
      rw [hs_q12]
      exact ⟨dvd_mul_right q₁ q₂, dvd_mul_left q₂ q₁⟩
  have ha₁_iff_ev : Even a₁ ↔ ¬ (q₁ ∣ P.s) := heven_iff_ndvd_s q₁ hq₁_prime
  have ha₁_iff_od : Odd a₁ ↔ q₁ ∣ P.s := hodd_iff_dvd_s q₁ hq₁_prime
  have ha₂_iff_ev : Even a₂ ↔ ¬ (q₂ ∣ P.s) := heven_iff_ndvd_s q₂ hq₂_prime
  have ha₂_iff_od : Odd a₂ ↔ q₂ ∣ P.s := hodd_iff_dvd_s q₂ hq₂_prime
  have hs1_iff : P.s = 1 ↔ Even a₁ ∧ Even a₂ := by
    rw [ha₁_iff_ev, ha₂_iff_ev]
    exact hs_cases_dvd.1.symm
  have hsq1_iff : P.s = q₁ ↔ Odd a₁ ∧ Even a₂ := by
    rw [ha₁_iff_od, ha₂_iff_ev]
    exact hs_cases_dvd.2.1.symm
  have hsq2_iff : P.s = q₂ ↔ Even a₁ ∧ Odd a₂ := by
    rw [ha₁_iff_ev, ha₂_iff_od]
    exact hs_cases_dvd.2.2.1.symm
  have hsq12_iff : P.s = q₁ * q₂ ↔ Odd a₁ ∧ Odd a₂ := by
    rw [ha₁_iff_od, ha₂_iff_od]
    exact hs_cases_dvd.2.2.2.symm
  have hs_disj : P.s = 1 ∨ P.s = q₁ ∨ P.s = q₂ ∨ P.s = q₁ * q₂ := by
    rcases Nat.even_or_odd a₁ with h1 | h1 <;> rcases Nat.even_or_odd a₂ with h2 | h2
    · exact Or.inl (hs1_iff.mpr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl (hsq2_iff.mpr ⟨h1, h2⟩)))
    · exact Or.inr (Or.inl (hsq1_iff.mpr ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (hsq12_iff.mpr ⟨h1, h2⟩)))
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_mem hp_dvd
  have hmod := euler_s_index_mod_congruences n hodd hperf P
  have hs1_imp : P.s = 1 →
      P.p % 16 = 1 ∧ 17 ≤ P.p ∧ 3 ≤ P.v ∧ 197 ≤ P.u ∧ 2 ≤ omega P.u ∧
      P.index = P.u ^ 2 ∧ ¬ (q₀ ∣ P.s) ∧ (P.p % 48 = 1 ∨ P.p % 144 = 17) := by
    intro hs1
    obtain ⟨hp16, hp17, hv3, hu197, hωu2⟩ := hchar.2.2.2.2.2.1 hp_lt hs1
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    have hndvd : ¬ (q₀ ∣ P.s) := by
      rw [hs1]
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega
    exact ⟨hp16, hp17, hv3, hu197, hωu2, hd_u2, hndvd, hmod.2.2.2.2.2 hα1 hs1⟩
  have hsq1_imp : P.s = q₁ →
      (q₀ = q₁ → 2 * q₁ ∣ g + 1 ∧ g ≠ 1 ∧ 5 ≤ g ∧ 2 ≤ e₀) ∧
      (q₀ = q₂ → q₁ ∈ m₀.primeFactors) := by
    intro hsq1
    constructor
    · intro hq01
      have hq₀_s : q₀ ∣ P.s := by rw [hq01, hsq1]
      have h2q₀ : 2 * q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hq₀_s)
      have h2q1 : 2 * q₁ ∣ g + 1 := by rwa [hq01] at h2q₀
      have hle := Nat.le_of_dvd (Nat.succ_pos g) h2q1
      have he2 : 2 ≤ e₀ := alpha_one_gen_dvd_s_forces_two_le_e0_lc1 hodd hperf P hα1 hq₀_mem hp_dvd hq₀_s
      exact ⟨h2q1, by omega, by omega, he2⟩
    · intro hq02
      have hq₁_m : q₁ ∈ P.m.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨hq₁_prime, ?_, (m_pos_lc1 P).ne'⟩
        dsimp only [OddPerfectParams.m]
        rw [hsq1]
        exact dvd_mul_of_dvd_left (dvd_mul_right q₁ P.u) P.v
      rw [hm₀_pf]
      exact Finset.mem_erase.mpr ⟨by omega, hq₁_m⟩
  have hsq2_imp : P.s = q₂ →
      (q₀ = q₂ → 2 * q₂ ∣ g + 1 ∧ g ≠ 1 ∧ 13 ≤ g ∧ 2 ≤ e₀) ∧
      (q₀ = q₁ → q₂ ∈ m₀.primeFactors) := by
    intro hsq2
    constructor
    · intro hq02
      have hq₀_s : q₀ ∣ P.s := by rw [hq02, hsq2]
      have h2q₀ : 2 * q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hq₀_s)
      have h2q2 : 2 * q₂ ∣ g + 1 := by rwa [hq02] at h2q₀
      have hle := Nat.le_of_dvd (Nat.succ_pos g) h2q2
      have he2 : 2 ≤ e₀ := alpha_one_gen_dvd_s_forces_two_le_e0_lc1 hodd hperf P hα1 hq₀_mem hp_dvd hq₀_s
      exact ⟨h2q2, by omega, by omega, he2⟩
    · intro hq01
      have hq₂_m : q₂ ∈ P.m.primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨hq₂_prime, ?_, (m_pos_lc1 P).ne'⟩
        dsimp only [OddPerfectParams.m]
        rw [hsq2]
        exact dvd_mul_of_dvd_left (dvd_mul_right q₂ P.u) P.v
      rw [hm₀_pf]
      exact Finset.mem_erase.mpr ⟨by omega, hq₂_m⟩
  have hsq12_imp : P.s = q₁ * q₂ →
      2 * q₀ ∣ g + 1 ∧ g ≠ 1 ∧ 5 ≤ g ∧ 2 ≤ e₀ ∧
      (q₀ = q₂ → 13 ≤ g) ∧ P.index = q₁ * q₂ * P.u ^ 2 := by
    intro hsq12
    have hq₀_s : q₀ ∣ P.s := by
      rw [hsq12]
      rcases hq₀_cases with hq01 | hq02
      · rw [hq01]; exact dvd_mul_right q₁ q₂
      · rw [hq02]; exact dvd_mul_left q₂ q₁
    have h2q₀ : 2 * q₀ ∣ g + 1 := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hq₀_s)
    have hle := Nat.le_of_dvd (Nat.succ_pos g) h2q₀
    have he2 : 2 ≤ e₀ := alpha_one_gen_dvd_s_forces_two_le_e0_lc1 hodd hperf P hα1 hq₀_mem hp_dvd hq₀_s
    have h13 : q₀ = q₂ → 13 ≤ g := fun hq02 ↦ by
      rw [hq02] at h2q₀
      have hle2 := Nat.le_of_dvd (Nat.succ_pos g) h2q₀
      omega
    have hd_eq : P.index = q₁ * q₂ * P.u ^ 2 := by
      dsimp only [OddPerfectParams.index]
      rw [hsq12]
    exact ⟨h2q₀, by omega, by omega, he2, h13, hd_eq⟩
  have hg1_imp : g = 1 → P.s ≠ q₁ * q₂ ∧ ¬ (q₀ ∣ P.s) ∧
      (P.s = q₁ → q₀ = q₂) ∧ (P.s = q₂ → q₀ = q₁) := by
    intro hg1
    have hns : ¬ (q₀ ∣ P.s) := (hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hg1).2.2.1
    refine ⟨fun h12 ↦ hns ?_, hns, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [h12]
      rcases hq₀_cases with hq01 | hq02
      · rw [hq01]; exact dvd_mul_right q₁ q₂
      · rw [hq02]; exact dvd_mul_left q₂ q₁
    · rcases hq₀_cases with hq01 | hq02
      · exact absurd (by rw [hq01, h1]) hns
      · exact hq02
    · rcases hq₀_cases with hq01 | hq02
      · exact hq01
      · exact absurd (by rw [hq02, h2]) hns
  exact ⟨hpart1, q₁, q₂, ⟨hq₁_prime, hq₂_prime, hq₁_odd, hq₂_odd, hq₁_lt_q₂, hq₁_ge3, hq₂_ge7,
      hq₁q₂_ne15, hq₁q₂_ge21, hpf_d, hrad_d, hd_fac, ha₁_ge1, ha₂_ge1⟩,
    q₀, hq₀_mem, hp_dvd, hq₀_cases, hidx_ctrl.2.2.2.1, hidx_ctrl.2.2.2.2.1, hm₀_ω3,
    hidx_ctrl.2.2.2.2.2.1, hidx_ctrl.2.2.2.2.2.2.1, hn_lt_m₀12, hs_disj,
    ⟨hs1_iff, hs1_imp⟩, ⟨hsq1_iff, hsq1_imp⟩, ⟨hsq2_iff, hsq2_imp⟩, ⟨hsq12_iff, hsq12_imp⟩,
    hg1_imp⟩

/-- **[Block 1 — Thm 2]** Complete structure of the pivotal regime `P.α = 1 ∧ P.p < P.m ∧ g = 1`
(`eulerGeneratorCofactor P q₀ = 1`): `P.p = σ 1 (q₀ ^ (2 * e₀))`, `P.index = σ 1 (m₀ ^ 2)`,
`q₀ ^ (2 * e₀) ∣ σ 1 (m₀ ^ 2)`, tight upper bounds `q₀ ^ e₀ < m₀`, `n < m₀ ^ 6`,
`P.p * q₀ ^ (2 * e₀) < m₀ ^ 4`, lower bound `139 ≤ m₀`, specializations `P.s = 1`, `omega P.index = 2`,
and `10 ^ 250 < m₀` under `OchemRaoLowerBoundStmt`. -/
theorem alpha_one_large_m_cofactor_one_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hp_lt : P.p < P.m) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    let e₀ := P.m.factorization q₀
    let m₀ := nonGeneratorPart P q₀
    (P.p = σ 1 (q₀ ^ (2 * e₀)) ∧ P.index = σ 1 (m₀ ^ 2) ∧ q₀ ∣ σ 1 (m₀ ^ 2) ∧
      q₀ ^ (2 * e₀) ∣ σ 1 (m₀ ^ 2)) ∧
    ((2 * e₀ + 1).Prime ∧ 2 ≤ omega P.index ∧ 3 ≤ omega m₀ ∧
      ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ ¬ (q₀ ∣ P.p + 1) ∧
      e₀ = P.u.factorization q₀ ∧ q₀ ^ e₀ ∣ P.u ∧ q₀ ^ (2 * e₀) ∣ P.u ^ 2 ∧
      P.s ∣ σ 1 (m₀ ^ 2)) ∧
    (q₀ ^ e₀ < m₀ ∧ 139 ≤ m₀ ∧ Odd m₀ ∧ 38611 ≤ P.index ∧ 48885890625 ≤ n ∧
      n < m₀ ^ 6 ∧ P.p * q₀ ^ (2 * e₀) < m₀ ^ 4) ∧
    (q₀ % 4 = 1 → 2 ∣ e₀ ∧ 2 ≤ e₀ ∧ 5 ≤ 2 * e₀ + 1) ∧
    (P.s = 1 →
      P.p % 16 = 1 ∧ (P.p % 48 = 1 ∨ P.p % 144 = 17) ∧ 3 ≤ P.v ∧ 197 ≤ P.u ∧
      2 ≤ omega P.u ∧ P.u ≠ q₀ ^ e₀ ∧ 3 * q₀ ^ e₀ ≤ P.u ∧
      (q₀ % 4 = 1 → 8 ∣ e₀ ∧ 8 ≤ e₀ ∧ 17 ≤ 2 * e₀ + 1)) ∧
    (omega P.index = 2 → P.s = 1 ∨ P.s.Prime) ∧
    (OchemRaoLowerBoundStmt → 10 ^ 250 < m₀) := by
  intro e₀ m₀
  have hm_pos := m_pos_lc1 P
  have hd_pos := index_pos_lc1 P
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_odd : Odd q₀ :=
    odd_of_dvd_odd_lc1 (m_odd_lc1 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hidx_ctrl :=
    alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hchar := alpha_one_small_euler_power_characterization n hodd hperf P hα1
  have hmod := euler_s_index_mod_congruences n hodd hperf P
  have hd_eq_σm₀ : P.index = σ 1 (m₀ ^ 2) := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mp hg1
  obtain ⟨hp_eq, h2e1_prime, hns, hnv, h2e_branch, hs1_branch⟩ :=
    hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hg1
  have hndvd_p1 : ¬ (q₀ ∣ P.p + 1) := by
    rw [hstruct.2.2.2.2.2.2.2.2.2.2.2.2.1, hg1]
    intro h2
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have he₀_eq_u : e₀ = P.u.factorization q₀ := by
    have hm_fac : P.m.factorization q₀ =
        P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd hns, Nat.factorization_eq_zero_of_not_dvd hnv,
      zero_add, add_zero] at hm_fac
    exact hm_fac
  have hq₀e_dvd_u : q₀ ^ e₀ ∣ P.u := by
    rw [he₀_eq_u]
    exact Nat.ordProj_dvd P.u q₀
  have hq₀2e_dvd_u2 : q₀ ^ (2 * e₀) ∣ P.u ^ 2 := by
    rw [mul_comm 2 e₀, pow_mul]
    exact pow_dvd_pow_of_dvd hq₀e_dvd_u 2
  have hq₀2e_dvd_σm₀ : q₀ ^ (2 * e₀) ∣ σ 1 (m₀ ^ 2) := by
    rw [← hd_eq_σm₀]
    dsimp only [OddPerfectParams.index]
    exact dvd_mul_of_dvd_right hq₀2e_dvd_u2 P.s
  have hs_dvd_σm₀ : P.s ∣ σ 1 (m₀ ^ 2) := by
    rw [← hd_eq_σm₀]
    exact ⟨P.u ^ 2, rfl⟩
  have hωd_ge2 : 2 ≤ omega P.index := hchar.2.2.2.1.mp hp_lt
  have hωm₀_ge3 : 3 ≤ omega m₀ := hm₀_spec.2.2.2.2.2.1
  have hm₀_pos : 0 < m₀ := hm₀_spec.1
  have hm₀_odd : Odd m₀ := odd_of_dvd_odd_lc1 (m_odd_lc1 hodd P) ⟨q₀ ^ e₀, hm₀_spec.2.1.symm⟩
  obtain ⟨hd38, _, h8n⟩ := hchar.2.2.2.2.1 hp_lt
  have hσm₀_lt_2m₀2 : σ 1 (m₀ ^ 2) < 2 * m₀ ^ 2 := hm₀_spec.2.2.2.2.2.2.2.2.2.1
  have hq₀2e_lt_m₀2 : q₀ ^ (2 * e₀) < m₀ ^ 2 := by
    set k : ℕ := P.index / q₀ ^ (2 * e₀)
    have hq₀2e_dvd_d : q₀ ^ (2 * e₀) ∣ P.index := hd_eq_σm₀ ▸ hq₀2e_dvd_σm₀
    have hd_eq_mul : P.index = q₀ ^ (2 * e₀) * k := (Nat.mul_div_cancel' hq₀2e_dvd_d).symm
    have hk_odd : Odd k :=
      odd_of_dvd_odd_lc1 (index_odd_lc1 hodd P) ⟨q₀ ^ (2 * e₀), by rw [hd_eq_mul, mul_comm]⟩
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      rw [hk1, mul_one] at hd_eq_mul
      have hω1 : omega P.index = 1 := by
        unfold omega
        rw [hd_eq_mul, Nat.primeFactors_prime_pow (by omega : 2 * e₀ ≠ 0) hq₀_prime,
          Finset.card_singleton]
      omega
    have hk_ge3 : 3 ≤ k := by rcases hk_odd with ⟨u, hu⟩; omega
    have h3q : 3 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 := by
      calc
        3 * q₀ ^ (2 * e₀) ≤ k * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ hk_ge3
        _ = P.index := by rw [hd_eq_mul, mul_comm]
        _ = σ 1 (m₀ ^ 2) := hd_eq_σm₀
        _ < 2 * m₀ ^ 2 := hσm₀_lt_2m₀2
    omega
  have hq₀e_lt_m₀ : q₀ ^ e₀ < m₀ := by
    have hsq : (q₀ ^ e₀) ^ 2 < m₀ ^ 2 := by
      rwa [← pow_mul, mul_comm e₀ 2]
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le m₀) hsq
  have hm₀_ge139 : 139 ≤ m₀ := by
    have h2m₀2 : 38611 < 2 * m₀ ^ 2 := lt_of_le_of_lt hd38 (hd_eq_σm₀ ▸ hσm₀_lt_2m₀2)
    by_contra hlt139
    have hm₀_le138 : m₀ ≤ 138 := by omega
    have hsq_le : m₀ ^ 2 ≤ 138 ^ 2 := Nat.pow_le_pow_left hm₀_le138 2
    have h138 : 2 * 138 ^ 2 = 38088 := by decide
    omega
  have hn_ge : 48885890625 ≤ n := by
    by_contra hlt
    exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
  have hn_lt_m₀6 : n < m₀ ^ 6 := by
    have h1 : 8 * n < 8 * m₀ ^ 6 := by
      calc
        8 * n < P.index ^ 3 := h8n
        _ = (σ 1 (m₀ ^ 2)) ^ 3 := by rw [hd_eq_σm₀]
        _ < (2 * m₀ ^ 2) ^ 3 := Nat.pow_lt_pow_left hσm₀_lt_2m₀2 (by decide : 3 ≠ 0)
        _ = 8 * m₀ ^ 6 := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hpq_lt_m₀4 : P.p * q₀ ^ (2 * e₀) < m₀ ^ 4 := by
    have hn_split : n = m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀))
      rw [hα1, pow_one, ← hm₀_spec.2.1, mul_pow, ← pow_mul, mul_comm e₀ 2]
      ring
    have h1 : m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) < m₀ ^ 2 * m₀ ^ 4 := by
      calc
        m₀ ^ 2 * (P.p * q₀ ^ (2 * e₀)) = n := hn_split.symm
        _ < m₀ ^ 6 := hn_lt_m₀6
        _ = m₀ ^ 2 * m₀ ^ 4 := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hq4_branch : q₀ % 4 = 1 → 2 ∣ e₀ ∧ 2 ≤ e₀ ∧ 5 ≤ 2 * e₀ + 1 := fun hq1 ↦ by
    obtain ⟨h2d, h2e⟩ := h2e_branch hq1
    exact ⟨h2d, h2e, by omega⟩
  have hs1_full : P.s = 1 →
      P.p % 16 = 1 ∧ (P.p % 48 = 1 ∨ P.p % 144 = 17) ∧ 3 ≤ P.v ∧ 197 ≤ P.u ∧
      2 ≤ omega P.u ∧ P.u ≠ q₀ ^ e₀ ∧ 3 * q₀ ^ e₀ ≤ P.u ∧
      (q₀ % 4 = 1 → 8 ∣ e₀ ∧ 8 ≤ e₀ ∧ 17 ≤ 2 * e₀ + 1) := by
    intro hs1
    obtain ⟨hp16, _, hv3, hu197, hωu2⟩ := hchar.2.2.2.2.2.1 hp_lt hs1
    have hmod48 := hmod.2.2.2.2.2 hα1 hs1
    have hu_ne : P.u ≠ q₀ ^ e₀ := by
      intro heq
      have hω1 : omega P.u = 1 := by
        unfold omega
        rw [heq, Nat.primeFactors_prime_pow (by omega : e₀ ≠ 0) hq₀_prime, Finset.card_singleton]
      omega
    have h3q_le_u : 3 * q₀ ^ e₀ ≤ P.u := by
      obtain ⟨t, ht⟩ := hq₀e_dvd_u
      have ht_odd : Odd t := odd_of_dvd_odd_lc1 (u_odd_lc1 hodd P) ⟨q₀ ^ e₀, by rw [ht, mul_comm]⟩
      have ht_ne1 : t ≠ 1 := by
        intro ht1
        rw [ht1, mul_one] at ht
        exact hu_ne ht
      have ht_ge3 : 3 ≤ t := by rcases ht_odd with ⟨u, hu⟩; omega
      rw [ht, mul_comm 3]
      exact Nat.mul_le_mul_left (q₀ ^ e₀) ht_ge3
    have hq1_imp : q₀ % 4 = 1 → 8 ∣ e₀ ∧ 8 ≤ e₀ ∧ 17 ≤ 2 * e₀ + 1 := fun hq1 ↦ by
      obtain ⟨h8d, h8e⟩ := (hs1_branch hs1).2 hq1
      exact ⟨h8d, h8e, by omega⟩
    exact ⟨hp16, hmod48, hv3, hu197, hωu2, hu_ne, h3q_le_u, hq1_imp⟩
  have hω2_branch : omega P.index = 2 → P.s = 1 ∨ P.s.Prime := by
    intro hω2
    have hsub : P.s.primeFactors ⊆ P.index.primeFactors.erase q₀ := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_s : q ∣ P.s := Nat.dvd_of_mem_primeFactors hq
      have hq_ne : q ≠ q₀ := fun heq ↦ hns (heq ▸ hq_dvd_s)
      have hq_dvd_d : q ∣ P.index := dvd_trans hq_dvd_s ⟨P.u ^ 2, rfl⟩
      exact Finset.mem_erase.mpr ⟨hq_ne, Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_d, hd_pos.ne'⟩⟩
    have hq₀_mem_d : q₀ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq₀_prime, hidx_ctrl.2.2.1, hd_pos.ne'⟩
    have hcard_le1 : P.s.primeFactors.card ≤ 1 := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hq₀_mem_d] at hle
      change P.s.primeFactors.card ≤ omega P.index - 1 at hle
      omega
    have hs_prod : P.s = ∏ q ∈ P.s.primeFactors, q :=
      (Nat.prod_primeFactors_of_squarefree P.hs_squarefree).symm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
    · left
      rw [hs_prod, Finset.card_eq_zero.mp h0, Finset.prod_empty]
    · right
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
      have hr_mem : r ∈ P.s.primeFactors := by rw [hr_eq]; exact Finset.mem_singleton_self r
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
      have hs_eq_r : P.s = r := by rw [hs_prod, hr_eq, Finset.prod_singleton]
      rwa [hs_eq_r]
  have hOR_branch : OchemRaoLowerBoundStmt → 10 ^ 250 < m₀ := fun hOR ↦ by
    have hn_gt : 10 ^ 1500 < n := (hOR n hodd hperf).1
    have hpow6 : (10 ^ 250) ^ 6 < m₀ ^ 6 := by
      calc
        (10 ^ 250) ^ 6 = 10 ^ (250 * 6) := (pow_mul 10 250 6).symm
        _ = 10 ^ 1500 := by rw [show 250 * 6 = 1500 by decide]
        _ < n := hn_gt
        _ < m₀ ^ 6 := hn_lt_m₀6
    exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le m₀) hpow6
  exact ⟨⟨hp_eq, hd_eq_σm₀, hidx_ctrl.2.2.2.1, hq₀2e_dvd_σm₀⟩,
    ⟨h2e1_prime, hωd_ge2, hωm₀_ge3, hns, hnv, hndvd_p1, he₀_eq_u, hq₀e_dvd_u, hq₀2e_dvd_u2,
      hs_dvd_σm₀⟩,
    ⟨hq₀e_lt_m₀, hm₀_ge139, hm₀_odd, hd38, hn_ge, hn_lt_m₀6, hpq_lt_m₀4⟩,
    hq4_branch, hs1_full, hω2_branch, hOR_branch⟩

/-! ### Block 2 — Conditional *abc*, finiteness & anti-*spoof* filter -/

/-- **[Block 2 — Thm 5 (Stratified anti-`IMP-12` reduction for Lock C)]**:
under `EffectiveABCConjectureStmt K` and a **single** finite bound `GoalNoOddPerfectBelowStmt B`,
delegates to `no_odd_perfect_of_effective_abc_and_tight_residual_locks` by splitting residual Lock C
`hResC` into its 4 disjoint strata (`hResC_omega2`, `hResC_omega_ge3_g1`,
`hResC_omega_ge3_g_gt1`, `hResC_alpha_ge5`). -/
theorem no_odd_perfect_of_effective_abc_and_alpha_one_strata (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  refine no_odd_perfect_of_effective_abc_and_tight_residual_locks K hABC a b hb_pos hab
    R S B₁ B_p B₂ B hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_A hB_s hB_sB hB_sA hB_C hBelow hResB ?_
  intro n hodd hperf P hlt hrad hω_imp
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
    have hω2 : 2 ≤ omega P.index := hω_imp hα1
    have hω_cases : omega P.index = 2 ∨ 3 ≤ omega P.index := by omega
    rcases hω_cases with h2 | h3
    · exact hResC_omega2 n hodd hperf P hα1 hp_lt hrad h2
    · obtain ⟨q₀, hq₀, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
        (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
      have hg_cases : eulerGeneratorCofactor P q₀ = 1 ∨ 1 < eulerGeneratorCofactor P q₀ := by
        omega
      rcases hg_cases with hg1 | hg_gt1
      · exact hResC_omega_ge3_g1 n hodd hperf P hα1 hp_lt hrad h3 q₀ hq₀ hp_dvd hg1
      · exact hResC_omega_ge3_g_gt1 n hodd hperf P hα1 hp_lt hrad h3 q₀ hq₀ hp_dvd hg_gt1
  · exact hResC_alpha_ge5 n hodd hperf P hα5 hlt hrad

/-- **[Block 2 — Thm 6 (Anti-*spoof* filter, 100% symbolic `IMP-04`)]**:
the Descartes *spoof* (`198585576189 = 22021 * 3003 ^ 2`, `d = 819`) satisfies `3003 < 22021`,
`omega 819 = 3 ≠ 2`, `819 < 38611`, `2 * 819 ^ 3 < 22021 * 3003 ^ 2`, `¬ Nat.Prime 22021`,
the absence of a generator `22021 ∣ σ 1 (q ^ 2)` on `{3, 7, 11, 13}`, `22021 % 16 = 5 ≠ 1`,
and the direct obstruction on `σ 1 (3 ^ 2) = 13` (`13 + 1 ≠ 2 * 1 ^ 2`). -/
theorem descartesSpoof_lock_c_strata_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    3003 < 22021 ∧
    (omega 819 = 3 ∧ omega 819 ≠ 2) ∧
    819 < 38611 ∧
    2 * 819 ^ 3 < 22021 * 3003 ^ 2 ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    (22021 % 16 = 5 ∧ 22021 % 16 ≠ 1) ∧
    (σ 1 (3 ^ 2) = 13 ∧ 13 + 1 ≠ 2 * 1 ^ 2) := by
  have hspoof := descartesSpoof_zelinsky_and_roberts_filter.1
  have htight := descartesSpoof_residual_locks_tight_filter
  have hsmall := descartesSpoof_small_euler_power_filter
  have hσ3 : σ 1 (3 ^ 2) = 13 := by
    rw [sigma_one_prime_pow Nat.prime_three, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    decide
  refine ⟨hspoof, by norm_num, ⟨hsmall.2.2.1, by rw [hsmall.2.2.1]; decide⟩,
    by norm_num, by norm_num, htight.2.2.2.2.2.2, fun q hq ↦ (htight.2.1 q hq).1,
    ⟨htight.2.2.2.1, htight.2.2.2.2.1⟩, ⟨hσ3, by norm_num⟩⟩

end Strategy.Proofs
