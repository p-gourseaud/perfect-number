module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCOmegaGeThreeTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou C (`P.α = 1`, `ω(d) = 3`, `e₀ ∈ {3, 4}`) — Fermetures fines `T13b` Volet A

Formalisation intégrale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`,
zéro `instance` [`IMP-06`], zéro hypersurface exceptionnelle `Poly = 0`) du **Volet A** de `T13b` :

- **Bloc 1 (`A1` — `e₀ = 3, g_unram = 1`)** :
  - `abc_witness_seven_and_ten_lt_K` (`1 + 2 * 3 ^ 7 = 5 ^ 4 * 7` ⇒ `7 < K (1 / N)` dès `5 ≤ N`
    et `10 < K (1 / N)` dès `8 ≤ N`) ;
  - `alpha_one_e0_three_g_unram_one_iff` (`100 % ℕ` : `g_unram = 1 ↔ g = 1 ∨ g = 7`) ;
  - `alpha_one_omega_three_e0_three_g7_complete_abc` (`rad(d) < M₂₈ ^ 21 ∧ M₉₆ ^ 13`) et
    `alpha_one_omega_three_e0_three_g_unram_one_complete_abc` (`rad(d) < M₉₆ ^ 36`).
- **Bloc 2 (`A2` — `e₀ = 4`, `σ(q₀⁸) = Φ₃(q₀) * Φ₉(q₀)`)** :
  - `alpha_one_e0_four_cyclotomic_dichotomy` (`gcd Φ₃ Φ₉ ∣ 3`, Cas A / Cas B) ;
  - `alpha_one_e0_four_case_a_parametric_abc` (Cas A `2 ≤ k ≤ 5` à `N = 2k + 4` et `N = 24`,
    dont `k = 3 ⇒ rad(d) < M₀ ^ 2`) ;
  - `alpha_one_omega_three_e0_four_case_b_joint_dvd` (divisibilité jointe et couplage des
    valuations `c₁ + v_{q₁}(σ(q₂^{2e₂})) ≤ 2e₁` et `c₂ + v_{q₂}(σ(q₁^{2e₁})) ≤ 2e₂`) ;
  - `alpha_one_omega_three_e0_four_case_b_abc_bounds` (fermeture B0, impossibilité pure `ℕ` B1
    `(1, 1)`, B2 `(1, 2 ≤ e₂)`, B3 `(3 ≤ e₁, 2 ≤ e₂) ∨ (2 ≤ e₁, 3 ≤ e₂)`, et bonus NL).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_e34`) & moteur `abc_nat_pow_of_effective_abc` -/

private theorem m_pos_e34 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_e34 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_e34 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_e34 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_e34 hodd hd_dvd_n

private theorem radical_pos_e34 (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem sigma_prime_pow_pos_e34 {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_lt_two_pow_sub_one_e34 {q e : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (he : 1 ≤ e) : σ 1 (q ^ e) < 2 * q ^ e - 1 := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq e
  have hqe : 3 ≤ q ^ e := le_trans hq3 (Nat.le_self_pow (by omega) q)
  have hprod_lt : (q - 1) * σ 1 (q ^ e) < (q - 1) * (2 * q ^ e - 1) := by
    have hL : (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) - 1 := by omega
    rw [hL, pow_succ]
    zify [(by omega : 1 ≤ q), (by omega : 1 ≤ q ^ e), (by omega : 1 ≤ 2 * q ^ e),
      (by nlinarith : 1 ≤ q ^ e * q)]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hprod_lt

private theorem prime_dvd_m_of_dvd_index_e34 {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_d : q ∣ P.index := Nat.dvd_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans hq_d hd_m2)
  have hmem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_e34 P).ne'⟩
  have h1 : 1 ≤ P.m.factorization q :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_e34 P).ne').mp hq_m
  exact ⟨hmem, h1⟩

private theorem q0_mem_index_pf_e34 {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_m : q₀ ∣ P.m := Nat.dvd_of_mem_primeFactors hq₀
  have hq₀_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hq₀_m (by decide : 2 ≠ 0)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_e34 hodd hq₀_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ := (hq₀_p.dvd_iff_one_le_factorization (m_pos_e34 P).ne').mp hq₀_m
  refine Nat.mem_primeFactors.mpr ⟨hq₀_p, ?_, (index_pos_e34 P).ne'⟩
  by_contra hndvd
  have hq₀_ndvd_s : ¬ q₀ ∣ P.s := fun hs ↦ hndvd (dvd_mul_of_dvd_left hs (P.u ^ 2))
  have hq₀_ndvd_u : ¬ q₀ ∣ P.u := fun hu ↦
    hndvd (dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) P.s)
  have hfs : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq₀_ndvd_s
  have hfu : P.u.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq₀_ndvd_u
  have hfm : P.m.factorization q₀ = P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ := by
    dsimp only [OddPerfectParams.m]
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
  have hfv : e₀ = P.v.factorization q₀ := by omega
  have hq₀e_dvd_v : q₀ ^ e₀ ∣ P.v :=
    (hq₀_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr (le_of_eq hfv)
  have hq₀2e_le_v2 : q₀ ^ (2 * e₀) ≤ P.v ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hq₀e_dvd_v) 2
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add, add_comm] using h
  have h2q_le : 2 * q₀ ^ (2 * e₀) ≤ P.p + 1 := by
    rw [hp1_eq]
    have hs1 : 1 ≤ P.s := P.hs_pos
    calc
      2 * q₀ ^ (2 * e₀) = 2 * 1 * q₀ ^ (2 * e₀) := by ring
      _ ≤ 2 * P.s * P.v ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs1) hq₀2e_le_v2
  have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) :=
    Nat.le_of_dvd (sigma_prime_pow_pos_e34 hq₀_p _) hp_dvd
  have hσ_lt := sigma_prime_pow_lt_two_pow_sub_one_e34 hq₀_p hq₀_ge3 (by omega : 1 ≤ 2 * e₀)
  omega

private theorem sigma_prime_pow_dvd_index_of_ne_e34 {n q₀ r : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hr : r ∈ P.m.primeFactors) (hne : r ≠ q₀) :
    σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.index := by
  set m₀ := nonGeneratorPart P q₀
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, hσm₀_dvd_d, _, _, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hr_m₀ : r ∈ m₀.primeFactors := by
    rw [hm₀_pf]; exact Finset.mem_erase.mpr ⟨hne, hr⟩
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m₀
  have hr_e := hm₀_fact r hr_m₀
  set a : ℕ := r ^ (2 * m₀.factorization r)
  set b : ℕ := (m₀ ^ 2) / a
  have ha_dvd : a ∣ m₀ ^ 2 := by
    dsimp only [a]; rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd m₀ r) 2
  have hcop : Nat.Coprime a b := by
    have hmul : a * b = m₀ ^ 2 := Nat.mul_div_cancel' ha_dvd
    have hfact_m2 : (m₀ ^ 2).factorization r = 2 * m₀.factorization r := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (pow_pos hm₀_pos 2) ha_dvd)
      (pow_pos hr_p.pos _)
    have hfact_eq : a.factorization r + b.factorization r = (m₀ ^ 2).factorization r := by
      rw [← hmul, Nat.factorization_mul (pow_pos hr_p.pos _).ne' hb_pos.ne', add_apply]
    have hfact_a : a.factorization r = 2 * m₀.factorization r := by
      dsimp only [a]; rw [hr_p.factorization_pow, Finsupp.single_eq_same]
    have hfact_b0 : b.factorization r = 0 := by omega
    have hr_ndvd_b : ¬ r ∣ b := fun hd ↦ by
      have := (hr_p.dvd_iff_one_le_factorization hb_pos.ne').mp hd
      omega
    exact (hr_p.coprime_iff_not_dvd.mpr hr_ndvd_b).pow_left _
  have hσ_mul : σ 1 (m₀ ^ 2) = σ 1 a * σ 1 b := by
    rw [← Nat.mul_div_cancel' ha_dvd]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [← hr_e]
  exact dvd_trans ⟨σ 1 b, hσ_mul⟩ hσm₀_dvd_d

/-- Helper performance *abc* en puissance entière `N` : ramène `c < K (1 / N) * R ^ (1 + 1 / N)`
à `(c : ℝ) ^ N < K (1 / N) ^ N * (R : ℝ) ^ (N + 1)` sans aucun `Real.rpow` en aval. -/
private theorem abc_nat_pow_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (N : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε_pos
  have habc_ineq := hbound a b c ha hb habc hcop
  have hrad_rpow : (radical (a * b * c) : ℝ) ^ (1 + 1 / (N : ℝ)) ≤ (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) (by positivity)
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_ineq (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
  have hpow := pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg _) hN.ne'
  have hR_pow : (K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N =
      K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg R)]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_natCast]
  rwa [hR_pow] at hpow

private theorem lt_pow_of_pow_lt_pow_mul_e34
    {x M : ℝ} {a b E : ℕ} (hM1 : 1 ≤ M) (_ha : 0 < a)
    (hlt : x ^ a < M ^ b) (hbe : b ≤ E * a) :
    x < M ^ E := by
  have h1 : x ^ a < (M ^ E) ^ a := by
    calc
      x ^ a < M ^ b := hlt
      _ ≤ M ^ (E * a) := pow_le_pow_right₀ hM1 hbe
      _ = (M ^ E) ^ a := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ a (pow_nonneg (by linarith) E) h1

/-! ### Bloc 1 (`A1`) — Témoins `7, 10 < K(1/N)` & fermeture `e₀ = 3, g_unram = 1` -/

/-- **[Bloc 1 — Thm 1 (`1 + 2 * 3^7 = 5^4 * 7`)]** :
Sous `EffectiveABCConjectureStmt K`, `(7 : ℝ) < K (1 / N)` pour tout `5 ≤ N`, et
`(10 : ℝ) < K (1 / N)` pour tout `8 ≤ N`. -/
theorem abc_witness_seven_and_ten_lt_K
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∀ N : ℕ, 5 ≤ N → (7 : ℝ) < K (1 / (N : ℝ))) ∧
    (∀ N : ℕ, 8 ≤ N → (10 : ℝ) < K (1 / (N : ℝ))) := by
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
  have hwitness : ∀ (c₀ N : ℕ), 0 < N → c₀ ^ N * 210 ^ (N + 1) ≤ 4375 ^ N →
      (c₀ : ℝ) < K (1 / (N : ℝ)) := by
    intro c₀ N hN hnat
    have hK_pos := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hN))).1
    have habc := abc_nat_pow_of_effective_abc K hABC N
      (by decide : 0 < 1) (by decide : 0 < 2 * 3 ^ 7) (by decide : 1 + 2 * 3 ^ 7 = 5 ^ 4 * 7)
      (by decide) hrad_le hN
    have hc_eq : ((5 ^ 4 * 7 : ℕ) : ℝ) = (4375 : ℝ) := by norm_num
    rw [hc_eq] at habc
    have hpow : (c₀ : ℝ) ^ N * (210 : ℝ) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (210 : ℝ) ^ (N + 1) := by
      have h1 : (c₀ : ℝ) ^ N * (210 : ℝ) ^ (N + 1) ≤ (4375 : ℝ) ^ N := by exact_mod_cast hnat
      exact lt_of_le_of_lt h1 habc
    have hltN : (c₀ : ℝ) ^ N < K (1 / (N : ℝ)) ^ N :=
      lt_of_mul_lt_mul_right hpow (by positivity)
    exact lt_of_pow_lt_pow_left₀ N hK_pos.le hltN
  refine ⟨fun N hN5 ↦ ?_, fun N hN8 ↦ ?_⟩
  · have hnat : 7 ^ N * 210 ^ (N + 1) ≤ 4375 ^ N := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN5
      clear hN5
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [show 5 + (k + 1) = (5 + k) + 1 by omega]
        calc
          7 ^ (5 + k + 1) * 210 ^ (5 + k + 1 + 1)
              = (7 ^ (5 + k) * 210 ^ (5 + k + 1)) * (7 * 210) := by ring
          _ ≤ 4375 ^ (5 + k) * 4375 := Nat.mul_le_mul ih (by decide)
          _ = 4375 ^ (5 + k + 1) := by rw [pow_succ]
    simpa only [Nat.cast_ofNat] using hwitness 7 N (by omega) hnat
  · have hnat : 10 ^ N * 210 ^ (N + 1) ≤ 4375 ^ N := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN8
      clear hN8
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [show 8 + (k + 1) = (8 + k) + 1 by omega]
        calc
          10 ^ (8 + k + 1) * 210 ^ (8 + k + 1 + 1)
              = (10 ^ (8 + k) * 210 ^ (8 + k + 1)) * (10 * 210) := by ring
          _ ≤ 4375 ^ (8 + k) * 4375 := Nat.mul_le_mul ih (by decide)
          _ = 4375 ^ (8 + k + 1) := by rw [pow_succ]
    simpa only [Nat.cast_ofNat] using hwitness 10 N (by omega) hnat

/-- **[Bloc 1 — Thm 2 (`100 % ℕ`)]** :
À `e₀ = 3`, `2 * e₀ + 1 = 7` est premier ; ainsi `g ∣ 2 * e₀ + 1` équivaut à `g = 1 ∨ g = 7`, et
dans toute décomposition LTE `g = g_ram * g_unram`, `g_unram = 1` équivaut à `g = 1 ∨ g = 7`
(car `7 ∣ σ(q₀⁶)` avec `(7, q₀) = 1` force `q₀ % 7 = 1` par le petit théorème de Fermat). -/
theorem alpha_one_e0_three_g_unram_one_iff
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3) :
    (eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 ↔
      eulerGeneratorCofactor P q₀ = 1 ∨ eulerGeneratorCofactor P q₀ = 7) ∧
    (∀ g_ram g_unram : ℕ,
      eulerGeneratorCofactor P q₀ = g_ram * g_unram →
      g_ram ∣ 2 * P.m.factorization q₀ + 1 →
      (∀ r ∈ g_unram.primeFactors, q₀ % r ≠ 1) →
      (g_unram = 1 ↔
        eulerGeneratorCofactor P q₀ = 1 ∨ eulerGeneratorCofactor P q₀ = 7)) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  set g := eulerGeneratorCofactor P q₀
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_σ : g ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hstruct.2.2.2.2.2.2.1
  have h7_p : Nat.Prime 7 := by decide
  have hiff_dvd : g ∣ 2 * P.m.factorization q₀ + 1 ↔ g = 1 ∨ g = 7 := by
    rw [he3, show 2 * 3 + 1 = 7 by decide]
    refine ⟨fun hd ↦ h7_p.eq_one_or_self_of_dvd g hd, fun h ↦ ?_⟩
    rcases h with hg1 | hg7
    · rw [hg1]; exact one_dvd 7
    · rw [hg7]
  have h7_mod1 : g = 7 → q₀ % 7 = 1 := by
    intro hg7
    have h7_dvd_σ : 7 ∣ σ 1 (q₀ ^ 6) := by
      rw [← hg7]; simpa only [he3, show 2 * 3 = 6 by decide] using hg_dvd_σ
    have hcop7 : Nat.Coprime 7 q₀ := hg7 ▸ hcop_g_q₀
    have hq0_ne0 : (q₀ : ZMod 7) ≠ 0 := by
      intro h0
      have h7q : 7 ∣ q₀ := (ZMod.natCast_eq_zero_iff q₀ 7).mp h0
      exact h7_p.not_dvd_one (hcop7.symm.gcd_eq_one ▸ Nat.dvd_gcd h7q dvd_rfl)
    have : Fact (Nat.Prime 7) := ⟨h7_p⟩
    have hfermat : (q₀ : ZMod 7) ^ 6 = 1 := by
      have := ZMod.pow_card_sub_one_eq_one hq0_ne0
      simpa only [show (7 : ℕ) - 1 = 6 by decide] using this
    have heq_nat : 1 + (q₀ - 1) * σ 1 (q₀ ^ 6) = q₀ ^ 7 := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
    have h7_dvd_sub : 7 ∣ q₀ ^ 7 - 1 := by
      have hsub : q₀ ^ 7 - 1 = (q₀ - 1) * σ 1 (q₀ ^ 6) := by omega
      rw [hsub]; exact dvd_mul_of_dvd_right h7_dvd_σ _
    have hz : ((q₀ ^ 7 - 1 : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ 7).mpr h7_dvd_sub
    have h1 : 1 ≤ q₀ ^ 7 := Nat.one_le_pow 7 q₀ hq₀_p.pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, pow_succ, hfermat, one_mul, sub_eq_zero] at hz
    have h7_dvd_q1 : 7 ∣ q₀ - 1 := by
      refine (ZMod.natCast_eq_zero_iff _ 7).mp ?_
      rw [Nat.cast_sub hq₀_p.one_le, Nat.cast_one, hz, sub_self]
    have hq0_pos : 1 ≤ q₀ := hq₀_p.one_le
    omega
  refine ⟨hiff_dvd, fun g_ram g_unram hg_eq hram_dvd hunram_ne1 ↦ ⟨fun hu1 ↦ ?_, fun h17 ↦ ?_⟩⟩
  · rw [hu1, mul_one] at hg_eq
    exact hiff_dvd.mp (hg_eq ▸ hram_dvd)
  · rcases h17 with hg1 | hg7
    · rw [hg1] at hg_eq
      exact (mul_eq_one.mp hg_eq.symm).2
    · have hmod1 := h7_mod1 hg7
      have hu_dvd7 : g_unram ∣ 7 := ⟨g_ram, by rw [← hg7, hg_eq, mul_comm]⟩
      rcases h7_p.eq_one_or_self_of_dvd g_unram hu_dvd7 with hu1 | hu7
      · exact hu1
      · exfalso
        have h7_mem : 7 ∈ g_unram.primeFactors := by
          rw [hu7]; exact Nat.mem_primeFactors.mpr ⟨h7_p, dvd_rfl, by decide⟩
        exact hunram_ne1 7 h7_mem hmod1

/-- **[Bloc 1 — Thm 3 (`ω(d) = 3, q₀ = q_max, e₀ = 3, g = 7` sous `EffectiveABC` seul)]** :
Sans compression ni Nagell–Ljunggren : `g = 7 ∈ {q₁, q₂}` donne `s₁ < q₀`,
`7 < K (1 / N) ≤ M_N` (dès `N ≥ 5`), et `rad(d) < M₂₈ ^ 21 ∧ rad(d) < M₉₆ ^ 13`. -/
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
  have hd_pos : 0 < P.index := index_pos_e34 P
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
  have hcore : ∀ (N E : ℕ), 14 ≤ N →
      (5 * N + 3) * 2 + (N - 13) ≤ E * (N - 13) →
      (radical P.index : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ E := by
    intro N E hN14 hE
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set ε : ℝ := 1 / (N : ℝ)
    have hε_pos : 0 < ε := one_div_pos.mpr hN_rpos
    set M : ℝ := max (K ε) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hKM : K ε ≤ M := le_max_left _ _
    have h7M : (7 : ℝ) < M :=
      lt_of_lt_of_le ((abc_witness_seven_and_ten_lt_K K hABC).1 N (by omega)) hKM
    have h1 := (alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC).1
      n hodd hperf P hα1 q₀ hq₀ hp_dvd s₁ s₂ hs_eq hs₂_sub ε hε_pos
    rw [he3, hg7] at h1
    have hs₂_ge1 : (1 : ℝ) ≤ (s₂ : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hs₂_pos) (by linarith)
    have h12 : ((2 * 3 + 6 : ℕ) : ℝ) * (1 + ε) = 12 * (1 + ε) := by norm_num
    rw [h12] at h1
    have hK2 : K ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hABC ε hε_pos).1.le hKM 2
    have h7s1 : ((7 ^ 3 * s₁ : ℕ) : ℝ) < M ^ 3 * (q₀ : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_lt_mul'' (pow_lt_pow_left₀ h7M (by norm_num) (by decide))
        (by exact_mod_cast hs₁_lt_q₀) (by positivity) (Nat.cast_nonneg _)
    have h7s1_rpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) h7s1 (by linarith : (0 : ℝ) < 1 + ε)
    have hq14 : (q₀ : ℝ) ^ 14 < M ^ 2 * (M ^ 3 * (q₀ : ℝ)) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) := by
      calc
        (q₀ : ℝ) ^ 14 ≤ (s₂ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (4 * 3 + 2) :=
          le_mul_of_one_le_left (by positivity) hs₂_ge1
        _ < K ε ^ 2 * ((7 ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) := h1
        _ ≤ M ^ 2 * ((7 ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity)
        _ < M ^ 2 * (M ^ 3 * (q₀ : ℝ)) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h7s1_rpow (by positivity)) (by positivity)
    have hpowN := pow_lt_pow_left₀ hq14 (by positivity) (by omega : N ≠ 0)
    have hL : ((q₀ : ℝ) ^ 14) ^ N = (q₀ : ℝ) ^ (N - 13) * (q₀ : ℝ) ^ (13 * (N + 1)) := by
      rw [← pow_mul, ← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    have hR : (M ^ 2 * (M ^ 3 * (q₀ : ℝ)) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε))) ^ N =
        M ^ (5 * N + 3) * (q₀ : ℝ) ^ (13 * (N + 1)) := by
      rw [mul_pow, mul_pow, Real.mul_rpow (by positivity) hq₀_rpos.le, mul_pow,
        ← Real.rpow_natCast ((M ^ 3 : ℝ) ^ _) N, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast M 3, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le,
        ← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le]
      have hexp1 : ((3 : ℕ) : ℝ) * ((1 + ε) * (N : ℕ)) = ((3 * (N + 1) : ℕ) : ℝ) := by
        dsimp only [ε]; push_cast; field_simp [hN_rpos.ne']
      have hexp2 : (1 + ε) * (N : ℕ) = ((N + 1 : ℕ) : ℝ) := by
        dsimp only [ε]; push_cast; field_simp [hN_rpos.ne']
      have hexp3 : 12 * (1 + ε) * (N : ℕ) = ((12 * (N + 1) : ℕ) : ℝ) := by
        dsimp only [ε]; push_cast; field_simp [hN_rpos.ne']
      rw [hexp1, hexp2, hexp3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, ← pow_mul]
      have hM_comb : M ^ (2 * N) * M ^ (3 * (N + 1)) = M ^ (5 * N + 3) := by
        rw [← pow_add]; exact congrArg (M ^ ·) (by omega)
      have hq_comb : (q₀ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (12 * (N + 1)) = (q₀ : ℝ) ^ (13 * (N + 1)) := by
        rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
      calc
        M ^ (2 * N) * (M ^ (3 * (N + 1)) * (q₀ : ℝ) ^ (N + 1)) * (q₀ : ℝ) ^ (12 * (N + 1))
            = (M ^ (2 * N) * M ^ (3 * (N + 1))) * ((q₀ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (12 * (N + 1))) := by ring
        _ = M ^ (5 * N + 3) * (q₀ : ℝ) ^ (13 * (N + 1)) := by rw [hM_comb, hq_comb]
    rw [hL, hR] at hpowN
    have hq_net : (q₀ : ℝ) ^ (N - 13) < M ^ (5 * N + 3) :=
      lt_of_mul_lt_mul_right hpowN (by positivity)
    have hrad_r : (radical P.index : ℝ) < M * (q₀ : ℝ) ^ 2 := by
      have h7q : (radical P.index : ℝ) < (7 : ℝ) * (q₀ : ℝ) ^ 2 := by exact_mod_cast hrad_lt_7q02
      exact lt_trans h7q (mul_lt_mul_of_pos_right h7M (by positivity))
    have hrad_pow : (radical P.index : ℝ) ^ (N - 13) < M ^ ((5 * N + 3) * 2 + (N - 13)) := by
      have h1' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by omega : N - 13 ≠ 0)
      have h2' : (M * (q₀ : ℝ) ^ 2) ^ (N - 13) = M ^ (N - 13) * ((q₀ : ℝ) ^ (N - 13)) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (N - 13)]
      have h3' : M ^ (N - 13) * ((q₀ : ℝ) ^ (N - 13)) ^ 2 < M ^ (N - 13) * (M ^ (5 * N + 3)) ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq_net (by positivity) (by decide : 2 ≠ 0))
          (by positivity)
      have h4' : M ^ (N - 13) * (M ^ (5 * N + 3)) ^ 2 = M ^ ((5 * N + 3) * 2 + (N - 13)) := by
        rw [← pow_mul, ← pow_add]; exact congrArg (M ^ ·) (by omega)
      exact lt_trans h1' (h2' ▸ h4' ▸ h3')
    exact lt_pow_of_pow_lt_pow_mul_e34 hM1 (by omega) hrad_pow hE
  exact ⟨hcore 28 21 (by decide) (by decide), hcore 96 13 (by decide) (by decide)⟩

/-- **[Bloc 1 — Thm 4 (`ω(d) = 3, q₀ = q_max, e₀ = 3, g_unram = 1` complet)]** :
Fermeture complète de `ω(d) = 3, q₀ = q_max, e₀ = 3, g ∣ 2 * e₀ + 1` (équivalent à
`g_unram = 1`) sous `EffectiveABCConjectureStmt K` seul : `rad(d) < M₉₆ ^ 36`. -/
theorem alpha_one_omega_three_e0_three_g_unram_one_complete_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hg_dvd : eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1) :
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 36 := by
  rcases (alpha_one_e0_three_g_unram_one_iff n hodd hperf P hα1 q₀ hq₀ hp_dvd he3).1.mp hg_dvd with
    hg1 | hg7
  · exact (alpha_one_omega_three_e0_three_g1_complete_abc K hABC n hodd hperf P hα1
      q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg1).2
  · have h := (alpha_one_omega_three_e0_three_g7_complete_abc K hABC n hodd hperf P hα1
      q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg7).2
    have hM96 : (1 : ℝ) ≤ max (K (1 / 96)) 1 := le_max_right _ _
    exact lt_of_lt_of_le h (pow_le_pow_right₀ hM96 (by decide : 13 ≤ 36))

/-! ### Bloc 2 (`A2`) — `e₀ = 4` (`σ(q₀⁸) = Φ₃(q₀) * Φ₉(q₀)`), Cas A (`k ≤ 5`) & Cas B -/

/-- **[Bloc 2 — Thm 1 (`100 % ℕ`)]** :
Dichotomie cyclotomique à `e₀ = 4` :
- `σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1)` ;
- `Nat.gcd (q₀ ^ 2 + q₀ + 1) (q₀ ^ 6 + q₀ ^ 3 + 1) ∣ 3` ;
- Cas A (`P.p ∣ Φ₃(q₀)`, alors `Φ₉(q₀) ∣ P.index`) ou Cas B (`P.p ∣ Φ₉(q₀)`, alors `Φ₃(q₀) ∣ P.index`). -/
theorem alpha_one_e0_four_cyclotomic_dichotomy
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he4 : P.m.factorization q₀ = 4) :
    σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) ∧
    Nat.gcd (q₀ ^ 2 + q₀ + 1) (q₀ ^ 6 + q₀ ^ 3 + 1) ∣ 3 ∧
    ((P.p ∣ q₀ ^ 2 + q₀ + 1 ∧ ¬ (P.p ∣ q₀ ^ 6 + q₀ ^ 3 + 1) ∧
        q₀ ^ 6 + q₀ ^ 3 + 1 ∣ P.index) ∨
     (¬ (P.p ∣ q₀ ^ 2 + q₀ + 1) ∧ P.p ∣ q₀ ^ 6 + q₀ ^ 3 + 1 ∧
        q₀ ^ 2 + q₀ + 1 ∣ P.index)) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hσ_fac : σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by
    rw [sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hgcd3 : Nat.gcd (q₀ ^ 2 + q₀ + 1) (q₀ ^ 6 + q₀ ^ 3 + 1) ∣ 3 := by
    have hid : (q₀ ^ 6 + q₀ ^ 3 + 1) + (q₀ ^ 3 + 2) * (q₀ ^ 2 + q₀ + 1) =
        q₀ * (q₀ ^ 3 + 2) * (q₀ ^ 2 + q₀ + 1) + 3 := by ring
    set g := Nat.gcd (q₀ ^ 2 + q₀ + 1) (q₀ ^ 6 + q₀ ^ 3 + 1)
    have hg1 : g ∣ q₀ ^ 2 + q₀ + 1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ q₀ ^ 6 + q₀ ^ 3 + 1 := Nat.gcd_dvd_right _ _
    have hgL : g ∣ (q₀ ^ 6 + q₀ ^ 3 + 1) + (q₀ ^ 3 + 2) * (q₀ ^ 2 + q₀ + 1) :=
      dvd_add hg2 (dvd_mul_of_dvd_right hg1 _)
    rw [hid] at hgL
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hg1 _)).mp hgL
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hpg : P.p * eulerGeneratorCofactor P q₀ = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by
    have h := hstruct.2.1
    rw [he4, show 2 * 4 = 8 by decide, hσ_fac] at h
    exact h
  have hg_dvd_d : eulerGeneratorCofactor P q₀ ∣ P.index := hstruct.2.2.2.2.2.1
  have hp_dvd8 : P.p ∣ (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by
    rw [← hσ_fac]
    simpa only [he4, show 2 * 4 = 8 by decide] using hp_dvd
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  refine ⟨hσ_fac, hgcd3, ?_⟩
  rcases P.hp_prime.dvd_mul.mp hp_dvd8 with hp_phi3 | hp_phi9
  · left
    have hnp : ¬ (P.p ∣ q₀ ^ 6 + q₀ ^ 3 + 1) := fun hp9 ↦
      hp_ne3 ((Nat.prime_dvd_prime_iff_eq P.hp_prime (by decide : Nat.Prime 3)).mp
        (dvd_trans (Nat.dvd_gcd hp_phi3 hp9) hgcd3))
    have hcop : Nat.Coprime P.p (q₀ ^ 6 + q₀ ^ 3 + 1) := P.hp_prime.coprime_iff_not_dvd.mpr hnp
    have hphi9_dvd_g : q₀ ^ 6 + q₀ ^ 3 + 1 ∣ eulerGeneratorCofactor P q₀ :=
      hcop.symm.dvd_of_dvd_mul_left ⟨q₀ ^ 2 + q₀ + 1, by rw [hpg, mul_comm]⟩
    exact ⟨hp_phi3, hnp, dvd_trans hphi9_dvd_g hg_dvd_d⟩
  · right
    have hnp : ¬ (P.p ∣ q₀ ^ 2 + q₀ + 1) := fun hp3 ↦
      hp_ne3 ((Nat.prime_dvd_prime_iff_eq P.hp_prime (by decide : Nat.Prime 3)).mp
        (dvd_trans (Nat.dvd_gcd hp3 hp_phi9) hgcd3))
    have hcop : Nat.Coprime P.p (q₀ ^ 2 + q₀ + 1) := P.hp_prime.coprime_iff_not_dvd.mpr hnp
    have hphi3_dvd_g : q₀ ^ 2 + q₀ + 1 ∣ eulerGeneratorCofactor P q₀ :=
      hcop.symm.dvd_of_dvd_mul_left ⟨q₀ ^ 6 + q₀ ^ 3 + 1, hpg⟩
    exact ⟨hnp, hp_phi9, dvd_trans hphi3_dvd_g hg_dvd_d⟩

/-- **[Bloc 2 — Thm 2 (`e₀ = 4`, Cas A `P.p ∣ Φ₃(q₀)`, `2 ≤ k ≤ 5`)]** :
Fermeture paramétrique sous `EffectiveABC` seul à `N = 2 * k + 4` et `N = 24`, dont
`k = 3 ⇒ rad(d) < M₀ ^ 2`. -/
theorem alpha_one_e0_four_case_a_parametric_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n k : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hωk : omega P.index = k)
    (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (he4 : P.m.factorization q₀ = 4)
    (hp_phi3 : P.p ∣ q₀ ^ 2 + q₀ + 1)
    (hq₀_max : ∀ q ∈ P.index.primeFactors, q ≤ q₀) :
    σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) ∧
    (∀ ε : ℝ, 0 < ε → (q₀ : ℝ) ^ 9 < K ε * ((q₀ : ℝ) ^ (k + 3)) ^ (1 + ε)) ∧
    (2 ≤ k → k ≤ 5 →
      (q₀ : ℝ) ^ (9 * (2 * k + 4) - (k + 3) * (2 * k + 5)) <
        K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (2 * k + 4)) ∧
    (k ≤ 5 → (q₀ : ℝ) ^ (216 - 25 * (k + 3)) < K (1 / 24) ^ 24) ∧
    (k = 3 → (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 2) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_ge2 : 2 ≤ q₀ := hq₀_p.two_le
  have hσ_fac : σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by
    rw [sigma_one_prime_pow hq₀_p]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
    rw [he4, show 2 * 4 = 8 by decide, hσ_fac]; exact dvd_mul_of_dvd_left hp_phi3 _
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hσ_eq_gp : σ 1 (q₀ ^ 8) = eulerGeneratorCofactor P q₀ * P.p := by
    have h := hstruct.2.1; rw [he4, show 2 * 4 = 8 by decide, mul_comm] at h; exact h.symm
  have hg_dvd_d : eulerGeneratorCofactor P q₀ ∣ P.index := hstruct.2.2.2.2.2.1
  have hd_pos : 0 < P.index := index_pos_e34 P
  have hrad_le_qk : radical P.index ≤ q₀ ^ k := by
    unfold radical
    calc
      ∏ q ∈ P.index.primeFactors, q ≤ ∏ _q ∈ P.index.primeFactors, q₀ :=
        Finset.prod_le_prod fun q hq ↦ hq₀_max q hq
      _ = q₀ ^ P.index.primeFactors.card := Finset.prod_const q₀
      _ = q₀ ^ k := by rw [← hωk]; rfl
  have hp_le_phi3 : P.p ≤ q₀ ^ 2 + q₀ + 1 := Nat.le_of_dvd (by positivity) hp_phi3
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_e34 hodd P hα1 hq₀ hp_dvd
  have hmain : ∀ ε : ℝ, 0 < ε → (q₀ : ℝ) ^ 9 < K ε * ((q₀ : ℝ) ^ (k + 3)) ^ (1 + ε) := by
    intro ε hε
    obtain ⟨hK_pos, hbound⟩ := hABC ε hε
    have hσ_pos : 0 < σ 1 (q₀ ^ 8) := by rw [hσ_fac]; positivity
    have heq : 1 + (q₀ - 1) * σ 1 (q₀ ^ 8) = q₀ ^ 9 := one_add_pred_mul_sigma_one_prime_pow hq₀_p 8
    have habc := hbound 1 ((q₀ - 1) * σ 1 (q₀ ^ 8)) (q₀ ^ 9)
      Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos) heq (Nat.coprime_one_left _)
    set R : ℕ := (q₀ - 1) * P.p * radical P.index
    have hrad_pos : 0 < radical P.index := radical_pos_e34 P.index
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
        have hmul : (q₀ - 1) * (q₀ ^ 2 + q₀ + 1) + 1 = q₀ ^ 3 := by zify [(by omega : 1 ≤ q₀)]; ring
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
  have hpow_N : ∀ N : ℕ, 0 < N → (k + 3) * (N + 1) ≤ 9 * N →
      (q₀ : ℝ) ^ (9 * N - (k + 3) * (N + 1)) < K (1 / (N : ℝ)) ^ N := by
    intro N hN hle
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h := hmain (1 / (N : ℝ)) (one_div_pos.mpr hN_rpos)
    have hpowN := pow_lt_pow_left₀ h (by positivity) hN.ne'
    have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    have hL : ((q₀ : ℝ) ^ 9) ^ N =
        (q₀ : ℝ) ^ (9 * N - (k + 3) * (N + 1)) * (q₀ : ℝ) ^ ((k + 3) * (N + 1)) := by
      rw [← pow_mul, ← pow_add]
      exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
    have hR : (K (1 / (N : ℝ)) * ((q₀ : ℝ) ^ (k + 3)) ^ (1 + 1 / (N : ℝ))) ^ N =
        K (1 / (N : ℝ)) ^ N * (q₀ : ℝ) ^ ((k + 3) * (N + 1)) := by
      rw [mul_pow, ← Real.rpow_natCast (((q₀ : ℝ) ^ (k + 3)) ^ _) N,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (q₀ : ℝ) (k + 3),
        ← Real.rpow_mul hq₀_rpos.le]
      have hexp : ((k + 3 : ℕ) : ℝ) * ((1 + 1 / (N : ℝ)) * (N : ℕ)) =
          (((k + 3) * (N + 1) : ℕ) : ℝ) := by
        push_cast; field_simp [hN_rpos.ne']
      rw [hexp, Real.rpow_natCast]
    rw [hL, hR] at hpowN
    exact lt_of_mul_lt_mul_right hpowN (by positivity)
  have hparam : 2 ≤ k → k ≤ 5 →
      (q₀ : ℝ) ^ (9 * (2 * k + 4) - (k + 3) * (2 * k + 5)) <
        K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (2 * k + 4) := by
    intro hk2 hk5
    have hbound_nat : (k + 3) * (2 * k + 4 + 1) ≤ 9 * (2 * k + 4) := by
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl <;> decide
    simpa only [show 2 * k + 4 + 1 = 2 * k + 5 by omega] using hpow_N (2 * k + 4) (by omega) hbound_nat
  have hk5 : k ≤ 5 → (q₀ : ℝ) ^ (216 - 25 * (k + 3)) < K (1 / 24) ^ 24 := by
    intro hk_le
    simpa only [Nat.cast_ofNat, show 9 * 24 = 216 by decide,
      show (k + 3) * (24 + 1) = 25 * (k + 3) by ring] using hpow_N 24 (by decide) (by omega)
  have hk3 : k = 3 → (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 2 := by
    intro hk_eq
    have hq66 : (q₀ : ℝ) ^ 66 < K (1 / 24) ^ 24 := by
      have h := hk5 (by omega); rwa [hk_eq] at h
    set M : ℝ := max (K (1 / 24)) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    have hq_lt_M : (q₀ : ℝ) ^ 66 < M ^ 24 :=
      lt_of_lt_of_le hq66 (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 24)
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
  exact ⟨hσ_fac, hmain, hparam, hk5, hk3⟩

/-- **[Bloc 2 — Thm 3 (`e₀ = 4`, Cas B — divisibilité jointe & couplage des valuations)]** :
Dans `ω(d) = 3, q₀ = q_max, e₀ = 4, P.p ∣ Φ₉(q₀)`, on a :
- `q₁, q₂ ∈ P.m.primeFactors`, `1 ≤ e₁, e₂` ;
- `(q₀ ^ 2 + q₀ + 1) * σ(q₁^(2e₁)) * σ(q₂^(2e₂)) ∣ P.index` ;
- `q₀ ^ 2 + q₀ + 1 = q₁ ^ c₁ * q₂ ^ c₂` avec `c₁ + v_{q₁}(σ(q₂^(2e₂))) ≤ 2e₁` et
  `c₂ + v_{q₂}(σ(q₁^(2e₁))) ≤ 2e₂` ;
- supports `(σ(q₁^(2e₁))).primeFactors ⊆ {q₂, q₀}` et `(σ(q₂^(2e₂))).primeFactors ⊆ {q₁, q₀}`. -/
theorem alpha_one_omega_three_e0_four_case_b_joint_dvd
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he4 : P.m.factorization q₀ = 4) (hnp_phi3 : ¬ (P.p ∣ q₀ ^ 2 + q₀ + 1)) :
    let e₁ := P.m.factorization q₁
    let e₂ := P.m.factorization q₂
    let c₁ := (q₀ ^ 2 + q₀ + 1).factorization q₁
    let c₂ := (q₀ ^ 2 + q₀ + 1).factorization q₂
    q₁ ∈ P.m.primeFactors ∧ q₂ ∈ P.m.primeFactors ∧ 1 ≤ e₁ ∧ 1 ≤ e₂ ∧
    (q₀ ^ 2 + q₀ + 1) * σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂)) ∣ P.index ∧
    q₀ ^ 2 + q₀ + 1 = q₁ ^ c₁ * q₂ ^ c₂ ∧
    c₁ + (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ ≤ 2 * e₁ ∧
    c₂ + (σ 1 (q₁ ^ (2 * e₁))).factorization q₂ ≤ 2 * e₂ ∧
    (∀ r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors, r ∣ q₂ * q₀) ∧
    (∀ r ∈ (σ 1 (q₂ ^ (2 * e₂))).primeFactors, r ∣ q₁ * q₀) := by
  intro e₁ e₂ c₁ c₂
  have hd_pos : 0 < P.index := index_pos_e34 P
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨hq₁_m, he₁_pos⟩ := prime_dvd_m_of_dvd_index_e34 P hq₁_d
  obtain ⟨hq₂_m, he₂_pos⟩ := prime_dvd_m_of_dvd_index_e34 P hq₂_d
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hd_eq : P.index = eulerGeneratorCofactor P q₀ * σ 1 (nonGeneratorPart P q₀ ^ 2) :=
    hstruct.2.2.2.2.1
  have hσ_fac : σ 1 (q₀ ^ 8) = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) :=
    (alpha_one_e0_four_cyclotomic_dichotomy n hodd hperf P hα1 q₀ hq₀ hp_dvd he4).1
  have hpg : P.p * eulerGeneratorCofactor P q₀ = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by
    have h := hstruct.2.1; rw [he4, show 2 * 4 = 8 by decide, hσ_fac] at h; exact h
  have hphi3_dvd_g : q₀ ^ 2 + q₀ + 1 ∣ eulerGeneratorCofactor P q₀ :=
    (P.hp_prime.coprime_iff_not_dvd.mpr hnp_phi3).symm.dvd_of_dvd_mul_left ⟨q₀ ^ 6 + q₀ ^ 3 + 1, hpg⟩
  set m₀ := nonGeneratorPart P q₀
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _, _, _, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hq₁_m₀ : q₁ ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨by omega, hq₁_m⟩
  have hq₂_m₀ : q₂ ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨by omega, hq₂_m⟩
  have hm₀_e1 := hm₀_fact q₁ hq₁_m₀
  have hm₀_e2 := hm₀_fact q₂ hq₂_m₀
  set a₁ : ℕ := q₁ ^ (2 * m₀.factorization q₁)
  set a₂ : ℕ := q₂ ^ (2 * m₀.factorization q₂)
  have ha₁_dvd : a₁ ∣ m₀ ^ 2 := by
    dsimp only [a₁]; rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd m₀ q₁) 2
  have ha₂_dvd : a₂ ∣ m₀ ^ 2 := by
    dsimp only [a₂]; rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd m₀ q₂) 2
  have hcop₁₂ : Nat.Coprime a₁ a₂ :=
    ((Nat.coprime_primes hq₁_p hq₂_p).mpr (by omega)).pow _ _
  have ha₁₂_dvd : a₁ * a₂ ∣ m₀ ^ 2 := hcop₁₂.mul_dvd_of_dvd_of_dvd ha₁_dvd ha₂_dvd
  set b := (m₀ ^ 2) / (a₁ * a₂)
  have hm₀2_eq : m₀ ^ 2 = (a₁ * a₂) * b := (Nat.mul_div_cancel' ha₁₂_dvd).symm
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (pow_pos hm₀_pos 2) ha₁₂_dvd)
    (Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos hq₂_p.pos _))
  have hcop_ab : Nat.Coprime (a₁ * a₂) b := by
    have hcop_pair : ∀ (q : ℕ), q.Prime → q ∣ a₁ * a₂ → ¬ q ∣ b := by
      intro q hqp hqd hqb
      have hq_12 : q = q₁ ∨ q = q₂ := by
        rcases hqp.dvd_mul.mp hqd with h1 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hq₁_p).mp (hqp.dvd_of_dvd_pow h1))
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hqp hq₂_p).mp (hqp.dvd_of_dvd_pow h2))
      have hfact_m2 : (m₀ ^ 2).factorization q = 2 * m₀.factorization q := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hfact_sum : (a₁ * a₂).factorization q + b.factorization q = (m₀ ^ 2).factorization q := by
        rw [hm₀2_eq, Nat.factorization_mul (Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos hq₂_p.pos _)).ne' hb_pos.ne',
          add_apply]
      have hq_b1 : 1 ≤ b.factorization q := (hqp.dvd_iff_one_le_factorization hb_pos.ne').mp hqb
      rcases hq_12 with hq1_eq | hq2_eq
      · have hzero : a₂.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ by
          have := (Nat.prime_dvd_prime_iff_eq hqp hq₂_p).mp (hqp.dvd_of_dvd_pow hd); omega)
        have hfa : (a₁ * a₂).factorization q = 2 * m₀.factorization q := by
          rw [Nat.factorization_mul (pow_pos hq₁_p.pos _).ne' (pow_pos hq₂_p.pos _).ne',
            add_apply, hzero, add_zero, hq1_eq, hq₁_p.factorization_pow, Finsupp.single_eq_same]
        omega
      · have hzero : a₁.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ by
          have := (Nat.prime_dvd_prime_iff_eq hqp hq₁_p).mp (hqp.dvd_of_dvd_pow hd); omega)
        have hfa : (a₁ * a₂).factorization q = 2 * m₀.factorization q := by
          rw [Nat.factorization_mul (pow_pos hq₁_p.pos _).ne' (pow_pos hq₂_p.pos _).ne',
            add_apply, hzero, zero_add, hq2_eq, hq₂_p.factorization_pow, Finsupp.single_eq_same]
        omega
    exact Nat.coprime_of_dvd fun q hqp hqd hqb ↦ hcop_pair q hqp hqd hqb
  have hσ_m0_dvd : σ 1 a₁ * σ 1 a₂ ∣ σ 1 (m₀ ^ 2) := by
    rw [hm₀2_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_ab,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop₁₂]
    exact dvd_mul_right _ _
  have hjoint_dvd : (q₀ ^ 2 + q₀ + 1) * σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂)) ∣ P.index := by
    have ha1_eq : a₁ = q₁ ^ (2 * e₁) := by dsimp only [a₁, e₁]; rw [hm₀_e1]
    have ha2_eq : a₂ = q₂ ^ (2 * e₂) := by dsimp only [a₂, e₂]; rw [hm₀_e2]
    rw [← ha1_eq, ← ha2_eq, mul_assoc, hd_eq]
    exact mul_dvd_mul hphi3_dvd_g hσ_m0_dvd
  have hphi3_dvd_d : q₀ ^ 2 + q₀ + 1 ∣ P.index := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hjoint_dvd
  have hσ₁_dvd_d : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hjoint_dvd
  have hσ₂_dvd_d : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index := dvd_trans (dvd_mul_left _ _) hjoint_dvd
  have hphi3_sub : (q₀ ^ 2 + q₀ + 1).primeFactors ⊆ {q₁, q₂} := by
    intro r hr
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_phi : r ∣ q₀ ^ 2 + q₀ + 1 := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_phi hphi3_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · simp
    · simp
    · exfalso
      have hcop := coprime_prime_sigma_one_prime_pow hq₀_p 2
      rw [(t5_cubic_eisenstein_descent hq₀_p).1] at hcop
      exact hr_p.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hr_phi)
  have hphi3_eq : q₀ ^ 2 + q₀ + 1 = q₁ ^ c₁ * q₂ ^ c₂ := by
    set S₀ : ℕ := q₀ ^ 2 + q₀ + 1
    have hS₀_pos : 0 < S₀ := by positivity
    have hprod := (Nat.prod_factorization_pow_eq_self hS₀_pos.ne').symm
    change S₀ = ∏ r ∈ S₀.factorization.support, r ^ S₀.factorization r at hprod
    rw [Nat.support_factorization] at hprod
    have hprod_big : ∏ r ∈ S₀.primeFactors, r ^ S₀.factorization r =
        ∏ r ∈ ({q₁, q₂} : Finset ℕ), r ^ S₀.factorization r := by
      refine Finset.prod_subset hphi3_sub fun r _ hr_nmem ↦ ?_
      have h0 : S₀.factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0, pow_zero]
    rw [hprod, hprod_big, Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton]
  have hd_fact_le : ∀ q : ℕ, P.index.factorization q ≤ 2 * P.m.factorization q := by
    intro q
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    have hm2_ne : P.m ^ 2 ≠ 0 := (pow_pos (m_pos_e34 P) 2).ne'
    have hle := Nat.factorization_le_iff_dvd hd_pos.ne' hm2_ne |>.mpr hd_dvd_m2 q
    rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle
  have hc1_le : c₁ + (σ 1 (q₂ ^ (2 * e₂))).factorization q₁ ≤ 2 * e₁ := by
    have hpos_j : (q₀ ^ 2 + q₀ + 1) * σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂)) ≠ 0 := by
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by positivity) (sigma_prime_pow_pos_e34 hq₁_p _))
        (sigma_prime_pow_pos_e34 hq₂_p _))
    have hle_f := Nat.factorization_le_iff_dvd hpos_j hd_pos.ne' |>.mpr hjoint_dvd q₁
    rw [Nat.factorization_mul (Nat.mul_pos (by positivity) (sigma_prime_pow_pos_e34 hq₁_p _)).ne'
        (sigma_prime_pow_pos_e34 hq₂_p _).ne',
      Nat.factorization_mul (by positivity) (sigma_prime_pow_pos_e34 hq₁_p _).ne',
      add_apply, add_apply] at hle_f
    exact le_trans (by omega) (hd_fact_le q₁)
  have hc2_le : c₂ + (σ 1 (q₁ ^ (2 * e₁))).factorization q₂ ≤ 2 * e₂ := by
    have hpos_j : (q₀ ^ 2 + q₀ + 1) * σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂)) ≠ 0 := by
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by positivity) (sigma_prime_pow_pos_e34 hq₁_p _))
        (sigma_prime_pow_pos_e34 hq₂_p _))
    have hle_f := Nat.factorization_le_iff_dvd hpos_j hd_pos.ne' |>.mpr hjoint_dvd q₂
    rw [Nat.factorization_mul (Nat.mul_pos (by positivity) (sigma_prime_pow_pos_e34 hq₁_p _)).ne'
        (sigma_prime_pow_pos_e34 hq₂_p _).ne',
      Nat.factorization_mul (by positivity) (sigma_prime_pow_pos_e34 hq₁_p _).ne',
      add_apply, add_apply] at hle_f
    exact le_trans (by omega) (hd_fact_le q₂)
  have hsupp₁ : ∀ r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors, r ∣ q₂ * q₀ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₁_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exfalso
      exact hr_p.not_dvd_one
        (by rw [← (coprime_prime_sigma_one_prime_pow hq₁_p (2 * e₁)).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hsupp₂ : ∀ r ∈ (σ 1 (q₂ ^ (2 * e₂))).primeFactors, r ∣ q₁ * q₀ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₂_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exfalso
      exact hr_p.not_dvd_one
        (by rw [← (coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_left _ _
  exact ⟨hq₁_m, hq₂_m, he₁_pos, he₂_pos, hjoint_dvd, hphi3_eq, hc1_le, hc2_le, hsupp₁, hsupp₂⟩

/-- Helper privé `e0_four_case_b_e11_impossible_e34` (Sonde E pur `ℕ`) : trichotomie
`q₁² + q₁ + 1 ∈ {q₂, q₀}` et impossibilité de `q₀ = q₁² + q₁ + 1` avec `q₁ ∣ q₀² + q₀ + 1`. -/
private theorem e0_four_case_b_e11_impossible_e34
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

/-- Helper privé `abc_phi3_q0_pow_e34` : de `1 + (q₀ - 1) * (q₀² + q₀ + 1) = q₀³` et
`q₀² + q₀ + 1 = q₁^c₁ * q₂^c₂`, déduit `(q₀ : ℝ)^(N - 2) < K(1/N)^N * ((q₁ * q₂ : ℕ) : ℝ)^(N + 1)`
pour tout `N ≥ 3`. -/
private theorem abc_phi3_q0_pow_e34
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ q₂ q₀ c₁ c₂ : ℕ} (N : ℕ) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime)
    (hq₀3 : 3 ≤ q₀) (hN3 : 3 ≤ N)
    (hphi3 : q₀ ^ 2 + q₀ + 1 = q₁ ^ c₁ * q₂ ^ c₂) :
    (q₀ : ℝ) ^ (N - 2) < K (1 / (N : ℝ)) ^ N * ((q₁ * q₂ : ℕ) : ℝ) ^ (N + 1) := by
  have hphi3_pos : 0 < q₀ ^ 2 + q₀ + 1 := by positivity
  have heq : 1 + (q₀ - 1) * (q₀ ^ 2 + q₀ + 1) = q₀ ^ 3 := by
    zify [(by omega : 1 ≤ q₀)]; ring
  set R : ℕ := (q₀ - 1) * q₁ * q₂ * q₀
  have hR_pos : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq₁.pos) hq₂.pos) hq₀.pos
  have hrad : radical (1 * ((q₀ - 1) * (q₀ ^ 2 + q₀ + 1)) * q₀ ^ 3) ≤ R := by
    refine radical_le_of_primeFactors_dvd hR_pos fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ((q₀ - 1) * (q₀ ^ 2 + q₀ + 1)) * q₀ ^ 3 := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
    · rcases hr_p.dvd_mul.mp hrb with hr1 | hrphi
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 q₁) q₂) q₀
      · rw [hphi3] at hrphi
        rcases hr_p.dvd_mul.mp hrphi with h1 | h2
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow h1) (q₀ - 1)) q₂) q₀
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow h2)
            ((q₀ - 1) * q₁)) q₀
    · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
  have hR_lt : R < q₀ ^ 2 * (q₁ * q₂) := by
    have hq1_lt : (q₀ - 1) * q₀ < q₀ ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq₀.pos
    calc
      R = ((q₀ - 1) * q₀) * (q₁ * q₂) := by dsimp only [R]; ring
      _ < q₀ ^ 2 * (q₁ * q₂) := Nat.mul_lt_mul_of_pos_right hq1_lt (Nat.mul_pos hq₁.pos hq₂.pos)
  have habc := abc_nat_pow_of_effective_abc K hABC N Nat.zero_lt_one (Nat.mul_pos (by omega) hphi3_pos)
    heq (Nat.coprime_one_left _) hrad (by omega)
  have hK_pos := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))).1
  have hR_pow_lt : (R : ℝ) ^ (N + 1) < ((q₀ : ℝ) ^ 2 * ((q₁ * q₂ : ℕ) : ℝ)) ^ (N + 1) := by
    have h1 : (R : ℝ) < (q₀ : ℝ) ^ 2 * ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast hR_lt
    exact pow_lt_pow_left₀ h1 (Nat.cast_nonneg _) (by omega)
  have hq3N : ((q₀ ^ 3 : ℕ) : ℝ) ^ N <
      K (1 / (N : ℝ)) ^ N * ((q₀ : ℝ) ^ 2 * ((q₁ * q₂ : ℕ) : ℝ)) ^ (N + 1) :=
    lt_trans habc (mul_lt_mul_of_pos_left hR_pow_lt (pow_pos hK_pos N))
  have hL : ((q₀ ^ 3 : ℕ) : ℝ) ^ N = (q₀ : ℝ) ^ (N - 2) * (q₀ : ℝ) ^ (2 * (N + 1)) := by
    rw [Nat.cast_pow, ← pow_mul, ← pow_add]
    exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
  have hR_eq : K (1 / (N : ℝ)) ^ N * ((q₀ : ℝ) ^ 2 * ((q₁ * q₂ : ℕ) : ℝ)) ^ (N + 1) =
      (K (1 / (N : ℝ)) ^ N * ((q₁ * q₂ : ℕ) : ℝ) ^ (N + 1)) * (q₀ : ℝ) ^ (2 * (N + 1)) := by
    rw [mul_pow, ← pow_mul]; ring
  rw [hL, hR_eq] at hq3N
  exact lt_of_mul_lt_mul_right hq3N (by positivity)

/-- Helper privé *abc* sur `σ(q^(2e))` en puissance entière `N` lorsque `supp(σ(q^(2e))) ⊆ {a, q₀}` :
`(q : ℝ)^(2e + 1) * N` vs `K(1/N)^N * (q^2 * a * q₀)^(N + 1)`. -/
private theorem abc_sigma_pow_pair_e34
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q a q₀ e : ℕ} (N : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (ha : a.Prime) (hq₀ : q₀.Prime)
    (he : 1 ≤ e) (hN2 : 2 ≤ N)
    (hsupp : ∀ r ∈ (σ 1 (q ^ (2 * e))).primeFactors, r ∣ a * q₀) :
    (q : ℝ) ^ ((2 * e + 1) * N - 2 * (N + 1)) <
      K (1 / (N : ℝ)) ^ N * (a : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) := by
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_e34 hq (2 * e)
  have heq := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  set B : ℕ := (q - 1) * (a * q₀) * q
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos ha.pos hq₀.pos)) hq.pos
  have hrad : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ B := by
    refine radical_le_of_primeFactors_dvd hB_pos fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
    · rcases hr_p.dvd_mul.mp hrb with hr1 | hrσ
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 (a * q₀)) q
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (hsupp r (Nat.mem_primeFactors.mpr ⟨hr_p, hrσ, hσ_pos.ne'⟩)) (q - 1)) q
    · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
  have hB_lt : B < q ^ 2 * (a * q₀) := by
    have h1 : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos
    calc
      B = ((q - 1) * q) * (a * q₀) := by dsimp only [B]; ring
      _ < q ^ 2 * (a * q₀) := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos ha.pos hq₀.pos)
  have habc := abc_nat_pow_of_effective_abc K hABC N Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos)
    heq (Nat.coprime_one_left _) hrad (by omega)
  have hK_pos := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))).1
  have hB_pow : (B : ℝ) ^ (N + 1) < ((q : ℝ) ^ 2 * (a : ℝ) * (q₀ : ℝ)) ^ (N + 1) := by
    have h1 : (B : ℝ) < (q : ℝ) ^ 2 * (a : ℝ) * (q₀ : ℝ) := by
      have : (B : ℝ) < ((q ^ 2 * (a * q₀) : ℕ) : ℝ) := by exact_mod_cast hB_lt
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using this
    exact pow_lt_pow_left₀ h1 (Nat.cast_nonneg _) (by omega)
  have hq_pow := lt_trans habc (mul_lt_mul_of_pos_left hB_pow (pow_pos hK_pos N))
  have hL : ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N =
      (q : ℝ) ^ ((2 * e + 1) * N - 2 * (N + 1)) * (q : ℝ) ^ (2 * (N + 1)) := by
    rw [Nat.cast_pow, ← pow_mul, ← pow_add]
    exact congrArg ((q : ℝ) ^ ·) (by
      have h1 : 3 ≤ 2 * e + 1 := by omega
      have h2 : 3 * N ≤ (2 * e + 1) * N := Nat.mul_le_mul_right N h1
      omega)
  have hR : K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (a : ℝ) * (q₀ : ℝ)) ^ (N + 1) =
      (K (1 / (N : ℝ)) ^ N * (a : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * (N + 1)) := by
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  rw [hL, hR] at hq_pow
  exact lt_of_mul_lt_mul_right hq_pow (by positivity)

/-- Helper privé pour `B3` : symétrique en `(a, b)` avec `e_a ≥ 3, e_b ≥ 2`, `q₀² + q₀ + 1 = q₁^c₁ * q₂^c₂`. -/
private theorem e0_four_case_b_b3_core_e34
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b q₁ q₂ q₀ c₁ c₂ e_a e_b : ℕ}
    (ha : a.Prime) (ha3 : 3 ≤ a) (hb : b.Prime) (hb3 : 3 ≤ b)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₀ : q₀.Prime) (hq₀3 : 3 ≤ q₀)
    (hab_eq : a * b = q₁ * q₂) (he_a : 3 ≤ e_a) (he_b : 2 ≤ e_b)
    (hsupp_a : ∀ r ∈ (σ 1 (a ^ (2 * e_a))).primeFactors, r ∣ b * q₀)
    (hsupp_b : ∀ r ∈ (σ 1 (b ^ (2 * e_b))).primeFactors, r ∣ a * q₀)
    (hphi3 : q₀ ^ 2 + q₀ + 1 = q₁ ^ c₁ * q₂ ^ c₂) :
    (q₁ * q₂ * q₀ : ℝ) < (max (K (1 / 24)) 1) ^ 32 ∧
    (q₁ * q₂ * q₀ : ℝ) < (max (K (1 / 96)) 1) ^ 22 := by
  have hcore : ∀ (N E : ℕ), 24 ≤ N →
      let A1 := 5 * N - 2
      let A2 := 3 * N - 2
      let B := N + 1
      let D := A1 * A2 - B * B
      let P_M := N * (A1 + A2 + 2 * B)
      let P_q := B * (A1 + A2 + 2 * B)
      let Delta := D * (N - 2) - (N + 1) * P_q
      0 < D → 0 < Delta →
      P_M * Delta + (D + P_q) * (N * D + (N + 1) * P_M) ≤ E * (D * Delta) →
      (q₁ * q₂ * q₀ : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ E := by
    intro N E hN24 A1 A2 B D P_M P_q Delta hD_pos hDelta_pos hE_ineq
    have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    set M : ℝ := max (K (1 / (N : ℝ))) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
    have hKM : K (1 / (N : ℝ)) ≤ M := le_max_left _ _
    have ha_abc := abc_sigma_pow_pair_e34 K hABC N ha ha3 hb hq₀ (by omega : 1 ≤ e_a)
      (by omega : 2 ≤ N) hsupp_a
    have hb_abc := abc_sigma_pow_pair_e34 K hABC N hb hb3 ha hq₀ (by omega : 1 ≤ e_b)
      (by omega : 2 ≤ N) hsupp_b
    have hA1_le : A1 ≤ (2 * e_a + 1) * N - 2 * (N + 1) := by
      have h1 : 7 ≤ 2 * e_a + 1 := by omega
      have h2 : 7 * N ≤ (2 * e_a + 1) * N := Nat.mul_le_mul_right N h1
      dsimp only [A1]; omega
    have hA2_le : A2 ≤ (2 * e_b + 1) * N - 2 * (N + 1) := by
      have h1 : 5 ≤ 2 * e_b + 1 := by omega
      have h2 : 5 * N ≤ (2 * e_b + 1) * N := Nat.mul_le_mul_right N h1
      dsimp only [A2]; omega
    have ha1 : (a : ℝ) ^ A1 < M ^ N * (b : ℝ) ^ B * (q₀ : ℝ) ^ B := by
      have h1 : (a : ℝ) ^ A1 ≤ (a : ℝ) ^ ((2 * e_a + 1) * N - 2 * (N + 1)) :=
        pow_le_pow_right₀ (by exact_mod_cast ha.one_le) hA1_le
      have h2 := lt_of_le_of_lt h1 ha_abc
      have hKM_N : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
      exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKM_N (by positivity)) (by positivity))
    have hb1 : (b : ℝ) ^ A2 < M ^ N * (a : ℝ) ^ B * (q₀ : ℝ) ^ B := by
      have h1 : (b : ℝ) ^ A2 ≤ (b : ℝ) ^ ((2 * e_b + 1) * N - 2 * (N + 1)) :=
        pow_le_pow_right₀ (by exact_mod_cast hb.one_le) hA2_le
      have h2 := lt_of_le_of_lt h1 hb_abc
      have hKM_N : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
      exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKM_N (by positivity)) (by positivity))
    have hBB_le : B * B ≤ A1 * A2 := by
      have hB1 : B < A1 := by dsimp only [A1, B]; omega
      have hB2 : B < A2 := by dsimp only [A2, B]; omega
      exact Nat.le_of_lt (Nat.mul_lt_mul'' hB1 hB2)
    have hA1_pos : 0 < A1 := by dsimp only [A1]; omega
    have hA2_pos : 0 < A2 := by dsimp only [A2]; omega
    have hB_pos : 0 < B := by dsimp only [B]; omega
    have ha_elim : (a : ℝ) ^ D < M ^ (N * (A2 + B)) * (q₀ : ℝ) ^ (B * (A2 + B)) := by
      have ha_pow := pow_lt_pow_left₀ ha1 (by positivity) hA2_pos.ne'
      rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at ha_pow
      have hb_pow := pow_lt_pow_left₀ hb1 (by positivity) hB_pos.ne'
      rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm A2 B] at hb_pow
      have hcomb := lt_trans ha_pow (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hb_pow (by positivity)) (by positivity))
      have hL : (a : ℝ) ^ (A1 * A2) = (a : ℝ) ^ D * (a : ℝ) ^ (B * B) := by
        rw [← pow_add]; exact congrArg ((a : ℝ) ^ ·) (by dsimp only [D]; omega)
      have hR : M ^ (N * A2) * (M ^ (N * B) * (a : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
          (q₀ : ℝ) ^ (B * A2) =
          (M ^ (N * (A2 + B)) * (q₀ : ℝ) ^ (B * (A2 + B))) * (a : ℝ) ^ (B * B) := by
        have hM_c : M ^ (N * A2) * M ^ (N * B) = M ^ (N * (A2 + B)) := by
          rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
        have hq_c : (q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A2) = (q₀ : ℝ) ^ (B * (A2 + B)) := by
          rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by ring)
        calc
          M ^ (N * A2) * (M ^ (N * B) * (a : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
              (q₀ : ℝ) ^ (B * A2)
              = (M ^ (N * A2) * M ^ (N * B)) * ((q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A2)) *
                  (a : ℝ) ^ (B * B) := by ring
          _ = (M ^ (N * (A2 + B)) * (q₀ : ℝ) ^ (B * (A2 + B))) * (a : ℝ) ^ (B * B) := by
              rw [hM_c, hq_c]
      rw [hL, hR] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hb_elim : (b : ℝ) ^ D < M ^ (N * (A1 + B)) * (q₀ : ℝ) ^ (B * (A1 + B)) := by
      have hb_pow := pow_lt_pow_left₀ hb1 (by positivity) hA1_pos.ne'
      rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hb_pow
      have ha_pow := pow_lt_pow_left₀ ha1 (by positivity) hB_pos.ne'
      rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm A1 B] at ha_pow
      have hcomb := lt_trans hb_pow (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left ha_pow (by positivity)) (by positivity))
      have hL : (b : ℝ) ^ (A2 * A1) = (b : ℝ) ^ D * (b : ℝ) ^ (B * B) := by
        rw [← pow_add]; exact congrArg ((b : ℝ) ^ ·) (by dsimp only [D]; rw [mul_comm A2 A1]; omega)
      have hR : M ^ (N * A1) * (M ^ (N * B) * (b : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
          (q₀ : ℝ) ^ (B * A1) =
          (M ^ (N * (A1 + B)) * (q₀ : ℝ) ^ (B * (A1 + B))) * (b : ℝ) ^ (B * B) := by
        have hM_c : M ^ (N * A1) * M ^ (N * B) = M ^ (N * (A1 + B)) := by
          rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
        have hq_c : (q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A1) = (q₀ : ℝ) ^ (B * (A1 + B)) := by
          rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by ring)
        calc
          M ^ (N * A1) * (M ^ (N * B) * (b : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
              (q₀ : ℝ) ^ (B * A1)
              = (M ^ (N * A1) * M ^ (N * B)) * ((q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A1)) *
                  (b : ℝ) ^ (B * B) := by ring
          _ = (M ^ (N * (A1 + B)) * (q₀ : ℝ) ^ (B * (A1 + B))) * (b : ℝ) ^ (B * B) := by
              rw [hM_c, hq_c]
      rw [hL, hR] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq12_D : ((q₁ * q₂ : ℕ) : ℝ) ^ D < M ^ P_M * (q₀ : ℝ) ^ P_q := by
      have hab_r : (a : ℝ) * (b : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast hab_eq
      rw [← hab_r, mul_pow]
      have hmul := mul_lt_mul'' ha_elim hb_elim (by positivity) (by positivity)
      have hM_c : M ^ (N * (A2 + B)) * M ^ (N * (A1 + B)) = M ^ P_M := by
        rw [← pow_add]; exact congrArg (M ^ ·) (by dsimp only [P_M]; ring)
      have hq_c : (q₀ : ℝ) ^ (B * (A2 + B)) * (q₀ : ℝ) ^ (B * (A1 + B)) = (q₀ : ℝ) ^ P_q := by
        rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by dsimp only [P_q]; ring)
      have hR_eq : M ^ (N * (A2 + B)) * (q₀ : ℝ) ^ (B * (A2 + B)) *
          (M ^ (N * (A1 + B)) * (q₀ : ℝ) ^ (B * (A1 + B))) = M ^ P_M * (q₀ : ℝ) ^ P_q := by
        calc
          M ^ (N * (A2 + B)) * (q₀ : ℝ) ^ (B * (A2 + B)) *
              (M ^ (N * (A1 + B)) * (q₀ : ℝ) ^ (B * (A1 + B)))
              = (M ^ (N * (A2 + B)) * M ^ (N * (A1 + B))) *
                  ((q₀ : ℝ) ^ (B * (A2 + B)) * (q₀ : ℝ) ^ (B * (A1 + B))) := by ring
          _ = M ^ P_M * (q₀ : ℝ) ^ P_q := by rw [hM_c, hq_c]
      rwa [hR_eq] at hmul
    have hphi3_abc := abc_phi3_q0_pow_e34 K hABC N hq₁ hq₂ hq₀ hq₀3 (by omega) hphi3
    have hphi3_M : (q₀ : ℝ) ^ (N - 2) < M ^ N * ((q₁ * q₂ : ℕ) : ℝ) ^ (N + 1) :=
      lt_of_lt_of_le hphi3_abc (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hK_pos.le hKM N) (by positivity))
    have hq0_Delta : (q₀ : ℝ) ^ Delta < M ^ (N * D + (N + 1) * P_M) := by
      have h1 := pow_lt_pow_left₀ hphi3_M (by positivity) hD_pos.ne'
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h1
      have h2 := pow_lt_pow_left₀ hq12_D (by positivity) (by omega : N + 1 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm D (N + 1)] at h2
      have hcomb := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
      have hL : (q₀ : ℝ) ^ ((N - 2) * D) = (q₀ : ℝ) ^ Delta * (q₀ : ℝ) ^ (P_q * (N + 1)) := by
        have hlt_sub : (N + 1) * P_q < D * (N - 2) := Nat.lt_of_sub_pos hDelta_pos
        have hexp : (N - 2) * D = Delta + P_q * (N + 1) := by
          dsimp only [Delta]
          rw [mul_comm (N - 2) D, mul_comm P_q (N + 1), Nat.sub_add_cancel hlt_sub.le]
        rw [← pow_add, hexp]
      have hM_c1 : M ^ (N * D) * M ^ (P_M * (N + 1)) = M ^ (N * D + (N + 1) * P_M) := by
        rw [← pow_add]; congr 1; ring
      have hR : M ^ (N * D) * (M ^ (P_M * (N + 1)) * ((q₀ : ℝ) ^ P_q) ^ (N + 1)) =
          M ^ (N * D + (N + 1) * P_M) * (q₀ : ℝ) ^ (P_q * (N + 1)) := by
        rw [← pow_mul, ← mul_assoc, hM_c1]
      rw [hL, hR] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hrad_D : (q₁ * q₂ * q₀ : ℝ) ^ D < M ^ P_M * (q₀ : ℝ) ^ (D + P_q) := by
      have hrew : (q₁ * q₂ * q₀ : ℝ) ^ D = ((q₁ * q₂ : ℕ) : ℝ) ^ D * (q₀ : ℝ) ^ D := by
        rw [Nat.cast_mul, mul_pow]
      rw [hrew]
      have h1 := mul_lt_mul_of_pos_right hq12_D (by positivity : (0 : ℝ) < (q₀ : ℝ) ^ D)
      have hR : M ^ P_M * (q₀ : ℝ) ^ P_q * (q₀ : ℝ) ^ D = M ^ P_M * (q₀ : ℝ) ^ (D + P_q) := by
        rw [mul_assoc, ← pow_add, add_comm P_q D]
      rwa [hR] at h1
    have hrad_fin : (q₁ * q₂ * q₀ : ℝ) ^ (D * Delta) < M ^ (P_M * Delta + (D + P_q) * (N * D + (N + 1) * P_M)) := by
      have h1 := pow_lt_pow_left₀ hrad_D (by positivity) hDelta_pos.ne'
      rw [← pow_mul] at h1
      have hR1 : (M ^ P_M * (q₀ : ℝ) ^ (D + P_q)) ^ Delta =
          M ^ (P_M * Delta) * ((q₀ : ℝ) ^ Delta) ^ (D + P_q) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (D + P_q) Delta]
      rw [hR1] at h1
      have h2 := pow_lt_pow_left₀ hq0_Delta (by positivity) (by omega : D + P_q ≠ 0)
      have hcomb := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
      rw [← pow_mul M (N * D + (N + 1) * P_M) (D + P_q)] at hcomb
      have hM_c : M ^ (P_M * Delta) * M ^ ((N * D + (N + 1) * P_M) * (D + P_q)) =
          M ^ (P_M * Delta + (D + P_q) * (N * D + (N + 1) * P_M)) := by
        rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
      rwa [hM_c] at hcomb
    exact lt_pow_of_pow_lt_pow_mul_e34 hM1 (Nat.mul_pos hD_pos hDelta_pos) hrad_fin hE_ineq
  exact ⟨hcore 24 32 (by decide) (by decide) (by decide) (by decide),
    hcore 96 22 (by decide) (by decide) (by decide) (by decide)⟩

/-- **[Bloc 2 — Thm 4 (`e₀ = 4`, Cas B — fermetures B0, B1 pur `ℕ`, B2, B3, bonus NL)]** :
Sous `EffectiveABCConjectureStmt K`, dans `ω(d) = 3, q₀ = q_max, e₀ = 4, ¬ (P.p ∣ Φ₃(q₀))` :
- **B0** (`c₁ = 0 ∨ c₂ = 0`) : `rad(d) < M₀ ^ 14` ;
- **B1** (`e₁ = 1 ∧ e₂ = 1`) : **`False` (`100 % ℕ`)** ;
- **B2** (`e₁ = 1 ∧ 2 ≤ e₂`) : `rad(d) < M₀ ^ 14` (et `< M₀ ^ 13` si `1 ≤ c₁ ∧ 1 ≤ c₂`) ;
- **B3** (`(3 ≤ e₁ ∧ 2 ≤ e₂) ∨ (2 ≤ e₁ ∧ 3 ≤ e₂)`) : `rad(d) < M₀ ^ 32 ∧ rad(d) < M₉₆ ^ 22` ;
- **Bonus NL** (`e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2))`) : `rad(d) < M₉₆ ^ 21`. -/
theorem alpha_one_omega_three_e0_four_case_b_abc_bounds
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he4 : P.m.factorization q₀ = 4) (hnp_phi3 : ¬ (P.p ∣ q₀ ^ 2 + q₀ + 1)) :
    let e₁ := P.m.factorization q₁
    let e₂ := P.m.factorization q₂
    let c₁ := (q₀ ^ 2 + q₀ + 1).factorization q₁
    let c₂ := (q₀ ^ 2 + q₀ + 1).factorization q₂
    let M₀ : ℝ := max (K (1 / 24)) 1
    let M₉₆ : ℝ := max (K (1 / 96)) 1
    ((c₁ = 0 ∨ c₂ = 0) → (radical P.index : ℝ) < M₀ ^ 14) ∧
    (e₁ = 1 ∧ e₂ = 1 → False) ∧
    (e₁ = 1 ∧ 2 ≤ e₂ →
      (radical P.index : ℝ) < M₀ ^ 14 ∧ (1 ≤ c₁ ∧ 1 ≤ c₂ → (radical P.index : ℝ) < M₀ ^ 13)) ∧
    (((3 ≤ e₁ ∧ 2 ≤ e₂) ∨ (2 ≤ e₁ ∧ 3 ≤ e₂)) →
      (radical P.index : ℝ) < M₀ ^ 32 ∧ (radical P.index : ℝ) < M₉₆ ^ 22) ∧
    (e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2)) → (radical P.index : ℝ) < M₉₆ ^ 21) := by
  intro e₁ e₂ c₁ c₂ M₀ M₉₆
  have hjoint := alpha_one_omega_three_e0_four_case_b_joint_dvd n hodd hperf P hα1
    q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he4 hnp_phi3
  dsimp only at hjoint
  obtain ⟨_, _, he₁_pos, he₂_pos, _, hphi3_eq, hc1_le, hc2_le, hsupp₁, hsupp₂⟩ := hjoint
  have hd_odd := index_odd_e34 hodd P
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_e34 hodd P hα1 hq₀ hp_dvd
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_o : Odd q₁ := odd_of_dvd_odd_e34 hd_odd (Nat.dvd_of_mem_primeFactors hq₁_d)
  have hq₂_o : Odd q₂ := odd_of_dvd_odd_e34 hd_odd (Nat.dvd_of_mem_primeFactors hq₂_d)
  have hq₀_o : Odd q₀ := odd_of_dvd_odd_e34 hd_odd (Nat.dvd_of_mem_primeFactors hq₀_d)
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_o; omega
  have hq₂_ge3 : 3 ≤ q₂ := by have := hq₂_p.two_le; have := Nat.odd_iff.mp hq₂_o; omega
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_o; omega
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  have hrad_lt_q03 : radical P.index < q₀ ^ 3 := by
    rw [hrad_eq]
    have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
    calc
      q₁ * q₂ * q₀ < q₀ * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_p.pos
      _ = q₀ ^ 3 := by ring
  have hM0_1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hM96_1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hB0 : (c₁ = 0 ∨ c₂ = 0) → (radical P.index : ℝ) < M₀ ^ 14 := by
    intro h0
    have hnl := (alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC).2.2
    have hq0_pow16 : (q₀ : ℝ) ^ 16 < M₀ ^ 72 := by
      rcases h0 with hc1_0 | hc2_0
      · dsimp only [c₁] at hc1_0
        rw [hc1_0, pow_zero, one_mul] at hphi3_eq
        have hc2_ge3 : 3 ≤ c₂ := by
          by_contra hlt
          have : q₂ ^ c₂ ≤ q₂ ^ 2 := Nat.pow_le_pow_right hq₂_p.pos (by omega)
          nlinarith
        have hσ2 : σ 1 (q₀ ^ (2 * 1)) = q₂ ^ c₂ := by
          rw [mul_one, (t5_cubic_eisenstein_descent hq₀_p).1]; exact hphi3_eq
        have h := (hnl q₀ q₂ 1 c₂ hq₀_p hq₀_o hq₂_p le_rfl hc2_ge3 hσ2).1
        rw [show 94 * 1 - 78 = 16 by decide] at h
        exact lt_of_lt_of_le h (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 72)
      · dsimp only [c₂] at hc2_0
        rw [hc2_0, pow_zero, mul_one] at hphi3_eq
        have hc1_ge3 : 3 ≤ c₁ := by
          by_contra hlt
          have : q₁ ^ c₁ ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.pos (by omega)
          nlinarith
        have hσ1 : σ 1 (q₀ ^ (2 * 1)) = q₁ ^ c₁ := by
          rw [mul_one, (t5_cubic_eisenstein_descent hq₀_p).1]; exact hphi3_eq
        have h := (hnl q₀ q₁ 1 c₁ hq₀_p hq₀_o hq₁_p le_rfl hc1_ge3 hσ1).1
        rw [show 94 * 1 - 78 = 16 by decide] at h
        exact lt_of_lt_of_le h (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 72)
    have hrad16 : (radical P.index : ℝ) ^ 16 < M₀ ^ (3 * 72) := by
      have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
      calc
        (radical P.index : ℝ) ^ 16 < ((q₀ : ℝ) ^ 3) ^ 16 :=
          pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide)
        _ = ((q₀ : ℝ) ^ 16) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (M₀ ^ 72) ^ 3 := pow_lt_pow_left₀ hq0_pow16 (by positivity) (by decide)
        _ = M₀ ^ (3 * 72) := by rw [← pow_mul, mul_comm]
    exact lt_pow_of_pow_lt_pow_mul_e34 hM0_1 (by decide) hrad16 (by decide)
  have hsupp1_e1 : e₁ = 1 → ∀ r : ℕ, r.Prime → r ∣ q₁ ^ 2 + q₁ + 1 → r = q₂ ∨ r = q₀ := by
    intro he1 r hrp hrd
    have hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₁ ^ 2 + q₁ + 1 := by
      rw [he1, mul_one]; exact (t5_cubic_eisenstein_descent hq₁_p).1
    have hr_mem : r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrp, hσ1.symm ▸ hrd, (sigma_prime_pow_pos_e34 hq₁_p _).ne'⟩
    rcases hrp.dvd_mul.mp (hsupp₁ r hr_mem) with h2 | h0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp hq₂_p).mp h2)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp hq₀_p).mp h0)
  have hsupp0_all : ∀ r : ℕ, r.Prime → r ∣ q₀ ^ 2 + q₀ + 1 → r = q₁ ∨ r = q₂ := by
    intro r hrp hrd
    rw [hphi3_eq] at hrd
    rcases hrp.dvd_mul.mp hrd with h1 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp hq₁_p).mp (hrp.dvd_of_dvd_pow h1))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp hq₂_p).mp (hrp.dvd_of_dvd_pow h2))
  have hB1 : e₁ = 1 ∧ e₂ = 1 → False := by
    rintro ⟨he1, he2⟩
    have himp := e0_four_case_b_e11_impossible_e34 hq₁_p hq₁_o hq₂_p hq₀_p hq₁₂ hq₂₀ (hsupp1_e1 he1)
    rcases himp.1 with hq2_eq | hq0_eq
    · have hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * e₁)) := by
        rw [he1, mul_one, (t5_cubic_eisenstein_descent hq₁_p).1, hq2_eq]
      have hv2 : 1 ≤ (σ 1 (q₁ ^ (2 * e₁))).factorization q₂ :=
        (hq₂_p.dvd_iff_one_le_factorization (sigma_prime_pow_pos_e34 hq₁_p _).ne').mp hq2_dvd_σ1
      dsimp only [e₁] at hv2
      have hc1_le2 : c₁ ≤ 2 := by dsimp only [e₁] at he1; rw [he1] at hc1_le; omega
      have hc2_le1 : c₂ ≤ 1 := by dsimp only [e₂] at he2; rw [he2] at hc2_le; omega
      have hq1_le : q₁ ^ c₁ ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.pos hc1_le2
      have hq2_le : q₂ ^ c₂ ≤ q₂ := by
        rcases (by omega : c₂ = 0 ∨ c₂ = 1) with hc2_0 | hc2_1
        · rw [hc2_0, pow_zero]; exact hq₂_p.one_le
        · rw [hc2_1, pow_one]
      have hq12_lt : q₁ ^ 2 < q₂ := by rw [← hq2_eq]; omega
      have hprod_lt : q₁ ^ c₁ * q₂ ^ c₂ < q₀ ^ 2 + q₀ + 1 := by
        calc
          q₁ ^ c₁ * q₂ ^ c₂ ≤ q₁ ^ 2 * q₂ := Nat.mul_le_mul hq1_le hq2_le
          _ < q₂ * q₂ := Nat.mul_lt_mul_of_pos_right hq12_lt hq₂_p.pos
          _ < q₀ ^ 2 + q₀ + 1 := by nlinarith
      dsimp only [c₁, c₂] at hprod_lt
      omega
    · have hc1_pos : 1 ≤ c₁ := by
        by_contra hc1_0
        have hc1_eq0 : c₁ = 0 := by omega
        dsimp only [c₁] at hc1_eq0
        rw [hc1_eq0, pow_zero, one_mul] at hphi3_eq
        have hc2_le2 : c₂ ≤ 2 := by dsimp only [e₂] at he2; rw [he2] at hc2_le; omega
        have hq2_le : q₂ ^ c₂ ≤ q₂ ^ 2 := Nat.pow_le_pow_right hq₂_p.pos hc2_le2
        nlinarith
      have hq1_dvd_phi3 : q₁ ∣ q₀ ^ 2 + q₀ + 1 := by
        rw [hphi3_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self q₁ (by omega)) _
      exact himp.2 hq0_eq.symm hq1_dvd_phi3 hsupp0_all
  have hB2_tight : e₁ = 1 ∧ 2 ≤ e₂ → 1 ≤ c₁ ∧ 1 ≤ c₂ → (radical P.index : ℝ) < M₀ ^ 13 := by
    rintro ⟨he1, he2⟩ ⟨_, _⟩
    have himp := e0_four_case_b_e11_impossible_e34 hq₁_p hq₁_o hq₂_p hq₀_p hq₁₂ hq₂₀ (hsupp1_e1 he1)
    have hq2_eq : q₁ ^ 2 + q₁ + 1 = q₂ := by
      rcases himp.1 with h | h
      · exact h
      · exfalso
        have hq1_dvd : q₁ ∣ q₀ ^ 2 + q₀ + 1 := by
          rw [hphi3_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self q₁ (by omega)) _
        exact himp.2 h.symm hq1_dvd hsupp0_all
    have hq1_sq : q₁ ^ 2 < q₂ := by rw [← hq2_eq]; omega
    have hq2_abc := abc_sigma_pow_pair_e34 K hABC 24 hq₂_p hq₂_ge3 hq₁_p hq₀_p (by omega)
      (by decide : 2 ≤ 24) hsupp₂
    have hq2_5 : (q₂ : ℝ) ^ (5 * 24 - 2 * (24 + 1)) ≤
        (q₂ : ℝ) ^ ((2 * e₂ + 1) * 24 - 2 * (24 + 1)) :=
      pow_le_pow_right₀ (by exact_mod_cast hq₂_p.one_le) (by omega)
    have hq2_70 : (q₂ : ℝ) ^ 70 < M₀ ^ 24 * (q₁ : ℝ) ^ 25 * (q₀ : ℝ) ^ 25 := by
      have h1 := lt_of_le_of_lt hq2_5 hq2_abc
      have hK_le : K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 * (q₀ : ℝ) ^ 25 ≤
          M₀ ^ 24 * (q₁ : ℝ) ^ 25 * (q₀ : ℝ) ^ 25 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 24) (by positivity)) (by positivity)
      simpa only [Nat.cast_ofNat] using lt_of_lt_of_le h1 hK_le
    have hq2_115 : (q₂ : ℝ) ^ 115 < M₀ ^ 48 * (q₀ : ℝ) ^ 50 := by
      have hsq := pow_lt_pow_left₀ hq2_70 (by positivity) (by decide : 2 ≠ 0)
      have hq1_50 : (q₁ : ℝ) ^ 50 < (q₂ : ℝ) ^ 25 := by
        have h1 : q₁ ^ 50 < q₂ ^ 25 := by
          calc
            q₁ ^ 50 = (q₁ ^ 2) ^ 25 := by ring
            _ < q₂ ^ 25 := Nat.pow_lt_pow_left hq1_sq (by decide)
        exact_mod_cast h1
      have hR : (M₀ ^ 24 * (q₁ : ℝ) ^ 25 * (q₀ : ℝ) ^ 25) ^ 2 <
          M₀ ^ 48 * (q₂ : ℝ) ^ 25 * (q₀ : ℝ) ^ 50 := by
        have hrew : (M₀ ^ 24 * (q₁ : ℝ) ^ 25 * (q₀ : ℝ) ^ 25) ^ 2 =
            M₀ ^ 48 * (q₁ : ℝ) ^ 50 * (q₀ : ℝ) ^ 50 := by ring
        rw [hrew]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq1_50 (by positivity)) (by positivity)
      have hlt := lt_trans hsq hR
      have hL : ((q₂ : ℝ) ^ 70) ^ 2 = (q₂ : ℝ) ^ 115 * (q₂ : ℝ) ^ 25 := by ring
      have hR' : M₀ ^ 48 * (q₂ : ℝ) ^ 25 * (q₀ : ℝ) ^ 50 =
          (M₀ ^ 48 * (q₀ : ℝ) ^ 50) * (q₂ : ℝ) ^ 25 := by ring
      rw [hL, hR'] at hlt
      exact lt_of_mul_lt_mul_right hlt (by positivity)
    have hq12_230 : ((q₁ * q₂ : ℕ) : ℝ) ^ 230 < M₀ ^ 144 * (q₀ : ℝ) ^ 150 := by
      have hsq : ((q₁ * q₂ : ℕ) : ℝ) ^ 2 < (q₂ : ℝ) ^ 3 := by
        have hnat : (q₁ * q₂) ^ 2 < q₂ ^ 3 := by
          calc
            (q₁ * q₂) ^ 2 = q₁ ^ 2 * q₂ ^ 2 := by ring
            _ < q₂ * q₂ ^ 2 := Nat.mul_lt_mul_of_pos_right hq1_sq (pow_pos hq₂_p.pos 2)
            _ = q₂ ^ 3 := by ring
        exact_mod_cast hnat
      have h1 := pow_lt_pow_left₀ hsq (by positivity) (by decide : 115 ≠ 0)
      have h2 := pow_lt_pow_left₀ hq2_115 (by positivity) (by decide : 3 ≠ 0)
      rw [← pow_mul] at h1
      rw [← pow_mul, mul_comm 3 115] at h1
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
      exact lt_trans h1 h2
    have hphi3_abc := abc_phi3_q0_pow_e34 K hABC 24 hq₁_p hq₂_p hq₀_p hq₀_ge3 (by decide : 3 ≤ 24) hphi3_eq
    have hphi3_M : (q₀ : ℝ) ^ 22 < M₀ ^ 24 * ((q₁ * q₂ : ℕ) : ℝ) ^ 25 :=
      lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using hphi3_abc)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 24) (by positivity))
    have hq0_131 : (q₀ : ℝ) ^ 131 < M₀ ^ 912 := by
      have hpow46 := pow_lt_pow_left₀ hphi3_M (by positivity) (by decide : 46 ≠ 0)
      have hq12_5 := pow_lt_pow_left₀ hq12_230 (by positivity) (by decide : 5 ≠ 0)
      have h1 : (q₀ : ℝ) ^ (22 * 46) < M₀ ^ (24 * 46) * (M₀ ^ (144 * 5) * (q₀ : ℝ) ^ (150 * 5)) := by
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, show 25 * 46 = 230 * 5 by decide] at hpow46
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hq12_5
        exact lt_trans hpow46 (mul_lt_mul_of_pos_left hq12_5 (by positivity))
      have hL : (q₀ : ℝ) ^ (22 * 46) = (q₀ : ℝ) ^ 262 * (q₀ : ℝ) ^ (150 * 5) := by
        rw [← pow_add]
      have hR : M₀ ^ (24 * 46) * (M₀ ^ (144 * 5) * (q₀ : ℝ) ^ (150 * 5)) =
          M₀ ^ 1824 * (q₀ : ℝ) ^ (150 * 5) := by
        rw [← mul_assoc, ← pow_add, show 24 * 46 + 144 * 5 = 1824 by decide]
      rw [hL, hR] at h1
      have h262 := lt_of_mul_lt_mul_right h1 (by positivity)
      rw [show (q₀ : ℝ) ^ 262 = ((q₀ : ℝ) ^ 131) ^ 2 by ring,
        show M₀ ^ 1824 = (M₀ ^ 912) ^ 2 by ring] at h262
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h262
    have hrad_115 : (radical P.index : ℝ) ^ 115 < M₀ ^ 72 * (q₀ : ℝ) ^ 190 := by
      have h230 : (radical P.index : ℝ) ^ 230 < (M₀ ^ 72 * (q₀ : ℝ) ^ 190) ^ 2 := by
        have hrew : (radical P.index : ℝ) ^ 230 = ((q₁ * q₂ : ℕ) : ℝ) ^ 230 * (q₀ : ℝ) ^ 230 := by
          rw [hrad_eq, Nat.cast_mul, Nat.cast_mul, mul_pow, ← Nat.cast_mul q₁ q₂]
        rw [hrew]
        have h1 := mul_lt_mul_of_pos_right hq12_230 (by positivity : (0 : ℝ) < (q₀ : ℝ) ^ 230)
        have hR : M₀ ^ 144 * (q₀ : ℝ) ^ 150 * (q₀ : ℝ) ^ 230 = (M₀ ^ 72 * (q₀ : ℝ) ^ 190) ^ 2 := by
          ring
        rwa [hR] at h1
      rw [show (radical P.index : ℝ) ^ 230 = ((radical P.index : ℝ) ^ 115) ^ 2 by ring] at h230
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h230
    have hrad_15065 : (radical P.index : ℝ) ^ 15065 < M₀ ^ 182712 := by
      have h1 := pow_lt_pow_left₀ hrad_115 (by positivity) (by decide : 131 ≠ 0)
      have h2 := pow_lt_pow_left₀ hq0_131 (by positivity) (by decide : 190 ≠ 0)
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h1
      rw [← pow_mul, ← pow_mul, show 131 * 190 = 190 * 131 by decide] at h2
      have hcomb := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
      have hM_c : M₀ ^ (72 * 131) * M₀ ^ (912 * 190) = M₀ ^ 182712 := by
        rw [← pow_add]
      simpa only [show 115 * 131 = 15065 by decide, hM_c] using hcomb
    exact lt_pow_of_pow_lt_pow_mul_e34 hM0_1 (by decide) hrad_15065 (by decide)
  have hB2 : e₁ = 1 ∧ 2 ≤ e₂ →
      (radical P.index : ℝ) < M₀ ^ 14 ∧ (1 ≤ c₁ ∧ 1 ≤ c₂ → (radical P.index : ℝ) < M₀ ^ 13) := by
    intro he12
    refine ⟨?_, fun hc ↦ hB2_tight he12 hc⟩
    by_cases hc : 1 ≤ c₁ ∧ 1 ≤ c₂
    · exact lt_of_lt_of_le (hB2_tight he12 hc) (pow_le_pow_right₀ hM0_1 (by decide : 13 ≤ 14))
    · exact hB0 (by omega)
  have hB3 : (3 ≤ e₁ ∧ 2 ≤ e₂) ∨ (2 ≤ e₁ ∧ 3 ≤ e₂) →
      (radical P.index : ℝ) < M₀ ^ 32 ∧ (radical P.index : ℝ) < M₉₆ ^ 22 := by
    intro h32
    have hrad_cast : (radical P.index : ℝ) = (q₁ * q₂ * q₀ : ℝ) := by
      rw [hrad_eq, Nat.cast_mul, Nat.cast_mul]
    rw [hrad_cast]
    rcases h32 with ⟨he1_3, he2_2⟩ | ⟨he1_2, he2_3⟩
    · exact e0_four_case_b_b3_core_e34 K hABC hq₁_p hq₁_ge3 hq₂_p hq₂_ge3 hq₁_p hq₂_p hq₀_p hq₀_ge3
        rfl he1_3 he2_2 hsupp₁ hsupp₂ hphi3_eq
    · exact e0_four_case_b_b3_core_e34 K hABC hq₂_p hq₂_ge3 hq₁_p hq₁_ge3 hq₁_p hq₂_p hq₀_p hq₀_ge3
        (mul_comm q₂ q₁) he2_3 he1_2 hsupp₂ hsupp₁ hphi3_eq
  have hNL : e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2)) → (radical P.index : ℝ) < M₉₆ ^ 21 := by
    rintro ⟨he2, hndvd_q0⟩
    have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₂ ^ 2 + q₂ + 1 := by
      rw [he2, mul_one]; exact (t5_cubic_eisenstein_descent hq₂_p).1
    set S₂ := σ 1 (q₂ ^ (2 * e₂))
    have hS₂_pos : 0 < S₂ := sigma_prime_pow_pos_e34 hq₂_p (2 * e₂)
    set a := S₂.factorization q₁
    have hS₂_sub : S₂.primeFactors ⊆ {q₁} := by
      intro r hr
      have hr_p := Nat.prime_of_mem_primeFactors hr
      rcases hr_p.dvd_mul.mp (hsupp₂ r hr) with h1 | h0
      · rw [(Nat.prime_dvd_prime_iff_eq hr_p hq₁_p).mp h1]; simp
      · exfalso
        have hr_eq : r = q₀ := (Nat.prime_dvd_prime_iff_eq hr_p hq₀_p).mp h0
        dsimp only [S₂] at hr
        have hq0_dvd : q₀ ∣ σ 1 (q₂ ^ 2) := by
          rw [← hr_eq]
          simpa only [he2, mul_one] using Nat.dvd_of_mem_primeFactors hr
        exact hndvd_q0 hq0_dvd
    have hS₂_eq : σ 1 (q₂ ^ 2) = q₁ ^ a := by
      have hprod := (Nat.prod_factorization_pow_eq_self hS₂_pos.ne').symm
      change S₂ = ∏ r ∈ S₂.factorization.support, r ^ S₂.factorization r at hprod
      rw [Nat.support_factorization] at hprod
      have hprod_big : ∏ r ∈ S₂.primeFactors, r ^ S₂.factorization r =
          ∏ r ∈ ({q₁} : Finset ℕ), r ^ S₂.factorization r := by
        refine Finset.prod_subset hS₂_sub fun r _ hr_nmem ↦ ?_
        have h0 : S₂.factorization r = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [h0, pow_zero]
      have h1 : S₂ = q₁ ^ a := by rw [hprod, hprod_big, Finset.prod_singleton]
      simpa only [S₂, he2, mul_one] using h1
    have ha3 : 3 ≤ a := by
      by_contra hlt
      have hle : q₁ ^ a ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.one_le (by omega)
      rw [← hS₂_eq, (t5_cubic_eisenstein_descent hq₂_p).1] at hle
      nlinarith
    have hq12_lt : ((q₁ * q₂ : ℕ) : ℝ) < M₉₆ ^ 9 := by
      have h := (alpha_one_omega_three_small_primes_compression K hABC n hodd hperf P hα1
        q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd 96 (by decide))
      -- Appel direct à Nagell-Ljunggren via `abc_sigma_pow` ou `q₁ < q₂, σ(q₂²) = q₁^a`
      clear h
      have heq_nl : 1 + (q₂ - 1) * q₁ ^ a = q₂ ^ 3 := by
        rw [← hS₂_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq₂_p 2
      set B : ℕ := (q₂ - 1) * q₁ * q₂
      have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by omega) hq₁_p.pos) hq₂_p.pos
      have hrad_nl : radical (1 * ((q₂ - 1) * q₁ ^ a) * q₂ ^ 3) ≤ B := by
        refine radical_le_of_primeFactors_dvd hB_pos fun r hr ↦ ?_
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ ((q₂ - 1) * q₁ ^ a) * q₂ ^ 3 := by
          simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
        rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
        · rcases hr_p.dvd_mul.mp hrb with hr1 | hrq1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 q₁) q₂
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq1) (q₂ - 1)) q₂
        · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
      have hB3_lt : B ^ 3 < q₂ ^ 8 := by
        have hq1_3 : q₁ ^ 3 ≤ q₁ ^ a := Nat.pow_le_pow_right hq₁_p.pos ha3
        have hmul1 : (q₂ - 1) * q₁ ^ a < q₂ ^ 3 := by omega
        have hmul2 : (q₂ - 1) ^ 2 < q₂ ^ 2 := Nat.pow_lt_pow_left (by omega : q₂ - 1 < q₂) (by decide)
        calc
          B ^ 3 = (q₂ - 1) ^ 2 * ((q₂ - 1) * q₁ ^ 3) * q₂ ^ 3 := by dsimp only [B]; ring
          _ ≤ (q₂ - 1) ^ 2 * ((q₂ - 1) * q₁ ^ a) * q₂ ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq1_3))
          _ < q₂ ^ 2 * q₂ ^ 3 * q₂ ^ 3 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hmul2 hmul1) (pow_pos hq₂_p.pos 3)
          _ = q₂ ^ 8 := by ring
      have habc := abc_nat_pow_of_effective_abc K hABC 96 Nat.zero_lt_one
        (Nat.mul_pos (by omega) (pow_pos hq₁_p.pos a)) heq_nl (Nat.coprime_one_left _) hrad_nl
        (by decide : 0 < 96)
      have hB_pow : (B : ℝ) ^ (96 + 1) < (q₂ : ℝ) ^ (8 * 97 / 3 + 1) := by
        have hB3_r : ((B ^ 3 : ℕ) : ℝ) < (q₂ : ℝ) ^ 8 := by exact_mod_cast hB3_lt
        have h1 : (B : ℝ) ^ (3 * 97) < (q₂ : ℝ) ^ (8 * 97) := by
          have h' := pow_lt_pow_left₀ hB3_r (Nat.cast_nonneg _) (by decide : 97 ≠ 0)
          rw [Nat.cast_pow, ← pow_mul, ← pow_mul] at h'; exact h'
        have h2 : (B : ℝ) ^ (3 * 97) < ((q₂ : ℝ) ^ (8 * 97 / 3 + 1)) ^ 3 := by
          have hle : (q₂ : ℝ) ^ (8 * 97) ≤ (q₂ : ℝ) ^ ((8 * 97 / 3 + 1) * 3) :=
            pow_le_pow_right₀ (by exact_mod_cast hq₂_p.one_le) (by decide)
          rw [← pow_mul]; exact lt_of_lt_of_le h1 hle
        rw [show (B : ℝ) ^ (3 * 97) = ((B : ℝ) ^ 97) ^ 3 by ring] at h2
        exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h2
      have hq2_96 : (q₂ : ℝ) ^ 288 < M₉₆ ^ 96 * (q₂ : ℝ) ^ 259 := by
        have h1 : ((q₂ ^ 3 : ℕ) : ℝ) ^ 96 < M₉₆ ^ 96 * (B : ℝ) ^ 97 :=
          lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hK96_pos.le (le_max_left _ _) 96) (by positivity))
        have h2 := lt_trans h1 (mul_lt_mul_of_pos_left hB_pow (by positivity))
        simpa only [Nat.cast_pow, ← pow_mul, show 3 * 96 = 288 by decide,
          show 8 * 97 / 3 + 1 = 259 by decide] using h2
      have hq2_29 : (q₂ : ℝ) ^ 29 < M₉₆ ^ 96 := by
        have hL : (q₂ : ℝ) ^ 288 = (q₂ : ℝ) ^ 29 * (q₂ : ℝ) ^ 259 := by ring
        rw [hL] at hq2_96
        exact lt_of_mul_lt_mul_right hq2_96 (by positivity)
      have hq12_sq : ((q₁ * q₂ : ℕ) : ℝ) < (q₂ : ℝ) ^ 2 := by
        have h1 : q₁ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hq₁₂ hq₂_p.pos
        exact_mod_cast h1
      have hq12_29 : ((q₁ * q₂ : ℕ) : ℝ) ^ 29 < M₉₆ ^ (2 * 96) := by
        have h1 := pow_lt_pow_left₀ hq12_sq (Nat.cast_nonneg _) (by decide : 29 ≠ 0)
        have h2 := pow_lt_pow_left₀ hq2_29 (by positivity) (by decide : 2 ≠ 0)
        rw [← pow_mul, mul_comm 2 29, pow_mul] at h1
        rw [← pow_mul M₉₆ 96 2, show 96 * 2 = 2 * 96 by decide] at h2
        exact lt_trans h1 h2
      exact lt_pow_of_pow_lt_pow_mul_e34 hM96_1 (by decide) hq12_29 (by decide)
    have hphi3_abc := abc_phi3_q0_pow_e34 K hABC 96 hq₁_p hq₂_p hq₀_p hq₀_ge3 (by decide : 3 ≤ 96) hphi3_eq
    have hq0_94 : (q₀ : ℝ) ^ 94 < M₉₆ ^ 969 := by
      have h1 : (q₀ : ℝ) ^ 94 < M₉₆ ^ 96 * ((q₁ * q₂ : ℕ) : ℝ) ^ 97 :=
        lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using hphi3_abc)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK96_pos.le (le_max_left _ _) 96) (by positivity))
      have h2 := pow_lt_pow_left₀ hq12_lt (Nat.cast_nonneg _) (by decide : 97 ≠ 0)
      rw [← pow_mul] at h2
      have h3 := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
      rwa [← pow_add, show 96 + 9 * 97 = 969 by decide] at h3
    have hrad_94 : (radical P.index : ℝ) ^ 94 < M₉₆ ^ 1815 := by
      have hrew : (radical P.index : ℝ) ^ 94 = ((q₁ * q₂ : ℕ) : ℝ) ^ 94 * (q₀ : ℝ) ^ 94 := by
        rw [hrad_eq, Nat.cast_mul, Nat.cast_mul, mul_pow, ← Nat.cast_mul q₁ q₂]
      rw [hrew]
      have h1 := pow_lt_pow_left₀ hq12_lt (Nat.cast_nonneg _) (by decide : 94 ≠ 0)
      rw [← pow_mul] at h1
      have hmul := mul_lt_mul'' h1 hq0_94 (by positivity) (by positivity)
      rwa [← pow_add, show 9 * 94 + 969 = 1815 by decide] at hmul
    exact lt_pow_of_pow_lt_pow_mul_e34 hM96_1 (by decide) hrad_94 (by decide)
  exact ⟨hB0, hB1, hB2, hB3, hNL⟩

/-! ### Bloc 3 (`A3`) — Bonus `q₀ = Φ₃(q₁)` & compression raffinée `e₀ = 3` (tout `g ≥ 1`) -/

/-- Helper privé pour `A3.0` (`q₀ = Φ₃(q₁)` et `e_min ≤ e₂`, `3 ≤ e_min`, tout `e₀, g`) :
de `q₁ + 1 ≤ q₂` et `q₀ = q₁² + q₁ + 1 < (q₁ + 1)² ≤ q₂²`, on obtient `q₁ * q₀ < q₂³` et
`radical P.index = q₁ * q₂ * q₀ < q₂⁴` (sans facteur `2`), puis par `abc_sigma_pow_pair_e34`
à `N`, `radical P.index < M_N ^ E` dès que `4 * N ≤ E * ((2 * e_min + 1) * N - 5 * (N + 1))`. -/
private theorem phi3_q1_e2_ge_three_core_e34
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) {q₁ q₂ q₀ : ℕ} (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_phi3 : q₀ = q₁ ^ 2 + q₁ + 1)
    {e_min N E : ℕ} (he2_min : e_min ≤ P.m.factorization q₂) (he_min3 : 3 ≤ e_min)
    (hN2 : 2 ≤ N)
    (hnet_pos : 0 < (2 * e_min + 1) * N - 5 * (N + 1))
    (hE_ineq : 4 * N ≤ E * ((2 * e_min + 1) * N - 5 * (N + 1))) :
    (radical P.index : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ E := by
  have hd_pos : 0 < P.index := index_pos_e34 P
  have hd_odd := index_odd_e34 hodd P
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_e34 hodd P hα1 hq₀ hp_dvd
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_o : Odd q₁ := odd_of_dvd_odd_e34 hd_odd (Nat.dvd_of_mem_primeFactors hq₁_d)
  have hq₂_o : Odd q₂ := odd_of_dvd_odd_e34 hd_odd (Nat.dvd_of_mem_primeFactors hq₂_d)
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_o; omega
  have hq₂_ge3 : 3 ≤ q₂ := by have := hq₂_p.two_le; have := Nat.odd_iff.mp hq₂_o; omega
  obtain ⟨hq₂_m, _⟩ := prime_dvd_m_of_dvd_index_e34 P hq₂_d
  set e₂ : ℕ := P.m.factorization q₂
  have hσ₂_dvd_d : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_e34 hodd hperf P hα1 hq₀ hp_dvd hq₂_m (by omega)
  have hsupp₂ : ∀ r ∈ (σ 1 (q₂ ^ (2 * e₂))).primeFactors, r ∣ q₁ * q₀ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₂_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exfalso
      exact hr_p.not_dvd_one
        (by rw [← (coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_left _ _
  have hq1q0_lt : q₁ * q₀ < q₂ ^ 3 := by
    have hq0_lt_q22 : q₀ < q₂ ^ 2 := by
      have h1 : q₁ ^ 2 + q₁ + 1 < (q₁ + 1) ^ 2 := by
        have := hq₁_ge3; nlinarith
      have h2 : (q₁ + 1) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left (by omega : q₁ + 1 ≤ q₂) 2
      rw [hq₀_phi3]; exact lt_of_lt_of_le h1 h2
    calc
      q₁ * q₀ < q₂ * q₀ := Nat.mul_lt_mul_of_pos_right hq₁₂ hq₀_p.pos
      _ < q₂ * q₂ ^ 2 := Nat.mul_lt_mul_of_pos_left hq0_lt_q22 hq₂_p.pos
      _ = q₂ ^ 3 := by ring
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  have hrad_lt_q24 : radical P.index < q₂ ^ 4 := by
    rw [hrad_eq]
    calc
      q₁ * q₂ * q₀ = q₂ * (q₁ * q₀) := by ring
      _ < q₂ * q₂ ^ 3 := Nat.mul_lt_mul_of_pos_left hq1q0_lt hq₂_p.pos
      _ = q₂ ^ 4 := by ring
  have hN_pos : 0 < N := by omega
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN_pos)
  set M : ℝ := max (K (1 / (N : ℝ))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have hKM : K (1 / (N : ℝ)) ≤ M := le_max_left _ _
  have habc := abc_sigma_pow_pair_e34 K hABC N hq₂_p hq₂_ge3 hq₁_p hq₀_p
    (by omega : 1 ≤ e₂) hN2 hsupp₂
  have hpow_le : (q₂ : ℝ) ^ ((2 * e_min + 1) * N - 2 * (N + 1)) ≤
      (q₂ : ℝ) ^ ((2 * e₂ + 1) * N - 2 * (N + 1)) := by
    refine pow_le_pow_right₀ (by exact_mod_cast hq₂_p.one_le) ?_
    have hmul : (2 * e_min + 1) * N ≤ (2 * e₂ + 1) * N :=
      Nat.mul_le_mul_right N (by omega)
    omega
  have hq2_M : (q₂ : ℝ) ^ ((2 * e_min + 1) * N - 2 * (N + 1)) <
      M ^ N * (q₂ : ℝ) ^ (3 * (N + 1)) := by
    have h1 := lt_of_le_of_lt hpow_le habc
    have hK_M : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
    have hq10_r : (q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) < (q₂ : ℝ) ^ (3 * (N + 1)) := by
      have hnat : (q₁ * q₀) ^ (N + 1) < (q₂ ^ 3) ^ (N + 1) :=
        Nat.pow_lt_pow_left hq1q0_lt (by omega)
      have hr : ((q₁ * q₀ : ℕ) : ℝ) ^ (N + 1) < ((q₂ ^ 3 : ℕ) : ℝ) ^ (N + 1) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul] using hr
    have hR : K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) <
        M ^ N * (q₂ : ℝ) ^ (3 * (N + 1)) := by
      calc
        K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1)
            = K (1 / (N : ℝ)) ^ N * ((q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1)) := by ring
        _ ≤ M ^ N * ((q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1)) :=
            mul_le_mul_of_nonneg_right hK_M (by positivity)
        _ < M ^ N * (q₂ : ℝ) ^ (3 * (N + 1)) :=
            mul_lt_mul_of_pos_left hq10_r (by positivity)
    exact lt_trans h1 hR
  set A_net : ℕ := (2 * e_min + 1) * N - 5 * (N + 1)
  have hq2_net : (q₂ : ℝ) ^ A_net < M ^ N := by
    have hL : (q₂ : ℝ) ^ ((2 * e_min + 1) * N - 2 * (N + 1)) =
        (q₂ : ℝ) ^ A_net * (q₂ : ℝ) ^ (3 * (N + 1)) := by
      rw [← pow_add]
      refine congrArg ((q₂ : ℝ) ^ ·) ?_
      have h7N : 7 * N ≤ (2 * e_min + 1) * N := Nat.mul_le_mul_right N (by omega)
      dsimp only [A_net]
      omega
    rw [hL] at hq2_M
    exact lt_of_mul_lt_mul_right hq2_M (by positivity)
  have hrad_pow : (radical P.index : ℝ) ^ A_net < M ^ (4 * N) := by
    have hrad_r : (radical P.index : ℝ) < (q₂ : ℝ) ^ 4 := by exact_mod_cast hrad_lt_q24
    have h1 := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) hnet_pos.ne'
    have h2 := pow_lt_pow_left₀ hq2_net (by positivity) (by decide : 4 ≠ 0)
    rw [← pow_mul, mul_comm 4 A_net] at h1
    rw [← pow_mul, ← pow_mul, mul_comm N 4] at h2
    exact lt_trans h1 h2
  exact lt_pow_of_pow_lt_pow_mul_e34 hM1 hnet_pos hrad_pow hE_ineq

/-- **[Bloc 3 — Thm 1 (`A3.0` — `q₀ = Φ₃(q₁)` avec `3 ≤ e₂`, valable pour TOUT `e₀, g`)]** :
Sans facteur `2` (`q₁ + 1 ≤ q₂ ⇒ q₁ * q₀ < q₂³ ⇒ rad(d) < q₂⁴`) :
- pour `3 ≤ e₂` à `N = 24` : `(radical P.index : ℝ) < M₀ ^ 5` ;
- pour `4 ≤ e₂` à `N = 96` : `(radical P.index : ℝ) < M₉₆ ^ 2`. -/
theorem alpha_one_omega_three_q0_eq_phi3_q1_e2_ge_three_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_phi3 : q₀ = q₁ ^ 2 + q₁ + 1)
    (he2_ge3 : 3 ≤ P.m.factorization q₂) :
    let M₀ : ℝ := max (K (1 / 24)) 1
    let M₉₆ : ℝ := max (K (1 / 96)) 1
    (radical P.index : ℝ) < M₀ ^ 5 ∧
    (4 ≤ P.m.factorization q₂ → (radical P.index : ℝ) < M₉₆ ^ 2) := by
  intro M₀ M₉₆
  refine ⟨?_, fun he2_ge4 ↦ ?_⟩
  · simpa only [Nat.cast_ofNat] using
      phi3_q1_e2_ge_three_core_e34 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
        hq₀_phi3 he2_ge3 (le_refl 3) (by decide : 2 ≤ 24) (by decide) (by decide)
  · simpa only [Nat.cast_ofNat] using
      phi3_q1_e2_ge_three_core_e34 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
        hq₀_phi3 he2_ge4 (by decide : 3 ≤ 4) (by decide : 2 ≤ 96) (by decide) (by decide)

/-- Helper privé `e0_three_elim_g_pow_e34` : élève `alpha_one_universal_two_eq_abc_elim_g`
(à `e₀ = 3`, `R' = q₁ * q₂`, `ε = 1 / N`) à la puissance `N ≥ 21`, éliminant tout `Real.rpow` :
`(q₀ : ℝ) ^ (N - 20) < M_N ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1))`. -/
private theorem e0_three_elim_g_pow_e34
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) {q₁ q₂ q₀ : ℕ} (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (N : ℕ) (hN21 : 21 ≤ N) :
    let M : ℝ := max (K (1 / (N : ℝ))) 1
    (q₀ : ℝ) ^ (N - 20) < M ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1)) := by
  intro M
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  have hR'_eq : radical P.index / q₀ = q₁ * q₂ := by
    rw [hrad_eq, Nat.mul_div_cancel _ hq₀_p.pos]
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd
    (1 / (N : ℝ)) hε_pos
  dsimp only at hu
  rw [hR'_eq, he3] at hu
  have hKM : K (1 / (N : ℝ)) ≤ M := le_max_left _ _
  have huM : (q₀ : ℝ) ^ 14 <
      M ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
        (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) := by
    have hu1 : (q₀ : ℝ) ^ 14 <
        K (1 / (N : ℝ)) ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
          (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) := by
      simpa only [show 4 * 3 + 2 = 14 by decide, show 2 * 3 + 7 = 13 by decide,
        show 4 * 3 + 8 = 20 by decide, Nat.cast_ofNat] using hu
    exact lt_of_lt_of_le hu1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKM 3) (by positivity))
      (by positivity))
  have hpowN := pow_lt_pow_left₀ huM (by positivity) hN_pos.ne'
  have hL : ((q₀ : ℝ) ^ 14) ^ N = (q₀ : ℝ) ^ (N - 20) * (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [← pow_mul, ← pow_add]
    exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
  have hq12_rpow : (((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ)))) ^ N =
      ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1)) := by
    rw [← Real.rpow_natCast (((q₁ * q₂ : ℕ) : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : (3 + 3 * (1 / (N : ℝ))) * (N : ℝ) = ((3 * (N + 1) : ℕ) : ℝ) := by
      push_cast; field_simp [hN_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hq0_rpow : ((q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ)))) ^ N =
      (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le]
    have hexp : ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) * (N : ℝ) = ((13 * N + 20 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hR : (M ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
        (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ)))) ^ N =
      (M ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1))) * (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [mul_pow, mul_pow, ← pow_mul, hq12_rpow, hq0_rpow]
  rw [hL, hR] at hpowN
  exact lt_of_mul_lt_mul_right hpowN (by positivity)

/-- Helper privé générique de fermeture `e₀ = 3` : combine
`(q₀ : ℝ) ^ (N - 20) < M ^ (3 * N) * (q₁ * q₂) ^ (3 * (N + 1))` avec
`((q₁ * q₂ : ℕ) : ℝ) ^ D < M ^ Pm * (q₀ : ℝ) ^ Pq` pour obtenir `(radical P.index : ℝ) < M ^ E`. -/
private theorem e0_three_from_q12_pow_e34
    {q₁₂ q₀ rad M : ℝ} (hq₀_pos : 0 < q₀) (hq12_nn : 0 ≤ q₁₂) (hM1 : 1 ≤ M)
    (hrad_eq : rad = q₁₂ * q₀)
    {N D Pm Pq E : ℕ} (hN21 : 21 ≤ N) (hD_pos : 0 < D)
    (hq0_bd : q₀ ^ (N - 20) < M ^ (3 * N) * q₁₂ ^ (3 * (N + 1)))
    (hq12_bd : q₁₂ ^ D < M ^ Pm * q₀ ^ Pq)
    (hDelta_pos : 0 < (N - 20) * D - 3 * (N + 1) * Pq)
    (hE_ineq : Pm * ((N - 20) * D - 3 * (N + 1) * Pq) +
        (D + Pq) * (3 * N * D + 3 * (N + 1) * Pm) ≤
      E * (D * ((N - 20) * D - 3 * (N + 1) * Pq))) :
    rad < M ^ E := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hrad_nn : 0 ≤ rad := hrad_eq ▸ mul_nonneg hq12_nn hq₀_pos.le
  set Delta : ℕ := (N - 20) * D - 3 * (N + 1) * Pq
  set Q_M : ℕ := 3 * N * D + 3 * (N + 1) * Pm
  have hq0_Delta : q₀ ^ Delta < M ^ Q_M := by
    have h1 := pow_lt_pow_left₀ hq0_bd (by positivity) hD_pos.ne'
    rw [← pow_mul, mul_pow, ← pow_mul q₁₂ (3 * (N + 1)) D, ← pow_mul M (3 * N) D] at h1
    have h2 := pow_lt_pow_left₀ hq12_bd (pow_nonneg hq12_nn D) (by omega : 3 * (N + 1) ≠ 0)
    rw [mul_pow, ← pow_mul q₁₂ D (3 * (N + 1)), ← pow_mul M Pm (3 * (N + 1)),
      ← pow_mul q₀ Pq (3 * (N + 1)), mul_comm D (3 * (N + 1))] at h2
    have hcomb := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
    have hL : q₀ ^ ((N - 20) * D) = q₀ ^ Delta * q₀ ^ (Pq * (3 * (N + 1))) := by
      rw [← pow_add]
      refine congrArg (q₀ ^ ·) ?_
      have hlt : 3 * (N + 1) * Pq < (N - 20) * D := Nat.lt_of_sub_pos hDelta_pos
      dsimp only [Delta]
      rw [mul_comm Pq (3 * (N + 1)), Nat.sub_add_cancel hlt.le]
    have hM_c : M ^ (3 * N * D) * M ^ (Pm * (3 * (N + 1))) = M ^ Q_M := by
      rw [← pow_add]; exact congrArg (M ^ ·) (by dsimp only [Q_M]; ring)
    have hR : M ^ (3 * N * D) * (M ^ (Pm * (3 * (N + 1))) * q₀ ^ (Pq * (3 * (N + 1)))) =
        M ^ Q_M * q₀ ^ (Pq * (3 * (N + 1))) := by
      rw [← mul_assoc, hM_c]
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hrad_D : rad ^ D < M ^ Pm * q₀ ^ (D + Pq) := by
    rw [hrad_eq, mul_pow]
    have h1 := mul_lt_mul_of_pos_right hq12_bd (pow_pos hq₀_pos D)
    have hR : M ^ Pm * q₀ ^ Pq * q₀ ^ D = M ^ Pm * q₀ ^ (D + Pq) := by
      rw [mul_assoc, ← pow_add, add_comm Pq D]
    rwa [hR] at h1
  have hrad_fin : rad ^ (D * Delta) < M ^ (Pm * Delta + (D + Pq) * Q_M) := by
    have h1 := pow_lt_pow_left₀ hrad_D (pow_nonneg hrad_nn D) hDelta_pos.ne'
    rw [← pow_mul] at h1
    have hR1 : (M ^ Pm * q₀ ^ (D + Pq)) ^ Delta = M ^ (Pm * Delta) * (q₀ ^ Delta) ^ (D + Pq) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (D + Pq) Delta]
    rw [hR1] at h1
    have h2 := pow_lt_pow_left₀ hq0_Delta (pow_nonneg hq₀_pos.le Delta) (by omega : D + Pq ≠ 0)
    have hcomb := lt_trans h1 (mul_lt_mul_of_pos_left h2 (by positivity))
    rw [← pow_mul M Q_M (D + Pq)] at hcomb
    have hM_c : M ^ (Pm * Delta) * M ^ (Q_M * (D + Pq)) = M ^ (Pm * Delta + (D + Pq) * Q_M) := by
      rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
    rwa [hM_c] at hcomb
  exact lt_pow_of_pow_lt_pow_mul_e34 hM1 (Nat.mul_pos hD_pos hDelta_pos) hrad_fin hE_ineq

/-- Helper privé `sigma_2x2_q12_pow_e34` : résolution symétrique `2 × 2` pour `(e1_min ≤ e₁, e2_min ≤ e₂)` :
`((q₁ * q₂ : ℕ) : ℝ) ^ (A₁ * A₂ - B * B) < M ^ (N * (A₁ + A₂ + 2 * B)) * (q₀ : ℝ) ^ (B * (A₁ + A₂ + 2 * B))`. -/
private theorem sigma_2x2_q12_pow_e34
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ q₂ q₀ e₁ e₂ : ℕ} (hq₁ : q₁.Prime) (hq₁3 : 3 ≤ q₁) (hq₂ : q₂.Prime) (hq₂3 : 3 ≤ q₂)
    (hq₀ : q₀.Prime)
    (hsupp₁ : ∀ r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors, r ∣ q₂ * q₀)
    (hsupp₂ : ∀ r ∈ (σ 1 (q₂ ^ (2 * e₂))).primeFactors, r ∣ q₁ * q₀)
    {e1_min e2_min N : ℕ} (he1 : e1_min ≤ e₁) (he2 : e2_min ≤ e₂)
    (he1_1 : 1 ≤ e1_min) (he2_1 : 1 ≤ e2_min) (hN2 : 2 ≤ N)
    (hB_A1 : N + 1 < (2 * e1_min + 1) * N - 2 * (N + 1))
    (hB_A2 : N + 1 < (2 * e2_min + 1) * N - 2 * (N + 1)) :
    let A₁ := (2 * e1_min + 1) * N - 2 * (N + 1)
    let A₂ := (2 * e2_min + 1) * N - 2 * (N + 1)
    let B := N + 1
    let M := max (K (1 / (N : ℝ))) 1
    ((q₁ * q₂ : ℕ) : ℝ) ^ (A₁ * A₂ - B * B) <
      M ^ (N * (A₁ + A₂ + 2 * B)) * (q₀ : ℝ) ^ (B * (A₁ + A₂ + 2 * B)) := by
  intro A₁ A₂ B M
  have hN_pos : 0 < N := by omega
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have hKM : K (1 / (N : ℝ)) ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hK_pos hKM
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂.pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq₁_abc := abc_sigma_pow_pair_e34 K hABC N hq₁ hq₁3 hq₂ hq₀ (by omega : 1 ≤ e₁) hN2 hsupp₁
  have hq₂_abc := abc_sigma_pow_pair_e34 K hABC N hq₂ hq₂3 hq₁ hq₀ (by omega : 1 ≤ e₂) hN2 hsupp₂
  have hA1_le : A₁ ≤ (2 * e₁ + 1) * N - 2 * (N + 1) := by
    have hmul : (2 * e1_min + 1) * N ≤ (2 * e₁ + 1) * N := Nat.mul_le_mul_right N (by omega)
    dsimp only [A₁]; omega
  have hA2_le : A₂ ≤ (2 * e₂ + 1) * N - 2 * (N + 1) := by
    have hmul : (2 * e2_min + 1) * N ≤ (2 * e₂ + 1) * N := Nat.mul_le_mul_right N (by omega)
    dsimp only [A₂]; omega
  have hq1_lt : (q₁ : ℝ) ^ A₁ < M ^ N * (q₂ : ℝ) ^ B * (q₀ : ℝ) ^ B := by
    have h1 : (q₁ : ℝ) ^ A₁ ≤ (q₁ : ℝ) ^ ((2 * e₁ + 1) * N - 2 * (N + 1)) :=
      pow_le_pow_right₀ (by exact_mod_cast hq₁.one_le) hA1_le
    have h2 := lt_of_le_of_lt h1 hq₁_abc
    have hKM_N : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKM_N (by positivity)) (by positivity))
  have hq2_lt : (q₂ : ℝ) ^ A₂ < M ^ N * (q₁ : ℝ) ^ B * (q₀ : ℝ) ^ B := by
    have h1 : (q₂ : ℝ) ^ A₂ ≤ (q₂ : ℝ) ^ ((2 * e₂ + 1) * N - 2 * (N + 1)) :=
      pow_le_pow_right₀ (by exact_mod_cast hq₂.one_le) hA2_le
    have h2 := lt_of_le_of_lt h1 hq₂_abc
    have hKM_N : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKM_N (by positivity)) (by positivity))
  set D : ℕ := A₁ * A₂ - B * B
  have hBB_le : B * B ≤ A₁ * A₂ := Nat.le_of_lt (Nat.mul_lt_mul'' hB_A1 hB_A2)
  have hA1_pos : 0 < A₁ := by omega
  have hA2_pos : 0 < A₂ := by omega
  have hB_pos : 0 < B := by omega
  have hq1_elim : (q₁ : ℝ) ^ D < M ^ (N * (A₂ + B)) * (q₀ : ℝ) ^ (B * (A₂ + B)) := by
    have hp1 := pow_lt_pow_left₀ hq1_lt (by positivity) hA2_pos.ne'
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp1
    have hp2 := pow_lt_pow_left₀ hq2_lt (by positivity) hB_pos.ne'
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm A₂ B] at hp2
    have hcomb := lt_trans hp1 (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hp2 (by positivity)) (by positivity))
    have hL : (q₁ : ℝ) ^ (A₁ * A₂) = (q₁ : ℝ) ^ D * (q₁ : ℝ) ^ (B * B) := by
      rw [← pow_add]; exact congrArg ((q₁ : ℝ) ^ ·) (by dsimp only [D]; omega)
    have hR : M ^ (N * A₂) * (M ^ (N * B) * (q₁ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
        (q₀ : ℝ) ^ (B * A₂) =
        (M ^ (N * (A₂ + B)) * (q₀ : ℝ) ^ (B * (A₂ + B))) * (q₁ : ℝ) ^ (B * B) := by
      have hM_c : M ^ (N * A₂) * M ^ (N * B) = M ^ (N * (A₂ + B)) := by
        rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
      have hq_c : (q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A₂) = (q₀ : ℝ) ^ (B * (A₂ + B)) := by
        rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by ring)
      calc
        M ^ (N * A₂) * (M ^ (N * B) * (q₁ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
            (q₀ : ℝ) ^ (B * A₂)
            = (M ^ (N * A₂) * M ^ (N * B)) * ((q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A₂)) *
                (q₁ : ℝ) ^ (B * B) := by ring
        _ = (M ^ (N * (A₂ + B)) * (q₀ : ℝ) ^ (B * (A₂ + B))) * (q₁ : ℝ) ^ (B * B) := by
            rw [hM_c, hq_c]
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hq2_elim : (q₂ : ℝ) ^ D < M ^ (N * (A₁ + B)) * (q₀ : ℝ) ^ (B * (A₁ + B)) := by
    have hp2 := pow_lt_pow_left₀ hq2_lt (by positivity) hA1_pos.ne'
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp2
    have hp1 := pow_lt_pow_left₀ hq1_lt (by positivity) hB_pos.ne'
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm A₁ B] at hp1
    have hcomb := lt_trans hp2 (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hp1 (by positivity)) (by positivity))
    have hL : (q₂ : ℝ) ^ (A₂ * A₁) = (q₂ : ℝ) ^ D * (q₂ : ℝ) ^ (B * B) := by
      rw [← pow_add]; exact congrArg ((q₂ : ℝ) ^ ·) (by dsimp only [D]; rw [mul_comm A₂ A₁]; omega)
    have hR : M ^ (N * A₁) * (M ^ (N * B) * (q₂ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
        (q₀ : ℝ) ^ (B * A₁) =
        (M ^ (N * (A₁ + B)) * (q₀ : ℝ) ^ (B * (A₁ + B))) * (q₂ : ℝ) ^ (B * B) := by
      have hM_c : M ^ (N * A₁) * M ^ (N * B) = M ^ (N * (A₁ + B)) := by
        rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
      have hq_c : (q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A₁) = (q₀ : ℝ) ^ (B * (A₁ + B)) := by
        rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by ring)
      calc
        M ^ (N * A₁) * (M ^ (N * B) * (q₂ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * B)) *
            (q₀ : ℝ) ^ (B * A₁)
            = (M ^ (N * A₁) * M ^ (N * B)) * ((q₀ : ℝ) ^ (B * B) * (q₀ : ℝ) ^ (B * A₁)) *
                (q₂ : ℝ) ^ (B * B) := by ring
        _ = (M ^ (N * (A₁ + B)) * (q₀ : ℝ) ^ (B * (A₁ + B))) * (q₂ : ℝ) ^ (B * B) := by
            rw [hM_c, hq_c]
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  rw [Nat.cast_mul, mul_pow]
  have hmul := mul_lt_mul'' hq1_elim hq2_elim (by positivity) (by positivity)
  have hM_c : M ^ (N * (A₂ + B)) * M ^ (N * (A₁ + B)) = M ^ (N * (A₁ + A₂ + 2 * B)) := by
    rw [← pow_add]; exact congrArg (M ^ ·) (by ring)
  have hq_c : (q₀ : ℝ) ^ (B * (A₂ + B)) * (q₀ : ℝ) ^ (B * (A₁ + B)) =
      (q₀ : ℝ) ^ (B * (A₁ + A₂ + 2 * B)) := by
    rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by ring)
  have hR_eq : M ^ (N * (A₂ + B)) * (q₀ : ℝ) ^ (B * (A₂ + B)) *
      (M ^ (N * (A₁ + B)) * (q₀ : ℝ) ^ (B * (A₁ + B))) =
      M ^ (N * (A₁ + A₂ + 2 * B)) * (q₀ : ℝ) ^ (B * (A₁ + A₂ + 2 * B)) := by
    calc
      M ^ (N * (A₂ + B)) * (q₀ : ℝ) ^ (B * (A₂ + B)) *
          (M ^ (N * (A₁ + B)) * (q₀ : ℝ) ^ (B * (A₁ + B)))
          = (M ^ (N * (A₂ + B)) * M ^ (N * (A₁ + B))) *
              ((q₀ : ℝ) ^ (B * (A₂ + B)) * (q₀ : ℝ) ^ (B * (A₁ + B))) := by ring
      _ = M ^ (N * (A₁ + A₂ + 2 * B)) * (q₀ : ℝ) ^ (B * (A₁ + A₂ + 2 * B)) := by rw [hM_c, hq_c]
  rwa [hR_eq] at hmul

/-- Helper privé `nl_q1_q2_lt_M96_pow9_e34` : factorisation Nagell–Ljunggren `1 + (q₂ - 1) q₁^a = q₂^3`
(`3 ≤ a`) pour `e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2))`, donnant `((q₁ * q₂ : ℕ) : ℝ) < M₉₆ ^ 9`. -/
private theorem nl_q1_q2_lt_M96_pow9_e34
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ q₂ q₀ : ℕ} (hq₁_p : q₁.Prime) (hq₂_p : q₂.Prime) (hq₂_ge3 : 3 ≤ q₂)
    (hq₀_p : q₀.Prime) (hq₁₂ : q₁ < q₂)
    (hsupp₂ : ∀ r ∈ (σ 1 (q₂ ^ 2)).primeFactors, r ∣ q₁ * q₀)
    (hndvd_q0 : ¬ (q₀ ∣ σ 1 (q₂ ^ 2))) :
    ((q₁ * q₂ : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 9 := by
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  have hM96_1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  set S₂ := σ 1 (q₂ ^ 2)
  have hS₂_pos : 0 < S₂ := sigma_prime_pow_pos_e34 hq₂_p 2
  set a := S₂.factorization q₁
  have hS₂_sub : S₂.primeFactors ⊆ {q₁} := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp (hsupp₂ r hr) with h1 | h0
    · rw [(Nat.prime_dvd_prime_iff_eq hr_p hq₁_p).mp h1]; simp
    · exfalso
      have hr_eq : r = q₀ := (Nat.prime_dvd_prime_iff_eq hr_p hq₀_p).mp h0
      exact hndvd_q0 (hr_eq ▸ Nat.dvd_of_mem_primeFactors hr)
  have hS₂_eq : σ 1 (q₂ ^ 2) = q₁ ^ a := by
    have hprod := (Nat.prod_factorization_pow_eq_self hS₂_pos.ne').symm
    change S₂ = ∏ r ∈ S₂.factorization.support, r ^ S₂.factorization r at hprod
    rw [Nat.support_factorization] at hprod
    have hprod_big : ∏ r ∈ S₂.primeFactors, r ^ S₂.factorization r =
        ∏ r ∈ ({q₁} : Finset ℕ), r ^ S₂.factorization r := by
      refine Finset.prod_subset hS₂_sub fun r _ hr_nmem ↦ ?_
      have h0 : S₂.factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0, pow_zero]
    have h1 : S₂ = q₁ ^ a := by rw [hprod, hprod_big, Finset.prod_singleton]
    exact h1
  have ha3 : 3 ≤ a := by
    by_contra hlt
    have hle : q₁ ^ a ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.one_le (by omega)
    rw [← hS₂_eq, (t5_cubic_eisenstein_descent hq₂_p).1] at hle
    nlinarith
  have heq_nl : 1 + (q₂ - 1) * q₁ ^ a = q₂ ^ 3 := by
    rw [← hS₂_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq₂_p 2
  set B : ℕ := (q₂ - 1) * q₁ * q₂
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by omega) hq₁_p.pos) hq₂_p.pos
  have hrad_nl : radical (1 * ((q₂ - 1) * q₁ ^ a) * q₂ ^ 3) ≤ B := by
    refine radical_le_of_primeFactors_dvd hB_pos fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ((q₂ - 1) * q₁ ^ a) * q₂ ^ 3 := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
    · rcases hr_p.dvd_mul.mp hrb with hr1 | hrq1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 q₁) q₂
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq1) (q₂ - 1)) q₂
    · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
  have hB3_lt : B ^ 3 < q₂ ^ 8 := by
    have hq1_3 : q₁ ^ 3 ≤ q₁ ^ a := Nat.pow_le_pow_right hq₁_p.pos ha3
    have hmul1 : (q₂ - 1) * q₁ ^ a < q₂ ^ 3 := by omega
    have hmul2 : (q₂ - 1) ^ 2 < q₂ ^ 2 := Nat.pow_lt_pow_left (by omega : q₂ - 1 < q₂) (by decide)
    calc
      B ^ 3 = (q₂ - 1) ^ 2 * ((q₂ - 1) * q₁ ^ 3) * q₂ ^ 3 := by dsimp only [B]; ring
      _ ≤ (q₂ - 1) ^ 2 * ((q₂ - 1) * q₁ ^ a) * q₂ ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq1_3))
      _ < q₂ ^ 2 * q₂ ^ 3 * q₂ ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hmul2 hmul1) (pow_pos hq₂_p.pos 3)
      _ = q₂ ^ 8 := by ring
  have habc := abc_nat_pow_of_effective_abc K hABC 96 Nat.zero_lt_one
    (Nat.mul_pos (by omega) (pow_pos hq₁_p.pos a)) heq_nl (Nat.coprime_one_left _) hrad_nl
    (by decide : 0 < 96)
  have hB_pow : (B : ℝ) ^ (96 + 1) < (q₂ : ℝ) ^ (8 * 97 / 3 + 1) := by
    have hB3_r : ((B ^ 3 : ℕ) : ℝ) < (q₂ : ℝ) ^ 8 := by exact_mod_cast hB3_lt
    have h1 : (B : ℝ) ^ (3 * 97) < (q₂ : ℝ) ^ (8 * 97) := by
      have h' := pow_lt_pow_left₀ hB3_r (Nat.cast_nonneg _) (by decide : 97 ≠ 0)
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul] at h'; exact h'
    have h2 : (B : ℝ) ^ (3 * 97) < ((q₂ : ℝ) ^ (8 * 97 / 3 + 1)) ^ 3 := by
      have hle : (q₂ : ℝ) ^ (8 * 97) ≤ (q₂ : ℝ) ^ ((8 * 97 / 3 + 1) * 3) :=
        pow_le_pow_right₀ (by exact_mod_cast hq₂_p.one_le) (by decide)
      rw [← pow_mul]; exact lt_of_lt_of_le h1 hle
    rw [show (B : ℝ) ^ (3 * 97) = ((B : ℝ) ^ 97) ^ 3 by ring] at h2
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h2
  have hq2_96 : (q₂ : ℝ) ^ 288 < M₉₆ ^ 96 * (q₂ : ℝ) ^ 259 := by
    have h1 : ((q₂ ^ 3 : ℕ) : ℝ) ^ 96 < M₉₆ ^ 96 * (B : ℝ) ^ 97 :=
      lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hK96_pos.le (le_max_left _ _) 96) (by positivity))
    have h2 := lt_trans h1 (mul_lt_mul_of_pos_left hB_pow (by positivity))
    simpa only [Nat.cast_pow, ← pow_mul, show 3 * 96 = 288 by decide,
      show 8 * 97 / 3 + 1 = 259 by decide] using h2
  have hq2_29 : (q₂ : ℝ) ^ 29 < M₉₆ ^ 96 := by
    have hL : (q₂ : ℝ) ^ 288 = (q₂ : ℝ) ^ 29 * (q₂ : ℝ) ^ 259 := by ring
    rw [hL] at hq2_96
    exact lt_of_mul_lt_mul_right hq2_96 (by positivity)
  have hq12_sq : ((q₁ * q₂ : ℕ) : ℝ) < (q₂ : ℝ) ^ 2 := by
    have h1 : q₁ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hq₁₂ hq₂_p.pos
    exact_mod_cast h1
  have hq12_29 : ((q₁ * q₂ : ℕ) : ℝ) ^ 29 < M₉₆ ^ (2 * 96) := by
    have h1 := pow_lt_pow_left₀ hq12_sq (Nat.cast_nonneg _) (by decide : 29 ≠ 0)
    have h2 := pow_lt_pow_left₀ hq2_29 (by positivity) (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_comm 2 29, pow_mul] at h1
    rw [← pow_mul M₉₆ 96 2, show 96 * 2 = 2 * 96 by decide] at h2
    exact lt_trans h1 h2
  exact lt_pow_of_pow_lt_pow_mul_e34 hM96_1 (by decide) hq12_29 (by decide)

/-- **[Bloc 3 — Thm 2 (`A3.1–A3.4` — compression raffinée `e₀ = 3` pour TOUT `g ≥ 1`)]** :
Sous `EffectiveABCConjectureStmt K`, dans `ω(d) = 3, q₀ = q_max, e₀ = 3` (sans `g ∣ 7`) :
- `5 ≤ e₂`: `(radical P.index : ℝ) < M₉₆ ^ 492 ∧ (radical P.index : ℝ) < M₄₈₀ ^ 56` ;
- `e₂ = 4 ∧ (e₁ = 1 ∨ 5 ≤ e₁)`: `(radical P.index : ℝ) < M₄₈₀ ^ 141` ;
- `e₂ = 3 ∧ 7 ≤ e₁`: `(radical P.index : ℝ) < M₄₈₀ ^ 745` ;
- `e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2))`: `(radical P.index : ℝ) < M₉₆ ^ 48`. -/
theorem alpha_one_omega_three_e0_three_any_g_refined_compression_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3) :
    let e₁ := P.m.factorization q₁
    let e₂ := P.m.factorization q₂
    let M₉₆ : ℝ := max (K (1 / 96)) 1
    let M₄₈₀ : ℝ := max (K (1 / 480)) 1
    (5 ≤ e₂ → (radical P.index : ℝ) < M₉₆ ^ 492 ∧ (radical P.index : ℝ) < M₄₈₀ ^ 56) ∧
    (e₂ = 4 ∧ (e₁ = 1 ∨ 5 ≤ e₁) → (radical P.index : ℝ) < M₄₈₀ ^ 141) ∧
    (e₂ = 3 ∧ 7 ≤ e₁ → (radical P.index : ℝ) < M₄₈₀ ^ 745) ∧
    (e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2)) → (radical P.index : ℝ) < M₉₆ ^ 48) := by
  intro e₁ e₂ M₉₆ M₄₈₀
  have hd_pos : 0 < P.index := index_pos_e34 P
  have hd_odd := index_odd_e34 hodd P
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_e34 hodd P hα1 hq₀ hp_dvd
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_o : Odd q₁ := odd_of_dvd_odd_e34 hd_odd (Nat.dvd_of_mem_primeFactors hq₁_d)
  have hq₂_o : Odd q₂ := odd_of_dvd_odd_e34 hd_odd (Nat.dvd_of_mem_primeFactors hq₂_d)
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_o; omega
  have hq₂_ge3 : 3 ≤ q₂ := by have := hq₂_p.two_le; have := Nat.odd_iff.mp hq₂_o; omega
  obtain ⟨hq₁_m, he₁_pos⟩ := prime_dvd_m_of_dvd_index_e34 P hq₁_d
  obtain ⟨hq₂_m, he₂_pos⟩ := prime_dvd_m_of_dvd_index_e34 P hq₂_d
  have hσ₁_dvd_d : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_e34 hodd hperf P hα1 hq₀ hp_dvd hq₁_m (by omega)
  have hσ₂_dvd_d : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_e34 hodd hperf P hα1 hq₀ hp_dvd hq₂_m (by omega)
  have hsupp₁ : ∀ r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors, r ∣ q₂ * q₀ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₁_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exfalso
      exact hr_p.not_dvd_one
        (by rw [← (coprime_prime_sigma_one_prime_pow hq₁_p (2 * e₁)).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hsupp₂ : ∀ r ∈ (σ 1 (q₂ ^ (2 * e₂))).primeFactors, r ∣ q₁ * q₀ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₂_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exfalso
      exact hr_p.not_dvd_one
        (by rw [← (coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_left _ _
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  have hrad_r_eq : (radical P.index : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) * (q₀ : ℝ) := by
    rw [hrad_eq, Nat.cast_mul]
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hM96_1 : (1 : ℝ) ≤ M₉₆ := le_max_right _ _
  have hM480_1 : (1 : ℝ) ≤ M₄₈₀ := le_max_right _ _
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK480_pos : 0 < K (1 / 480) := (hABC (1 / 480) (by norm_num)).1
  have hq0_96 : (q₀ : ℝ) ^ (96 - 20) < M₉₆ ^ (3 * 96) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (96 + 1)) := by
    simpa only [Nat.cast_ofNat] using e0_three_elim_g_pow_e34 K hABC hodd hperf P hα1 hq₁₂ hq₂₀
      hpf_d hq₀ hp_dvd he3 96 (by decide)
  have hq0_480 : (q₀ : ℝ) ^ (480 - 20) < M₄₈₀ ^ (3 * 480) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (480 + 1)) := by
    simpa only [Nat.cast_ofNat] using e0_three_elim_g_pow_e34 K hABC hodd hperf P hα1 hq₁₂ hq₂₀
      hpf_d hq₀ hp_dvd he3 480 (by decide)
  have hA3_1 : 5 ≤ e₂ → (radical P.index : ℝ) < M₉₆ ^ 492 ∧ (radical P.index : ℝ) < M₄₈₀ ^ 56 := by
    intro he2_5
    have hcore : ∀ (N E : ℕ) (M : ℝ), 21 ≤ N → M = max (K (1 / (N : ℝ))) 1 →
        (q₀ : ℝ) ^ (N - 20) < M ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1)) →
        0 < (N - 20) * (8 * N - 3) - 3 * (N + 1) * (2 * (N + 1)) →
        (2 * N) * ((N - 20) * (8 * N - 3) - 3 * (N + 1) * (2 * (N + 1))) +
            ((8 * N - 3) + 2 * (N + 1)) * (3 * N * (8 * N - 3) + 3 * (N + 1) * (2 * N)) ≤
          E * ((8 * N - 3) * ((N - 20) * (8 * N - 3) - 3 * (N + 1) * (2 * (N + 1)))) →
        (radical P.index : ℝ) < M ^ E := by
      intro N E M hN21 hM_eq hq0_bd hDelta_pos hE_ineq
      have hN_pos : 0 < N := by omega
      have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN_pos)
      have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
      have hM1 : (1 : ℝ) ≤ M := hM_eq ▸ le_max_right _ _
      have hKM : K (1 / (N : ℝ)) ≤ M := hM_eq ▸ le_max_left _ _
      have hq2_abc := abc_sigma_pow_pair_e34 K hABC N hq₂_p hq₂_ge3 hq₁_p hq₀_p
        (by omega : 1 ≤ e₂) (by omega : 2 ≤ N) hsupp₂
      have hq2_pow_le : (q₂ : ℝ) ^ (11 * N - 2 * (N + 1)) ≤
          (q₂ : ℝ) ^ ((2 * e₂ + 1) * N - 2 * (N + 1)) := by
        refine pow_le_pow_right₀ (by exact_mod_cast hq₂_p.one_le) ?_
        have hmul : 11 * N ≤ (2 * e₂ + 1) * N := Nat.mul_le_mul_right N (by omega)
        omega
      have hq2_M : (q₂ : ℝ) ^ (11 * N - 2 * (N + 1)) < M ^ N * (q₂ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) := by
        have h1 := lt_of_le_of_lt hq2_pow_le hq2_abc
        have hK_M : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
        have hq1_lt : (q₁ : ℝ) ^ (N + 1) < (q₂ : ℝ) ^ (N + 1) := by
          have : q₁ ^ (N + 1) < q₂ ^ (N + 1) := Nat.pow_lt_pow_left hq₁₂ (by omega)
          exact_mod_cast this
        calc
          (q₂ : ℝ) ^ (11 * N - 2 * (N + 1))
              < K (1 / (N : ℝ)) ^ N * (q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) := h1
          _ ≤ M ^ N * (q₁ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_M (by positivity)) (by positivity)
          _ < M ^ N * (q₂ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq1_lt (by positivity)) (by positivity)
      have hq2_net : (q₂ : ℝ) ^ (8 * N - 3) < M ^ N * (q₀ : ℝ) ^ (N + 1) := by
        have hL : (q₂ : ℝ) ^ (11 * N - 2 * (N + 1)) = (q₂ : ℝ) ^ (8 * N - 3) * (q₂ : ℝ) ^ (N + 1) := by
          rw [← pow_add]; exact congrArg ((q₂ : ℝ) ^ ·) (by omega)
        have hR : M ^ N * (q₂ : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 1) =
            (M ^ N * (q₀ : ℝ) ^ (N + 1)) * (q₂ : ℝ) ^ (N + 1) := by ring
        rw [hL, hR] at hq2_M
        exact lt_of_mul_lt_mul_right hq2_M (by positivity)
      have hq12_D : ((q₁ * q₂ : ℕ) : ℝ) ^ (8 * N - 3) < M ^ (2 * N) * (q₀ : ℝ) ^ (2 * (N + 1)) := by
        have hsq : ((q₁ * q₂ : ℕ) : ℝ) < (q₂ : ℝ) ^ 2 := by
          have : q₁ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hq₁₂ hq₂_p.pos
          exact_mod_cast this
        have h1 := pow_lt_pow_left₀ hsq (Nat.cast_nonneg _) (by omega : 8 * N - 3 ≠ 0)
        have h2 := pow_lt_pow_left₀ hq2_net (by positivity) (by decide : 2 ≠ 0)
        rw [← pow_mul, mul_comm 2 (8 * N - 3)] at h1
        rw [mul_pow, ← pow_mul (q₂ : ℝ) (8 * N - 3) 2, ← pow_mul M N 2,
          ← pow_mul (q₀ : ℝ) (N + 1) 2, mul_comm N 2, mul_comm (N + 1) 2] at h2
        exact lt_trans h1 h2
      exact e0_three_from_q12_pow_e34 hq₀_rpos (Nat.cast_nonneg _) hM1 hrad_r_eq
        hN21 (by omega : 0 < 8 * N - 3) hq0_bd hq12_D hDelta_pos hE_ineq
    exact ⟨hcore 96 492 M₉₆ (by decide) (by simp only [M₉₆, Nat.cast_ofNat]) hq0_96
        (by norm_num) (by norm_num),
      hcore 480 56 M₄₈₀ (by decide) (by simp only [M₄₈₀, Nat.cast_ofNat]) hq0_480
        (by norm_num) (by norm_num)⟩
  have hA3_2 : e₂ = 4 ∧ (e₁ = 1 ∨ 5 ≤ e₁) → (radical P.index : ℝ) < M₄₈₀ ^ 141 := by
    rintro ⟨he2_4, he1_cases⟩
    rcases he1_cases with he1_1 | he1_5
    · have hsupp1_e1 : ∀ r : ℕ, r.Prime → r ∣ q₁ ^ 2 + q₁ + 1 → r = q₂ ∨ r = q₀ := by
        intro r hrp hrd
        have hσ1 : σ 1 (q₁ ^ (2 * e₁)) = q₁ ^ 2 + q₁ + 1 := by
          rw [he1_1, mul_one]; exact (t5_cubic_eisenstein_descent hq₁_p).1
        have hr_mem : r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrp, hσ1.symm ▸ hrd, (sigma_prime_pow_pos_e34 hq₁_p _).ne'⟩
        rcases hrp.dvd_mul.mp (hsupp₁ r hr_mem) with h2 | h0
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp hq₂_p).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp hq₀_p).mp h0)
      rcases (e0_four_case_b_e11_impossible_e34 hq₁_p hq₁_o hq₂_p hq₀_p hq₁₂ hq₂₀ hsupp1_e1).1 with
        hq2_eq | hq0_eq
      · have hq1_sq : q₁ ^ 2 < q₂ := by rw [← hq2_eq]; omega
        have hq2_abc := abc_sigma_pow_pair_e34 K hABC 480 hq₂_p hq₂_ge3 hq₁_p hq₀_p
          (by omega : 1 ≤ e₂) (by decide : 2 ≤ 480) hsupp₂
        have hq2_pow : (q₂ : ℝ) ^ 3358 < M₄₈₀ ^ 480 * (q₁ : ℝ) ^ 481 * (q₀ : ℝ) ^ 481 := by
          have h1 : (q₂ : ℝ) ^ 3358 ≤ (q₂ : ℝ) ^ ((2 * e₂ + 1) * 480 - 2 * (480 + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast hq₂_p.one_le) (by rw [he2_4])
          have hK_M : K (1 / 480) ^ 480 ≤ M₄₈₀ ^ 480 := pow_le_pow_left₀ hK480_pos.le (le_max_left _ _) 480
          have h2 : K (1 / 480) ^ 480 * (q₁ : ℝ) ^ 481 * (q₀ : ℝ) ^ 481 ≤
              M₄₈₀ ^ 480 * (q₁ : ℝ) ^ 481 * (q₀ : ℝ) ^ 481 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_M (by positivity)) (by positivity)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by simpa only [Nat.cast_ofNat] using hq2_abc) h2)
        have hq2_net : (q₂ : ℝ) ^ 6235 < M₄₈₀ ^ 960 * (q₀ : ℝ) ^ 962 := by
          have hsq := pow_lt_pow_left₀ hq2_pow (by positivity) (by decide : 2 ≠ 0)
          have hq1_lt : (q₁ : ℝ) ^ 962 < (q₂ : ℝ) ^ 481 := by
            have hq1_sq_r : (q₁ : ℝ) ^ 2 < (q₂ : ℝ) := by exact_mod_cast hq1_sq
            have h1 := pow_lt_pow_left₀ hq1_sq_r (by positivity) (by decide : 481 ≠ 0)
            rw [← pow_mul] at h1
            rwa [show 2 * 481 = 962 by decide] at h1
          have hR : (M₄₈₀ ^ 480 * (q₁ : ℝ) ^ 481 * (q₀ : ℝ) ^ 481) ^ 2 <
              M₄₈₀ ^ 960 * (q₂ : ℝ) ^ 481 * (q₀ : ℝ) ^ 962 := by
            rw [show (M₄₈₀ ^ 480 * (q₁ : ℝ) ^ 481 * (q₀ : ℝ) ^ 481) ^ 2 =
                M₄₈₀ ^ 960 * (q₁ : ℝ) ^ 962 * (q₀ : ℝ) ^ 962 by ring]
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq1_lt (by positivity)) (by positivity)
          have hlt := lt_trans hsq hR
          rw [show ((q₂ : ℝ) ^ 3358) ^ 2 = (q₂ : ℝ) ^ 6235 * (q₂ : ℝ) ^ 481 by ring,
            show M₄₈₀ ^ 960 * (q₂ : ℝ) ^ 481 * (q₀ : ℝ) ^ 962 =
              (M₄₈₀ ^ 960 * (q₀ : ℝ) ^ 962) * (q₂ : ℝ) ^ 481 by ring] at hlt
          exact lt_of_mul_lt_mul_right hlt (by positivity)
        have hq12_D : ((q₁ * q₂ : ℕ) : ℝ) ^ 12470 < M₄₈₀ ^ 2880 * (q₀ : ℝ) ^ 2886 := by
          have hsq : ((q₁ * q₂ : ℕ) : ℝ) ^ 2 < (q₂ : ℝ) ^ 3 := by
            have h1 : (q₁ * q₂) ^ 2 < q₂ ^ 3 := by
              calc
                (q₁ * q₂) ^ 2 = q₁ ^ 2 * q₂ ^ 2 := by ring
                _ < q₂ * q₂ ^ 2 := Nat.mul_lt_mul_of_pos_right hq1_sq (pow_pos hq₂_p.pos 2)
                _ = q₂ ^ 3 := by ring
            exact_mod_cast h1
          have h1 := pow_lt_pow_left₀ hsq (by positivity) (by decide : 6235 ≠ 0)
          have h2 := pow_lt_pow_left₀ hq2_net (by positivity) (by decide : 3 ≠ 0)
          rw [← pow_mul, show 2 * 6235 = 12470 by decide] at h1
          rw [← pow_mul, show 3 * 6235 = 6235 * 3 by decide] at h1
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            show 960 * 3 = 2880 by decide, show 962 * 3 = 2886 by decide] at h2
          exact lt_trans h1 h2
        exact e0_three_from_q12_pow_e34 hq₀_rpos (Nat.cast_nonneg _) hM480_1 hrad_r_eq
          (by decide : 21 ≤ 480) (by decide : 0 < 12470) hq0_480 hq12_D (by norm_num) (by norm_num)
      · have h3 : (radical P.index : ℝ) < M₄₈₀ ^ 3 := by
          simpa only [Nat.cast_ofNat] using
            phi3_q1_e2_ge_three_core_e34 K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
              hq0_eq.symm (by dsimp only [e₂] at he2_4; rw [he2_4]; decide)
              (le_refl 3) (by decide : 2 ≤ 480) (by decide) (by decide)
        exact lt_of_lt_of_le h3 (pow_le_pow_right₀ hM480_1 (by decide : 3 ≤ 141))
    · have h2x2 := sigma_2x2_q12_pow_e34 K hABC hq₁_p hq₁_ge3 hq₂_p hq₂_ge3 hq₀_p hsupp₁ hsupp₂
        he1_5 (by rw [he2_4]) (by decide : 1 ≤ 5) (by decide : 1 ≤ 4) (by decide : 2 ≤ 480)
        (by decide) (by decide)
      dsimp only at h2x2
      norm_num only at h2x2
      exact e0_three_from_q12_pow_e34 hq₀_rpos (Nat.cast_nonneg _) hM480_1 hrad_r_eq
        (by decide : 21 ≤ 480) (by norm_num) hq0_480 h2x2 (by norm_num) (by norm_num)
  have hA3_3 : e₂ = 3 ∧ 7 ≤ e₁ → (radical P.index : ℝ) < M₄₈₀ ^ 745 := by
    rintro ⟨he2_3, he1_7⟩
    have h2x2 := sigma_2x2_q12_pow_e34 K hABC hq₁_p hq₁_ge3 hq₂_p hq₂_ge3 hq₀_p hsupp₁ hsupp₂
      he1_7 (by rw [he2_3]) (by decide : 1 ≤ 7) (by decide : 1 ≤ 3) (by decide : 2 ≤ 480)
      (by decide) (by decide)
    dsimp only at h2x2
    norm_num only at h2x2
    exact e0_three_from_q12_pow_e34 hq₀_rpos (Nat.cast_nonneg _) hM480_1 hrad_r_eq
      (by decide : 21 ≤ 480) (by norm_num) hq0_480 h2x2 (by norm_num) (by norm_num)
  have hA3_4 : e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2)) → (radical P.index : ℝ) < M₉₆ ^ 48 := by
    rintro ⟨he2_1, hndvd_q0⟩
    have hsupp₂_sq : ∀ r ∈ (σ 1 (q₂ ^ 2)).primeFactors, r ∣ q₁ * q₀ := by
      simpa only [he2_1, mul_one] using hsupp₂
    have hq12_lt := nl_q1_q2_lt_M96_pow9_e34 K hABC hq₁_p hq₂_p hq₂_ge3 hq₀_p hq₁₂
      hsupp₂_sq hndvd_q0
    have hq12_pow1 : ((q₁ * q₂ : ℕ) : ℝ) ^ 1 < M₉₆ ^ 9 * (q₀ : ℝ) ^ 0 := by
      simpa only [pow_one, pow_zero, mul_one] using hq12_lt
    exact e0_three_from_q12_pow_e34 hq₀_rpos (Nat.cast_nonneg _) hM96_1 hrad_r_eq
      (by decide : 21 ≤ 96) (by decide : 0 < 1) hq0_96 hq12_pow1 (by decide) (by decide)
  exact ⟨hA3_1, hA3_2, hA3_3, hA3_4⟩

/-! ### Bloc 4 — Prédicat `IsLockCOmegaThreeCapturedV3`, Enveloppe, Finitude 4-variantes & Anti-*spoof* -/

private theorem exists_effective_abc_of_abc_e34 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-- **[Bloc 4 — Prédicat élargi `T13b` (`IsLockCOmegaThreeCapturedV3`)]** :
Étend strictement `IsLockCOmegaThreeCapturedV2` (`T12`) sur `P.α = 1 ∧ omega P.index = 3` en
incorporant toutes les strates Volet A (zéro `Poly = 0`) prouvées dans les Blocs 1–3 :
- `e₀ = 3, g_unram = 1` (`g ∣ 2 * e₀ + 1`) ;
- `e₀ = 4` Cas A (`P.p ∣ Φ₃(q₀)`) et Cas B (`c₁ = 0 ∨ c₂ = 0 ∨ e₁ = 1 ∨ (3 ≤ e₁, 2 ≤ e₂) ∨ (2 ≤ e₁, 3 ≤ e₂) ∨ (e₂ = 1, ¬(q₀ ∣ σ(q₂²)))`) ;
- `q₀ = Φ₃(q₁) ∧ 3 ≤ e₂` (tout `e₀, g`) ;
- `e₀ = 3` (tout `g ≥ 1`) : `5 ≤ e₂`, `e₂ = 4 ∧ (e₁ = 1 ∨ 5 ≤ e₁)`, `e₂ = 3 ∧ 7 ≤ e₁`, `e₂ = 1 ∧ ¬(q₀ ∣ σ(q₂²))`. -/
@[expose] def IsLockCOmegaThreeCapturedV3 {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  IsLockCOmegaThreeCapturedV2 P q₀ ∨
  (P.α = 1 ∧ omega P.index = 3 ∧
    q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
    ∃ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂, q₀} ∧ q₁ < q₂ ∧ q₂ < q₀ ∧
      let e₀ := P.m.factorization q₀
      let e₁ := P.m.factorization q₁
      let e₂ := P.m.factorization q₂
      ((e₀ = 3 ∧ eulerGeneratorCofactor P q₀ ∣ 2 * e₀ + 1) ∨
       (e₀ = 4 ∧
         (P.p ∣ q₀ ^ 2 + q₀ + 1 ∨
           (¬ (P.p ∣ q₀ ^ 2 + q₀ + 1) ∧
             ((q₀ ^ 2 + q₀ + 1).factorization q₁ = 0 ∨
              (q₀ ^ 2 + q₀ + 1).factorization q₂ = 0 ∨
              e₁ = 1 ∨
              (3 ≤ e₁ ∧ 2 ≤ e₂) ∨
              (2 ≤ e₁ ∧ 3 ≤ e₂) ∨
              (e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2))))))) ∨
       (q₀ = q₁ ^ 2 + q₁ + 1 ∧ 3 ≤ e₂) ∨
       (e₀ = 3 ∧
         (5 ≤ e₂ ∨
          (e₂ = 4 ∧ (e₁ = 1 ∨ 5 ≤ e₁)) ∨
          (e₂ = 3 ∧ 7 ≤ e₁) ∨
          (e₂ = 1 ∧ ¬ (q₀ ∣ σ 1 (q₂ ^ 2)))))))

/-- **[Bloc 4 — Thm 1 : Enveloppe explicite unifiée `rad(d)` sur `IsLockCOmegaThreeCapturedV3`]** :
Pour tous `M₀, M₉₆, M₄₈₀` vérifiant `K (1 / 24) < M₀`, `max (K (1 / 96)) 1 ≤ M₉₆` et
`max (K (1 / 480)) 1 ≤ M₄₈₀`, tout nombre parfait impair satisfaisant `IsLockCOmegaThreeCapturedV3 P q₀`
vérifie `radical P.index < max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745)`. -/
theorem lock_c_omega_three_captured_v3_explicit_rad_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ M₉₆ M₄₈₀ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q₀ : ℕ) (hcap : IsLockCOmegaThreeCapturedV3 P q₀) :
    radical P.index < max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) := by
  have hK24_pos := (hABC (1 / 24) (by norm_num)).1
  have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans hK24_pos hM₀)
  have hM0_r1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hM0_max : max (K (1 / 24)) 1 ≤ (M₀ : ℝ) := max_le hM₀.le hM0_r1
  have hM96_ge1 : (1 : ℝ) ≤ (M₉₆ : ℝ) := le_trans (le_max_right _ _) hM₉₆
  have hM480_ge1 : (1 : ℝ) ≤ (M₄₈₀ : ℝ) := le_trans (le_max_right _ _) hM₄₈₀
  have hof_M0 : ∀ E : ℕ, E ≤ 17 → (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ E →
      radical P.index < max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) := by
    intro E hE17 hrad
    have h1 : (radical P.index : ℝ) < (M₀ : ℝ) ^ 17 := by
      calc
        (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ E := hrad
        _ ≤ (M₀ : ℝ) ^ E := pow_le_pow_left₀ (by positivity) hM0_max E
        _ ≤ (M₀ : ℝ) ^ 17 := pow_le_pow_right₀ hM0_r1 hE17
    have hnat : radical P.index < M₀ ^ 17 :=
      (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_pow]; exact h1)
    have hle : M₀ ^ 17 ≤ 9 ^ 21 * M₀ ^ 17 :=
      Nat.le_mul_of_pos_left _ (by norm_num)
    exact lt_of_lt_of_le (lt_of_lt_of_le hnat hle) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hof_M96 : ∀ E : ℕ, E ≤ 169 → (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ E →
      radical P.index < max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) := by
    intro E hE169 hrad
    have h1 : (radical P.index : ℝ) < (M₉₆ : ℝ) ^ 169 := by
      calc
        (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ E := hrad
        _ ≤ (M₉₆ : ℝ) ^ E := pow_le_pow_left₀ (by positivity) hM₉₆ E
        _ ≤ (M₉₆ : ℝ) ^ 169 := pow_le_pow_right₀ hM96_ge1 hE169
    have hnat : radical P.index < M₉₆ ^ 169 :=
      (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_pow]; exact h1)
    exact lt_of_lt_of_le hnat (le_trans (le_max_right _ _) (le_max_left _ _))
  have hof_M480 : ∀ E : ℕ, E ≤ 745 → (radical P.index : ℝ) < (max (K (1 / 480)) 1) ^ E →
      radical P.index < max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) := by
    intro E hE745 hrad
    have h1 : (radical P.index : ℝ) < (M₄₈₀ : ℝ) ^ 745 := by
      calc
        (radical P.index : ℝ) < (max (K (1 / 480)) 1) ^ E := hrad
        _ ≤ (M₄₈₀ : ℝ) ^ E := pow_le_pow_left₀ (by positivity) hM₄₈₀ E
        _ ≤ (M₄₈₀ : ℝ) ^ 745 := pow_le_pow_right₀ hM480_ge1 hE745
    have hnat : radical P.index < M₄₈₀ ^ 745 :=
      (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_pow]; exact h1)
    exact lt_of_lt_of_le hnat (le_max_right _ _)
  rcases hcap with hV2 | ⟨hα1, hω3, hq₀, hp_dvd, q₁, q₂, hpf_d, hq₁₂, hq₂₀, hcases⟩
  · exact lt_of_lt_of_le (lock_c_omega_three_captured_v2_explicit_rad_bound K hABC
      M₀ M₉₆ hM₀ hM₉₆ n hodd hperf P q₀ hV2) (le_max_left _ _)
  · rcases hcases with ⟨he3, hg_dvd⟩ | ⟨he4, hcas⟩ | ⟨hq0_phi3, he2_3⟩ | ⟨he3, ha3⟩
    · exact hof_M96 36 (by decide) (alpha_one_omega_three_e0_three_g_unram_one_complete_abc
        K hABC n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg_dvd)
    · rcases hcas with hp_phi3 | ⟨hnp_phi3, hb_cases⟩
      · have hq0_max : ∀ q ∈ P.index.primeFactors, q ≤ q₀ := by
          intro q hq
          rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> omega
        exact hof_M0 2 (by decide) ((alpha_one_e0_four_case_a_parametric_abc K hABC
          n 3 hodd hperf P hα1 hω3 q₀ hq₀ he4 hp_phi3 hq0_max).2.2.2.2 rfl)
      · have hjoint := alpha_one_omega_three_e0_four_case_b_joint_dvd n hodd hperf P hα1
          q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he4 hnp_phi3
        dsimp only at hjoint
        have hb := alpha_one_omega_three_e0_four_case_b_abc_bounds K hABC n hodd hperf P hα1
          q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he4 hnp_phi3
        dsimp only at hb
        rcases hb_cases with hc1_0 | hc2_0 | he1_1 | h32 | h23 | hnl
        · exact hof_M0 14 (by decide) (hb.1 (Or.inl hc1_0))
        · exact hof_M0 14 (by decide) (hb.1 (Or.inr hc2_0))
        · have he2_ge1 : 1 ≤ P.m.factorization q₂ := hjoint.2.2.2.1
          rcases (by omega : P.m.factorization q₂ = 1 ∨ 2 ≤ P.m.factorization q₂) with he2_1 | he2_2
          · exact False.elim (hb.2.1 ⟨he1_1, he2_1⟩)
          · exact hof_M0 14 (by decide) (hb.2.2.1 ⟨he1_1, he2_2⟩).1
        · exact hof_M96 22 (by decide) (hb.2.2.2.1 (Or.inl h32)).2
        · exact hof_M96 22 (by decide) (hb.2.2.2.1 (Or.inr h23)).2
        · exact hof_M96 21 (by decide) (hb.2.2.2.2 hnl)
    · exact hof_M0 5 (by decide) (alpha_one_omega_three_q0_eq_phi3_q1_e2_ge_three_abc K hABC
        n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd hq0_phi3 he2_3).1
    · have ha3_bd := alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC
        n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3
      dsimp only at ha3_bd
      rcases ha3 with he2_5 | he2_4 | he2_3 | hnl
      · exact hof_M480 56 (by decide) (ha3_bd.1 he2_5).2
      · exact hof_M480 141 (by decide) (ha3_bd.2.1 he2_4)
      · exact hof_M480 745 (by decide) (ha3_bd.2.2.1 he2_3)
      · exact hof_M96 48 (by decide) (ha3_bd.2.2.2 hnl)

/-- **[Bloc 4 — Thm 2 : Finitude 4-variantes *abc* de toutes les strates `T13b`]** :
L'union de `IsLockCOmegaThreeCapturedV3` et des familles paramétriques `T12.1` (`k + 1 ≤ 2 e_max`),
`T12.3` (`3 k + 3 ≤ 2 e₀`, tout `g ≥ 1`), et `e₀ = 4` Cas A (`k ≤ 5, q₀ = q_max, P.p ∣ Φ₃(q₀)`)
pour `ω(d) ≤ K_d` est finie sous `EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC`. -/
theorem lock_c_e0_three_four_captured_v3_finite_of_abc (K_d : ℕ) :
    let CapturedV3 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        (∃ q₀ : ℕ, IsLockCOmegaThreeCapturedV3 P q₀) ∨
        (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            ((∃ q_max ∈ P.index.primeFactors,
                (∀ q ∈ P.index.primeFactors, q ≤ q_max) ∧
                q_max ≠ q₀ ∧ omega P.index + 1 ≤ 2 * P.m.factorization q_max) ∨
             ((∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
                3 * omega P.index + 3 ≤ 2 * P.m.factorization q₀) ∨
             (omega P.index ≤ 5 ∧ P.m.factorization q₀ = 4 ∧
                (∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧ P.p ∣ q₀ ^ 2 + q₀ + 1)))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV3.Finite) ∧
    (ABCConjectureStmt → CapturedV3.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedV3.Finite) ∧
    (BakerExplicitABCStmt → CapturedV3.Finite) := by
  intro CapturedV3
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV3.Finite := by
    intro K hABC
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
    obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
    obtain ⟨M₄₈₀, hM₄₈₀⟩ := exists_nat_gt (max (K (1 / 480)) 1)
    let fR : ℕ → ℕ := fun k ↦
      max (Nat.ceil (K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (k * (2 * k + 4))) + 1)
          (Nat.ceil (K (1 / ((9 * k + 12 : ℕ) : ℝ)) ^ (3 * k * (9 * k + 12))) + 1)
    set R_param : ℕ := (Finset.Icc 2 K_d).sup fR
    set R_caseA : ℕ := Nat.ceil (K (1 / 24) ^ 24) + 1
    set R_all : ℕ := max (max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745)) (max R_param R_caseA)
    obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R_all 1 : ℝ) ^ 7)
    set B₁ : ℕ := max B₁₀ 1
    obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R_all 1 : ℝ) ^ 35)
    set B_p : ℕ := max B_p₀ 1
    obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R_all 1 : ℕ) : ℝ) ^ 7)
    set B₂ : ℕ := max B₂₀ 1
    set B_fin : ℕ := max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1
    refine (Set.finite_lt_nat B_fin).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    have hrad_le : radical P.index ≤ R_all := by
      rcases hcap with ⟨q₀, hV3⟩ | ⟨hα1, hω2, hωK, q₀, hq₀, hp_dvd, hbranch⟩
      · exact le_trans (le_of_lt (lock_c_omega_three_captured_v3_explicit_rad_bound
          K hABC M₀ M₉₆ M₄₈₀ hM₀ hM₉₆.le hM₄₈₀.le n hodd hperf P q₀ hV3)) (le_max_left _ _)
      · set k : ℕ := omega P.index
        have hk_mem : k ∈ Finset.Icc 2 K_d := Finset.mem_Icc.mpr ⟨hω2, hωK⟩
        have hfR_le : fR k ≤ R_param := Finset.le_sup hk_mem
        rcases hbranch with ⟨q_max, hqm_d, hqm_max, hqm_ne, he_m⟩ | ⟨hq₀_max, he_g⟩ |
            ⟨hk5, he4, hq₀_max, hp_phi3⟩
        · have h := (alpha_one_non_max_prime_large_exp_effective_abc K hABC
            n k hodd hperf P hα1 hω2 rfl q₀ hq₀ hp_dvd q_max hqm_d hqm_max hqm_ne he_m).1.2
          have hrad1 : (radical P.index : ℝ) ≤ (radical P.index : ℝ) ^ (k + 3) := by
            simpa only [pow_one] using pow_le_pow_right₀
              (Nat.one_le_cast.mpr (radical_pos_e34 P.index)) (by omega : 1 ≤ k + 3)
          have hlt := lt_of_le_of_lt hrad1 h
          have hle_ceil : radical P.index ≤ Nat.ceil (K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (k * (2 * k + 4))) :=
            Nat.cast_le.mp (le_trans hlt.le (Nat.le_ceil _))
          have hle_fR : radical P.index ≤ fR k :=
            le_trans (le_trans hle_ceil (Nat.le_succ _)) (le_max_left _ _)
          exact le_trans (le_trans hle_fR hfR_le) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have h := (alpha_one_parametric_k_any_g_abc K hABC
            n k hodd hperf P hα1 hω2 rfl q₀ hq₀ hp_dvd hq₀_max he_g).2
          have hle_ceil : radical P.index ≤ Nat.ceil (K (1 / ((9 * k + 12 : ℕ) : ℝ)) ^ (3 * k * (9 * k + 12))) :=
            Nat.cast_le.mp (le_trans h.le (Nat.le_ceil _))
          have hle_fR : radical P.index ≤ fR k :=
            le_trans (le_trans hle_ceil (Nat.le_succ _)) (le_max_right _ _)
          exact le_trans (le_trans hle_fR hfR_le) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hq0_lt := (alpha_one_e0_four_case_a_parametric_abc K hABC
            n k hodd hperf P hα1 rfl q₀ hq₀ he4 hp_phi3 hq₀_max).2.2.2.1 hk5
          have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
          have hrad_le_qk : radical P.index ≤ q₀ ^ k := by
            unfold radical
            calc
              ∏ q ∈ P.index.primeFactors, q ≤ ∏ _q ∈ P.index.primeFactors, q₀ :=
                Finset.prod_le_prod fun q hq ↦ hq₀_max q hq
              _ = q₀ ^ P.index.primeFactors.card := Finset.prod_const q₀
              _ = q₀ ^ k := rfl
          have hrad_le_q16 : radical P.index ≤ q₀ ^ (216 - 25 * (k + 3)) :=
            le_trans hrad_le_qk (Nat.pow_le_pow_right hq₀_p.one_le (by omega))
          have hrad_lt : (radical P.index : ℝ) < K (1 / 24) ^ 24 :=
            lt_of_le_of_lt (by exact_mod_cast hrad_le_q16) hq0_lt
          have hle_ceil : radical P.index ≤ Nat.ceil (K (1 / 24) ^ 24) :=
            Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
          exact le_trans (le_trans hle_ceil (Nat.le_succ _))
            (le_trans (le_max_right _ _) (le_max_right _ _))
    have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R_all B₁ B_p B₂
      (le_max_right _ _)
      (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
      (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
      (le_max_right _ _)
      (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
      n hodd hperf P hrad_le
    exact lt_of_le_of_lt hle (Nat.lt_succ_self _)
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_e34 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Bloc 4 — Thm 3 : Filtre anti-*spoof* & témoins `T13b` (`100 % ℕ`)]** :
Certifie symboliquement le témoin `1 + 2 * 3 ^ 7 = 5 ^ 4 * 7` (`7 < K (1 / 5)`, `10 < K (1 / 8)`)
et `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`, `22021` composé avec fuites `19, 61` hors `819`). -/
theorem descartesSpoof_and_e0_three_four_filter :
    (1 + 2 * 3 ^ 7 = 5 ^ 4 * 7 ∧ 7 ^ 5 * 210 ^ 6 ≤ 4375 ^ 5 ∧ 10 ^ 8 * 210 ^ 9 ≤ 4375 ^ 8) ∧
    (198585576189 = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021 ∧
      19 ∣ 22021 ∧ 61 ∣ 13 ^ 2 + 13 + 1 ∧ ¬ (19 ∣ 819) ∧ ¬ (61 ∣ 819)) := by
  refine ⟨⟨by decide, by norm_num, by norm_num⟩,
    ⟨by norm_num, ?_, ⟨19 * 61, by norm_num⟩, ⟨3, by norm_num⟩, by decide, by decide⟩⟩
  intro hprime
  have h19 : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
  rcases hprime.eq_one_or_self_of_dvd 19 h19 with h | h <;> omega

end Strategy.Proofs
