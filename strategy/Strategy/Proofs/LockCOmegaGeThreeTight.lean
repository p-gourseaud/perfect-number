module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCOmegaGeThreeDeep
public import Strategy.Proofs.EisensteinDescent
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou C (`P.α = 1`, `3 ≤ ω(d)`) — Fermetures profondes `T12` sous `EffectiveABC` seul

Formalisation intégrale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`,
zéro `instance` [`IMP-06`], zéro hypersurface exceptionnelle `Poly = 0`) des percées **T12** :

- **Bloc 1 (`T12.1` — Générateur non-maximal `q₀ < q_max`)** :
  - `alpha_one_non_max_prime_large_exp_effective_abc` : pour tout `ω(d) = k ≥ 2` et `q_max = max(d.pf)`
    distinct de `q₀` vérifiant `k + 1 ≤ 2 * e_max`, borne explicite sur `q_max` et `radical P.index`
    à `ε = 1 / (2 * k + 4)` ; spécialisation **`k = 3, 2 ≤ e_max`** à `ε = 1 / 24` :
    **`(q_max : ℝ) ^ 5 < K (1 / 24) ^ 6`** et **`radical P.index < M₀ ^ 4`** ;
  - `alpha_one_omega_three_non_max_e_max_one_eisenstein` : descente d'Eisenstein sur
    `σ 1 (q_max ^ 2) = q_max ^ 2 + q_max + 1` dans le mur résiduel `e_max = 1`.
- **Bloc 2 (`T12.2` — Compression des petits premiers & `e₀ = 3, g = 1`)** :
  - `alpha_one_omega_three_small_primes_compression` : pour `d.primeFactors = {q₁, q₂, q₀}`
    (`q₁ < q₂ < q₀`) et tout `28 ≤ N` (`M := max (K (1 / N)) 1`), dichotomie exhaustive des 5 cas :
    soit Nagell–Ljunggren (`(q₁ * q₂ : ℝ) < M ^ 9`), soit compression fine
    **`(q₁ * q₂ : ℝ) < M ^ 2 * (q₀ : ℝ) ^ ((3 : ℝ) / 2)`** ;
  - `alpha_one_omega_three_e0_three_g1_complete_abc` : ferme **100 % de `ω(d) = 3, q₀ = q_max, e₀ = 3, g = 1`**
    (à `N = 28` et à `N = 96` : `radical P.index < M₉₆ ^ 36`), éliminant les 5 clauses résiduelles
    de `IsLockCOmegaThreeCaptured`.
- **Bloc 3 (`T12.3` — Élimination universelle de `g`, y compris `1 < g_unram`)** :
  - `alpha_one_universal_two_eq_abc_elim_g` : lemme maître 2-équations **valide pour tout `ω(d) ≥ 2`,
    tout `q₀ ∈ P.m.primeFactors` (même `q₀ < q_max`), tout `g ≥ 1` (sans `g ∣ 2 e₀ + 1`), et tout `ε > 0`**
    via `G = gcd(q₀^(2e₀+1), g(q₀-1)-1)` (où `G^(-2ε) ≤ 1` joue en notre faveur) ;
  - `alpha_one_omega_three_e0_ge_five_any_g_abc` : ferme **100 % de `ω(d) = 3, q₀ = q_max, 5 ≤ e₀`**
    pour **tout `g ≥ 1`** (à `N = 66` et à `N = 96` : `radical P.index < M₉₆ ^ 169`) ;
  - `alpha_one_parametric_k_any_g_abc` : ferme **tout `k = ω(d) ≥ 2, q₀ = q_max, 3 * k + 3 ≤ 2 * e₀`**
    pour **tout `g ≥ 1`** à `ε = 1 / (9 * k + 12)`.
- **Bloc 4 (`IsLockCOmegaThreeCapturedV2`, finitude 4-variantes & filtre anti-*spoof*)** :
  - `IsLockCOmegaThreeCapturedV2` (`@[expose]`) + enveloppe unifiée
    `radical P.index < max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)` + finitude 4-variantes *abc* +
    filtre anti-*spoof* `descartesSpoof_and_t12_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_t12`) -/

private theorem m_pos_t12 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_t12 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_t12 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_t12 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_t12 hodd hd_dvd_n

private theorem radical_pos_t12 (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem sigma_prime_pow_pos_t12 {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_t12 {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_lt_two_pow_sub_one_t12 {q e : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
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

private theorem prime_dvd_m_of_dvd_index_t12 {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_d : q ∣ P.index := Nat.dvd_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans hq_d hd_m2)
  have hmem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_t12 P).ne'⟩
  have h1 : 1 ≤ P.m.factorization q :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_t12 P).ne').mp hq_m
  exact ⟨hmem, h1⟩

private theorem q0_mem_index_pf_t12 {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_m : q₀ ∣ P.m := Nat.dvd_of_mem_primeFactors hq₀
  have hq₀_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hq₀_m (by decide : 2 ≠ 0)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_t12 hodd hq₀_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ := (hq₀_p.dvd_iff_one_le_factorization (m_pos_t12 P).ne').mp hq₀_m
  refine Nat.mem_primeFactors.mpr ⟨hq₀_p, ?_, (index_pos_t12 P).ne'⟩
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
      _ ≤ 2 * P.s * P.v ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs1) hq₀2e_le_v2
  have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) :=
    Nat.le_of_dvd (sigma_prime_pow_pos_t12 hq₀_p _) hp_dvd
  have hσ_lt := sigma_prime_pow_lt_two_pow_sub_one_t12 hq₀_p hq₀_ge3 (by omega : 1 ≤ 2 * e₀)
  omega

private theorem sigma_prime_pow_dvd_index_of_ne_t12 {n q₀ r : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hr : r ∈ P.m.primeFactors) (hne : r ≠ q₀) :
    σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.index := by
  set m₀ := nonGeneratorPart P q₀
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, hσm₀_dvd_d, _, _, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hr_m₀ : r ∈ m₀.primeFactors := by
    rw [hm₀_pf]
    exact Finset.mem_erase.mpr ⟨hne, hr⟩
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m₀
  have hr_e := hm₀_fact r hr_m₀
  set a : ℕ := r ^ (2 * m₀.factorization r)
  set b : ℕ := (m₀ ^ 2) / a
  have ha_dvd : a ∣ m₀ ^ 2 := by
    dsimp only [a]
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd m₀ r) 2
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
  have hσ_dvd_σm₀ : σ 1 a ∣ σ 1 (m₀ ^ 2) := ⟨σ 1 b, hσ_mul⟩
  rw [← hr_e]
  exact dvd_trans hσ_dvd_σm₀ hσm₀_dvd_d

/-- Lemme générique *abc* sur `1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1)` lorsque tous
les facteurs premiers de `σ 1 (q ^ (2 * e))` divisent `R` (`0 < R`). -/
private theorem abc_sigma_prime_pow_general_t12
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q e R : ℕ} (hq : q.Prime) (_he : 1 ≤ e) (hR_pos : 0 < R)
    (hsupp : ∀ r ∈ (σ 1 (q ^ (2 * e))).primeFactors, r ∣ R)
    (ε : ℝ) (hε : 0 < ε) :
    (q : ℝ) ^ (2 * e + 1) < K ε * ((q : ℝ) ^ 2 * (R : ℝ)) ^ (1 + ε) := by
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
  have hq2 : 2 ≤ q := hq.two_le
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_t12 hq (2 * e)
  have hb_pos : 0 < (q - 1) * σ 1 (q ^ (2 * e)) := Nat.mul_pos (by omega) hσ_pos
  have heq : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have habc := hABC_ineq 1 ((q - 1) * σ 1 (q ^ (2 * e))) (q ^ (2 * e + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set B : ℕ := (q - 1) * R * q
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by omega) hR_pos) hq.pos
  have hrad : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ B := by
    refine radical_le_of_primeFactors_dvd hB_pos fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
    · rcases hr_p.dvd_mul.mp hrb with hr1 | hrσ
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 R) q
      · have hrR := hsupp r (Nat.mem_primeFactors.mpr ⟨hr_p, hrσ, hσ_pos.ne'⟩)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrR (q - 1)) q
    · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
  have hB_lt : B < q ^ 2 * R := by
    dsimp only [B]
    have h1 : (q - 1) * q < q ^ 2 := by
      have : q - 1 < q := by omega
      calc
        (q - 1) * q < q * q := Nat.mul_lt_mul_of_pos_right this hq.pos
        _ = q ^ 2 := (sq q).symm
    calc
      (q - 1) * R * q = ((q - 1) * q) * R := by ring
      _ < q ^ 2 * R := Nat.mul_lt_mul_of_pos_right h1 hR_pos
  have hrad_r : (radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) : ℝ) <
      (q : ℝ) ^ 2 * (R : ℝ) := by
    have hlt : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) < q ^ 2 * R :=
      lt_of_le_of_lt hrad hB_lt
    exact_mod_cast hlt
  have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hrad_r (by linarith : (0 : ℝ) < 1 + ε)
  have hcast_c : ((q ^ (2 * e + 1) : ℕ) : ℝ) = (q : ℝ) ^ (2 * e + 1) := by push_cast; rfl
  rw [hcast_c] at habc
  exact lt_trans habc (mul_lt_mul_of_pos_left hrpow hK_pos)

/-- Nagell–Ljunggren *abc* à `ε = 1 / N` (`10 ≤ N`) pour `σ 1 (q ^ 2) = q₁ ^ a` (`3 ≤ a`) :
`(q₁ * q : ℝ) ^ (1 - 8 / N) < K (1 / N) ^ 6`, et en particulier pour `28 ≤ N`,
`((q₁ * q : ℕ) : ℝ) < (max (K (1 / N)) 1) ^ 9`. -/
private theorem nagell_ljunggren_sq_general_N_t12
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q q₁ a N : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hq₁ : q₁.Prime) (hq₁_lt : q₁ < q)
    (ha3 : 3 ≤ a) (hσ : σ 1 (q ^ 2) = q₁ ^ a) (hN28 : 28 ≤ N) :
    ((q₁ * q : ℕ) : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ 9 := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC (1 / (N : ℝ)) hε_pos
  set M : ℝ := max (K (1 / (N : ℝ))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hKM : K (1 / (N : ℝ)) ≤ M := le_max_left _ _
  have hσ_pos : 0 < σ 1 (q ^ 2) := sigma_prime_pow_pos_t12 hq 2
  have heq : 1 + (q - 1) * q₁ ^ a = q ^ 3 := by
    rw [← hσ]; exact one_add_pred_mul_sigma_one_prime_pow hq 2
  have hb_pos : 0 < (q - 1) * q₁ ^ a := Nat.mul_pos (by omega) (pow_pos hq₁.pos a)
  have habc := hABC_ineq 1 ((q - 1) * q₁ ^ a) (q ^ 3) Nat.zero_lt_one hb_pos heq
    (Nat.coprime_one_left _)
  set B : ℕ := (q - 1) * q₁ * q
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by omega) hq₁.pos) hq.pos
  have hrad : radical (1 * ((q - 1) * q₁ ^ a) * q ^ 3) ≤ B := by
    refine radical_le_of_primeFactors_dvd hB_pos fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ((q - 1) * q₁ ^ a) * q ^ 3 := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
    · rcases hr_p.dvd_mul.mp hrb with hr1 | hrq1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 q₁) q
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq1) (q - 1)) q
    · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
  -- Identité exacte `B ^ 3 < q ^ 8` (car `(q - 1) ^ 3 * q₁ ^ 3 ≤ (q - 1) ^ 2 * (q ^ 3 - 1) < q ^ 5`)
  have hB3_lt : B ^ 3 < q ^ 8 := by
    have hq1_3_le : q₁ ^ 3 ≤ q₁ ^ a := Nat.pow_le_pow_right hq₁.pos ha3
    have hmul1 : (q - 1) * q₁ ^ a < q ^ 3 := by omega
    have hmul2 : (q - 1) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left (by omega : q - 1 < q) (by decide)
    calc
      B ^ 3 = (q - 1) ^ 2 * ((q - 1) * q₁ ^ 3) * q ^ 3 := by dsimp only [B]; ring
      _ ≤ (q - 1) ^ 2 * ((q - 1) * q₁ ^ a) * q ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq1_3_le))
      _ < q ^ 2 * q ^ 3 * q ^ 3 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hmul2 hmul1) (pow_pos hq.pos 3)
      _ = q ^ 8 := by ring
  have hq3_lt : ((q ^ 3 : ℕ) : ℝ) < M * (B : ℝ) ^ (1 + 1 / (N : ℝ)) := by
    have h1 := lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hrad : (radical _ : ℝ) ≤ (B : ℝ)) (by positivity)) hK_pos.le)
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hcube := pow_lt_pow_left₀ hq3_lt (by positivity) (by decide : 3 ≠ 0)
  have hB3_r : ((B ^ 3 : ℕ) : ℝ) < (q : ℝ) ^ 8 := by exact_mod_cast hB3_lt
  have hq9_lt : (q : ℝ) ^ 9 < M ^ 3 * ((q : ℝ) ^ 8) ^ (1 + 1 / (N : ℝ)) := by
    have hL : (((q ^ 3 : ℕ) : ℝ)) ^ 3 = (q : ℝ) ^ 9 := by push_cast; ring
    have hR : (M * (B : ℝ) ^ (1 + 1 / (N : ℝ))) ^ 3 = M ^ 3 * ((B ^ 3 : ℕ) : ℝ) ^ (1 + 1 / (N : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg B),
        mul_comm (1 + 1 / (N : ℝ)), Real.rpow_mul (Nat.cast_nonneg B), Real.rpow_natCast,
        Nat.cast_pow]
    rw [hL, hR] at hcube
    have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hB3_r (by positivity : (0 : ℝ) < 1 + 1 / (N : ℝ))
    exact lt_trans hcube (mul_lt_mul_of_pos_left hrpow (by positivity))
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
  have hq_net : (q : ℝ) ^ ((1 : ℝ) - 8 / (N : ℝ)) < M ^ 3 := by
    have hpos_div : (0 : ℝ) < (q : ℝ) ^ ((8 : ℝ) * (1 + 1 / (N : ℝ))) := by positivity
    have hL_eq : (q : ℝ) ^ 9 =
        (q : ℝ) ^ ((1 : ℝ) - 8 / (N : ℝ)) * (q : ℝ) ^ ((8 : ℝ) * (1 + 1 / (N : ℝ))) := by
      rw [← Real.rpow_add hq_rpos, ← Real.rpow_natCast (q : ℝ) 9]
      congr 1; ring
    have hR_eq : ((q : ℝ) ^ 8) ^ (1 + 1 / (N : ℝ)) = (q : ℝ) ^ ((8 : ℝ) * (1 + 1 / (N : ℝ))) := by
      rw [← Real.rpow_natCast (q : ℝ) 8, ← Real.rpow_mul hq_rpos.le]; push_cast; rfl
    rw [hL_eq, hR_eq] at hq9_lt
    exact lt_of_mul_lt_mul_right hq9_lt hpos_div.le
  -- `28 ≤ N ⟹ 5 / 7 ≤ 1 - 8 / N ⟹ q ^ (2 / 3) ≤ q ^ (5 / 7) ≤ q ^ (1 - 8 / N) < M ^ 3 ⟹ q ^ 2 < M ^ 9`
  have hN_real : (28 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN28
  have hexp_ge : (2 : ℝ) / 3 ≤ (1 : ℝ) - 8 / (N : ℝ) := by
    have h1 : 8 / (N : ℝ) ≤ 8 / 28 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_real
    linarith
  have hq23 : (q : ℝ) ^ ((2 : ℝ) / 3) < M ^ 3 :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_ge) hq_net
  have hq2_lt : (q : ℝ) ^ 2 < M ^ 9 := by
    have h3 := pow_lt_pow_left₀ hq23 (Real.rpow_nonneg hq_rpos.le _) (by decide : 3 ≠ 0)
    have hL : ((q : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (q : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq_rpos.le]
      norm_num
    have hR : (M ^ 3) ^ 3 = M ^ 9 := by ring
    rwa [hL, hR] at h3
  have hprod_lt : ((q₁ * q : ℕ) : ℝ) < (q : ℝ) ^ 2 := by
    have h1 : q₁ * q < q ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_right hq₁_lt hq.pos
    exact_mod_cast h1
  exact lt_trans hprod_lt hq2_lt

private theorem exists_effective_abc_of_abc_t12 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-! ### Bloc 1 (`T12.1`) — Générateur non-maximal `q₀ < q_max` (`k + 1 ≤ 2 * e_max`) -/

/-- **[Bloc 1 — Thm 1 (`T12.1`)]** : Sous `EffectiveABCConjectureStmt K`, pour tout nombre parfait
impair à `P.α = 1`, `omega P.index = k ≥ 2`, `q₀ ∈ P.m.primeFactors` générateur de `P.p`, et
`q_max ∈ P.index.primeFactors` maximal (`∀ q ∈ P.index.primeFactors, q ≤ q_max`) tel que
`q_max ≠ q₀` et `k + 1 ≤ 2 * P.m.factorization q_max` :
1. (**Cas général `k ≥ 2`**, `ε = 1 / (2 * k + 4)`) :
   `(q_max : ℝ) ^ (k + 3) < K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (2 * k + 4)` et
   `(radical P.index : ℝ) ^ (k + 3) < K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (k * (2 * k + 4))` ;
2. (**Spécialisation `k = 3, 2 ≤ e_max`** à `ε = 1 / 24`) :
   **`(q_max : ℝ) ^ 5 < K (1 / 24) ^ 6`**, et pour tout `M₀` avec `K (1 / 24) < M₀`,
   **`radical P.index < M₀ ^ 4`** ! -/
theorem alpha_one_non_max_prime_large_exp_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n k : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hk2 : 2 ≤ k) (hωk : omega P.index = k)
    (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (q_max : ℕ) (hqm_d : q_max ∈ P.index.primeFactors)
    (hqm_max : ∀ q ∈ P.index.primeFactors, q ≤ q_max)
    (hqm_ne : q_max ≠ q₀) (he_max : k + 1 ≤ 2 * P.m.factorization q_max) :
    let N := 2 * k + 4
    ((q_max : ℝ) ^ (k + 3) < K (1 / (N : ℝ)) ^ N ∧
      (radical P.index : ℝ) ^ (k + 3) < K (1 / (N : ℝ)) ^ (k * N)) ∧
    (k = 3 →
      (q_max : ℝ) ^ 5 < K (1 / 24) ^ 6 ∧
      ∀ M₀ : ℕ, K (1 / 24) < (M₀ : ℝ) → radical P.index < M₀ ^ 4) := by
  intro N
  have hqm_p : q_max.Prime := Nat.prime_of_mem_primeFactors hqm_d
  obtain ⟨hqm_m, he_pos⟩ := prime_dvd_m_of_dvd_index_t12 P hqm_d
  have hσ_dvd_d : σ 1 (q_max ^ (2 * P.m.factorization q_max)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_t12 hodd hperf P hα1 hq₀ hp_dvd hqm_m hqm_ne
  set R' : ℕ := radical P.index / q_max
  have hqm_dvd_rad : q_max ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hqm_d
  have hrad_eq : q_max * R' = radical P.index := Nat.mul_div_cancel' hqm_dvd_rad
  have hR'_pos : 0 < R' := by
    have := radical_pos_t12 P.index; nlinarith
  have hsupp : ∀ r ∈ (σ 1 (q_max ^ (2 * P.m.factorization q_max))).primeFactors, r ∣ R' := by
    intro r hr
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_σ : r ∣ σ 1 (q_max ^ (2 * P.m.factorization q_max)) := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ_dvd_d, (index_pos_t12 P).ne'⟩
    have hr_rad : r ∣ q_max * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
    have hr_ne : r ≠ q_max := fun heq ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hqm_p (2 * P.m.factorization q_max)
      exact hr_p.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (heq ▸ dvd_rfl) hr_σ)
    exact ((Nat.coprime_primes hr_p hqm_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad
  have hrad_lt_qk : radical P.index < q_max ^ k := by
    have hq_ne_card : (P.index.primeFactors.erase q_max).card = k - 1 := by
      rw [Finset.card_erase_of_mem hqm_d]; exact congrArg (· - 1) hωk
    have hprod_erase : ∏ q ∈ P.index.primeFactors.erase q_max, q < q_max ^ (k - 1) := by
      have hne_empty : (P.index.primeFactors.erase q_max).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨q₁, hq₁⟩ := hne_empty
      have hq₁_d : q₁ ∈ P.index.primeFactors := Finset.mem_of_mem_erase hq₁
      have hq₁_lt : q₁ < q_max := lt_of_le_of_ne (hqm_max q₁ hq₁_d) (Finset.ne_of_mem_erase hq₁)
      have hle_all : ∀ q ∈ P.index.primeFactors.erase q_max, q ≤ q_max :=
        fun q hq ↦ hqm_max q (Finset.mem_of_mem_erase hq)
      calc
        ∏ q ∈ P.index.primeFactors.erase q_max, q
            = q₁ * ∏ q ∈ (P.index.primeFactors.erase q_max).erase q₁, q :=
              (Finset.mul_prod_erase _ _ hq₁).symm
        _ < q_max * ∏ q ∈ (P.index.primeFactors.erase q_max).erase q₁, q_max := by
              have hprod_le : ∏ q ∈ (P.index.primeFactors.erase q_max).erase q₁, q ≤
                  ∏ _q ∈ (P.index.primeFactors.erase q_max).erase q₁, q_max :=
                Finset.prod_le_prod fun q hq ↦ hle_all q (Finset.mem_of_mem_erase hq)
              have hprod_pos : 0 < ∏ q ∈ (P.index.primeFactors.erase q_max).erase q₁, q :=
                Finset.prod_pos fun q hq ↦
                  (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).pos
              exact Nat.mul_lt_mul_of_lt_of_le' hq₁_lt hprod_le hprod_pos
        _ = q_max * q_max ^ ((P.index.primeFactors.erase q_max).card - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem hq₁]
        _ = q_max ^ (k - 1) := by
              rw [← pow_succ', hq_ne_card, Nat.sub_add_cancel (by omega : 1 ≤ k - 1)]
    have hrad_split : radical P.index = q_max * ∏ q ∈ P.index.primeFactors.erase q_max, q := by
      unfold radical
      exact (Finset.mul_prod_erase _ _ hqm_d).symm
    rw [hrad_split]
    calc
      q_max * ∏ q ∈ P.index.primeFactors.erase q_max, q < q_max * q_max ^ (k - 1) :=
        Nat.mul_lt_mul_of_pos_left hprod_erase hqm_p.pos
      _ = q_max ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hR'_lt : R' < q_max ^ (k - 1) := by
    have h1 : q_max * R' < q_max * q_max ^ (k - 1) := by
      rw [hrad_eq, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact hrad_lt_qk
    exact Nat.lt_of_mul_lt_mul_left h1
  have hqm_rpos : (0 : ℝ) < (q_max : ℝ) := by exact_mod_cast hqm_p.pos
  have hqm_ge1 : (1 : ℝ) ≤ (q_max : ℝ) := by exact_mod_cast hqm_p.one_le
  -- Borne générique `q_max ^ (k + 2) < K ε * (q_max ^ (k + 1)) ^ (1 + ε)`
  have hstep_eps : ∀ ε : ℝ, 0 < ε →
      (q_max : ℝ) ^ (k + 2) < K ε * ((q_max : ℝ) ^ (k + 1)) ^ (1 + ε) := by
    intro ε hε
    have hK_pos := (hABC ε hε).1
    have habc := abc_sigma_prime_pow_general_t12 K hABC hqm_p he_pos hR'_pos hsupp ε hε
    have hL : (q_max : ℝ) ^ (k + 2) ≤ (q_max : ℝ) ^ (2 * P.m.factorization q_max + 1) :=
      pow_le_pow_right₀ hqm_ge1 (by omega)
    have hR'_r : (q_max : ℝ) ^ 2 * (R' : ℝ) ≤ (q_max : ℝ) ^ (k + 1) := by
      have hnat : q_max ^ 2 * R' ≤ q_max ^ (k + 1) := by
        have h1 : q_max ^ 2 * R' ≤ q_max ^ 2 * q_max ^ (k - 1) :=
          Nat.mul_le_mul_left _ (le_of_lt hR'_lt)
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega] at h1
        exact h1
      exact_mod_cast hnat
    have hrpow := Real.rpow_le_rpow (by positivity) hR'_r (by linarith : (0 : ℝ) ≤ 1 + ε)
    exact lt_of_le_of_lt hL (lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le))
  refine ⟨?_, ?_⟩
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
    have hK_pos := (hABC (1 / (N : ℝ)) hε_pos).1
    have h := hstep_eps (1 / (N : ℝ)) hε_pos
    have hpowN := pow_lt_pow_left₀ h (by positivity) (by omega : N ≠ 0)
    have hL : ((q_max : ℝ) ^ (k + 2)) ^ N = (q_max : ℝ) ^ ((k + 2) * N) := by rw [← pow_mul]
    have hR : (K (1 / (N : ℝ)) * ((q_max : ℝ) ^ (k + 1)) ^ (1 + 1 / (N : ℝ))) ^ N =
        K (1 / (N : ℝ)) ^ N * (q_max : ℝ) ^ ((k + 1) * (N + 1)) := by
      rw [mul_pow, ← Real.rpow_natCast (((q_max : ℝ) ^ (k + 1)) ^ _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (q_max : ℝ) (k + 1),
        ← Real.rpow_mul hqm_rpos.le]
      have hexp : ((k + 1 : ℕ) : ℝ) * ((1 + 1 / (N : ℝ)) * (N : ℕ)) =
          (((k + 1) * (N + 1) : ℕ) : ℝ) := by
        push_cast; field_simp [hN_pos.ne']
      rw [hexp, Real.rpow_natCast]
    rw [hL, hR] at hpowN
    have hexp_split : (k + 2) * N = (k + 3) + (k + 1) * (N + 1) := by dsimp only [N]; ring
    rw [hexp_split, pow_add] at hpowN
    have hq_bd : (q_max : ℝ) ^ (k + 3) < K (1 / (N : ℝ)) ^ N :=
      lt_of_mul_lt_mul_right hpowN (by positivity)
    have hrad_bd : (radical P.index : ℝ) ^ (k + 3) < K (1 / (N : ℝ)) ^ (k * N) := by
      have hrad_r : (radical P.index : ℝ) < (q_max : ℝ) ^ k := by exact_mod_cast hrad_lt_qk
      have h1 := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by omega : k + 3 ≠ 0)
      have h2 : ((q_max : ℝ) ^ k) ^ (k + 3) = ((q_max : ℝ) ^ (k + 3)) ^ k := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have h3 : ((q_max : ℝ) ^ (k + 3)) ^ k < K (1 / (N : ℝ)) ^ (k * N) := by
        have h' := pow_lt_pow_left₀ hq_bd (by positivity) (by omega : k ≠ 0)
        rwa [← pow_mul (K (1 / (N : ℝ))), mul_comm N k] at h'
      exact lt_trans (h2 ▸ h1) h3
    exact ⟨hq_bd, hrad_bd⟩
  · intro hk3
    have hK24_pos := (hABC (1 / 24) (by norm_num)).1
    have h := hstep_eps (1 / 24) (by norm_num)
    rw [hk3] at h
    have hpow6 := pow_lt_pow_left₀ h (by positivity) (by decide : 6 ≠ 0)
    have hL : ((q_max : ℝ) ^ (3 + 2)) ^ 6 = (q_max : ℝ) ^ 5 * (q_max : ℝ) ^ 25 := by ring
    have hR : (K (1 / 24) * ((q_max : ℝ) ^ (3 + 1)) ^ (1 + 1 / 24 : ℝ)) ^ 6 =
        K (1 / 24) ^ 6 * (q_max : ℝ) ^ 25 := by
      rw [mul_pow, ← Real.rpow_natCast (((q_max : ℝ) ^ (3 + 1)) ^ _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (q_max : ℝ) (3 + 1),
        ← Real.rpow_mul hqm_rpos.le]
      have hexp : ((3 + 1 : ℕ) : ℝ) * ((1 + 1 / 24 : ℝ) * (6 : ℕ)) = ((25 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [hL, hR] at hpow6
    have hq5 : (q_max : ℝ) ^ 5 < K (1 / 24) ^ 6 := lt_of_mul_lt_mul_right hpow6 (by positivity)
    refine ⟨hq5, fun M₀ hM₀ ↦ ?_⟩
    have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans hK24_pos hM₀)
    have hrad_r : (radical P.index : ℝ) < (q_max : ℝ) ^ 3 := by
      rw [hk3] at hrad_lt_qk; exact_mod_cast hrad_lt_qk
    have hrad5 : ((radical P.index : ℕ) : ℝ) ^ 5 < ((M₀ ^ 4 : ℕ) : ℝ) ^ 5 := by
      have h1 : (radical P.index : ℝ) ^ 5 < ((q_max : ℝ) ^ 5) ^ 3 := by
        have h' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide : 5 ≠ 0)
        rwa [← pow_mul, mul_comm 3 5, pow_mul] at h'
      have h2 : ((q_max : ℝ) ^ 5) ^ 3 < (M₀ : ℝ) ^ 18 := by
        have hqM := lt_trans hq5 (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 6 ≠ 0))
        simpa only [← pow_mul] using pow_lt_pow_left₀ hqM (by positivity) (by decide : 3 ≠ 0)
      have h3 : (M₀ : ℝ) ^ 18 ≤ ((M₀ ^ 4 : ℕ) : ℝ) ^ 5 := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 18 ≤ 4 * 5)
      exact lt_of_lt_of_le (lt_trans h1 h2) h3
    exact Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 5 (by positivity) hrad5)

/-- Descente cubique d'Eisenstein sur le mur résiduel `e_max = 1` (`σ(q_max²) = q_max² + q_max + 1`). -/
theorem alpha_one_omega_three_non_max_e_max_one_eisenstein
    {n q_max : ℕ} (P : OddPerfectParams n) (hqm_d : q_max ∈ P.index.primeFactors)
    (he1 : P.m.factorization q_max = 1) :
    σ 1 (q_max ^ (2 * P.m.factorization q_max)) = q_max ^ 2 + q_max + 1 ∧
    (∀ M : ℕ, 0 < M → M ∣ σ 1 (q_max ^ (2 * P.m.factorization q_max)) →
      (∃ u v : ℕ, M = u ^ 2 + u * v + v ^ 2) ∧ (∃ A B : ℕ, 4 * M = A ^ 2 + 3 * B ^ 2)) := by
  rw [he1, mul_one]
  have h := t5_cubic_eisenstein_descent (Nat.prime_of_mem_primeFactors hqm_d)
  exact ⟨h.1, h.2.1⟩

/-! ### Bloc 2 (`T12.2`) — Compression des petits premiers (`ω(d) = 3`) & fermeture `e₀ = 3, g = 1` -/

/-- **[Bloc 2 — Thm 2 : Compression des petits premiers (`ω(d) = 3, q₁ < q₂ < q₀`)]** :
Pour `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`,
et tout `28 ≤ N`, en posant `M := max (K (1 / N)) 1` :
- soit Nagell–Ljunggren (`q₂² + q₂ + 1 = q₁ ^ a`, `a ≥ 3`) : **`((q₁ * q₂ : ℕ) : ℝ) < M ^ 9`** ;
- soit compression uniforme de tous les 5 cas `(e₁, e₂)` :
  **`((q₁ * q₂ : ℕ) : ℝ) < M ^ 2 * (q₀ : ℝ) ^ ((3 : ℝ) / 2)`**. -/
theorem alpha_one_omega_three_small_primes_compression
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (N : ℕ) (hN28 : 28 ≤ N) :
    let M : ℝ := max (K (1 / (N : ℝ))) 1
    ((q₁ * q₂ : ℕ) : ℝ) < M ^ 9 ∨
    ((q₁ * q₂ : ℕ) : ℝ) < M ^ 2 * (q₀ : ℝ) ^ ((3 : ℝ) / 2) := by
  intro M
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  set ε : ℝ := 1 / (N : ℝ)
  have hN_ge28 : (28 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN28
  have hε_le : ε ≤ 1 / 28 := by
    dsimp only [ε]; exact one_div_le_one_div_of_le (by norm_num) hN_ge28
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < M := by linarith
  have hKM : K ε ≤ M := le_max_left _ _
  have hd_odd := index_odd_t12 hodd P
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_o : Odd q₁ := odd_of_dvd_odd_t12 hd_odd (Nat.dvd_of_mem_primeFactors hq₁_d)
  have hq₂_o : Odd q₂ := odd_of_dvd_odd_t12 hd_odd (Nat.dvd_of_mem_primeFactors hq₂_d)
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_o; omega
  have hq₂_ge5 : 5 ≤ q₂ := by have := hq₂_p.two_le; have := Nat.odd_iff.mp hq₂_o; omega
  obtain ⟨hq₁_m, he₁_pos⟩ := prime_dvd_m_of_dvd_index_t12 P hq₁_d
  obtain ⟨hq₂_m, he₂_pos⟩ := prime_dvd_m_of_dvd_index_t12 P hq₂_d
  set e₁ : ℕ := P.m.factorization q₁
  set e₂ : ℕ := P.m.factorization q₂
  have hσ₁_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_t12 hodd hperf P hα1 hq₀ hp_dvd hq₁_m (by omega)
  have hσ₂_dvd : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_t12 hodd hperf P hα1 hq₀ hp_dvd hq₂_m (by omega)
  have hsupp₁ : ∀ r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors, r ∣ q₂ * q₀ := by
    intro r hr
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_σ : r ∣ σ 1 (q₁ ^ (2 * e₁)) := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₁_dvd, (index_pos_t12 P).ne'⟩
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
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_σ : r ∣ σ 1 (q₂ ^ (2 * e₂)) := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₂_dvd, (index_pos_t12 P).ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exfalso
      exact hr_p.not_dvd_one
        (by rw [← (coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)).gcd_eq_one]
            exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_left _ _
  have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_p.pos
  have hq₂_rpos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂_p.pos
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_p.one_le
  have hq₂_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_p.one_le
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  -- Borne `q₁ < q₀^(1/2)` si `e₁ = 1` (`q₁² + q₁ + 1 ∈ {q₂, q₀}` donc `q₁² < q₀`).
  have he1_q1_sq_lt_q0 : e₁ = 1 → q₁ ^ 2 < q₀ := by
    intro he1
    have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₁ ^ 2 + q₁ + 1 := by
      rw [he1, mul_one]; exact (t5_cubic_eisenstein_descent hq₁_p).1
    have hne1 : q₁ ^ 2 + q₁ + 1 ≠ 1 := by nlinarith
    set r := (q₁ ^ 2 + q₁ + 1).minFac
    have hr_p : r.Prime := Nat.minFac_prime hne1
    have hr_dvd : r ∣ q₁ ^ 2 + q₁ + 1 := Nat.minFac_dvd _
    have hr_mem : r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, hσ1_eq.symm ▸ hr_dvd, by positivity⟩
    have hr_pair : r = q₂ ∨ r = q₀ := by
      have hd := hsupp₁ r hr_mem
      rcases hr_p.dvd_mul.mp hd with h2 | h0
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr_p hq₂_p).mp h2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr_p hq₀_p).mp h0)
    have hr_le : r ≤ q₀ := by rcases hr_pair with rfl | rfl <;> omega
    have hq_div : (q₁ ^ 2 + q₁ + 1) / r = 1 := by
      by_contra hne
      set r' := ((q₁ ^ 2 + q₁ + 1) / r).minFac
      have hr'_p : r'.Prime := Nat.minFac_prime hne
      have hr'_dvd : r' ∣ q₁ ^ 2 + q₁ + 1 :=
        dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hr_dvd)
      have hr'_mem : r' ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr'_p, hσ1_eq.symm ▸ hr'_dvd, by positivity⟩
      have hr'_pair : r' = q₂ ∨ r' = q₀ := by
        rcases hr'_p.dvd_mul.mp (hsupp₁ r' hr'_mem) with h2 | h0
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr'_p hq₂_p).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr'_p hq₀_p).mp h0)
      have hr_gt : q₁ < r := by rcases hr_pair with rfl | rfl <;> omega
      have hr'_gt : q₁ < r' := by rcases hr'_pair with rfl | rfl <;> omega
      have hprod_le : r * r' ≤ q₁ ^ 2 + q₁ + 1 := by
        have h1 : r' ≤ (q₁ ^ 2 + q₁ + 1) / r :=
          Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by positivity) hr_dvd) hr_p.pos)
            (Nat.minFac_dvd _)
        calc
          r * r' ≤ r * ((q₁ ^ 2 + q₁ + 1) / r) := Nat.mul_le_mul_left r h1
          _ = q₁ ^ 2 + q₁ + 1 := Nat.mul_div_cancel' hr_dvd
      nlinarith
    have hr_eq : r = q₁ ^ 2 + q₁ + 1 := by
      have := Nat.mul_div_cancel' hr_dvd
      rw [hq_div, mul_one] at this; exact this
    omega
  -- Borne fine *abc* lorsque `2 ≤ e₁` : `q₁ ^ (3 - 2ε) < M * (q₂ * q₀) ^ (1 + ε)`
  have he1_ge2_abc : 2 ≤ e₁ →
      (q₁ : ℝ) ^ (3 - 2 * ε) < M * ((q₂ : ℝ) * (q₀ : ℝ)) ^ (1 + ε) := by
    intro he1_2
    have h := abc_sigma_prime_pow_general_t12 K hABC hq₁_p he₁_pos
      (Nat.mul_pos hq₂_p.pos hq₀_p.pos) hsupp₁ ε hε_pos
    have hL : (q₁ : ℝ) ^ 5 ≤ (q₁ : ℝ) ^ (2 * e₁ + 1) := pow_le_pow_right₀ hq₁_ge1 (by omega)
    have h1 := lt_of_le_of_lt hL h
    have hKM' : K ε * ((q₁ : ℝ) ^ 2 * ((q₂ : ℝ) * (q₀ : ℝ))) ^ (1 + ε) ≤
        M * ((q₁ : ℝ) ^ 2 * ((q₂ : ℝ) * (q₀ : ℝ))) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg (by positivity) _)
    have h2 : (q₁ : ℝ) ^ 5 < M * ((q₁ : ℝ) ^ 2 * ((q₂ : ℝ) * (q₀ : ℝ))) ^ (1 + ε) := by
      rw [Nat.cast_mul] at h1; exact lt_of_lt_of_le h1 hKM'
    rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast (q₁ : ℝ) 2,
      ← Real.rpow_mul hq₁_rpos.le] at h2
    have hsplit : (q₁ : ℝ) ^ 5 = (q₁ : ℝ) ^ (3 - 2 * ε) * (q₁ : ℝ) ^ ((2 : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_add hq₁_rpos, ← Real.rpow_natCast (q₁ : ℝ) 5]; congr 1; push_cast; ring
    rw [hsplit] at h2
    have hR_reord : M * ((q₁ : ℝ) ^ ((2 : ℕ) * (1 + ε)) * ((q₂ : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) =
        (M * ((q₂ : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) * (q₁ : ℝ) ^ ((2 : ℝ) * (1 + ε)) := by
      push_cast; ring
    rw [hR_reord] at h2
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  -- Borne fine *abc* lorsque `2 ≤ e₂` : `q₂ ^ (3 - 2ε) < M * (q₁ * q₀) ^ (1 + ε)`
  have he2_ge2_abc : 2 ≤ e₂ →
      (q₂ : ℝ) ^ (3 - 2 * ε) < M * ((q₁ : ℝ) * (q₀ : ℝ)) ^ (1 + ε) := by
    intro he2_2
    have h := abc_sigma_prime_pow_general_t12 K hABC hq₂_p he₂_pos
      (Nat.mul_pos hq₁_p.pos hq₀_p.pos) hsupp₂ ε hε_pos
    have hL : (q₂ : ℝ) ^ 5 ≤ (q₂ : ℝ) ^ (2 * e₂ + 1) := pow_le_pow_right₀ hq₂_ge1 (by omega)
    have h1 := lt_of_le_of_lt hL h
    have hKM' : K ε * ((q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₀ : ℝ))) ^ (1 + ε) ≤
        M * ((q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₀ : ℝ))) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg (by positivity) _)
    have h2 : (q₂ : ℝ) ^ 5 < M * ((q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₀ : ℝ))) ^ (1 + ε) := by
      rw [Nat.cast_mul] at h1; exact lt_of_lt_of_le h1 hKM'
    rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast (q₂ : ℝ) 2,
      ← Real.rpow_mul hq₂_rpos.le] at h2
    have hsplit : (q₂ : ℝ) ^ 5 = (q₂ : ℝ) ^ (3 - 2 * ε) * (q₂ : ℝ) ^ ((2 : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_add hq₂_rpos, ← Real.rpow_natCast (q₂ : ℝ) 5]; congr 1; push_cast; ring
    rw [hsplit] at h2
    have hR_reord : M * ((q₂ : ℝ) ^ ((2 : ℕ) * (1 + ε)) * ((q₁ : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) =
        (M * ((q₁ : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) * (q₂ : ℝ) ^ ((2 : ℝ) * (1 + ε)) := by
      push_cast; ring
    rw [hR_reord] at h2
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  -- Helper pour passer de `(q₁ * q₂) ^ α < M ^ β * q₀ ^ γ` (`0 < α`, `β ≤ 2α`, `γ ≤ (3/2)α`) au but.
  have hfinish : ∀ α β γ : ℝ, 0 < α → β ≤ 2 * α → γ ≤ (3 / 2 : ℝ) * α →
      ((q₁ * q₂ : ℕ) : ℝ) ^ α < M ^ β * (q₀ : ℝ) ^ γ →
      ((q₁ * q₂ : ℕ) : ℝ) < M ^ 2 * (q₀ : ℝ) ^ ((3 : ℝ) / 2) := by
    intro α β γ hα hβ hγ hlt
    have hM_le : M ^ β ≤ M ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le hM1 hβ
    have hq_le : (q₀ : ℝ) ^ γ ≤ (q₀ : ℝ) ^ ((3 / 2 : ℝ) * α) :=
      Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hγ
    have hlt2 : ((q₁ * q₂ : ℕ) : ℝ) ^ α < (M ^ 2 * (q₀ : ℝ) ^ ((3 : ℝ) / 2)) ^ α := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M 2,
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hq₀_rpos.le,
        show ((2 : ℕ) : ℝ) = 2 by norm_num]
      exact lt_of_lt_of_le hlt (mul_le_mul hM_le hq_le (by positivity) (by positivity))
    have hinv := Real.rpow_lt_rpow (by positivity) hlt2 (inv_pos.mpr hα)
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα.ne', Real.rpow_one] at hinv
    exact hinv
  rcases (by omega : e₂ = 1 ∨ 2 ≤ e₂) with he2_1 | he2_2
  · -- Branche `e₂ = 1` : `q₂² + q₂ + 1 = q₁^a * q₀^b` avec `b ∈ {0, 1}`
    have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₂ ^ 2 + q₂ + 1 := by
      rw [he2_1, mul_one]; exact (t5_cubic_eisenstein_descent hq₂_p).1
    set S₂ : ℕ := σ 1 (q₂ ^ (2 * e₂))
    have hS₂_pos : 0 < S₂ := sigma_prime_pow_pos_t12 hq₂_p (2 * e₂)
    set a : ℕ := S₂.factorization q₁
    set b : ℕ := S₂.factorization q₀
    have hS₂_sub : S₂.primeFactors ⊆ {q₁, q₀} := by
      intro r hr
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      rcases hr_p.dvd_mul.mp (hsupp₂ r hr) with h1 | h0
      · rw [(Nat.prime_dvd_prime_iff_eq hr_p hq₁_p).mp h1]; simp
      · rw [(Nat.prime_dvd_prime_iff_eq hr_p hq₀_p).mp h0]; simp
    have hS₂_eq : q₂ ^ 2 + q₂ + 1 = q₁ ^ a * q₀ ^ b := by
      rw [← hσ2_eq]
      have hprod := (Nat.prod_factorization_pow_eq_self hS₂_pos.ne').symm
      change S₂ = ∏ r ∈ S₂.factorization.support, r ^ S₂.factorization r at hprod
      rw [Nat.support_factorization] at hprod
      have hprod_big : ∏ r ∈ S₂.primeFactors, r ^ S₂.factorization r =
          ∏ r ∈ ({q₁, q₀} : Finset ℕ), r ^ S₂.factorization r := by
        refine Finset.prod_subset hS₂_sub fun r _ hr_nmem ↦ ?_
        have h0 : S₂.factorization r = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [h0, pow_zero]
      rw [hprod, hprod_big, Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton]
    have hb_le1 : b ≤ 1 := by
      by_contra h2
      have hq02 : q₀ ^ 2 ≤ q₂ ^ 2 + q₂ + 1 := by
        rw [hS₂_eq]
        calc
          q₀ ^ 2 = 1 * q₀ ^ 2 := (one_mul _).symm
          _ ≤ q₁ ^ a * q₀ ^ b :=
              Nat.mul_le_mul (pow_pos hq₁_p.pos a) (Nat.pow_le_pow_right hq₀_p.pos (by omega))
      nlinarith
    rcases (by omega : b = 0 ∨ b = 1) with hb0 | hb1
    · -- `b = 0` : `q₂² + q₂ + 1 = q₁^a` (`a ≥ 3`) → Nagell–Ljunggren !
      rw [hb0, pow_zero, mul_one] at hS₂_eq
      have ha3 : 3 ≤ a := by
        by_contra hlt
        have ha_le2 : a ≤ 2 := by omega
        have hq1_le : q₁ ^ a ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.one_le ha_le2
        nlinarith
      left
      exact nagell_ljunggren_sq_general_N_t12 K hABC hq₂_p (by omega) hq₁_p hq₁₂ ha3
        ((t5_cubic_eisenstein_descent hq₂_p).1.trans hS₂_eq) hN28
    · -- `b = 1` : `q₂² + q₂ + 1 = q₁^a * q₀`
      right
      rw [hb1, pow_one] at hS₂_eq
      rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with ha0 | ha1 | ha2
      · -- `a = 0` : `q₂² + q₂ + 1 = q₀ ⟹ q₁ * q₂ < q₂² < q₀ < M² * q₀^(3/2)`
        rw [ha0, pow_zero, one_mul] at hS₂_eq
        have h1 : ((q₁ * q₂ : ℕ) : ℝ) < (q₀ : ℝ) := by
          have : q₁ * q₂ < q₀ := by nlinarith
          exact_mod_cast this
        have h2 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ ((3 : ℝ) / 2) := by
          conv_lhs => rw [← Real.rpow_one (q₀ : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by norm_num)
        have h3 : (q₀ : ℝ) ^ ((3 : ℝ) / 2) ≤ M ^ 2 * (q₀ : ℝ) ^ ((3 : ℝ) / 2) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM1)
        exact lt_of_lt_of_le h1 (le_trans h2 h3)
      · -- `a = 1` : `q₂² + q₂ + 1 = q₁ * q₀`, donc `q₂² < q₁ * q₀`
        rw [ha1, pow_one] at hS₂_eq
        have hq2_sq : (q₂ : ℝ) ^ 2 < (q₁ : ℝ) * (q₀ : ℝ) := by
          have : q₂ ^ 2 < q₁ * q₀ := by omega
          exact_mod_cast this
        rcases (by omega : e₁ = 1 ∨ 2 ≤ e₁) with he1_1 | he1_2
        · -- `C1`: `q₁² < q₀` et `q₂² < q₁ * q₀ ⟹ (q₁ * q₂) ^ 4 < q₀ ^ 5`
          have hq1_sq : q₁ ^ 2 < q₀ := he1_q1_sq_lt_q0 he1_1
          have hpow4 : ((q₁ * q₂ : ℕ) : ℝ) ^ (4 : ℝ) < M ^ (0 : ℝ) * (q₀ : ℝ) ^ (5 : ℝ) := by
            rw [Real.rpow_zero, one_mul,
              show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hnat : (q₁ * q₂) ^ 4 < q₀ ^ 5 := by
              have hq2_nat : q₂ ^ 2 < q₁ * q₀ := by omega
              have h1 : (q₁ * q₂) ^ 2 < q₁ ^ 3 * q₀ := by nlinarith
              have h2 : ((q₁ * q₂) ^ 2) ^ 2 < (q₁ ^ 3 * q₀) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
              have h3 : (q₁ ^ 2) ^ 3 < q₀ ^ 3 := Nat.pow_lt_pow_left hq1_sq (by decide)
              calc
                (q₁ * q₂) ^ 4 = ((q₁ * q₂) ^ 2) ^ 2 := by ring
                _ < (q₁ ^ 3 * q₀) ^ 2 := h2
                _ = (q₁ ^ 2) ^ 3 * q₀ ^ 2 := by ring
                _ < q₀ ^ 3 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hq₀_p.pos 2)
                _ = q₀ ^ 5 := by ring
            exact_mod_cast hnat
          exact hfinish 4 0 5 (by norm_num) (by norm_num) (by norm_num) hpow4
        · -- `C2a_tight`: `q₁^(3-2ε) < M * (q₂*q₀)^(1+ε)` et `q₂² < q₁*q₀`
          -- → `q₁^(5 - 5ε) < M^2 * q₀^(3 + 3ε)` → `(q₁*q₂)^(5 - 5ε) < M^3 * q₀^(7 + 2ε)`
          have hq1_abc := he1_ge2_abc he1_2
          have hsq := pow_lt_pow_left₀ hq1_abc (by positivity) (by decide : 2 ≠ 0)
          have hq1_5 : (q₁ : ℝ) ^ (5 - 5 * ε) < M ^ 2 * (q₀ : ℝ) ^ (3 + 3 * ε) := by
            have hL : ((q₁ : ℝ) ^ (3 - 2 * ε)) ^ 2 = (q₁ : ℝ) ^ (6 - 4 * ε) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq₁_rpos.le]; congr 1; push_cast; ring
            have hR : (M * ((q₂ : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) ^ 2 =
                M ^ 2 * ((q₂ : ℝ) ^ 2) ^ (1 + ε) * ((q₀ : ℝ) ^ 2) ^ (1 + ε) := by
              rw [mul_pow, Real.mul_rpow hq₂_rpos.le hq₀_rpos.le, mul_pow,
                ← Real.rpow_natCast ((q₂ : ℝ) ^ _), ← Real.rpow_mul hq₂_rpos.le, mul_comm (1 + ε),
                Real.rpow_mul hq₂_rpos.le, Real.rpow_natCast,
                ← Real.rpow_natCast ((q₀ : ℝ) ^ _), ← Real.rpow_mul hq₀_rpos.le, mul_comm (1 + ε),
                Real.rpow_mul hq₀_rpos.le, Real.rpow_natCast]
              ring
            rw [hL, hR] at hsq
            have hq2_rpow := Real.rpow_lt_rpow (sq_nonneg _) hq2_sq (by linarith : (0 : ℝ) < 1 + ε)
            rw [Real.mul_rpow hq₁_rpos.le hq₀_rpos.le] at hq2_rpow
            have h2 : (q₁ : ℝ) ^ (6 - 4 * ε) <
                M ^ 2 * ((q₁ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ε)) * ((q₀ : ℝ) ^ 2) ^ (1 + ε) :=
              lt_trans hsq (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq2_rpow (by positivity)) (by positivity))
            have hq0_comb : (q₀ : ℝ) ^ (1 + ε) * ((q₀ : ℝ) ^ 2) ^ (1 + ε) = (q₀ : ℝ) ^ (3 + 3 * ε) := by
              rw [← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq₀_rpos.le,
                ← Real.rpow_add hq₀_rpos]
              congr 1; push_cast; ring
            have hq1_split : (q₁ : ℝ) ^ (6 - 4 * ε) = (q₁ : ℝ) ^ (5 - 5 * ε) * (q₁ : ℝ) ^ (1 + ε) := by
              rw [← Real.rpow_add hq₁_rpos]; congr 1; ring
            rw [hq1_split] at h2
            have hR_rew : M ^ 2 * ((q₁ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ε)) * ((q₀ : ℝ) ^ 2) ^ (1 + ε) =
                (M ^ 2 * (q₀ : ℝ) ^ (3 + 3 * ε)) * (q₁ : ℝ) ^ (1 + ε) := by
              rw [← hq0_comb]; ring
            rw [hR_rew] at h2
            exact lt_of_mul_lt_mul_right h2 (by positivity)
          have hprod_sq : ((q₁ * q₂ : ℕ) : ℝ) ^ 2 < (q₁ : ℝ) ^ 3 * (q₀ : ℝ) := by
            rw [Nat.cast_mul, mul_pow]
            calc
              (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 < (q₁ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₀ : ℝ)) :=
                mul_lt_mul_of_pos_left hq2_sq (by positivity)
              _ = (q₁ : ℝ) ^ 3 * (q₀ : ℝ) := by ring
          have h10 : ((q₁ * q₂ : ℕ) : ℝ) ^ (10 - 10 * ε) < M ^ (6 : ℝ) * (q₀ : ℝ) ^ (14 + 4 * ε) := by
            have hα_pos : (0 : ℝ) < 5 - 5 * ε := by linarith
            have h1 := Real.rpow_lt_rpow (sq_nonneg _) hprod_sq hα_pos
            rw [← Real.rpow_natCast ((q₁ * q₂ : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity),
              Real.mul_rpow (by positivity) hq₀_rpos.le, ← Real.rpow_natCast (q₁ : ℝ) 3,
              ← Real.rpow_mul hq₁_rpos.le] at h1
            have hq1_cube := pow_lt_pow_left₀ hq1_5 (by positivity) (by decide : 3 ≠ 0)
            have hq1_3L : ((q₁ : ℝ) ^ (5 - 5 * ε)) ^ 3 = (q₁ : ℝ) ^ ((3 : ℕ) * (5 - 5 * ε)) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq₁_rpos.le]; congr 1; push_cast; ring
            have hq1_3R : (M ^ 2 * (q₀ : ℝ) ^ (3 + 3 * ε)) ^ 3 =
                M ^ (6 : ℝ) * (q₀ : ℝ) ^ (9 + 9 * ε) := by
              rw [mul_pow, ← pow_mul, ← Real.rpow_natCast M 6, ← Real.rpow_natCast ((q₀ : ℝ) ^ _),
                ← Real.rpow_mul hq₀_rpos.le]
              congr 2; push_cast; ring
            rw [hq1_3L, hq1_3R] at hq1_cube
            have h2 := lt_trans h1 (mul_lt_mul_of_pos_right hq1_cube (by positivity))
            have hL_eq : (2 : ℕ) * (5 - 5 * ε) = 10 - 10 * ε := by push_cast; ring
            have hR_eq : M ^ (6 : ℝ) * (q₀ : ℝ) ^ (9 + 9 * ε) * (q₀ : ℝ) ^ (5 - 5 * ε) =
                M ^ (6 : ℝ) * (q₀ : ℝ) ^ (14 + 4 * ε) := by
              rw [mul_assoc, ← Real.rpow_add hq₀_rpos]; congr 2; ring
            rwa [hL_eq, hR_eq] at h2
          exact hfinish (10 - 10 * ε) 6 (14 + 4 * ε) (by linarith) (by linarith) (by linarith) h10
      · -- `a ≥ 2` (`C2b`, exact en `ℕ` !): `q₁² * q₀ ≤ q₁^a * q₀ = q₂² + q₂ + 1 < q₂ * q₀ ⟹ q₁² < q₂ ⟹ (q₁*q₂)² < q₀³`
        have hq1_2_lt : q₁ ^ 2 < q₂ := by
          have h1 : q₁ ^ 2 * q₀ ≤ q₂ ^ 2 + q₂ + 1 := by
            rw [hS₂_eq]; exact Nat.mul_le_mul_right q₀ (Nat.pow_le_pow_right hq₁_p.pos ha2)
          have h2 : q₂ ^ 2 + q₂ + 1 < q₂ * q₀ := by
            have : q₂ + 2 ≤ q₀ := by
              have hq₀_o : Odd q₀ := odd_of_dvd_odd_t12 hd_odd
                (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp))
              have := Nat.odd_iff.mp hq₂_o; have := Nat.odd_iff.mp hq₀_o; omega
            nlinarith
          exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
        have hsq : ((q₁ * q₂ : ℕ) : ℝ) ^ (2 : ℝ) < M ^ (0 : ℝ) * (q₀ : ℝ) ^ (3 : ℝ) := by
          rw [Real.rpow_zero, one_mul, Real.rpow_two,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hnat : (q₁ * q₂) ^ 2 < q₀ ^ 3 := by
            calc
              (q₁ * q₂) ^ 2 = q₁ ^ 2 * q₂ ^ 2 := by ring
              _ < q₂ * q₂ ^ 2 := Nat.mul_lt_mul_of_pos_right hq1_2_lt (pow_pos hq₂_p.pos 2)
              _ = q₂ ^ 3 := by ring
              _ < q₀ ^ 3 := Nat.pow_lt_pow_left hq₂₀ (by decide)
          exact_mod_cast hnat
        exact hfinish 2 0 3 (by norm_num) (by norm_num) (by norm_num) hsq
  · -- Branche `2 ≤ e₂` : `C3` (`e₁ = 1`) et `C4` (`2 ≤ e₁`)
    right
    have hq2_abc := he2_ge2_abc he2_2
    rcases (by omega : e₁ = 1 ∨ 2 ≤ e₁) with he1_1 | he1_2
    · -- `C3` (`e₁ = 1, 2 ≤ e₂`) : `q₁² < q₀` et `q₂^(3-2ε) < M * (q₁*q₀)^(1+ε)` → `(q₁*q₂)^(6-4ε) < M² * q₀^(6+ε)`
      have hq1_sq : (q₁ : ℝ) ^ 2 < (q₀ : ℝ) := by exact_mod_cast he1_q1_sq_lt_q0 he1_1
      have hsq := pow_lt_pow_left₀ hq2_abc (by positivity) (by decide : 2 ≠ 0)
      have hq2_6 : (q₂ : ℝ) ^ (6 - 4 * ε) < M ^ 2 * (q₀ : ℝ) ^ (3 + 3 * ε) := by
        have hL : ((q₂ : ℝ) ^ (3 - 2 * ε)) ^ 2 = (q₂ : ℝ) ^ (6 - 4 * ε) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq₂_rpos.le]; congr 1; push_cast; ring
        have hR : (M * ((q₁ : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) ^ 2 =
            M ^ 2 * ((q₁ : ℝ) ^ 2) ^ (1 + ε) * ((q₀ : ℝ) ^ 2) ^ (1 + ε) := by
          rw [mul_pow, Real.mul_rpow hq₁_rpos.le hq₀_rpos.le, mul_pow,
            ← Real.rpow_natCast ((q₁ : ℝ) ^ _), ← Real.rpow_mul hq₁_rpos.le, mul_comm (1 + ε),
            Real.rpow_mul hq₁_rpos.le, Real.rpow_natCast,
            ← Real.rpow_natCast ((q₀ : ℝ) ^ _), ← Real.rpow_mul hq₀_rpos.le, mul_comm (1 + ε),
            Real.rpow_mul hq₀_rpos.le, Real.rpow_natCast]
          ring
        rw [hL, hR] at hsq
        have hq1_rpow := Real.rpow_lt_rpow (sq_nonneg _) hq1_sq (by linarith : (0 : ℝ) < 1 + ε)
        have h2 := lt_trans hsq (mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hq1_rpow (by positivity)) (by positivity))
        have hq0_comb : (q₀ : ℝ) ^ (1 + ε) * ((q₀ : ℝ) ^ 2) ^ (1 + ε) = (q₀ : ℝ) ^ (3 + 3 * ε) := by
          rw [← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq₀_rpos.le,
            ← Real.rpow_add hq₀_rpos]
          congr 1; push_cast; ring
        rwa [mul_assoc, hq0_comb] at h2
      have hq1_pow : (q₁ : ℝ) ^ (6 - 4 * ε) < (q₀ : ℝ) ^ (3 - 2 * ε) := by
        have h := Real.rpow_lt_rpow (sq_nonneg _) hq1_sq (by linarith : (0 : ℝ) < 3 - 2 * ε)
        rw [← Real.rpow_natCast (q₁ : ℝ) 2, ← Real.rpow_mul hq₁_rpos.le] at h
        simpa only [show (2 : ℕ) * (3 - 2 * ε) = 6 - 4 * ε by push_cast; ring] using h
      have hprod : ((q₁ * q₂ : ℕ) : ℝ) ^ (6 - 4 * ε) < M ^ (2 : ℝ) * (q₀ : ℝ) ^ (6 + ε) := by
        rw [Nat.cast_mul, Real.mul_rpow hq₁_rpos.le hq₂_rpos.le, Real.rpow_two]
        have h1 := mul_lt_mul'' hq1_pow hq2_6 (by positivity) (by positivity)
        have hR : (q₀ : ℝ) ^ (3 - 2 * ε) * (M ^ 2 * (q₀ : ℝ) ^ (3 + 3 * ε)) =
            M ^ 2 * (q₀ : ℝ) ^ (6 + ε) := by
          rw [show (q₀ : ℝ) ^ (3 - 2 * ε) * (M ^ 2 * (q₀ : ℝ) ^ (3 + 3 * ε)) =
              M ^ 2 * ((q₀ : ℝ) ^ (3 - 2 * ε) * (q₀ : ℝ) ^ (3 + 3 * ε)) by ring,
            ← Real.rpow_add hq₀_rpos]
          congr 2; ring
        rwa [hR] at h1
      exact hfinish (6 - 4 * ε) 2 (6 + ε) (by linarith) (by linarith) (by linarith) hprod
    · -- `C4` (`2 ≤ e₁, 2 ≤ e₂`) : multiplier les deux bornes → `(q₁*q₂)^(2-3ε) < M² * q₀^(2+2ε)`
      have hq1_abc := he1_ge2_abc he1_2
      have hmul := mul_lt_mul'' hq1_abc hq2_abc (by positivity) (by positivity)
      have hL : (q₁ : ℝ) ^ (3 - 2 * ε) * (q₂ : ℝ) ^ (3 - 2 * ε) =
          ((q₁ * q₂ : ℕ) : ℝ) ^ (2 - 3 * ε) * ((q₁ * q₂ : ℕ) : ℝ) ^ (1 + ε) := by
        rw [Nat.cast_mul, ← Real.mul_rpow hq₁_rpos.le hq₂_rpos.le, ← Real.rpow_add (by positivity)]
        congr 1; ring
      have hR : M * ((q₂ : ℝ) * (q₀ : ℝ)) ^ (1 + ε) * (M * ((q₁ : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) =
          (M ^ (2 : ℝ) * (q₀ : ℝ) ^ (2 + 2 * ε)) * ((q₁ * q₂ : ℕ) : ℝ) ^ (1 + ε) := by
        rw [Nat.cast_mul, Real.mul_rpow hq₂_rpos.le hq₀_rpos.le,
          Real.mul_rpow hq₁_rpos.le hq₀_rpos.le, Real.mul_rpow hq₁_rpos.le hq₂_rpos.le,
          Real.rpow_two]
        have hq0_sq : (q₀ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ε) = (q₀ : ℝ) ^ (2 + 2 * ε) := by
          rw [← Real.rpow_add hq₀_rpos]; congr 1; ring
        calc
          M * ((q₂ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ε)) *
              (M * ((q₁ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ε)))
              = M ^ 2 * ((q₀ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ε)) *
                  ((q₁ : ℝ) ^ (1 + ε) * (q₂ : ℝ) ^ (1 + ε)) := by ring
          _ = (M ^ 2 * (q₀ : ℝ) ^ (2 + 2 * ε)) * ((q₁ : ℝ) ^ (1 + ε) * (q₂ : ℝ) ^ (1 + ε)) := by
              rw [hq0_sq]
      rw [hL, hR] at hmul
      have hnet : ((q₁ * q₂ : ℕ) : ℝ) ^ (2 - 3 * ε) < M ^ (2 : ℝ) * (q₀ : ℝ) ^ (2 + 2 * ε) :=
        lt_of_mul_lt_mul_right hmul (by positivity)
      exact hfinish (2 - 3 * ε) 2 (2 + 2 * ε) (by linarith) (by linarith) (by linarith) hnet

/-- **[Bloc 2 — Thm 3 (`T12.2` : fermeture 100 % de `ω(d) = 3, q₀ = q_max, e₀ = 3, g = 1`)]** :
Sous `EffectiveABCConjectureStmt K`, sans aucune des 5 clauses auxiliaires de `IsLockCOmegaThreeCaptured`,
pour `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), `e₀ = 3` et `g = 1` :
- à `N = 28` (`M₂₈ := max (K (1 / 28)) 1`) : `(radical P.index : ℝ) < M₂₈ ^ 684` ;
- à `N = 96` (`M₉₆ := max (K (1 / 96)) 1`) : **`(radical P.index : ℝ) < M₉₆ ^ 36`**. -/
theorem alpha_one_omega_three_e0_three_g1_complete_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3) (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    (radical P.index : ℝ) < (max (K (1 / 28)) 1) ^ 684 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 36 := by
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_ge3 : 3 ≤ q₀ := by
    have := hq₁_p.two_le; omega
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
      q₁ * q₂ * q₀ < (q₀ * q₀) * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_p.pos
      _ = q₀ ^ 3 := by ring
  -- `P.s ≤ q₁ * q₂` car `g = 1 ⟹ ¬ (q₀ ∣ P.s)` et `P.s.primeFactors ⊆ {q₁, q₂}`
  have hndvd_s : ¬ q₀ ∣ P.s := by
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hnd := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine (hnd ?_).1
    rw [hg1]
    intro hd2
    have := Nat.le_of_dvd (by decide : 0 < 1 + 1) hd2
    omega
  have hs_le_q12 : P.s ≤ q₁ * q₂ := by
    have hsub : P.s.primeFactors ⊆ {q₁, q₂} := by
      intro r hr
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_s : r ∣ P.s := Nat.dvd_of_mem_primeFactors hr
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_mul_of_dvd_left hr_s (P.u ^ 2), (index_pos_t12 P).ne'⟩
      rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hr_s hndvd_s
    have hs_eq : P.s = ∏ r ∈ P.s.primeFactors, r := by
      have hprod := (Nat.prod_factorization_pow_eq_self P.hs_pos.ne').symm
      change P.s = ∏ r ∈ P.s.factorization.support, r ^ P.s.factorization r at hprod
      rw [Nat.support_factorization] at hprod
      conv_lhs => rw [hprod]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have h1 : 1 ≤ P.s.factorization r :=
        (hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      have hle1 : P.s.factorization r ≤ 1 := by
        by_contra h2
        have hr2 : r * r ∣ P.s := by
          rw [← sq]
          exact dvd_trans (pow_dvd_pow r (by omega : 2 ≤ P.s.factorization r)) (Nat.ordProj_dvd P.s r)
        exact hr_p.not_isUnit (P.hs_squarefree r hr2)
      rw [show P.s.factorization r = 1 by omega, pow_one]
    have hprod_le : ∏ r ∈ P.s.primeFactors, r ≤ ∏ r ∈ ({q₁, q₂} : Finset ℕ), r :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hq₁_p.one_le
        · exact hq₂_p.one_le
    rwa [← hs_eq, Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton] at hprod_le
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  -- Step générique pour `N ∈ {28, 96}`
  have hcore : ∀ (N E : ℕ), 28 ≤ N →
      (0 : ℝ) < 14 - (27 / 2 : ℝ) * (1 + 1 / (N : ℝ)) →
      3 * ((2 + 2 * (1 + 1 / (N : ℝ))) / (14 - (27 / 2 : ℝ) * (1 + 1 / (N : ℝ)))) ≤ (E : ℝ) →
      (2 + 9 * (1 + 1 / (N : ℝ))) / (14 - 12 * (1 + 1 / (N : ℝ))) + 9 ≤ (E : ℝ) →
      (radical P.index : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ E := by
    intro N E hN28 hnet_pos hE_comp hE_nl
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set ε : ℝ := 1 / (N : ℝ)
    have hε_pos : 0 < ε := one_div_pos.mpr hN_rpos
    set M : ℝ := max (K ε) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hM_pos : (0 : ℝ) < M := by linarith
    have hKM : K ε ≤ M := le_max_left _ _
    have h1 := (alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC).1
      n hodd hperf P hα1 q₀ hq₀ hp_dvd P.s 1 (mul_one P.s).symm
      (fun r hr ↦ by simp only [Nat.primeFactors_one, Finset.notMem_empty] at hr) ε hε_pos
    rw [he3, hg1, Nat.cast_one, Real.one_rpow, one_mul, one_pow, one_mul] at h1
    have hq14 : (q₀ : ℝ) ^ 14 < M ^ 2 * ((q₁ * q₂ : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) := by
      have hK2 : K ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hABC ε hε_pos).1.le hKM 2
      have hs_rpow : (P.s : ℝ) ^ (1 + ε) ≤ ((q₁ * q₂ : ℕ) : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hs_le_q12) (by linarith)
      have hR_le : K ε ^ 2 * (P.s : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (((2 * 3 + 6 : ℕ) : ℝ) * (1 + ε)) ≤
          M ^ 2 * ((q₁ * q₂ : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (12 * (1 + ε)) := by
        have h12 : ((2 * 3 + 6 : ℕ) : ℝ) = 12 := by norm_num
        rw [h12]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hK2 hs_rpow (by positivity) (by positivity))
          (by positivity)
      exact lt_of_lt_of_le (by simpa only [(by decide : 4 * 3 + 2 = 14)] using h1) hR_le
    rcases alpha_one_omega_three_small_primes_compression K hABC n hodd hperf P hα1
        q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd N hN28 with hnl | hcomp
    · -- Branche NL : `q₁ * q₂ < M ^ 9`
      have hq12_rpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hnl (by linarith : (0 : ℝ) < 1 + ε)
      rw [← Real.rpow_natCast M 9, ← Real.rpow_mul hM_pos.le] at hq12_rpow
      have hlt := lt_trans hq14 (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hq12_rpow (by positivity)) (by positivity))
      set net_nl : ℝ := 14 - 12 * (1 + ε)
      have hnet_nl_pos : 0 < net_nl := by
        have h1 : ε ≤ 1 / 28 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN28)
        dsimp only [net_nl]; linarith
      have hq_net : (q₀ : ℝ) ^ net_nl < M ^ (2 + 9 * (1 + ε)) := by
        have hL_eq : (q₀ : ℝ) ^ 14 = (q₀ : ℝ) ^ net_nl * (q₀ : ℝ) ^ (12 * (1 + ε)) := by
          rw [← Real.rpow_add hq₀_rpos, ← Real.rpow_natCast (q₀ : ℝ) 14]
          congr 1; dsimp only [net_nl]; ring
        have hM_eq : M ^ 2 * M ^ ((9 : ℕ) * (1 + ε)) = M ^ (2 + 9 * (1 + ε)) := by
          rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; push_cast; rfl
        rw [hL_eq, hM_eq] at hlt
        exact lt_of_mul_lt_mul_right hlt (by positivity)
      have hq0_lt : (q₀ : ℝ) < M ^ ((2 + 9 * (1 + ε)) / net_nl) := by
        have hinv := Real.rpow_lt_rpow (by positivity) hq_net (inv_pos.mpr hnet_nl_pos)
        rw [← Real.rpow_mul hq₀_rpos.le, mul_inv_cancel₀ hnet_nl_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hM_pos.le, ← div_eq_mul_inv] at hinv
        exact hinv
      have hrad_r : (radical P.index : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) * (q₀ : ℝ) := by
        rw [hrad_eq, Nat.cast_mul]
      rw [hrad_r]
      have hprod := mul_lt_mul'' hnl hq0_lt (by positivity) (by positivity)
      have hM_comb : M ^ 9 * M ^ ((2 + 9 * (1 + ε)) / net_nl) =
          M ^ ((2 + 9 * (1 + ε)) / net_nl + 9) := by
        rw [← Real.rpow_natCast M 9, ← Real.rpow_add hM_pos]; congr 1; push_cast; ring
      rw [hM_comb] at hprod
      exact lt_of_lt_of_le hprod (by
        rw [← Real.rpow_natCast M E]
        exact Real.rpow_le_rpow_of_exponent_le hM1 hE_nl)
    · -- Branche compression : `q₁ * q₂ < M ^ 2 * q₀ ^ (3 / 2)`
      have hq12_rpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hcomp (by linarith : (0 : ℝ) < 1 + ε)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M 2,
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hq₀_rpos.le] at hq12_rpow
      have hlt := lt_trans hq14 (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hq12_rpow (by positivity)) (by positivity))
      set net_c : ℝ := 14 - (27 / 2 : ℝ) * (1 + ε)
      have hq_net : (q₀ : ℝ) ^ net_c < M ^ (2 + 2 * (1 + ε)) := by
        have hL_eq : (q₀ : ℝ) ^ 14 = (q₀ : ℝ) ^ net_c * (q₀ : ℝ) ^ ((27 / 2 : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_add hq₀_rpos, ← Real.rpow_natCast (q₀ : ℝ) 14]
          congr 1; dsimp only [net_c]; ring
        have hR_eq : M ^ 2 * (M ^ ((2 : ℕ) * (1 + ε)) * (q₀ : ℝ) ^ ((3 : ℝ) / 2 * (1 + ε))) *
            (q₀ : ℝ) ^ (12 * (1 + ε)) =
            M ^ (2 + 2 * (1 + ε)) * (q₀ : ℝ) ^ ((27 / 2 : ℝ) * (1 + ε)) := by
          have hM' : M ^ 2 * M ^ ((2 : ℕ) * (1 + ε)) = M ^ (2 + 2 * (1 + ε)) := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; push_cast; rfl
          have hq' : (q₀ : ℝ) ^ ((3 : ℝ) / 2 * (1 + ε)) * (q₀ : ℝ) ^ (12 * (1 + ε)) =
              (q₀ : ℝ) ^ ((27 / 2 : ℝ) * (1 + ε)) := by
            rw [← Real.rpow_add hq₀_rpos]; congr 1; ring
          calc
            M ^ 2 * (M ^ ((2 : ℕ) * (1 + ε)) * (q₀ : ℝ) ^ ((3 : ℝ) / 2 * (1 + ε))) *
                (q₀ : ℝ) ^ (12 * (1 + ε))
                = (M ^ 2 * M ^ ((2 : ℕ) * (1 + ε))) *
                    ((q₀ : ℝ) ^ ((3 : ℝ) / 2 * (1 + ε)) * (q₀ : ℝ) ^ (12 * (1 + ε))) := by ring
            _ = M ^ (2 + 2 * (1 + ε)) * (q₀ : ℝ) ^ ((27 / 2 : ℝ) * (1 + ε)) := by rw [hM', hq']
        rw [hL_eq, hR_eq] at hlt
        exact lt_of_mul_lt_mul_right hlt (by positivity)
      have hq0_lt : (q₀ : ℝ) < M ^ ((2 + 2 * (1 + ε)) / net_c) := by
        have hinv := Real.rpow_lt_rpow (by positivity) hq_net (inv_pos.mpr hnet_pos)
        rw [← Real.rpow_mul hq₀_rpos.le, mul_inv_cancel₀ hnet_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hM_pos.le, ← div_eq_mul_inv] at hinv
        exact hinv
      have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
      have hcube := pow_lt_pow_left₀ hq0_lt hq₀_rpos.le (by decide : 3 ≠ 0)
      rw [← Real.rpow_natCast (M ^ _) 3, ← Real.rpow_mul hM_pos.le,
        mul_comm _ ((3 : ℕ) : ℝ)] at hcube
      exact lt_of_lt_of_le (lt_trans hrad_r hcube) (by
        rw [← Real.rpow_natCast M E]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by simpa only [Nat.cast_ofNat] using hE_comp))
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hcore 28 684 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using hcore 96 36 (by decide) (by norm_num) (by norm_num) (by norm_num)

/-! ### Bloc 3 (`T12.3`) — Élimination universelle de `g` (y compris `1 < g_unram`) -/

private theorem eq1_elim_g_t12
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ e₀ g R' : ℕ} (P : OddPerfectParams n)
    (hq₀_p : q₀.Prime) (hq₀_ge3 : 3 ≤ q₀) (hg_pos : 0 < g) (hR'_pos : 0 < R')
    (hσ_eq_gp : σ 1 (q₀ ^ (2 * e₀)) = g * P.p)
    (hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R')
    {ε : ℝ} (hε : 0 < ε) :
    (g : ℝ) ^ (1 + ε) <
      K ε * (R' : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε) := by
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hR'_rpos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
  have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have heq1 : 1 + (q₀ - 1) * (g * P.p) = q₀ ^ (2 * e₀ + 1) := by
    rw [← hσ_eq_gp]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
  have hb1_pos : 0 < (q₀ - 1) * (g * P.p) := Nat.mul_pos (by omega) (Nat.mul_pos hg_pos P.hp_prime.pos)
  have habc1 := hABC_ineq 1 ((q₀ - 1) * (g * P.p)) (q₀ ^ (2 * e₀ + 1))
    Nat.zero_lt_one hb1_pos heq1 (Nat.coprime_one_left _)
  set R₁ : ℕ := (q₀ - 1) * R' * P.p * q₀
  have hR₁_pos : 0 < R₁ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hR'_pos) P.hp_prime.pos) hq₀_p.pos
  have hrad1 : radical (1 * ((q₀ - 1) * (g * P.p)) * q₀ ^ (2 * e₀ + 1)) ≤ R₁ := by
    refine radical_le_of_primeFactors_dvd hR₁_pos fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ ((q₀ - 1) * (g * P.p)) * q₀ ^ (2 * e₀ + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrb | hrq
    · rcases hr_p.dvd_mul.mp hrb with hr1 | hrgp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 R') P.p) q₀
      · rcases hr_p.dvd_mul.mp hrgp with hrg | hrp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hrad_g_dvd r hr_p hrg) (q₀ - 1)) P.p) q₀
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrp ((q₀ - 1) * R')) q₀
    · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrq) _
  have hgR1_lt : g * R₁ < R' * q₀ ^ (2 * e₀ + 2) := by
    have hgp_lt : (q₀ - 1) * (g * P.p) < q₀ ^ (2 * e₀ + 1) := by omega
    calc
      g * R₁ = ((q₀ - 1) * (g * P.p)) * (R' * q₀) := by dsimp only [R₁]; ring
      _ < q₀ ^ (2 * e₀ + 1) * (R' * q₀) :=
          Nat.mul_lt_mul_of_pos_right hgp_lt (Nat.mul_pos hR'_pos hq₀_p.pos)
      _ = R' * q₀ ^ (2 * e₀ + 2) := by rw [pow_succ]; ring
  have hc1_lt : (q₀ : ℝ) ^ (2 * e₀ + 1) < K ε * (R₁ : ℝ) ^ (1 + ε) := by
    have h1 := lt_of_lt_of_le habc1 (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hrad1 : (radical _ : ℝ) ≤ (R₁ : ℝ)) (by linarith)) hK_pos.le)
    simpa only [Nat.cast_pow] using h1
  have hmul := mul_lt_mul_of_pos_left hc1_lt (by positivity : (0 : ℝ) < (g : ℝ) ^ (1 + ε))
  have hR1_rew : (g : ℝ) ^ (1 + ε) * (K ε * (R₁ : ℝ) ^ (1 + ε)) =
      K ε * ((g * R₁ : ℕ) : ℝ) ^ (1 + ε) := by
    rw [Nat.cast_mul g R₁, Real.mul_rpow hg_rpos.le (Nat.cast_nonneg R₁)]; ring
  rw [hR1_rew] at hmul
  have hgR1_r : ((g * R₁ : ℕ) : ℝ) < (R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2) := by exact_mod_cast hgR1_lt
  have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hgR1_r (by linarith : (0 : ℝ) < 1 + ε)
  rw [Real.mul_rpow hR'_rpos.le (by positivity), ← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 2),
    ← Real.rpow_mul hq₀_rpos.le] at hrpow
  have h2 := lt_trans hmul (mul_lt_mul_of_pos_left hrpow hK_pos)
  have hq_split : (q₀ : ℝ) ^ (((2 * e₀ + 2 : ℕ) : ℝ) * (1 + ε)) =
      (q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε) * (q₀ : ℝ) ^ (2 * e₀ + 1) := by
    rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 1), ← Real.rpow_add hq₀_rpos]
    congr 1; push_cast; ring
  rw [hq_split] at h2
  have hR_reord : K ε * ((R' : ℝ) ^ (1 + ε) *
      ((q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε) * (q₀ : ℝ) ^ (2 * e₀ + 1))) =
      (K ε * (R' : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε)) *
        (q₀ : ℝ) ^ (2 * e₀ + 1) := by ring
  rw [hR_reord] at h2
  exact lt_of_mul_lt_mul_right h2 (by positivity)

private theorem eq2_elim_g_t12
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ e₀ g R' : ℕ} (P : OddPerfectParams n)
    (hq₀_p : q₀.Prime) (hq₀_o : Odd q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hg_pos : 0 < g) (hR'_pos : 0 < R') (hrad_eq : q₀ * R' = radical P.index)
    (h3g_lt : 3 * g < q₀ ^ (2 * e₀)) (ha_ge1 : 1 ≤ g * (q₀ - 1) - 1)
    (habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2)
    (hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R')
    {ε : ℝ} (hε : 0 < ε) :
    (q₀ : ℝ) ^ (4 * e₀ + 2) <
      K ε ^ 2 * (g : ℝ) ^ (1 + ε) * (R' : ℝ) ^ (2 + 2 * ε) *
        (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) := by
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hR'_rpos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
  have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  set a : ℕ := g * (q₀ - 1) - 1
  set b : ℕ := q₀ ^ (2 * e₀ + 1)
  set c : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hb_pos : 0 < b := pow_pos hq₀_p.pos (2 * e₀ + 1)
  set G : ℕ := Nat.gcd a b
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left b ha_ge1
  have hG_dvd_a : G ∣ a := Nat.gcd_dvd_left a b
  have hG_dvd_b : G ∣ b := Nat.gcd_dvd_right a b
  have hG_dvd_c : G ∣ c := by rw [← habc2_eq]; exact dvd_add hG_dvd_a hG_dvd_b
  set a' : ℕ := a / G
  set b' : ℕ := b / G
  set c' : ℕ := c / G
  have ha_eq : G * a' = a := Nat.mul_div_cancel' hG_dvd_a
  have hb_eq : G * b' = b := Nat.mul_div_cancel' hG_dvd_b
  have hc_eq : G * c' = c := Nat.mul_div_cancel' hG_dvd_c
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha_ge1 hG_dvd_a) hG_pos
  have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb_pos hG_dvd_b) hG_pos
  have habc'_eq : a' + b' = c' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, ha_eq, hb_eq, hc_eq]; exact habc2_eq)
  have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hG_pos
  have habc2 := hABC_ineq a' b' c' ha'_pos hb'_pos habc'_eq hcop'
  set R₂ : ℕ := a' * (q₀ - 1) * q₀ * R' * P.v
  have hR₂_pos : 0 < R₂ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha'_pos (by omega)) hq₀_p.pos) hR'_pos)
      P.hv_pos
  have hrad2 : radical (a' * b' * c') ≤ R₂ := by
    refine radical_le_of_primeFactors_dvd hR₂_pos fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ a' * b' * c' := Nat.dvd_of_mem_primeFactors hr
    rcases hr_p.dvd_mul.mp hr_dvd with hrab | hrc'
    · rcases hr_p.dvd_mul.mp hrab with hra' | hrb'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hra' (q₀ - 1)) q₀) R') P.v
      · have hrb : r ∣ b := dvd_trans hrb' ⟨G, by rw [mul_comm]; exact hb_eq.symm⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrb) (a' * (q₀ - 1))) R') P.v
    · have hrc : r ∣ c := dvd_trans hrc' ⟨G, by rw [mul_comm]; exact hc_eq.symm⟩
      dsimp only [c] at hrc
      rcases hr_p.dvd_mul.mp hrc with hrc1 | hrv2
      · rcases hr_p.dvd_mul.mp hrc1 with hrc2 | hrs
        · rcases hr_p.dvd_mul.mp hrc2 with hr2g | hrq1
          · rcases hr_p.dvd_mul.mp hr2g with hr2 | hrg
            · have h2_q1 : 2 ∣ q₀ - 1 := by have := Nat.odd_iff.mp hq₀_o; omega
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (dvd_trans hr2 h2_q1) a') q₀) R') P.v
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (hrad_g_dvd r hr_p hrg) (a' * (q₀ - 1) * q₀)) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hrq1 a') q₀) R') P.v
        · have hr_d : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr_p, dvd_mul_of_dvd_left hrs (P.u ^ 2), (index_pos_t12 P).ne'⟩
          have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
          exact dvd_mul_of_dvd_left (by
            have : a' * (q₀ - 1) * q₀ * R' = a' * (q₀ - 1) * (q₀ * R') := by ring
            rw [this]; exact dvd_mul_of_dvd_right hr_rad _) P.v
      · exact dvd_mul_of_dvd_right (hr_p.dvd_of_dvd_pow hrv2) _
  have hGR2_sq : G ^ 2 * R₂ ^ 2 < g * R' ^ 2 * q₀ ^ (2 * e₀ + 6) := by
    have ha_lt : a < g * (q₀ - 1) := by dsimp only [a]; omega
    have hgv2_lt : g * (q₀ - 1) * P.v ^ 2 < b := by
      have hgb : g * (q₀ - 1) < b := by
        have h1 : g * (q₀ - 1) < 3 * g * q₀ := by
          have : q₀ - 1 < q₀ := by omega
          have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left this hg_pos
          have h1b : g * q₀ ≤ 3 * g * q₀ := by
            calc g * q₀ = 1 * (g * q₀) := (one_mul _).symm
              _ ≤ 3 * (g * q₀) := Nat.mul_le_mul_right _ (by decide)
              _ = 3 * g * q₀ := by ring
          exact lt_of_lt_of_le h1a h1b
        have h2 : 3 * g * q₀ < q₀ ^ (2 * e₀ + 1) := by
          rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_p.pos
        exact lt_trans h1 h2
      have hc_lt2b : c < 2 * b := by rw [← habc2_eq]; omega
      have h1 : 2 * (g * (q₀ - 1) * P.v ^ 2) ≤ c := by
        dsimp only [c]
        calc
          2 * (g * (q₀ - 1) * P.v ^ 2) = 2 * g * (q₀ - 1) * 1 * P.v ^ 2 := by ring
          _ ≤ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ P.hs_pos)
      omega
    have hq1_lt : q₀ - 1 < q₀ := by omega
    have hGa'_sq : G ^ 2 * a' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
      rw [show G ^ 2 * a' ^ 2 = (G * a') ^ 2 by ring, ha_eq, ← mul_pow]
      exact Nat.pow_lt_pow_left ha_lt (by decide : 2 ≠ 0)
    have hq1_pos : 0 < q₀ - 1 := by omega
    calc
      G ^ 2 * R₂ ^ 2 = (G ^ 2 * a' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 2 * P.v ^ 2 := by
          dsimp only [R₂]; ring
      _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 2 * P.v ^ 2 := by
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos P.hv_pos 2)
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 2)
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
          exact Nat.mul_lt_mul_of_pos_right hGa'_sq (pow_pos hq1_pos 2)
      _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 2 * (g * (q₀ - 1) * P.v ^ 2) := by ring
      _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 2 * b :=
          Nat.mul_lt_mul_of_pos_left hgv2_lt
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_pos (pow_pos hq1_pos 3))
              (pow_pos hq₀_p.pos 2)) (pow_pos hR'_pos 2))
      _ < g * q₀ ^ 3 * q₀ ^ 2 * R' ^ 2 * b := by
          refine Nat.mul_lt_mul_of_pos_right ?_ hb_pos
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 2)
          refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_p.pos 2)
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq1_lt (by decide)) hg_pos
      _ = g * R' ^ 2 * q₀ ^ (2 * e₀ + 6) := by
          dsimp only [b]; rw [show q₀ ^ (2 * e₀ + 6) = q₀ ^ 3 * q₀ ^ 2 * q₀ ^ (2 * e₀ + 1) by
            rw [← pow_add, ← pow_add]; congr 1; omega]; ring
  have hb'_lt : (b' : ℝ) < K ε * (R₂ : ℝ) ^ (1 + ε) :=
    lt_trans (by exact_mod_cast (by omega : b' < c'))
      (lt_of_lt_of_le habc2 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast hrad2 : (radical _ : ℝ) ≤ (R₂ : ℝ)) (by linarith)) hK_pos.le))
  have hsq := pow_lt_pow_left₀ hb'_lt (by positivity) (by decide : 2 ≠ 0)
  have hsq_R : (K ε * (R₂ : ℝ) ^ (1 + ε)) ^ 2 = K ε ^ 2 * ((R₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
    rw [mul_pow, ← Real.rpow_natCast ((R₂ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg R₂),
      mul_comm (1 + ε), Real.rpow_mul (Nat.cast_nonneg R₂), Real.rpow_natCast, Nat.cast_pow]
  rw [hsq_R] at hsq
  have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG_pos
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG_pos
  have hG2_le : (G : ℝ) ^ 2 ≤ ((G ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (G : ℝ) 2, ← Real.rpow_mul hG_pos_r.le]
    exact Real.rpow_le_rpow_of_exponent_le hG_ge1 (by push_cast; linarith)
  have hmulG := mul_lt_mul_of_pos_left hsq (by positivity : (0 : ℝ) < ((G ^ 2 : ℕ) : ℝ) ^ (1 + ε))
  have hL_le : (q₀ : ℝ) ^ (4 * e₀ + 2) ≤ ((G ^ 2 : ℕ) : ℝ) ^ (1 + ε) * (b' : ℝ) ^ 2 := by
    have hb_sq : (q₀ : ℝ) ^ (4 * e₀ + 2) = (G : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by
      have hnat : q₀ ^ (4 * e₀ + 2) = G ^ 2 * b' ^ 2 := by
        rw [show G ^ 2 * b' ^ 2 = (G * b') ^ 2 by ring, hb_eq]
        dsimp only [b]; rw [← pow_mul]; congr 1; ring
      exact_mod_cast hnat
    rw [hb_sq]
    exact mul_le_mul_of_nonneg_right hG2_le (sq_nonneg _)
  have hR_rew : ((G ^ 2 : ℕ) : ℝ) ^ (1 + ε) * (K ε ^ 2 * ((R₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε)) =
      K ε ^ 2 * ((G ^ 2 * R₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
    rw [Nat.cast_mul (G ^ 2) (R₂ ^ 2), Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
  rw [hR_rew] at hmulG
  have hGR2_r : ((G ^ 2 * R₂ ^ 2 : ℕ) : ℝ) <
      (g : ℝ) * (R' : ℝ) ^ 2 * (q₀ : ℝ) ^ (2 * e₀ + 6) := by exact_mod_cast hGR2_sq
  have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hGR2_r (by linarith : (0 : ℝ) < 1 + ε)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hg_rpos.le (sq_nonneg _),
    ← Real.rpow_natCast (R' : ℝ) 2, ← Real.rpow_mul hR'_rpos.le,
    ← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 6), ← Real.rpow_mul hq₀_rpos.le] at hrpow
  have hR'_exp : ((2 : ℕ) : ℝ) * (1 + ε) = 2 + 2 * ε := by push_cast; ring
  rw [hR'_exp] at hrpow
  have hfin := lt_trans (lt_of_le_of_lt hL_le hmulG) (mul_lt_mul_of_pos_left hrpow (by positivity))
  simpa only [mul_assoc] using hfin

/-- **[Bloc 3 — Thm 4 (`T12.3`, LEMME MAÎTRE UNIVERSEL)]** :
Sous `EffectiveABCConjectureStmt K`, pour **tout** nombre parfait impair à `P.α = 1`, **tout**
`q₀ ∈ P.m.primeFactors` avec `P.p ∣ σ 1 (q₀ ^ (2 * e₀))` (**sans supposer `q₀ = q_max` ni
`g ∣ 2 e₀ + 1`** !), en posant `R' := radical P.index / q₀`, pour tout `ε > 0` :
`(q₀ : ℝ) ^ (4 * e₀ + 2) < K ε ^ 3 * (R' : ℝ) ^ (3 + 3 * ε) * (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε)`. -/
theorem alpha_one_universal_two_eq_abc_elim_g
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ε : ℝ) (hε : 0 < ε) :
    let e₀ := P.m.factorization q₀
    let R' := radical P.index / q₀
    (q₀ : ℝ) ^ (4 * e₀ + 2) <
      K ε ^ 3 * (R' : ℝ) ^ (3 + 3 * ε) *
        (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) := by
  intro e₀ R'
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_t12 hodd P hα1 hq₀ hp_dvd
  have hq₀_o : Odd q₀ := odd_of_dvd_odd_t12 (index_odd_t12 hodd P) (Nat.dvd_of_mem_primeFactors hq₀_d)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_o; omega
  have hq₀_dvd_rad : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq₀_d
  have hrad_eq : q₀ * R' = radical P.index := Nat.mul_div_cancel' hq₀_dvd_rad
  have hR'_pos : 0 < R' := by have := radical_pos_t12 P.index; nlinarith
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  have hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R' := by
    intro r hr hrg
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrg hg_dvd_d, (index_pos_t12 P).ne'⟩
    have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
    have hr_ne : r ≠ q₀ := fun heq ↦ hr.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hrg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hr hq₀_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hR'_rpos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
  have heq1_bd := eq1_elim_g_t12 K hABC P hq₀_p hq₀_ge3 hg_pos hR'_pos hσ_eq_gp hrad_g_dvd hε
  have heq2_bd := eq2_elim_g_t12 K hABC P hq₀_p hq₀_o hq₀_ge3 hg_pos hR'_pos hrad_eq
    h3g_lt ha_ge1 habc2_eq hrad_g_dvd hε
  have hcomb := lt_trans heq2_bd (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left heq1_bd (pow_pos hK_pos 2)) (by positivity))
    (by positivity))
  have hR_simpl :
      K ε ^ 2 * (K ε * (R' : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε)) *
          (R' : ℝ) ^ (2 + 2 * ε) * (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) =
        K ε ^ 3 * (R' : ℝ) ^ (3 + 3 * ε) *
          (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) := by
    have hR'_c : (R' : ℝ) ^ (1 + ε) * (R' : ℝ) ^ (2 + 2 * ε) = (R' : ℝ) ^ (3 + 3 * ε) := by
      rw [← Real.rpow_add hR'_rpos]; congr 1; ring
    have hq₀_c : (q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε) *
        (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) =
        (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) := by
      rw [← Real.rpow_add hq₀_rpos]; congr 1; push_cast; ring
    calc
      K ε ^ 2 * (K ε * (R' : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε)) *
          (R' : ℝ) ^ (2 + 2 * ε) * (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε))
          = (K ε ^ 2 * K ε) * ((R' : ℝ) ^ (1 + ε) * (R' : ℝ) ^ (2 + 2 * ε)) *
              ((q₀ : ℝ) ^ ((1 : ℝ) + ((2 * e₀ + 2 : ℕ) : ℝ) * ε) *
                (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε))) := by ring
      _ = K ε ^ 3 * (R' : ℝ) ^ (3 + 3 * ε) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) := by
          rw [hR'_c, hq₀_c]; ring
  rwa [hR_simpl] at hcomb

/-- **[Bloc 3 — Thm 5 (`T12.3` : fermeture 100 % de `ω(d) = 3, q₀ = q_max, 5 ≤ e₀` pour TOUT `g ≥ 1`)]** :
Sans supposer `g ∣ 2 * e₀ + 1`, pour tout `5 ≤ e₀` :
- à `N = 66` (`M₆₆ := max (K (1 / 66)) 1`) : `(radical P.index : ℝ) < M₆₆ ^ 3600` ;
- à `N = 96` (`M₉₆ := max (K (1 / 96)) 1`) : **`(radical P.index : ℝ) < M₉₆ ^ 169`**. -/
theorem alpha_one_omega_three_e0_ge_five_any_g_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₂ q₀ : ℕ) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he5 : 5 ≤ P.m.factorization q₀) :
    (radical P.index : ℝ) < (max (K (1 / 66)) 1) ^ 3600 ∧
    (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 169 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  have hR'_eq : radical P.index / q₀ = q₁ * q₂ := by
    rw [hrad_eq, Nat.mul_div_cancel _ hq₀_p.pos]
  have hrad_lt_q03 : radical P.index < q₀ ^ 3 := by
    rw [hrad_eq]
    have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
    calc
      q₁ * q₂ * q₀ < (q₀ * q₀) * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_p.pos
      _ = q₀ ^ 3 := by ring
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_real : (5 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he5
  have hcore : ∀ (N E : ℕ), 66 ≤ N →
      (0 : ℝ) < 1 / 2 - (65 / 2 : ℝ) * (1 / (N : ℝ)) →
      3 * ((3 + 6 * (1 + 1 / (N : ℝ))) / (1 / 2 - (65 / 2 : ℝ) * (1 / (N : ℝ)))) ≤ (E : ℝ) →
      (3 + 27 * (1 + 1 / (N : ℝ))) / (5 - 28 * (1 / (N : ℝ))) + 9 ≤ (E : ℝ) →
      (radical P.index : ℝ) < (max (K (1 / (N : ℝ))) 1) ^ E := by
    intro N E hN66 hnet_pos hE_comp hE_nl
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set ε : ℝ := 1 / (N : ℝ)
    have hε_pos : 0 < ε := one_div_pos.mpr hN_rpos
    have hε_le : ε ≤ 1 / 66 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN66)
    set M : ℝ := max (K ε) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hM_pos : (0 : ℝ) < M := by linarith
    have hKM : K ε ≤ M := le_max_left _ _
    have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd ε hε_pos
    dsimp only at hu
    rw [hR'_eq] at hu
    have huM : (q₀ : ℝ) ^ (4 * e₀ + 2) <
        M ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * ε) *
          (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) := by
      have hK3 : K ε ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (hABC ε hε_pos).1.le hKM 3
      exact lt_of_lt_of_le hu (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK3 (by positivity)) (by positivity))
    rcases alpha_one_omega_three_small_primes_compression K hABC n hodd hperf P hα1
        q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd N (by omega) with hnl | hcomp
    · -- Branche NL : `q₁ * q₂ < M ^ 9`
      have hq12_rpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hnl (by linarith : (0 : ℝ) < 3 + 3 * ε)
      rw [← Real.rpow_natCast M 9, ← Real.rpow_mul hM_pos.le] at hq12_rpow
      have hlt := lt_trans huM (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hq12_rpow (by positivity)) (by positivity))
      set net_nl : ℝ := 5 - 28 * ε
      have hnet_nl_pos : 0 < net_nl := by dsimp only [net_nl]; linarith
      have hexp_ge : net_nl + (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) ≤
          ((4 * e₀ + 2 : ℕ) : ℝ) := by
        dsimp only [net_nl]; push_cast; nlinarith
      have hL_le : (q₀ : ℝ) ^ net_nl * (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) ≤
          (q₀ : ℝ) ^ (4 * e₀ + 2) := by
        rw [← Real.rpow_add hq₀_rpos, ← Real.rpow_natCast (q₀ : ℝ) (4 * e₀ + 2)]
        exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hexp_ge
      have hM_eq : M ^ 3 * M ^ ((9 : ℕ) * (3 + 3 * ε)) = M ^ (3 + 27 * (1 + ε)) := by
        rw [← Real.rpow_natCast M 3, ← Real.rpow_add hM_pos]; congr 1; push_cast; ring
      rw [hM_eq] at hlt
      have hq_net : (q₀ : ℝ) ^ net_nl < M ^ (3 + 27 * (1 + ε)) :=
        lt_of_mul_lt_mul_right (lt_of_le_of_lt hL_le hlt) (by positivity)
      have hq0_lt : (q₀ : ℝ) < M ^ ((3 + 27 * (1 + ε)) / net_nl) := by
        have hinv := Real.rpow_lt_rpow (by positivity) hq_net (inv_pos.mpr hnet_nl_pos)
        rw [← Real.rpow_mul hq₀_rpos.le, mul_inv_cancel₀ hnet_nl_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hM_pos.le, ← div_eq_mul_inv] at hinv
        exact hinv
      have hrad_r : (radical P.index : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) * (q₀ : ℝ) := by
        rw [hrad_eq, Nat.cast_mul]
      rw [hrad_r]
      have hprod := mul_lt_mul'' hnl hq0_lt (by positivity) (by positivity)
      have hM_comb : M ^ 9 * M ^ ((3 + 27 * (1 + ε)) / net_nl) =
          M ^ ((3 + 27 * (1 + ε)) / net_nl + 9) := by
        rw [← Real.rpow_natCast M 9, ← Real.rpow_add hM_pos]; congr 1; push_cast; ring
      rw [hM_comb] at hprod
      exact lt_of_lt_of_le hprod (by
        rw [← Real.rpow_natCast M E]
        exact Real.rpow_le_rpow_of_exponent_le hM1 hE_nl)
    · -- Branche compression : `q₁ * q₂ < M ^ 2 * q₀ ^ (3 / 2)`
      have hq12_rpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hcomp (by linarith : (0 : ℝ) < 3 + 3 * ε)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M 2,
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hq₀_rpos.le] at hq12_rpow
      have hlt := lt_trans huM (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hq12_rpow (by positivity)) (by positivity))
      set net_c : ℝ := 1 / 2 - (65 / 2 : ℝ) * ε
      set rhs_q : ℝ := (3 / 2 : ℝ) * (3 + 3 * ε) + (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε)
      have hexp_ge : net_c + rhs_q ≤ ((4 * e₀ + 2 : ℕ) : ℝ) := by
        dsimp only [net_c, rhs_q]; push_cast; nlinarith
      have hL_le : (q₀ : ℝ) ^ net_c * (q₀ : ℝ) ^ rhs_q ≤ (q₀ : ℝ) ^ (4 * e₀ + 2) := by
        rw [← Real.rpow_add hq₀_rpos, ← Real.rpow_natCast (q₀ : ℝ) (4 * e₀ + 2)]
        exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hexp_ge
      have hR_eq : M ^ 3 * (M ^ ((2 : ℕ) * (3 + 3 * ε)) * (q₀ : ℝ) ^ ((3 : ℝ) / 2 * (3 + 3 * ε))) *
          (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) =
          M ^ (3 + 6 * (1 + ε)) * (q₀ : ℝ) ^ rhs_q := by
        have hM' : M ^ 3 * M ^ ((2 : ℕ) * (3 + 3 * ε)) = M ^ (3 + 6 * (1 + ε)) := by
          rw [← Real.rpow_natCast M 3, ← Real.rpow_add hM_pos]; congr 1; push_cast; ring
        have hq' : (q₀ : ℝ) ^ ((3 : ℝ) / 2 * (3 + 3 * ε)) *
            (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) =
            (q₀ : ℝ) ^ rhs_q := by
          rw [← Real.rpow_add hq₀_rpos]
        calc
          M ^ 3 * (M ^ ((2 : ℕ) * (3 + 3 * ε)) * (q₀ : ℝ) ^ ((3 : ℝ) / 2 * (3 + 3 * ε))) *
              (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε)
              = (M ^ 3 * M ^ ((2 : ℕ) * (3 + 3 * ε))) *
                  ((q₀ : ℝ) ^ ((3 : ℝ) / 2 * (3 + 3 * ε)) *
                    (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε)) := by ring
          _ = M ^ (3 + 6 * (1 + ε)) * (q₀ : ℝ) ^ rhs_q := by rw [hM', hq']
      rw [hR_eq] at hlt
      have hq_net : (q₀ : ℝ) ^ net_c < M ^ (3 + 6 * (1 + ε)) :=
        lt_of_mul_lt_mul_right (lt_of_le_of_lt hL_le hlt) (by positivity)
      have hq0_lt : (q₀ : ℝ) < M ^ ((3 + 6 * (1 + ε)) / net_c) := by
        have hinv := Real.rpow_lt_rpow (by positivity) hq_net (inv_pos.mpr hnet_pos)
        rw [← Real.rpow_mul hq₀_rpos.le, mul_inv_cancel₀ hnet_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hM_pos.le, ← div_eq_mul_inv] at hinv
        exact hinv
      have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
      have hcube := pow_lt_pow_left₀ hq0_lt hq₀_rpos.le (by decide : 3 ≠ 0)
      rw [← Real.rpow_natCast (M ^ _) 3, ← Real.rpow_mul hM_pos.le,
        mul_comm _ ((3 : ℕ) : ℝ)] at hcube
      exact lt_of_lt_of_le (lt_trans hrad_r hcube) (by
        rw [← Real.rpow_natCast M E]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by simpa only [Nat.cast_ofNat] using hE_comp))
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hcore 66 3600 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using hcore 96 169 (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- **[Bloc 3 — Thm 6 (`T12.3` général pour TOUT `k = ω(d) ≥ 2`, TOUT `g ≥ 1`)]** :
Pour `P.α = 1`, `omega P.index = k ≥ 2`, `q₀ = max(d.pf)` et `3 * k + 3 ≤ 2 * e₀` (sans `g ∣ 2 e₀ + 1`),
à `N_k := 9 * k + 12` :
`(q₀ : ℝ) < K (1 / (N_k : ℝ)) ^ (3 * N_k)` et `(radical P.index : ℝ) < K (1 / (N_k : ℝ)) ^ (3 * k * N_k)`. -/
theorem alpha_one_parametric_k_any_g_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n k : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hk2 : 2 ≤ k) (hωk : omega P.index = k)
    (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_max : ∀ q ∈ P.index.primeFactors, q ≤ q₀)
    (he_ge : 3 * k + 3 ≤ 2 * P.m.factorization q₀) :
    let N_k := 9 * k + 12
    (q₀ : ℝ) < K (1 / (N_k : ℝ)) ^ (3 * N_k) ∧
    (radical P.index : ℝ) < K (1 / (N_k : ℝ)) ^ (3 * k * N_k) := by
  intro N_k
  have hN_rpos : (0 : ℝ) < (N_k : ℝ) := by exact_mod_cast (by omega : 0 < N_k)
  set ε : ℝ := 1 / (N_k : ℝ)
  have hε_pos : 0 < ε := one_div_pos.mpr hN_rpos
  have hK_pos := (hABC ε hε_pos).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_t12 hodd P hα1 hq₀ hp_dvd
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_le
  set e₀ : ℕ := P.m.factorization q₀
  set R' : ℕ := radical P.index / q₀
  have hq₀_dvd_rad : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq₀_d
  have hrad_eq : q₀ * R' = radical P.index := Nat.mul_div_cancel' hq₀_dvd_rad
  have hR'_le : R' < q₀ ^ (k - 1) := by
    have hcard : (P.index.primeFactors.erase q₀).card = k - 1 := by
      rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hωk
    have hprod_lt : ∏ q ∈ P.index.primeFactors.erase q₀, q < q₀ ^ (k - 1) := by
      obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < (P.index.primeFactors.erase q₀).card)
      have hq₁_lt : q₁ < q₀ :=
        lt_of_le_of_ne (hq₀_max q₁ (Finset.mem_of_mem_erase hq₁)) (Finset.ne_of_mem_erase hq₁)
      calc
        ∏ q ∈ P.index.primeFactors.erase q₀, q
            = q₁ * ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q :=
              (Finset.mul_prod_erase _ _ hq₁).symm
        _ < q₀ * ∏ _q ∈ (P.index.primeFactors.erase q₀).erase q₁, q₀ := by
              have hle : ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q ≤
                  ∏ _q ∈ (P.index.primeFactors.erase q₀).erase q₁, q₀ :=
                Finset.prod_le_prod fun q hq ↦ hq₀_max q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
              have hpos : 0 < ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q :=
                Finset.prod_pos fun q hq ↦
                  (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).pos
              exact Nat.mul_lt_mul_of_lt_of_le' hq₁_lt hle hpos
        _ = q₀ ^ (k - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem hq₁, ← pow_succ', hcard,
                Nat.sub_add_cancel (by omega : 1 ≤ k - 1)]
    have hrad_split : radical P.index = q₀ * ∏ q ∈ P.index.primeFactors.erase q₀, q := by
      unfold radical; exact (Finset.mul_prod_erase _ _ hq₀_d).symm
    have hR'_eq' : R' = ∏ q ∈ P.index.primeFactors.erase q₀, q :=
      Nat.eq_of_mul_eq_mul_left hq₀_p.pos (by rw [hrad_eq, hrad_split])
    rwa [hR'_eq']
  have hrad_lt_qk : radical P.index < q₀ ^ k := by
    rw [← hrad_eq]
    calc
      q₀ * R' < q₀ * q₀ ^ (k - 1) := Nat.mul_lt_mul_of_pos_left hR'_le hq₀_p.pos
      _ = q₀ ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd ε hε_pos
  dsimp only at hu
  have hR'_r : (R' : ℝ) < (q₀ : ℝ) ^ (k - 1) := by exact_mod_cast hR'_le
  have hR'_rpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hR'_r (by linarith : (0 : ℝ) < 3 + 3 * ε)
  rw [← Real.rpow_natCast (q₀ : ℝ) (k - 1), ← Real.rpow_mul hq₀_rpos.le] at hR'_rpow
  have hlt := lt_trans hu (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hR'_rpow (pow_pos hK_pos 3)) (by positivity))
  -- Exposant net ≥ `1 / N_k` : `(2 * e₀ - 3 * k - 2) - (4 * e₀ + 3 * k + 5) / N_k ≥ 1 / N_k`
  set rhs_exp : ℝ := ((k - 1 : ℕ) : ℝ) * (3 + 3 * ε) +
      (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε)
  have hexp_ge : ε + rhs_exp ≤ ((4 * e₀ + 2 : ℕ) : ℝ) := by
    -- Multiplier par `N_k > 0` pour conclure en arithmétique linéaire exacte
    have hmul : (ε + rhs_exp) * (N_k : ℝ) ≤ ((4 * e₀ + 2 : ℕ) : ℝ) * (N_k : ℝ) := by
      have hεN : ε * (N_k : ℝ) = 1 := one_div_mul_cancel hN_rpos.ne'
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hrew : (ε + rhs_exp) * (N_k : ℝ) =
          1 + ((k : ℝ) - 1) * (3 * (N_k : ℝ) + 3) +
            ((2 * (e₀ : ℝ) + 7) * (N_k : ℝ) + (4 * (e₀ : ℝ) + 8)) := by
        dsimp only [rhs_exp]
        rw [hkm1]
        have h1 : ε * (N_k : ℝ) = 1 := hεN
        have h2 : (3 + 3 * ε) * (N_k : ℝ) = 3 * (N_k : ℝ) + 3 := by
          rw [add_mul, mul_assoc, h1]; ring
        have h3 : (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) * (N_k : ℝ) =
            (2 * (e₀ : ℝ) + 7) * (N_k : ℝ) + (4 * (e₀ : ℝ) + 8) := by
          rw [add_mul, mul_assoc, h1]; push_cast; ring
        rw [add_mul, add_mul, h1, mul_assoc, h2, h3]; ring
      rw [hrew]
      have hN_cast : (N_k : ℝ) = 9 * (k : ℝ) + 12 := by dsimp only [N_k]; push_cast; ring
      have he_r : 3 * (k : ℝ) + 3 ≤ 2 * (e₀ : ℝ) := by exact_mod_cast he_ge
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [hN_cast]
      push_cast
      -- Différence = `(2e₀ - 3k - 2) * (9k + 12) - (4e₀ + 3k + 6)`
      -- = `(2e₀ - 3k - 3) * (9k + 10) + (3k + 2) ≥ 0`
      nlinarith
    exact le_of_mul_le_mul_right hmul hN_rpos
  have hL_le : (q₀ : ℝ) ^ ε * (q₀ : ℝ) ^ rhs_exp ≤ (q₀ : ℝ) ^ (4 * e₀ + 2) := by
    rw [← Real.rpow_add hq₀_rpos, ← Real.rpow_natCast (q₀ : ℝ) (4 * e₀ + 2)]
    exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hexp_ge
  have hR_eq : K ε ^ 3 * (q₀ : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (3 + 3 * ε)) *
      (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * ε) =
      K ε ^ 3 * (q₀ : ℝ) ^ rhs_exp := by
    rw [mul_assoc, ← Real.rpow_add hq₀_rpos]
  rw [hR_eq] at hlt
  have hq_eps : (q₀ : ℝ) ^ ε < K ε ^ 3 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hL_le hlt) (by positivity)
  have hq0_lt : (q₀ : ℝ) < K ε ^ (3 * N_k) := by
    have hpow := pow_lt_pow_left₀ hq_eps (by positivity) (by omega : N_k ≠ 0)
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ ε) N_k, ← Real.rpow_mul hq₀_rpos.le,
      show ε * (N_k : ℕ) = 1 from one_div_mul_cancel hN_rpos.ne', Real.rpow_one, ← pow_mul] at hpow
    exact hpow
  have hrad_lt : (radical P.index : ℝ) < K ε ^ (3 * k * N_k) := by
    have h1 : (radical P.index : ℝ) < (q₀ : ℝ) ^ k := by exact_mod_cast hrad_lt_qk
    have h2 := pow_lt_pow_left₀ hq0_lt hq₀_rpos.le (by omega : k ≠ 0)
    rw [← pow_mul, show 3 * N_k * k = 3 * k * N_k by ring] at h2
    exact lt_trans h1 h2
  exact ⟨hq0_lt, hrad_lt⟩

/-! ### Bloc 4 — Prédicat `IsLockCOmegaThreeCapturedV2`, Finitude 4-variantes & Filtre anti-*spoof* -/

/-- **[Bloc 4 — Prédicat élargi `T12` (`IsLockCOmegaThreeCapturedV2`)]** :
Étend strictement `IsLockCOmegaThreeCaptured` (`AssemblyStatusV4`) sur `P.α = 1 ∧ omega P.index = 3`
en ajoutant les 3 strates fermées sous `EffectiveABC` seul (zéro hypersurface `Poly = 0`) par **T12** :
1. `IsLockCOmegaThreeCaptured P q₀` (`T9`) ;
2. `q₀ = max(d.pf)` avec `e₀ = 3 ∧ g = 1` (**T12.2**, élimine les 5 clauses résiduelles !) ;
3. `q₀ = max(d.pf)` avec `5 ≤ e₀` pour **tout `g ≥ 1`** (**T12.3**, y compris `1 < g_unram` !) ;
4. `q₀ < q_max` avec `2 ≤ e_max` pour **tout `e₀ ≥ 1` et tout `g ≥ 1`** (**T12.1** !). -/
@[expose] def IsLockCOmegaThreeCapturedV2 {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  IsLockCOmegaThreeCaptured P q₀ ∨
  (P.α = 1 ∧ omega P.index = 3 ∧
    q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
    ((∃ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂, q₀} ∧ q₁ < q₂ ∧ q₂ < q₀ ∧
        ((P.m.factorization q₀ = 3 ∧ eulerGeneratorCofactor P q₀ = 1) ∨
         5 ≤ P.m.factorization q₀)) ∨
     (∃ q_max : ℕ, q_max ∈ P.index.primeFactors ∧
        (∀ q ∈ P.index.primeFactors, q ≤ q_max) ∧
        q_max ≠ q₀ ∧ 2 ≤ P.m.factorization q_max)))

/-- **[Bloc 4 — Thm 7 : Enveloppe explicite unifiée `rad(d)` sur `IsLockCOmegaThreeCapturedV2`]** :
Pour tout `M₀, M₉₆` avec `K (1 / 24) < M₀` et `max (K (1 / 96)) 1 ≤ M₉₆`, tout nombre parfait
impair satisfaisant `IsLockCOmegaThreeCapturedV2 P q₀` vérifie
`radical P.index < max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)`. -/
theorem lock_c_omega_three_captured_v2_explicit_rad_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ M₉₆ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q₀ : ℕ) (hcap : IsLockCOmegaThreeCapturedV2 P q₀) :
    radical P.index < max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169) := by
  have hK24_pos := (hABC (1 / 24) (by norm_num)).1
  have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans hK24_pos hM₀)
  have hM96_ge1 : (1 : ℝ) ≤ (M₉₆ : ℝ) := le_trans (le_max_right _ _) hM₉₆
  rcases hcap with hT9 | ⟨hα1, hω3, hq₀, hp_dvd, hcases⟩
  · -- Strate `T9` : `radical P.index < 9 ^ 21 * M₀ ^ 17`
    obtain ⟨B₀, hB₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7)
    have h := (alpha_one_omega_three_and_parametric_k_effective_abc_bounds K hABC).1
      M₀ B₀ ((B₀ ^ B₀) ^ 12) hM₀ hB₀ le_rfl n hodd hperf P q₀ hT9
    exact lt_of_lt_of_le h.1 (le_max_left _ _)
  · rcases hcases with ⟨q₁, q₂, hpf_d, hq₁₂, hq₂₀, ⟨he3, hg1⟩ | he5⟩ |
      ⟨q_max, hqm_d, hqm_max, hqm_ne, he2⟩
    · -- `T12.2` : `e₀ = 3, g = 1` → `rad(d) < M₉₆ ^ 36 ≤ M₉₆ ^ 169`
      have h := (alpha_one_omega_three_e0_three_g1_complete_abc K hABC
        n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg1).2
      have h1 : (radical P.index : ℝ) < (M₉₆ : ℝ) ^ 169 := by
        calc
          (radical P.index : ℝ) < (max (K (1 / 96)) 1) ^ 36 := h
          _ ≤ (M₉₆ : ℝ) ^ 36 := pow_le_pow_left₀ (by positivity) hM₉₆ 36
          _ ≤ (M₉₆ : ℝ) ^ 169 := pow_le_pow_right₀ hM96_ge1 (by decide : 36 ≤ 169)
      exact lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_pow]; exact h1)) (le_max_right _ _)
    · -- `T12.3` : `5 ≤ e₀`, tout `g` → `rad(d) < M₉₆ ^ 169`
      have h := (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC
        n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he5).2
      have h1 : (radical P.index : ℝ) < (M₉₆ : ℝ) ^ 169 :=
        lt_of_lt_of_le h (pow_le_pow_left₀ (by positivity) hM₉₆ 169)
      exact lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_pow]; exact h1)) (le_max_right _ _)
    · -- `T12.1` : `q_max ≠ q₀, 2 ≤ e_max` → `rad(d) < M₀ ^ 4 ≤ 9 ^ 21 * M₀ ^ 17`
      have h := (alpha_one_non_max_prime_large_exp_effective_abc K hABC
        n 3 hodd hperf P hα1 (by decide) hω3 q₀ hq₀ hp_dvd q_max hqm_d hqm_max hqm_ne
        (by omega)).2 rfl
      have h4 := h.2 M₀ hM₀
      have hle : M₀ ^ 4 ≤ 9 ^ 21 * M₀ ^ 17 := by
        calc
          M₀ ^ 4 = 1 * M₀ ^ 4 := (one_mul _).symm
          _ ≤ 9 ^ 21 * M₀ ^ 17 :=
              Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hM₀_ge1 (by decide : 4 ≤ 17))
      exact lt_of_lt_of_le (lt_of_lt_of_le h4 hle) (le_max_left _ _)

/-- **[Bloc 4 — Thm 8 : Finitude 4-variantes *abc* de toutes les strates `T12`]** :
L'union de `IsLockCOmegaThreeCapturedV2` et des familles paramétriques `T12.1` (`k + 1 ≤ 2 e_max`)
et `T12.3` (`3 k + 3 ≤ 2 e₀`, tout `g ≥ 1`) pour `ω(d) ≤ K_d` est finie sous `EffectiveABC`,
`ABC`, `NTermABC` et `BakerExplicitABC`. -/
theorem lock_c_t12_captured_finite_of_abc (K_d : ℕ) :
    let CapturedT12 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        (∃ q₀ : ℕ, IsLockCOmegaThreeCapturedV2 P q₀) ∨
        (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            ((∃ q_max ∈ P.index.primeFactors,
                (∀ q ∈ P.index.primeFactors, q ≤ q_max) ∧
                q_max ≠ q₀ ∧ omega P.index + 1 ≤ 2 * P.m.factorization q_max) ∨
             ((∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
                3 * omega P.index + 3 ≤ 2 * P.m.factorization q₀)))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedT12.Finite) ∧
    (ABCConjectureStmt → CapturedT12.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedT12.Finite) ∧
    (BakerExplicitABCStmt → CapturedT12.Finite) := by
  intro CapturedT12
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedT12.Finite := by
    intro K hABC
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
    obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
    -- Enveloppe finie sur `k ∈ Finset.Icc 2 K_d` pour `T12.1` et `T12.3`
    let fR : ℕ → ℕ := fun k ↦
      max (Nat.ceil (K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (k * (2 * k + 4))) + 1)
          (Nat.ceil (K (1 / ((9 * k + 12 : ℕ) : ℝ)) ^ (3 * k * (9 * k + 12))) + 1)
    set R_param : ℕ := (Finset.Icc 2 K_d).sup fR
    set R_all : ℕ := max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) R_param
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
      rcases hcap with ⟨q₀, hV2⟩ | ⟨hα1, hω2, hωK, q₀, hq₀, hp_dvd, hbranch⟩
      · exact le_trans (le_of_lt (lock_c_omega_three_captured_v2_explicit_rad_bound
          K hABC M₀ M₉₆ hM₀ hM₉₆.le n hodd hperf P q₀ hV2)) (le_max_left _ _)
      · set k : ℕ := omega P.index
        have hk_mem : k ∈ Finset.Icc 2 K_d := Finset.mem_Icc.mpr ⟨hω2, hωK⟩
        have hfR_le : fR k ≤ R_param := Finset.le_sup hk_mem
        rcases hbranch with ⟨q_max, hqm_d, hqm_max, hqm_ne, he_m⟩ | ⟨hq₀_max, he_g⟩
        · have h := (alpha_one_non_max_prime_large_exp_effective_abc K hABC
            n k hodd hperf P hα1 hω2 rfl q₀ hq₀ hp_dvd q_max hqm_d hqm_max hqm_ne he_m).1.2
          have hrad1 : (radical P.index : ℝ) ≤ (radical P.index : ℝ) ^ (k + 3) := by
            simpa only [pow_one] using pow_le_pow_right₀
              (Nat.one_le_cast.mpr (radical_pos_t12 P.index)) (by omega : 1 ≤ k + 3)
          have hlt := lt_of_le_of_lt hrad1 h
          have hle_ceil : radical P.index ≤ Nat.ceil (K (1 / ((2 * k + 4 : ℕ) : ℝ)) ^ (k * (2 * k + 4))) :=
            Nat.cast_le.mp (le_trans hlt.le (Nat.le_ceil _))
          have hle_fR : radical P.index ≤ fR k :=
            le_trans (le_trans hle_ceil (Nat.le_succ _)) (le_max_left _ _)
          exact le_trans (le_trans hle_fR hfR_le) (le_max_right _ _)
        · have h := (alpha_one_parametric_k_any_g_abc K hABC
            n k hodd hperf P hα1 hω2 rfl q₀ hq₀ hp_dvd hq₀_max he_g).2
          have hle_ceil : radical P.index ≤ Nat.ceil (K (1 / ((9 * k + 12 : ℕ) : ℝ)) ^ (3 * k * (9 * k + 12))) :=
            Nat.cast_le.mp (le_trans h.le (Nat.le_ceil _))
          have hle_fR : radical P.index ≤ fR k :=
            le_trans (le_trans hle_ceil (Nat.le_succ _)) (le_max_right _ _)
          exact le_trans (le_trans hle_fR hfR_le) (le_max_right _ _)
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
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_t12 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Bloc 4 — Thm 9 : Filtre anti-*spoof* & témoins `T12` (`100 % ℕ`)]** :
Certifie symboliquement `descartesSpoof`, le piège `G > 1` (`q₀ = 5, g = 19, G = 25`),
le témoin `3 < K (1 / 10)` (`45 ^ 10 * 30 < 64 ^ 10`), et le témoin Pell `(3, 181, 313)`. -/
theorem descartesSpoof_and_t12_filter :
    (Nat.gcd (5 ^ 3) (19 * (5 - 1) - 1) = 25 ∧ 1 < 25) ∧
    (45 ^ 10 * 30 < 64 ^ 10) ∧
    (313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧ 198585576189 = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) := by
  refine ⟨⟨by decide, by decide⟩, by norm_num, ⟨by norm_num, by norm_num, ?_⟩⟩
  intro hprime
  have h19 : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
  rcases hprime.eq_one_or_self_of_dvd 19 h19 with h | h <;> omega

end Strategy.Proofs
