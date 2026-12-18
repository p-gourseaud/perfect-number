module

public import Strategy.Proofs.RadicalRegimeTightV2
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.EvenExponentsTight
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Axe 4 — Régime radical serré V3 (`3072 * rad(n) ^ 8 < n ^ 5`, `403 / 116467 / 1402843`, 3 régimes sous-`5/8` & mur LP `5/8`)

Amélioration inconditionnelle en arithmétique pure sur `ℕ` (et `ℚ` pour les certificats LP exacts,
zéro `ℝ`, zéro `sorry`, zéro `axiom`, zéro `native_decide`, zéro `instance`) de `RadicalRegimeTightV2` :
- **Bloc 0** : auxiliaires privés (`_rrt3`), élimination de `q ∣ P.s * P.v ^ 2` et lemme cubique
  de Hagis–McDaniel (`hagis_mcdaniel_cubic_three_mul_q_sq_rad_le`) ;
- **Bloc 1** : chaîne unifiée `403 / 116467 / 1402843` pour `α = 1, v_q(m) = 1` et contraposée
  `P.m ≤ 14 * P.p → 2 ≤ v_q(m)` ;
- **Bloc 2** : 3 régimes sous-`5/8` inconditionnels (`52488 * rad^12 < n^7` / `rad^9 < n^5`,
  `1020 * rad^18 < n^11` en H2 `f ≥ 3` sans `N_MIN`, et `759375 * rad^5 < n^3` pour `P.p^2 ≤ P.m`) ;
- **Bloc 3** : relèvement global `3072 * (radical n) ^ 8 < n ^ 5` (`2048`, `1024`), parfaits pairs
  `8192 * (radical n) ^ 8 < n ^ 5` pour `8128 < n` et optimalité exacte en `n = 8128` ;
- **Bloc 4** : certificats primaux et duaux exacts dans `ℚ` du mur LP `5/8` et filtre anti-*spoof* `O(1)`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_rrt3`) & lemme cubique de Hagis–McDaniel -/

private theorem m_pos_rrt3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_ge_10_pow_17_rrt3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    10 ^ 17 ≤ n := by
  by_contra hlt
  exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf

private theorem odd_of_dvd_odd_rrt3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_rrt3 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_rrt3 hodd hqdvd

private theorem alpha_one_basic_eqs_rrt3 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 ∧ P.p + 1 = 2 * (P.s * P.v ^ 2) ∧
    P.m ^ 2 = (P.s * P.v ^ 2) * P.index ∧ σ 1 (P.m ^ 2) = P.p * P.index := by
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq
    change n = P.p ^ P.α * P.m ^ 2 at h
    rwa [hα1, pow_one] at h
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have hσm : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]
    dsimp only [OddPerfectParams.index]
    ring
  exact ⟨hn1, hp1, hm2, hσm⟩

private theorem sigma_one_prime_sq_rrt3 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_ge_quad_rrt3 {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) :
    r ^ 2 + r + 1 ≤ σ 1 (r ^ (2 * e)) := by
  have h2e : 2 ≤ 2 * e := by omega
  have hsub : Finset.range 3 ⊆ Finset.range (2 * e + 1) :=
    Finset.range_mono (by omega)
  rw [sigma_one_prime_pow hr]
  have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ r ^ i) hsub
  have h3 : ∑ i ∈ Finset.range 3, r ^ i = r ^ 2 + r + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  omega

private theorem q_dvd_h_contra_rrt3 {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime] at hp_dvd_σq
  set k : ℕ := (q ^ 2 + q + 1) / P.p
  have hk_eq : k * P.p = q ^ 2 + q + 1 := Nat.div_mul_cancel hp_dvd_quad
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · rw [hk0, zero_mul] at hk_eq; omega
    · exact hkp
  have hquad_odd : Odd (q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_rrt3 hquad_odd ⟨P.p, hk_eq.symm⟩
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ 3 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_prime 2
    rwa [sigma_one_prime_sq_rrt3 hq_prime, ← hk_eq] at h
  have hqk_ge1 : 1 ≤ (q - 1) * k :=
    le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk_pos)
  have hadd : q ^ 3 + ((q - 1) * k - 1) = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by
    have h1 : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
    calc
      q ^ 3 + ((q - 1) * k - 1) = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
      _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
      _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [h1]
      _ = (q - 1) * k * (P.p + 1) := by ring
      _ = (q - 1) * k * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q - 1) * k * (P.s * P.v ^ 2) := by ring
  have hq_dvd_sub : q ∣ (q - 1) * k - 1 :=
    (Nat.dvd_add_right (dvd_pow_self q (by decide))).mp (hadd.symm ▸ dvd_mul_of_dvd_right hqh _)
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hsum : ((q - 1) * k - 1) + (k + 1) = q * k := by
      have hsub1 : (q - 1) * k - 1 + 1 = (q - 1) * k := Nat.sub_add_cancel hqk_ge1
      have hq1 : q - 1 + 1 = q := by omega
      calc
        ((q - 1) * k - 1) + (k + 1) = ((q - 1) * k - 1 + 1) + k := by ring
        _ = (q - 1) * k + k := by rw [hsub1]
        _ = (q - 1 + 1) * k := by ring
        _ = q * k := by rw [hq1]
    exact (Nat.dvd_add_right hq_dvd_sub).mp (hsum.symm ▸ dvd_mul_right q k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le_k1 : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have hp_lt_q : P.p < q := by
    have hquad_lt : q ^ 2 + q + 1 < (2 * q - 1) * q := by
      have h1 : (2 * q - 1) * q + q = 2 * q ^ 2 := by
        calc (2 * q - 1) * q + q = (2 * q - 1 + 1) * q := by ring
          _ = 2 * q * q := by rw [show 2 * q - 1 + 1 = 2 * q by omega]
          _ = 2 * q ^ 2 := by ring
      have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
      omega
    by_contra hle
    have h1 : (2 * q - 1) * q ≤ k * P.p := Nat.mul_le_mul (by omega) (Nat.le_of_not_lt hle)
    omega
  have h2q_le : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh
    omega
  omega

/-- **[Bloc 0]** : `3 * q ^ 2 * radical n ≤ P.p * P.m` pour `v_q(m) = 3` via `no_odd_perfect_hagis_mcdaniel_cubic`. -/
theorem hagis_mcdaniel_cubic_three_mul_q_sq_rad_le {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) (he3 : P.m.factorization q = 3) :
    P.m / radical P.m ≠ q ^ 2 ∧ 3 * q ^ 2 * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hm_eq; omega
    · exact hp
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r
    unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization r =
        ∑ p ∈ P.m.primeFactors, if r = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ r ∈ P.m.primeFactors, P.m.factorization r = k.factorization r + 1 := by
    intro r hr
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply, hrad_fact r]
    simp only [hr, ↓reduceIte]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hk_ne_q2 : k ≠ q ^ 2 := by
    intro heq
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkr : k.factorization r = 0 := by
        rw [heq, Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp (hr_p.dvd_of_dvd_pow hdvd))
      rw [hfact r hr, hkr, zero_add]
    exact no_odd_perfect_hagis_mcdaniel_cubic n hodd hperf P q hq_mem he3 hrest
  have hq2_dvd_k : q ^ 2 ∣ k := by
    have hkq : k.factorization q = 2 := by have := hfact q hq_mem; omega
    exact (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
  obtain ⟨t, ht⟩ := hq2_dvd_k
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have ht_odd : Odd t := odd_of_dvd_odd_rrt3 hodd (dvd_trans ⟨q ^ 2, by rw [ht, mul_comm]⟩ hk_dvd_n)
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_ne1 : t ≠ 1 := fun h1 ↦ hk_ne_q2 (by rw [ht, h1, mul_one])
  have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q2_le : 3 * q ^ 2 ≤ k := by
    rw [ht, mul_comm (q ^ 2) t]
    exact Nat.mul_le_mul_right (q ^ 2) ht_ge3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  refine ⟨hk_ne_q2, ?_⟩
  calc
    3 * q ^ 2 * radical n = P.p * ((3 * q ^ 2) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q2_le)
    _ = P.p * P.m := by rw [hm_eq]

/-! ### Bloc 1 — Lemme Maître `403 / 116467 / 1402843` (`v_q(m) = 1`) & contraposée `P.m ≤ 14 * P.p` -/

/-- **[Bloc 1 — Thm 1]** : Chaîne unifiée `403 / 116467 / 1402843` pour `α = 1, v_q(m) = 1`
via `kuhnel_omega_ge_six`. -/
theorem alpha_one_euler_gen_exp_one_index_and_ratio_bounds
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    403 * q ^ 2 ≤ P.index ∧
    403 * P.p ^ 2 < 3 * P.m ^ 2 ∧
    403 * P.p ^ 3 < 3 * n ∧
    116467 * P.p ^ 2 < 614 * P.m ^ 2 ∧
    116467 * P.p ^ 3 < 614 * n ∧
    1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧
    1402843 * P.p ^ 3 < 7082 * n := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2) :=
    fun hqh ↦ q_dvd_h_contra_rrt3 hodd P hα1 hq_mem he1 hp_dvd_σq hqh
  have hq2_dvd_idx : q ^ 2 ∣ P.index :=
    ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2)
  set d' : ℕ := P.index / q ^ 2
  have hidx_eq : P.index = q ^ 2 * d' := (Nat.mul_div_cancel' hq2_dvd_idx).symm
  have hd'_pos : 0 < d' := by
    have hidx_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
    rcases Nat.eq_zero_or_pos d' with h0 | hp
    · rw [h0, mul_zero] at hidx_eq; omega
    · exact hp
  have hq_ndvd_d' : ¬ (q ∣ d') := by
    intro hqd'
    have hq3_m2 : q ^ 3 ∣ P.m ^ 2 := by
      rw [hm2_eq, hidx_eq]
      exact dvd_mul_of_dvd_right (by rw [pow_succ]; exact mul_dvd_mul_left (q ^ 2) hqd') _
    have hle := (hq_prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm0)).mp hq3_m2
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he1] at hle
    omega
  set S : Finset ℕ := P.m.primeFactors.erase q
  have hσm_prod :
      σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) *
        ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm0), Nat.primeFactors_pow P.m (by decide)]
    have hcongr : ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (P.m ^ 2).factorization r) =
        ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_congr rfl fun r _ ↦ by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [hcongr, ← Finset.mul_prod_erase P.m.primeFactors
      (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_σq : σ 1 (q ^ (2 * P.m.factorization q)) = P.p * k := by
    rw [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime]; exact hk
  have hk_odd : Odd k := by
    have hquad_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_rrt3 hquad_odd ⟨P.p, by rw [hk, mul_comm]⟩
  have hprod_eq : q ^ 2 * d' = k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hmul : P.p * (q ^ 2 * d') = P.p * (k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) := by
      calc
        P.p * (q ^ 2 * d') = P.p * P.index := by rw [← hidx_eq]
        _ = σ 1 (P.m ^ 2) := hσm_eq.symm
        _ = (P.p * k) * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by rw [hσm_prod, hk_σq]
        _ = P.p * (k * ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) := by ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hσ_pos : ∀ r ∈ S, 0 < σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hr_p := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    rw [sigma_one_prime_pow hr_p]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  set Sq : Finset ℕ := S.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  set T : Finset ℕ := S.filter (fun r ↦ ¬ (q ∣ σ 1 (r ^ (2 * P.m.factorization r))))
  have hSq_card : Sq.card ≤ 2 := by
    have hprod_dvd : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))) ∣ q ^ 2 * d' :=
      ⟨k, by rw [hprod_eq, mul_comm]⟩
    have hsum_le : Sq.card ≤ ∑ r ∈ S, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
      have h1 : Sq.card ≤ ∑ r ∈ Sq, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact (hq_prime.dvd_iff_one_le_factorization (hσ_pos r (Finset.mem_filter.mp hr).1).ne').mp
          (Finset.mem_filter.mp hr).2
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S))
    have hprod_fact : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))).factorization q =
        ∑ r ∈ S, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q :=
      Nat.factorization_prod_apply fun r hr ↦ (hσ_pos r hr).ne'
    have hle_rhs : (∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r))).factorization q ≤
        (q ^ 2 * d').factorization q :=
      (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun r hr ↦ (hσ_pos r hr).ne')
        (Nat.mul_pos (pow_pos hq_prime.pos 2) hd'_pos).ne').mpr hprod_dvd q
    have hrhs_eq : (q ^ 2 * d').factorization q = 2 := by
      rw [Nat.factorization_mul (pow_pos hq_prime.pos 2).ne' hd'_pos.ne', add_apply,
        hq_prime.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hq_ndvd_d', add_zero]
    omega
  have hS_card : 4 ≤ S.card := by
    have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hS_eq : S.card = P.m.primeFactors.card - 1 := Finset.card_erase_of_mem hq_mem
    unfold omega at hω6 hω_eq
    omega
  have hT_card : 2 ≤ T.card := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := S) (p := fun r ↦ q ∣ σ 1 (r ^ (2 * P.m.factorization r)))
    dsimp only [Sq, T] at hSq_card ⊢
    omega
  have hcop_k_q : Nat.Coprime k q := by
    have hcop_quad : Nat.Coprime (q ^ 2 + q + 1) q := by
      rw [← sigma_one_prime_sq_rrt3 hq_prime]
      exact (coprime_prime_sigma_one_prime_pow hq_prime 2).symm
    exact hcop_quad.coprime_dvd_left ⟨P.p, by rw [hk, mul_comm]⟩
  have hkT_dvd_d' : k * (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣ d' := by
    have hT_dvd_S : (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣
        ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ S)
    have hkT_dvd_q2d' : k * (∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) ∣ q ^ 2 * d' := by
      rw [hprod_eq]; exact mul_dvd_mul_left k hT_dvd_S
    have hcop_T : Nat.Coprime (k * ∏ r ∈ T, σ 1 (r ^ (2 * P.m.factorization r))) (q ^ 2) := by
      refine Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left hcop_k_q (Nat.Coprime.prod_left fun r hr ↦ ?_))
      exact (hq_prime.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hr).2).symm
    exact hcop_T.dvd_of_dvd_mul_left hkT_dvd_q2d'
  obtain ⟨r₁, hr₁, r₂, hr₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hpair_sub : ({r₁, r₂} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hkpair_dvd : k * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) ∣ d' := by
    have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hpair_sub
    rw [Finset.prod_pair hne12] at h1
    exact dvd_trans (mul_dvd_mul_left k h1) hkT_dvd_d'
  have hodd_ge3 : ∀ r ∈ T, 3 ≤ r ∧ Odd r ∧ r ≠ q := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_neq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt3 hodd P hrm
    exact ⟨by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega, hr_odd, hr_neq⟩
  have hσ_ge_quad : ∀ r ∈ T, r ^ 2 + r + 1 ≤ σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr ↦ by
    have hrm : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hf1 : 1 ≤ P.m.factorization r :=
      (hr_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hrm)
    exact sigma_prime_pow_ge_quad_rrt3 hr_p hf1
  obtain ⟨hr₁3, hr₁_odd, hr₁_neq⟩ := hodd_ge3 r₁ hr₁
  obtain ⟨hr₂3, hr₂_odd, hr₂_neq⟩ := hodd_ge3 r₂ hr₂
  have h403_le_pair : 403 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
    have h1 : (3 ≤ r₁ ∧ 5 ≤ r₂) ∨ (5 ≤ r₁ ∧ 3 ≤ r₂) := by
      have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hqa : 13 ≤ r₁ ^ 2 + r₁ + 1 := by
        have := Nat.pow_le_pow_left ha 2; omega
      have hqb : 31 ≤ r₂ ^ 2 + r₂ + 1 := by
        have := Nat.pow_le_pow_left hb 2; omega
      exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
    · have hqa : 31 ≤ r₁ ^ 2 + r₁ + 1 := by
        have := Nat.pow_le_pow_left ha 2; omega
      have hqb : 13 ≤ r₂ ^ 2 + r₂ + 1 := by
        have := Nat.pow_le_pow_left hb 2; omega
      exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
  have hd'_ge_403k : 403 * k ≤ d' := by
    have hle := Nat.le_of_dvd hd'_pos hkpair_dvd
    have hmul := Nat.mul_le_mul (hσ_ge_quad r₁ hr₁) (hσ_ge_quad r₂ hr₂)
    calc
      403 * k = k * 403 := by ring
      _ ≤ k * ((r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)) := Nat.mul_le_mul_left k h403_le_pair
      _ ≤ k * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) :=
          Nat.mul_le_mul_left k hmul
      _ ≤ d' := hle
  have hk_ge1 : 1 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
  have hd'_ge403 : 403 ≤ d' := le_trans (by omega : 403 ≤ 403 * k) hd'_ge_403k
  have hidx_ge : 403 * q ^ 2 ≤ P.index := by
    rw [hidx_eq, mul_comm (q ^ 2) d']
    exact Nat.mul_le_mul_right (q ^ 2) hd'_ge403
  have h1402843 : 1402843 * P.p ^ 2 < 7082 * P.m ^ 2 := by
    by_cases hk1 : k = 1
    · have hp_eq_quad : P.p = q ^ 2 + q + 1 := by rw [hk, hk1, mul_one]
      by_cases hq_eq3 : q = 3
      · have hp13 : P.p = 13 := by rw [hp_eq_quad, hq_eq3]; decide
        have hr₁5 : 5 ≤ r₁ := by have := Nat.odd_iff.mp hr₁_odd; omega
        have hr₂5 : 5 ≤ r₂ := by have := Nat.odd_iff.mp hr₂_odd; omega
        have h1767_le : 1767 ≤ (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
          have h1 : (5 ≤ r₁ ∧ 7 ≤ r₂) ∨ (7 ≤ r₁ ∧ 5 ≤ r₂) := by
            have := Nat.odd_iff.mp hr₁_odd; have := Nat.odd_iff.mp hr₂_odd; omega
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hqa : 31 ≤ r₁ ^ 2 + r₁ + 1 := by
              have := Nat.pow_le_pow_left ha 2; omega
            have hqb : 57 ≤ r₂ ^ 2 + r₂ + 1 := by
              have := Nat.pow_le_pow_left hb 2; omega
            exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
          · have hqa : 57 ≤ r₁ ^ 2 + r₁ + 1 := by
              have := Nat.pow_le_pow_left ha 2; omega
            have hqb : 31 ≤ r₂ ^ 2 + r₂ + 1 := by
              have := Nat.pow_le_pow_left hb 2; omega
            exact le_trans (by norm_num) (Nat.mul_le_mul hqa hqb)
        have hd'_1767 : 1767 ≤ d' := by
          have hle := Nat.le_of_dvd hd'_pos hkpair_dvd
          rw [hk1, one_mul] at hle
          exact le_trans h1767_le (le_trans (Nat.mul_le_mul (hσ_ge_quad r₁ hr₁) (hσ_ge_quad r₂ hr₂)) hle)
        have hm2_ge : 111321 ≤ P.m ^ 2 := by
          have h1 : 2 * 111321 ≤ 2 * P.m ^ 2 := by
            calc
              2 * 111321 = (13 + 1) * (3 ^ 2 * 1767) := by norm_num
              _ ≤ (P.p + 1) * (q ^ 2 * d') := by
                  rw [hp13, hq_eq3]
                  exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left 9 hd'_1767)
              _ = (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1, ← hidx_eq]
              _ = 2 * P.m ^ 2 := by rw [hm2_eq]; ring
          omega
        rw [hp13]
        omega
      · have hq_mod4 : q % 4 = 3 := by
          have h1 := P.hp4
          rw [hp_eq_quad] at h1
          have hlt : q % 4 < 4 := Nat.mod_lt q (by decide)
          have hmod : (q ^ 2 + q + 1) % 4 = ((q % 4) ^ 2 + q % 4 + 1) % 4 := by
            have hsq : q ^ 2 % 4 = (q % 4) ^ 2 % 4 := Nat.pow_mod q 2 4
            calc
              (q ^ 2 + q + 1) % 4 = ((q ^ 2 + q) % 4 + 1 % 4) % 4 := Nat.add_mod _ _ _
              _ = ((q ^ 2 % 4 + q % 4) % 4 + 1 % 4) % 4 := by rw [Nat.add_mod (q ^ 2)]
              _ = (((q % 4) ^ 2 % 4 + (q % 4) % 4) % 4 + 1 % 4) % 4 := by rw [hsq, Nat.mod_eq_of_lt hlt]
              _ = (((q % 4) ^ 2 + q % 4) % 4 + 1 % 4) % 4 := by rw [← Nat.add_mod ((q % 4) ^ 2)]
              _ = ((q % 4) ^ 2 + q % 4 + 1) % 4 := (Nat.add_mod _ _ _).symm
          rw [hmod] at h1
          have hq_m2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
          interval_cases h : q % 4 <;> omega
        have hq_mod3 : q % 3 = 2 := by
          have hq_nd3 : ¬ (3 ∣ q) := fun h3 ↦
            hq_eq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_prime).mp h3).symm
          have hq_m3_ne0 : q % 3 ≠ 0 := fun h0 ↦ hq_nd3 (Nat.dvd_of_mod_eq_zero h0)
          by_contra hne2
          have hq_m3 : q % 3 = 1 := by omega
          have h3_dvd_p : 3 ∣ P.p := by
            rw [hp_eq_quad]
            exact Nat.dvd_of_mod_eq_zero (by
              have hsq : q ^ 2 % 3 = (q % 3) ^ 2 % 3 := Nat.pow_mod q 2 3
              calc
                (q ^ 2 + q + 1) % 3 = ((q ^ 2 + q) % 3 + 1 % 3) % 3 := Nat.add_mod _ _ _
                _ = ((q ^ 2 % 3 + q % 3) % 3 + 1 % 3) % 3 := by rw [Nat.add_mod (q ^ 2)]
                _ = ((1 + 1) % 3 + 1 % 3) % 3 := by rw [hsq, hq_m3]; decide
                _ = 0 := by decide)
          have hp3 : P.p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3_dvd_p).symm
          have := P.hp4; omega
        have hq_ge59 : 59 ≤ q := by
          by_contra hlt59
          have hq_cases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 := by omega
          rcases hq_cases with rfl | rfl | rfl | rfl
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
          · norm_num at hq_prime
          · have hp_pr := P.hp_prime; rw [hp_eq_quad] at hp_pr; norm_num at hp_pr
        have h3481 : 3481 * P.p ≤ 3541 * q ^ 2 := by
          rw [hp_eq_quad]
          have hq_sq : 59 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge59
          omega
        have hmul : 2 * (1402843 * P.p ^ 2) < 2 * (7082 * P.m ^ 2) := by
          calc
            2 * (1402843 * P.p ^ 2) = 403 * P.p * (2 * (3481 * P.p)) := by ring
            _ ≤ 403 * P.p * (2 * (3541 * q ^ 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h3481)
            _ = 7082 * P.p * (403 * q ^ 2) := by ring
            _ < 7082 * (P.p + 1) * P.index := by
                calc
                  7082 * P.p * (403 * q ^ 2) < 7082 * (P.p + 1) * (403 * q ^ 2) :=
                      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by decide) (pow_pos hq_prime.pos 2))
                  _ ≤ 7082 * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hidx_ge
            _ = 7082 * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1]
            _ = 2 * (7082 * ((P.s * P.v ^ 2) * P.index)) := by ring
            _ = 2 * (7082 * P.m ^ 2) := by rw [← hm2_eq]
        exact Nat.lt_of_mul_lt_mul_left hmul
    · have hk3 : 3 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
      have hd'_1209 : 1209 ≤ d' := le_trans (by omega : 1209 ≤ 403 * k) hd'_ge_403k
      have hidx_1209 : 1209 * q ^ 2 ≤ P.index := by
        rw [hidx_eq, mul_comm (q ^ 2) d']
        exact Nat.mul_le_mul_right (q ^ 2) hd'_1209
      have h3p_lt : 3 * P.p < 2 * q ^ 2 := by
        have hq_sq : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
        have h3p_le : 3 * P.p ≤ k * P.p := Nat.mul_le_mul_right P.p hk3
        have : k * P.p = q ^ 2 + q + 1 := by rw [mul_comm, ← hk]
        omega
      have h3627 : 3627 * P.p ^ 2 < 4 * P.m ^ 2 := by
        have hmul : 2 * (3627 * P.p ^ 2) < 2 * (4 * P.m ^ 2) := by
          calc
            2 * (3627 * P.p ^ 2) = 2 * 1209 * P.p * (3 * P.p) := by ring
            _ < 2 * 1209 * P.p * (2 * q ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h3p_lt (Nat.mul_pos (by decide) P.hp_prime.pos)
            _ = 4 * P.p * (1209 * q ^ 2) := by ring
            _ ≤ 4 * (P.p + 1) * P.index :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_succ P.p)) hidx_1209
            _ = 4 * (2 * (P.s * P.v ^ 2)) * P.index := by rw [hp1]
            _ = 2 * (4 * ((P.s * P.v ^ 2) * P.index)) := by ring
            _ = 2 * (4 * P.m ^ 2) := by rw [← hm2_eq]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmul : 4 * (1402843 * P.p ^ 2) < 4 * (7082 * P.m ^ 2) := by
        calc
          4 * (1402843 * P.p ^ 2) = (4 * 1402843) * P.p ^ 2 := by ring
          _ < (7082 * 3627) * P.p ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
          _ = 7082 * (3627 * P.p ^ 2) := by ring
          _ < 7082 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h3627 (by norm_num)
          _ = 4 * (7082 * P.m ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  have h116467 : 116467 * P.p ^ 2 < 614 * P.m ^ 2 := by
    have hmul : 7082 * (116467 * P.p ^ 2) < 7082 * (614 * P.m ^ 2) := by
      calc
        7082 * (116467 * P.p ^ 2) = (7082 * 116467) * P.p ^ 2 := by ring
        _ < (614 * 1402843) * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
        _ = 614 * (1402843 * P.p ^ 2) := by ring
        _ < 614 * (7082 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h1402843 (by norm_num)
        _ = 7082 * (614 * P.m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h403 : 403 * P.p ^ 2 < 3 * P.m ^ 2 := by
    have hmul : 614 * (403 * P.p ^ 2) < 614 * (3 * P.m ^ 2) := by
      calc
        614 * (403 * P.p ^ 2) = (614 * 403) * P.p ^ 2 := by ring
        _ < (3 * 116467) * P.p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos P.hp_prime.pos 2)
        _ = 3 * (116467 * P.p ^ 2) := by ring
        _ < 3 * (614 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left h116467 (by decide)
        _ = 614 * (3 * P.m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hmul_p : ∀ A B : ℕ, A * P.p ^ 2 < B * P.m ^ 2 → A * P.p ^ 3 < B * n := fun A B h ↦ by
    calc
      A * P.p ^ 3 = (A * P.p ^ 2) * P.p := by ring
      _ < (B * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h P.hp_prime.pos
      _ = B * (P.p * P.m ^ 2) := by ring
      _ = B * n := by rw [← hn1]
  exact ⟨hidx_ge, h403, hmul_p _ _ h403, h116467, hmul_p _ _ h116467, h1402843, hmul_p _ _ h1402843⟩

/-- **[Bloc 1 — Thm 2]** : `P.m ≤ 14 * P.p` (et `2 * P.m ≤ 27 * P.p`) force `2 ≤ P.m.factorization q`. -/
theorem alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p
    {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    (P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q) ∧
    (2 * P.m ≤ 27 * P.p → 2 ≤ P.m.factorization q) := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he_ge1 : 1 ≤ P.m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have h14 : P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q := by
    intro hle
    by_contra hlt
    have he1 : P.m.factorization q = 1 := by omega
    have hrat := (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.1
    have hsq : P.m ^ 2 ≤ (14 * P.p) ^ 2 := Nat.pow_le_pow_left hle 2
    have hle2 : 7082 * P.m ^ 2 ≤ 7082 * (14 * P.p) ^ 2 := Nat.mul_le_mul_left 7082 hsq
    have hlt2 : 7082 * (14 * P.p) ^ 2 < 1402843 * P.p ^ 2 := by
      have : 7082 * 196 < 1402843 := by norm_num
      calc
        7082 * (14 * P.p) ^ 2 = (7082 * 196) * P.p ^ 2 := by ring
        _ < 1402843 * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right this (pow_pos P.hp_prime.pos 2)
    omega
  exact ⟨h14, fun h27 ↦ h14 (by omega)⟩

/-! ### Bloc 2 — Les 3 régimes sous-`5/8` inconditionnels en pur `ℕ` -/

private theorem pow_pred_mul_radical_le_rrt3 {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
    q ^ (m.factorization q - 1) * radical m ≤ m := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ge1 : 1 ≤ m.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : q ^ (m.factorization q - 1) * radical m ∣ m := by
    unfold radical
    rw [← Finset.mul_prod_erase m.primeFactors (fun p ↦ p) hq]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.mul_prod_erase m.primeFactors (fun p ↦ p ^ m.factorization p) hq, ← mul_assoc]
    refine mul_dvd_mul ?_ ?_
    · rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
    · refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      have hr_in : r ∈ m.primeFactors := Finset.mem_of_mem_erase hr
      have hne : m.factorization r ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hr_in
      exact dvd_pow_self r hne
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd

private theorem euler_prime_cube_lt_three_mul_rrt3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : P.p ^ 3 < 3 * n := by
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self P.p P.m.primeFactors
  exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem

private theorem two_mul_sigma_prime_pow_lt_three_mul_rrt3 {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc
      (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem brauer_or_cubic_mul_rad_le_rrt3 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors) :
    (P.m.factorization q = 2 → 3 * q * radical n ≤ P.p * P.m) ∧
    (P.m.factorization q = 3 → 3 * q ^ 2 * radical n ≤ P.p * P.m) := by
  refine ⟨?_, fun he3 ↦ (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P hq_mem he3).2⟩
  intro he2
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hm_eq; omega
    · exact hp
  have hrad_fact : ∀ r : ℕ, (radical P.m).factorization r = if r ∈ P.m.primeFactors then 1 else 0 := by
    intro r
    unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization r =
        ∑ p ∈ P.m.primeFactors, if r = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ r ∈ P.m.primeFactors, P.m.factorization r = k.factorization r + 1 := by
    intro r hr
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply, hrad_fact r]
    simp only [hr, ↓reduceIte]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hq_dvd_k : q ∣ k := by
    have : q ^ 1 ∣ k := (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by have := hfact q hq_mem; omega)
    simpa only [pow_one] using this
  obtain ⟨t, ht⟩ := hq_dvd_k
  have ht_odd : Odd t := odd_of_dvd_odd_rrt3 hodd (dvd_trans ⟨q, by rw [ht, mul_comm]⟩ hk_dvd_n)
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by
    have hk_eq_q : k = q := by rw [ht, h1, mul_one]
    have hrest : ∀ r ∈ P.m.primeFactors, r ≠ q → P.m.factorization r = 1 := fun r hr hrq ↦ by
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hkr : k.factorization r = 0 := by
        rw [hk_eq_q, Nat.factorization_eq_zero_iff]
        right; left; intro hdvd; exact hrq ((Nat.prime_dvd_prime_iff_eq hr_p hq_prime).mp hdvd)
      rw [hfact r hr, hkr, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hq_mem he2 hrest
  have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3q : 3 * q ≤ k := by rw [ht, mul_comm q t]; exact Nat.mul_le_mul_right q ht_ge3
  calc
    3 * q * radical n = P.p * ((3 * q) * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (k * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3q)
    _ = P.p * P.m := by rw [hm_eq]

/-- **[Bloc 2 — Thm 3]** : Régime 1 (`2 ≤ v_q(m)`) : `52488 * rad(n)^12 < n^7` et `3 ≤ v_q(m) → rad(n)^9 < n^5`. -/
theorem odd_perfect_radical_sub_five_eighths_of_euler_gen_exp_ge_two
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (he2 : 2 ≤ P.m.factorization q) :
    52488 * (radical n) ^ 12 < n ^ 7 ∧
    (3 ≤ P.m.factorization q → (radical n) ^ 9 < n ^ 5) := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hn1 : n = P.p * P.m ^ 2 := by
    have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1, pow_one] at h
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_rrt3 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_rrt3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  set e : ℕ := P.m.factorization q
  by_cases he_eq2 : e = 2
  · have h3q := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P hq_mem).1 he_eq2
    have h2p_q4 : 2 * P.p < 3 * q ^ 4 := by simpa only [he_eq2] using h2p_lt
    have h54 : 54 * (radical n) ^ 4 < P.p * n ^ 2 := by
      have hmul : (3 * P.p) * (54 * (radical n) ^ 4) < (3 * P.p) * (P.p * n ^ 2) := by
        calc
          (3 * P.p) * (54 * (radical n) ^ 4) = (2 * P.p) * (3 ^ 4 * (radical n) ^ 4) := by ring
          _ < (3 * q ^ 4) * (3 ^ 4 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right h2p_q4 (Nat.mul_pos (by decide) (pow_pos hrad_pos 4))
          _ = 3 * (3 * q * radical n) ^ 4 := by ring
          _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h3q 4)
          _ = (3 * P.p) * (P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = (3 * P.p) * (P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left h54 (by decide : 3 ≠ 0)
      have hmul : 3 * (52488 * (radical n) ^ 12) < 3 * n ^ 7 := by
        calc
          3 * (52488 * (radical n) ^ 12) = (54 * (radical n) ^ 4) ^ 3 := by ring
          _ < (P.p * n ^ 2) ^ 3 := hcube
          _ = P.p ^ 3 * n ^ 6 := by ring
          _ < (3 * n) * n ^ 6 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 6)
          _ = 3 * n ^ 7 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact ⟨h52488, fun h3 ↦ absurd h3 (by omega)⟩
  · by_cases he_eq3 : e = 3
    · have h3q2 := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P hq_mem).2 he_eq3
      have h2p_q6 : 2 * P.p < 3 * q ^ 6 := by simpa only [he_eq3] using h2p_lt
      have h4p2 : 4 * P.p ^ 2 < 9 * (q ^ 2) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left h2p_q6 (by decide : 2 ≠ 0)
        calc
          4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
          _ < (3 * q ^ 6) ^ 2 := hsq
          _ = 9 * (q ^ 2) ^ 6 := by ring
      have h324 : 324 * (radical n) ^ 6 < P.p * n ^ 3 := by
        have hmul : (9 * P.p ^ 2) * (324 * (radical n) ^ 6) < (9 * P.p ^ 2) * (P.p * n ^ 3) := by
          calc
            (9 * P.p ^ 2) * (324 * (radical n) ^ 6) = (4 * P.p ^ 2) * (3 ^ 6 * (radical n) ^ 6) := by ring
            _ < (9 * (q ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                Nat.mul_lt_mul_of_pos_right h4p2 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
            _ = 9 * (3 * q ^ 2 * radical n) ^ 6 := by ring
            _ ≤ 9 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h3q2 6)
            _ = (9 * P.p ^ 2) * (P.p * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = (9 * P.p ^ 2) * (P.p * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h18 : 11337408 * (radical n) ^ 18 < n ^ 10 := by
        have hcube := Nat.pow_lt_pow_left h324 (by decide : 3 ≠ 0)
        have hmul : 3 * (11337408 * (radical n) ^ 18) < 3 * n ^ 10 := by
          calc
            3 * (11337408 * (radical n) ^ 18) = (324 * (radical n) ^ 6) ^ 3 := by ring
            _ < (P.p * n ^ 3) ^ 3 := hcube
            _ = P.p ^ 3 * n ^ 9 := by ring
            _ < (3 * n) * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hperf.2 9)
            _ = 3 * n ^ 10 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h59 : (radical n) ^ 9 < n ^ 5 := by
        have hsq : ((radical n) ^ 9) ^ 2 < (n ^ 5) ^ 2 := by
          calc
            ((radical n) ^ 9) ^ 2 = (radical n) ^ 18 := by ring
            _ ≤ 11337408 * (radical n) ^ 18 := Nat.le_mul_of_pos_left _ (by decide)
            _ < n ^ 10 := h18
            _ = (n ^ 5) ^ 2 := by ring
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
        have hsq := Nat.pow_lt_pow_left h18 (by decide : 2 ≠ 0)
        have hc : 52488 ^ 3 ≤ 11337408 ^ 2 * n := by
          have : 52488 ^ 3 ≤ 11337408 ^ 2 * 2 := by norm_num
          exact le_trans this (Nat.mul_le_mul_left _ (by omega : 2 ≤ n))
        have hcube : (52488 * (radical n) ^ 12) ^ 3 < (n ^ 7) ^ 3 := by
          have hmul : 11337408 ^ 2 * (52488 * (radical n) ^ 12) ^ 3 < 11337408 ^ 2 * (n ^ 7) ^ 3 := by
            calc
              11337408 ^ 2 * (52488 * (radical n) ^ 12) ^ 3
                = 52488 ^ 3 * (11337408 * (radical n) ^ 18) ^ 2 := by ring
              _ < 52488 ^ 3 * (n ^ 10) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 52488 ^ 3 * n ^ 20 := by ring
              _ ≤ (11337408 ^ 2 * n) * n ^ 20 := Nat.mul_le_mul_right _ hc
              _ = 11337408 ^ 2 * (n ^ 7) ^ 3 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) hcube
      exact ⟨h52488, fun _ ↦ h59⟩
    · have he4 : 4 ≤ e := by omega
      have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
        have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' hq_mem
        calc
          q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
          _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
      have h8p3 : 8 * P.p ^ 3 < 27 * (q ^ (e - 1)) ^ 8 := by
        have hcube := Nat.pow_lt_pow_left h2p_lt (by decide : 3 ≠ 0)
        have hle : q ^ (6 * e) ≤ q ^ (8 * (e - 1)) := Nat.pow_le_pow_right hq_prime.pos (by omega)
        calc
          8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
          _ < (3 * q ^ (2 * e)) ^ 3 := hcube
          _ = 27 * q ^ (6 * e) := by rw [mul_pow, ← pow_mul, show 2 * e * 3 = 6 * e by ring]; ring
          _ ≤ 27 * q ^ (8 * (e - 1)) := Nat.mul_le_mul_left 27 hle
          _ = 27 * (q ^ (e - 1)) ^ 8 := by rw [mul_comm 8 (e - 1), pow_mul]
      have hrad8 : 8 * (radical n) ^ 8 < 27 * P.p * n ^ 4 := by
        have hmul : P.p ^ 3 * (8 * (radical n) ^ 8) < P.p ^ 3 * (27 * P.p * n ^ 4) := by
          calc
            P.p ^ 3 * (8 * (radical n) ^ 8) = (8 * P.p ^ 3) * (radical n) ^ 8 := by ring
            _ < (27 * (q ^ (e - 1)) ^ 8) * (radical n) ^ 8 :=
                Nat.mul_lt_mul_of_pos_right h8p3 (pow_pos hrad_pos 8)
            _ = 27 * (q ^ (e - 1) * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hq_rad 8)
            _ = P.p ^ 3 * (27 * P.p * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = P.p ^ 3 * (27 * P.p * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h24 : 512 * (radical n) ^ 24 < 59049 * n ^ 13 := by
        have hcube := Nat.pow_lt_pow_left hrad8 (by decide : 3 ≠ 0)
        calc
          512 * (radical n) ^ 24 = (8 * (radical n) ^ 8) ^ 3 := by ring
          _ < (27 * P.p * n ^ 4) ^ 3 := hcube
          _ = 19683 * P.p ^ 3 * n ^ 12 := by ring
          _ < 19683 * (3 * n) * n ^ 12 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 12)
          _ = 59049 * n ^ 13 := by ring
      have h52488 : 52488 * (radical n) ^ 12 < n ^ 7 := by
        have hc : 52488 ^ 2 * 59049 ≤ 512 * n :=
          le_trans (by norm_num : 52488 ^ 2 * 59049 ≤ 512 * 10 ^ 17) (Nat.mul_le_mul_left 512 hn17)
        have hsq : (52488 * (radical n) ^ 12) ^ 2 < (n ^ 7) ^ 2 := by
          have hmul : 512 * (52488 * (radical n) ^ 12) ^ 2 < 512 * (n ^ 7) ^ 2 := by
            calc
              512 * (52488 * (radical n) ^ 12) ^ 2 = 52488 ^ 2 * (512 * (radical n) ^ 24) := by ring
              _ < 52488 ^ 2 * (59049 * n ^ 13) := Nat.mul_lt_mul_of_pos_left h24 (by positivity)
              _ = (52488 ^ 2 * 59049) * n ^ 13 := by ring
              _ ≤ (512 * n) * n ^ 13 := Nat.mul_le_mul_right _ hc
              _ = 512 * (n ^ 7) ^ 2 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have h59 : (radical n) ^ 9 < n ^ 5 := by
        have h3 := Nat.pow_lt_pow_left h24 (by decide : 3 ≠ 0)
        have hc : 59049 ^ 3 ≤ 512 ^ 3 * n :=
          le_trans (by norm_num : 59049 ^ 3 ≤ 512 ^ 3 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
        have h8 : ((radical n) ^ 9) ^ 8 < (n ^ 5) ^ 8 := by
          have hmul : 512 ^ 3 * ((radical n) ^ 9) ^ 8 < 512 ^ 3 * (n ^ 5) ^ 8 := by
            calc
              512 ^ 3 * ((radical n) ^ 9) ^ 8 = (512 * (radical n) ^ 24) ^ 3 := by ring
              _ < (59049 * n ^ 13) ^ 3 := h3
              _ = 59049 ^ 3 * n ^ 39 := by ring
              _ ≤ (512 ^ 3 * n) * n ^ 39 := Nat.mul_le_mul_right _ hc
              _ = 512 ^ 3 * (n ^ 5) ^ 8 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) h8
      exact ⟨h52488, fun _ ↦ h59⟩

/-- **[Bloc 2 — Thm 4]** : Régime 2 (H2 `3 ≤ f`, ZÉRO `N_MIN`) : `1020 * (radical n) ^ 18 < n ^ 11`. -/
theorem odd_perfect_radical_eleven_eighteenths_of_branch_H2_ge_three
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r : ℕ} (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr_mem : r ∈ P.m.primeFactors) (hf3 : 3 ≤ P.m.factorization r)
    (hq_dvd_r : q ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    1020 * (radical n) ^ 18 < n ^ 11 ∧ 935 * (radical n) ^ 18 < n ^ 11 ∧
    469 * (radical n) ^ 18 < n ^ 11 ∧ 161 * (radical n) ^ 18 < n ^ 11 := by
  have h1402843_p3 : 1402843 * P.p ^ 3 < 7082 * n :=
    (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_rrt3 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt3 hodd P hr_mem
  set f : ℕ := P.m.factorization r
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by
    have hσ_pos : 0 < σ 1 (q ^ 2) := by
      rw [sigma_one_prime_pow hq_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hle : P.p ≤ σ 1 (q ^ 2) := Nat.le_of_dvd hσ_pos (by simpa only [he1, mul_one] using hp_dvd_σq)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) (two_mul_sigma_prime_pow_lt_three_mul_rrt3 hq_prime hq_odd 2)
  have h2q_lt : 2 * q < 3 * r ^ (2 * f) := by
    have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
      rw [sigma_one_prime_pow hr_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq_dvd_r))
      (two_mul_sigma_prime_pow_lt_three_mul_rrt3 hr_prime hr_odd (2 * f))
  have h8p_pow6 : 8 * P.p < 27 * (r ^ (f - 1)) ^ 6 := by
    have hsq := Nat.pow_lt_pow_left h2q_lt (by decide : 2 ≠ 0)
    have hle : r ^ (4 * f) ≤ r ^ (6 * (f - 1)) := Nat.pow_le_pow_right hr_prime.pos (by omega)
    calc
      8 * P.p = 4 * (2 * P.p) := by ring
      _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
      _ = 3 * (2 * q) ^ 2 := by ring
      _ < 3 * (3 * r ^ (2 * f)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
      _ ≤ 27 * r ^ (6 * (f - 1)) := Nat.mul_le_mul_left 27 hle
      _ = 27 * (r ^ (f - 1)) ^ 6 := by rw [mul_comm 6 (f - 1), pow_mul]
  have hr_rad : r ^ (f - 1) * radical n ≤ P.p * P.m := by
    have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' hr_mem
    calc
      r ^ (f - 1) * radical n = P.p * (r ^ (f - 1) * radical P.m) := by rw [hrad_eq]; ring
      _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
  have hrad6 : 8 * (radical n) ^ 6 < 27 * P.p ^ 2 * n ^ 3 := by
    have hmul : P.p * (8 * (radical n) ^ 6) < P.p * (27 * P.p ^ 2 * n ^ 3) := by
      calc
        P.p * (8 * (radical n) ^ 6) = (8 * P.p) * (radical n) ^ 6 := by ring
        _ < (27 * (r ^ (f - 1)) ^ 6) * (radical n) ^ 6 :=
            Nat.mul_lt_mul_of_pos_right h8p_pow6 (pow_pos hrad_pos 6)
        _ = 27 * (r ^ (f - 1) * radical n) ^ 6 := by ring
        _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr_rad 6)
        _ = P.p * (27 * P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
        _ = P.p * (27 * P.p ^ 2 * n ^ 3) := by rw [← hn1]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h1020 : 1020 * (radical n) ^ 18 < n ^ 11 := by
    have hcube := Nat.pow_lt_pow_left hrad6 (by decide : 3 ≠ 0)
    have hp6 := Nat.pow_lt_pow_left h1402843_p3 (by decide : 2 ≠ 0)
    have hc : 1020 * (19683 * 7082 ^ 2) ≤ 512 * 1402843 ^ 2 := by norm_num
    have hmul : (19683 * 7082 ^ 2) * (1020 * (radical n) ^ 18) < (19683 * 7082 ^ 2) * n ^ 11 := by
      calc
        (19683 * 7082 ^ 2) * (1020 * (radical n) ^ 18)
          = (1020 * (19683 * 7082 ^ 2)) * (radical n) ^ 18 := by ring
        _ ≤ (512 * 1402843 ^ 2) * (radical n) ^ 18 := Nat.mul_le_mul_right _ hc
        _ = 1402843 ^ 2 * (8 * (radical n) ^ 6) ^ 3 := by ring
        _ < 1402843 ^ 2 * (27 * P.p ^ 2 * n ^ 3) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by positivity)
        _ = 19683 * (1402843 * P.p ^ 3) ^ 2 * n ^ 9 := by ring
        _ < 19683 * (7082 * n) ^ 2 * n ^ 9 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp6 (by decide)) (pow_pos hperf.2 9)
        _ = (19683 * 7082 ^ 2) * n ^ 11 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨h1020,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 935 ≤ 1020)) h1020,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 469 ≤ 1020)) h1020,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 161 ≤ 1020)) h1020⟩

/-- **[Bloc 2 — Thm 5]** : Régime 3 (`P.p ^ 2 ≤ P.m`, tous `α`, ZÉRO `N_MIN`) : `759375 * (radical n) ^ 5 < n ^ 3`. -/
theorem odd_perfect_radical_three_fifths_of_p_sq_le_m
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hp2_le : P.p ^ 2 ≤ P.m) :
    759375 * (radical n) ^ 5 < n ^ 3 := by
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := by
    have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
    have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
    calc
      225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
      _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
      _ ≤ P.p * n := h1
  have hp2_lt : P.p ^ 2 < P.m := by
    refine lt_of_le_of_ne hp2_le fun heq ↦ ?_
    have hp_dvd_m : P.p ∣ P.m := heq ▸ dvd_pow_self P.p (by decide)
    have h1 : P.p ∣ Nat.gcd P.p P.m := Nat.dvd_gcd dvd_rfl hp_dvd_m
    rw [P.hcop.gcd_eq_one] at h1
    exact P.hp_prime.not_dvd_one h1
  have hp5_lt_n : P.p ^ 5 < n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpow : P.p ≤ P.p ^ P.α := by
      simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos hα1
    have h4 : (P.p ^ 2) ^ 2 < P.m ^ 2 := Nat.pow_lt_pow_left hp2_lt (by decide : 2 ≠ 0)
    calc
      P.p ^ 5 = P.p * (P.p ^ 2) ^ 2 := by ring
      _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left h4 P.hp_prime.pos
      _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hpow
      _ = n := P.hn_eq.symm
  have h5 := Nat.pow_le_pow_left h225 5
  have hsq : (759375 * (radical n) ^ 5) ^ 2 < (n ^ 3) ^ 2 := by
    calc
      (759375 * (radical n) ^ 5) ^ 2 = (225 * (radical n) ^ 2) ^ 5 := by ring
      _ ≤ (P.p * n) ^ 5 := h5
      _ = P.p ^ 5 * n ^ 5 := by ring
      _ < n * n ^ 5 := Nat.mul_lt_mul_of_pos_right hp5_lt_n (pow_pos hperf.2 5)
      _ = (n ^ 3) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

/-! ### Bloc 3 — Relèvement global `3072 * (radical n) ^ 8 < n ^ 5` & optimalité `8128 < n` -/

private theorem radical_sq_le_225_rrt3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 225 * (radical n) ^ 2 ≤ P.p * n := by
  have h1 := (fifteen_mul_radical_m_le n hodd hperf P).2.2
  have hpow : 1 ≤ P.p ^ (P.α - 1) := Nat.one_le_pow _ _ P.hp_prime.pos
  calc
    225 * (radical n) ^ 2 = 225 * 1 * (radical n) ^ 2 := by ring
    _ ≤ 225 * P.p ^ (P.α - 1) * (radical n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 225 hpow)
    _ ≤ P.p * n := h1

private theorem four_mul_sigma_prime_pow_lt_five_mul_rrt3 {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (e : ℕ) : 4 * σ 1 (r ^ e) < 5 * r ^ e := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 4 * r ≤ 5 * (r - 1) := by omega
  have hmul : (r - 1) * (4 * σ 1 (r ^ e)) < (r - 1) * (5 * r ^ e) := by
    calc
      (r - 1) * (4 * σ 1 (r ^ e)) = 4 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 4 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (4 * r) * r ^ e := by ring
      _ ≤ (5 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (5 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 (C : ℕ) {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hCAB : C * B ≤ A * 225 ^ 4) (h : A * p ^ 4 < B * n) :
    C * (radical n) ^ 8 < n ^ 5 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa only [zero_mul] using pow_pos hn 5
  · have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · have hCB0 : C * B = 0 := by omega
        rcases Nat.mul_eq_zero.mp hCB0 with hC0 | rfl
        · omega
        · simp only [zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      · exact hA
    have h4 := Nat.pow_le_pow_left h225 4
    have hmul : (A * 225 ^ 4) * (C * (radical n) ^ 8) < (A * 225 ^ 4) * n ^ 5 := by
      calc
        (A * 225 ^ 4) * (C * (radical n) ^ 8) = C * (A * (225 * (radical n) ^ 2) ^ 4) := by ring
        _ ≤ C * (A * (p * n) ^ 4) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left A h4)
        _ = C * ((A * p ^ 4) * n ^ 4) := by ring
        _ < C * ((B * n) * n ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h (pow_pos hn 4)) hC
        _ = (C * B) * n ^ 5 := by ring
        _ ≤ (A * 225 ^ 4) * n ^ 5 := Nat.mul_le_mul_right _ hCAB
    exact Nat.lt_of_mul_lt_mul_left hmul

private theorem c_mul_rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt3 (C : ℕ) {n p A B : ℕ}
    (hn : 0 < n) (h225 : 225 * (radical n) ^ 2 ≤ p * n)
    (hCAB : C ^ 2 * B ≤ A * 225 ^ 8) (h : A * p ^ 8 < B * n ^ 2) :
    C * (radical n) ^ 8 < n ^ 5 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa only [zero_mul] using pow_pos hn 5
  · have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | hA
      · have hCB0 : C ^ 2 * B = 0 := by omega
        rcases Nat.mul_eq_zero.mp hCB0 with hC0 | rfl
        · exact absurd hC0 (pow_ne_zero 2 hC.ne')
        · simp only [zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      · exact hA
    have h8 := Nat.pow_le_pow_left h225 8
    have hmul : (A * 225 ^ 8) * (C * (radical n) ^ 8) ^ 2 < (A * 225 ^ 8) * (n ^ 5) ^ 2 := by
      calc
        (A * 225 ^ 8) * (C * (radical n) ^ 8) ^ 2 = C ^ 2 * (A * (225 * (radical n) ^ 2) ^ 8) := by ring
        _ ≤ C ^ 2 * (A * (p * n) ^ 8) := Nat.mul_le_mul_left (C ^ 2) (Nat.mul_le_mul_left A h8)
        _ = C ^ 2 * ((A * p ^ 8) * n ^ 8) := by ring
        _ < C ^ 2 * ((B * n ^ 2) * n ^ 8) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h (pow_pos hn 8)) (pow_pos hC 2)
        _ = (C ^ 2 * B) * (n ^ 5) ^ 2 := by ring
        _ ≤ (A * 225 ^ 8) * (n ^ 5) ^ 2 := Nat.mul_le_mul_right _ hCAB
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hmul)

private theorem branch_H_3072_rrt3
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (hH : 2 ≤ P.m.factorization q ∨
      (P.m.factorization q = 1 ∧ 1402843 * P.p ^ 3 < 7082 * n ∧
        ∃ r ∈ P.m.primeFactors, r ≠ q ∧ 2 ≤ P.m.factorization r ∧
          q ∣ σ 1 (r ^ (2 * P.m.factorization r)))) :
    3072 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_rrt3 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_rrt3 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_rrt3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  rcases hH with he2 | ⟨he1, h140, r, hr_mem, _, hf2, hq_dvd_r⟩
  · set e : ℕ := P.m.factorization q
    have hq_rad : q ^ (e - 1) * radical n ≤ P.p * P.m := by
      have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' hq_mem
      calc q ^ (e - 1) * radical n = P.p * (q ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
    have h2p_pow4 : 2 * P.p < 3 * (q ^ (e - 1)) ^ 4 := by
      have hle : q ^ (2 * e) ≤ q ^ (4 * (e - 1)) := Nat.pow_le_pow_right hq_prime.pos (by omega)
      calc 2 * P.p < 3 * q ^ (2 * e) := h2p_lt
        _ ≤ 3 * q ^ (4 * (e - 1)) := Nat.mul_le_mul_left 3 hle
        _ = 3 * (q ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
    have hrad4_lt : 2 * (radical n) ^ 4 < 3 * P.p * n ^ 2 := by
      have hmul : P.p * (2 * (radical n) ^ 4) < P.p * (3 * P.p * n ^ 2) := by
        calc
          P.p * (2 * (radical n) ^ 4) = (2 * P.p) * (radical n) ^ 4 := by ring
          _ < (3 * (q ^ (e - 1)) ^ 4) * (radical n) ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h2p_pow4 (pow_pos hrad_pos 4)
          _ = 3 * (q ^ (e - 1) * radical n) ^ 4 := by ring
          _ ≤ 3 * (P.p * P.m) ^ 4 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hq_rad 4)
          _ = P.p * (3 * P.p * (P.p * P.m ^ 2) ^ 2) := by ring
          _ = P.p * (3 * P.p * n ^ 2) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h12 : 8 * (radical n) ^ 12 < 81 * n ^ 7 := by
      have hcube := Nat.pow_lt_pow_left hrad4_lt (by decide : 3 ≠ 0)
      calc
        8 * (radical n) ^ 12 = (2 * (radical n) ^ 4) ^ 3 := by ring
        _ < (3 * P.p * n ^ 2) ^ 3 := hcube
        _ = 27 * P.p ^ 3 * n ^ 6 := by ring
        _ < 27 * (3 * n) * n ^ 6 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3 (by decide)) (pow_pos hperf.2 6)
        _ = 81 * n ^ 7 := by ring
    have hsq := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
    have hc : 3072 ^ 3 * 6561 ≤ 64 * n :=
      le_trans (by norm_num : 3072 ^ 3 * 6561 ≤ 64 * 10 ^ 17) (Nat.mul_le_mul_left 64 hn17)
    have hcube : 64 * (3072 * (radical n) ^ 8) ^ 3 < 64 * (n ^ 5) ^ 3 := by
      calc
        64 * (3072 * (radical n) ^ 8) ^ 3 = 3072 ^ 3 * (8 * (radical n) ^ 12) ^ 2 := by ring
        _ < 3072 ^ 3 * (81 * n ^ 7) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ = (3072 ^ 3 * 6561) * n ^ 14 := by ring
        _ ≤ (64 * n) * n ^ 14 := Nat.mul_le_mul_right _ hc
        _ = 64 * (n ^ 5) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hcube)
  · have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_odd : Odd r := odd_of_mem_m_primeFactors_rrt3 hodd P hr_mem
    set f : ℕ := P.m.factorization r
    have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
    have h2q_lt : 2 * q < 3 * r ^ (2 * f) := by
      have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
        rw [sigma_one_prime_pow hr_prime]
        exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hq_dvd_r))
        (two_mul_sigma_prime_pow_lt_three_mul_rrt3 hr_prime hr_odd (2 * f))
    have h8p_lt : 8 * P.p < 27 * r ^ (4 * f) := by
      have hsq := Nat.pow_lt_pow_left h2q_lt (by decide : 2 ≠ 0)
      calc
        8 * P.p = 4 * (2 * P.p) := by ring
        _ < 4 * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2p_q2 (by decide)
        _ = 3 * (2 * q) ^ 2 := by ring
        _ < 3 * (3 * r ^ (2 * f)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * r ^ (4 * f) := by rw [mul_pow, ← pow_mul, show 2 * f * 2 = 4 * f by ring]; ring
    by_cases hf_eq2 : f = 2
    · have h3r := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P hr_mem).1 hf_eq2
      have h8p_r8 : 8 * P.p < 27 * r ^ 8 := by simpa only [hf_eq2] using h8p_lt
      have h1944 : 1944 * (radical n) ^ 8 < P.p ^ 3 * n ^ 4 := by
        have hmul : (27 * P.p) * (1944 * (radical n) ^ 8) < (27 * P.p) * (P.p ^ 3 * n ^ 4) := by
          calc
            (27 * P.p) * (1944 * (radical n) ^ 8) = (8 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
            _ < (27 * r ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
                Nat.mul_lt_mul_of_pos_right h8p_r8 (Nat.mul_pos (by decide) (pow_pos hrad_pos 8))
            _ = 27 * (3 * r * radical n) ^ 8 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3r 8)
            _ = (27 * P.p) * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
            _ = (27 * P.p) * (P.p ^ 3 * n ^ 4) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hmul : 7082 * (3072 * (radical n) ^ 8) < 7082 * n ^ 5 := by
        have hc : 7082 * 3072 ≤ 1402843 * 1944 := by norm_num
        calc
          7082 * (3072 * (radical n) ^ 8) = (7082 * 3072) * (radical n) ^ 8 := by ring
          _ ≤ (1402843 * 1944) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
          _ = 1402843 * (1944 * (radical n) ^ 8) := by ring
          _ < 1402843 * (P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h1944 (by norm_num)
          _ = (1402843 * P.p ^ 3) * n ^ 4 := by ring
          _ < (7082 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right h140 (pow_pos hperf.2 4)
          _ = 7082 * n ^ 5 := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    · by_cases hf_eq3 : f = 3
      · have h3r2 := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P hr_mem).2 hf_eq3
        have h8p_r12 : 8 * P.p < 27 * (r ^ 2) ^ 6 := by
          have : 8 * P.p < 27 * r ^ 12 := by simpa only [hf_eq3] using h8p_lt
          calc 8 * P.p < 27 * r ^ 12 := this
            _ = 27 * (r ^ 2) ^ 6 := by ring
        have h216 : 216 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
          have hmul : (27 * P.p) * (216 * (radical n) ^ 6) < (27 * P.p) * (P.p ^ 2 * n ^ 3) := by
            calc
              (27 * P.p) * (216 * (radical n) ^ 6) = (8 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
              _ < (27 * (r ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                  Nat.mul_lt_mul_of_pos_right h8p_r12 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
              _ = 27 * (3 * r ^ 2 * radical n) ^ 6 := by ring
              _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3r2 6)
              _ = (27 * P.p) * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
              _ = (27 * P.p) * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h18 : 1119744 * (radical n) ^ 18 < n ^ 11 := by
          have hcube := Nat.pow_lt_pow_left h216 (by decide : 3 ≠ 0)
          have hp6 := Nat.pow_lt_pow_left hp3 (by decide : 2 ≠ 0)
          have hmul : 9 * (1119744 * (radical n) ^ 18) < 9 * n ^ 11 := by
            calc
              9 * (1119744 * (radical n) ^ 18) = (216 * (radical n) ^ 6) ^ 3 := by ring
              _ < (P.p ^ 2 * n ^ 3) ^ 3 := hcube
              _ = (P.p ^ 3) ^ 2 * n ^ 9 := by ring
              _ < (3 * n) ^ 2 * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos hperf.2 9)
              _ = 9 * n ^ 11 := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h4 := Nat.pow_lt_pow_left h18 (by decide : 4 ≠ 0)
        have hc : 3072 ^ 9 ≤ 1119744 ^ 4 * n :=
          le_trans (by norm_num : 3072 ^ 9 ≤ 1119744 ^ 4 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
        have h9 : 1119744 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 < 1119744 ^ 4 * (n ^ 5) ^ 9 := by
          calc
            1119744 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 = 3072 ^ 9 * (1119744 * (radical n) ^ 18) ^ 4 := by ring
            _ < 3072 ^ 9 * (n ^ 11) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ = 3072 ^ 9 * n ^ 44 := by ring
            _ ≤ (1119744 ^ 4 * n) * n ^ 44 := Nat.mul_le_mul_right _ hc
            _ = 1119744 ^ 4 * (n ^ 5) ^ 9 := by ring
        exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h9)
      · have hf4 : 4 ≤ f := by omega
        have hr_rad : r ^ (f - 1) * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' hr_mem
          calc r ^ (f - 1) * radical n = P.p * (r ^ (f - 1) * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have h512p3 : 512 * P.p ^ 3 < 19683 * (r ^ (f - 1)) ^ 16 := by
          have hcube := Nat.pow_lt_pow_left h8p_lt (by decide : 3 ≠ 0)
          have hle : r ^ (12 * f) ≤ r ^ (16 * (f - 1)) := Nat.pow_le_pow_right hr_prime.pos (by omega)
          calc
            512 * P.p ^ 3 = (8 * P.p) ^ 3 := by ring
            _ < (27 * r ^ (4 * f)) ^ 3 := hcube
            _ = 19683 * r ^ (12 * f) := by rw [mul_pow, ← pow_mul, show 4 * f * 3 = 12 * f by ring]; ring
            _ ≤ 19683 * r ^ (16 * (f - 1)) := Nat.mul_le_mul_left 19683 hle
            _ = 19683 * (r ^ (f - 1)) ^ 16 := by rw [mul_comm 16 (f - 1), pow_mul]
        have hrad16 : 512 * (radical n) ^ 16 < 19683 * P.p ^ 5 * n ^ 8 := by
          have hmul : P.p ^ 3 * (512 * (radical n) ^ 16) < P.p ^ 3 * (19683 * P.p ^ 5 * n ^ 8) := by
            calc
              P.p ^ 3 * (512 * (radical n) ^ 16) = (512 * P.p ^ 3) * (radical n) ^ 16 := by ring
              _ < (19683 * (r ^ (f - 1)) ^ 16) * (radical n) ^ 16 :=
                  Nat.mul_lt_mul_of_pos_right h512p3 (pow_pos hrad_pos 16)
              _ = 19683 * (r ^ (f - 1) * radical n) ^ 16 := by ring
              _ ≤ 19683 * (P.p * P.m) ^ 16 := Nat.mul_le_mul_left 19683 (Nat.pow_le_pow_left hr_rad 16)
              _ = P.p ^ 3 * (19683 * P.p ^ 5 * (P.p * P.m ^ 2) ^ 8) := by ring
              _ = P.p ^ 3 * (19683 * P.p ^ 5 * n ^ 8) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hcube := Nat.pow_lt_pow_left hrad16 (by decide : 3 ≠ 0)
        have hp15 := Nat.pow_lt_pow_left h140 (by decide : 5 ≠ 0)
        have h48 : 1402843 ^ 5 * 512 ^ 3 * ((radical n) ^ 8) ^ 6 < 19683 ^ 3 * 7082 ^ 5 * n ^ 29 := by
          calc
            1402843 ^ 5 * 512 ^ 3 * ((radical n) ^ 8) ^ 6
              = 1402843 ^ 5 * (512 * (radical n) ^ 16) ^ 3 := by ring
            _ < 1402843 ^ 5 * (19683 * P.p ^ 5 * n ^ 8) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by positivity)
            _ = 19683 ^ 3 * (1402843 * P.p ^ 3) ^ 5 * n ^ 24 := by ring
            _ < 19683 ^ 3 * (7082 * n) ^ 5 * n ^ 24 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp15 (by positivity)) (pow_pos hperf.2 24)
            _ = 19683 ^ 3 * 7082 ^ 5 * n ^ 29 := by ring
        have hc : 3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5) ≤ (1402843 ^ 5 * 512 ^ 3) * n :=
          le_trans (by norm_num : 3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5) ≤ (1402843 ^ 5 * 512 ^ 3) * 10 ^ 17)
            (Nat.mul_le_mul_left _ hn17)
        have h6 : (1402843 ^ 5 * 512 ^ 3) * (3072 * (radical n) ^ 8) ^ 6 <
            (1402843 ^ 5 * 512 ^ 3) * (n ^ 5) ^ 6 := by
          calc
            (1402843 ^ 5 * 512 ^ 3) * (3072 * (radical n) ^ 8) ^ 6
              = 3072 ^ 6 * (1402843 ^ 5 * 512 ^ 3 * ((radical n) ^ 8) ^ 6) := by ring
            _ < 3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5 * n ^ 29) := Nat.mul_lt_mul_of_pos_left h48 (by positivity)
            _ = (3072 ^ 6 * (19683 ^ 3 * 7082 ^ 5)) * n ^ 29 := by ring
            _ ≤ ((1402843 ^ 5 * 512 ^ 3) * n) * n ^ 29 := Nat.mul_le_mul_right _ hc
            _ = (1402843 ^ 5 * 512 ^ 3) * (n ^ 5) ^ 6 := by ring
        exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h6)

private theorem c2_2diii_et_ge_two_3072_rrt3
    {n q r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors) (ht_mem : t ∈ P.m.primeFactors)
    (hq17 : 17 ≤ q) (h2p_q2 : 2 * P.p < 3 * q ^ 2) (hp_le_quad : P.p ≤ q ^ 2 + q + 1)
    (h140 : 1402843 * P.p ^ 3 < 7082 * n)
    (hq_lt_2r₂ : q < 2 * r₂) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (he2 : 2 ≤ P.m.factorization t) (hr₂_dvd_σt : r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    3072 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_rrt3 P hα1).1
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_pos : 0 < radical n := (radical_dvd_self hperf.2.ne').2
  have hp3 : P.p ^ 3 < 3 * n := euler_prime_cube_lt_three_mul_rrt3 hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_rrt3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_rrt3 hodd P ht_mem
  set e : ℕ := P.m.factorization t
  have h289 : 289 * P.p ≤ 307 * q ^ 2 := by
    have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
    have h289_le : 289 ≤ q ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hq17 2)
    have hmul := Nat.mul_le_mul_left 289 hp_le_quad
    omega
  have h2r₂_lt : 2 * r₂ < 3 * t ^ (2 * e) := by
    have hσ_pos : 0 < σ 1 (t ^ (2 * e)) := by
      rw [sigma_one_prime_pow ht_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hr₂_dvd_σt))
      (two_mul_sigma_prime_pow_lt_three_mul_rrt3 ht_prime ht_odd (2 * e))
  have hq_lt_3t : q < 3 * t ^ (2 * e) := lt_trans hq_lt_2r₂ h2r₂_lt
  by_cases he_eq2 : e = 2
  · have h3t := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P ht_mem).1 he_eq2
    have hq_t4 : q < 3 * t ^ 4 := by simpa only [he_eq2] using hq_lt_3t
    have h2p_t8 : 2 * P.p < 27 * t ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hq_t4 (by decide : 2 ≠ 0)
      calc 2 * P.p < 3 * q ^ 2 := h2p_q2
        _ < 3 * (3 * t ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * t ^ 8 := by ring
    have h486 : 486 * (radical n) ^ 8 < P.p ^ 3 * n ^ 4 := by
      have hmul : (27 * P.p) * (486 * (radical n) ^ 8) < (27 * P.p) * (P.p ^ 3 * n ^ 4) := by
        calc
          (27 * P.p) * (486 * (radical n) ^ 8) = (2 * P.p) * (3 ^ 8 * (radical n) ^ 8) := by ring
          _ < (27 * t ^ 8) * (3 ^ 8 * (radical n) ^ 8) :=
              Nat.mul_lt_mul_of_pos_right h2p_t8 (Nat.mul_pos (by decide) (pow_pos hrad_pos 8))
          _ = 27 * (3 * t * radical n) ^ 8 := by ring
          _ ≤ 27 * (P.p * P.m) ^ 8 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t 8)
          _ = (27 * P.p) * (P.p ^ 3 * (P.p * P.m ^ 2) ^ 4) := by ring
          _ = (27 * P.p) * (P.p ^ 3 * n ^ 4) := by rw [← hn1]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hmul : 7082 * (3072 * (radical n) ^ 8) < 7082 * n ^ 5 := by
      have hc : 7082 * 3072 ≤ 1402843 * 486 := by norm_num
      calc
        7082 * (3072 * (radical n) ^ 8) = (7082 * 3072) * (radical n) ^ 8 := by ring
        _ ≤ (1402843 * 486) * (radical n) ^ 8 := Nat.mul_le_mul_right _ hc
        _ = 1402843 * (486 * (radical n) ^ 8) := by ring
        _ < 1402843 * (P.p ^ 3 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h486 (by norm_num)
        _ = (1402843 * P.p ^ 3) * n ^ 4 := by ring
        _ < (7082 * n) * n ^ 4 := Nat.mul_lt_mul_of_pos_right h140 (pow_pos hperf.2 4)
        _ = 7082 * n ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · by_cases he_eq3 : e = 3
    · have h3t2 := (brauer_or_cubic_mul_rad_le_rrt3 hodd hperf P ht_mem).2 he_eq3
      have hq_t6 : q < 3 * t ^ 6 := by simpa only [he_eq3] using hq_lt_3t
      have h2p_t12 : 2 * P.p < 27 * (t ^ 2) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left hq_t6 (by decide : 2 ≠ 0)
        calc 2 * P.p < 3 * q ^ 2 := h2p_q2
          _ < 3 * (3 * t ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 27 * (t ^ 2) ^ 6 := by ring
      have h54 : 54 * (radical n) ^ 6 < P.p ^ 2 * n ^ 3 := by
        have hmul : (27 * P.p) * (54 * (radical n) ^ 6) < (27 * P.p) * (P.p ^ 2 * n ^ 3) := by
          calc
            (27 * P.p) * (54 * (radical n) ^ 6) = (2 * P.p) * (3 ^ 6 * (radical n) ^ 6) := by ring
            _ < (27 * (t ^ 2) ^ 6) * (3 ^ 6 * (radical n) ^ 6) :=
                Nat.mul_lt_mul_of_pos_right h2p_t12 (Nat.mul_pos (by decide) (pow_pos hrad_pos 6))
            _ = 27 * (3 * t ^ 2 * radical n) ^ 6 := by ring
            _ ≤ 27 * (P.p * P.m) ^ 6 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h3t2 6)
            _ = (27 * P.p) * (P.p ^ 2 * (P.p * P.m ^ 2) ^ 3) := by ring
            _ = (27 * P.p) * (P.p ^ 2 * n ^ 3) := by rw [← hn1]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h18 : 17496 * (radical n) ^ 18 < n ^ 11 := by
        have hcube := Nat.pow_lt_pow_left h54 (by decide : 3 ≠ 0)
        have hp6 := Nat.pow_lt_pow_left hp3 (by decide : 2 ≠ 0)
        have hmul : 9 * (17496 * (radical n) ^ 18) < 9 * n ^ 11 := by
          calc
            9 * (17496 * (radical n) ^ 18) = (54 * (radical n) ^ 6) ^ 3 := by ring
            _ < (P.p ^ 2 * n ^ 3) ^ 3 := hcube
            _ = (P.p ^ 3) ^ 2 * n ^ 9 := by ring
            _ < (3 * n) ^ 2 * n ^ 9 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos hperf.2 9)
            _ = 9 * n ^ 11 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h4 := Nat.pow_lt_pow_left h18 (by decide : 4 ≠ 0)
      have hc : 3072 ^ 9 ≤ 17496 ^ 4 * n :=
        le_trans (by norm_num : 3072 ^ 9 ≤ 17496 ^ 4 * 10 ^ 17) (Nat.mul_le_mul_left _ hn17)
      have h9 : 17496 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 < 17496 ^ 4 * (n ^ 5) ^ 9 := by
        calc
          17496 ^ 4 * (3072 * (radical n) ^ 8) ^ 9 = 3072 ^ 9 * (17496 * (radical n) ^ 18) ^ 4 := by ring
          _ < 3072 ^ 9 * (n ^ 11) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = 3072 ^ 9 * n ^ 44 := by ring
          _ ≤ (17496 ^ 4 * n) * n ^ 44 := Nat.mul_le_mul_right _ hc
          _ = 17496 ^ 4 * (n ^ 5) ^ 9 := by ring
      exact lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h9)
    · by_cases he_eq4 : e = 4
      · by_cases ht3 : t = 3
        · exfalso
          have hr₂_9841 : r₂ ∣ 13 * 757 := by
            have hσ38 : σ 1 (3 ^ 8) = 13 * 757 := by
              rw [sigma_one_prime_pow Nat.prime_three 8]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
              norm_num
            have h1 : r₂ ∣ σ 1 (3 ^ 8) := by simpa only [ht3, he_eq4] using hr₂_dvd_σt
            rwa [hσ38] at h1
          rcases hr₂_prime.dvd_mul.mp hr₂_9841 with hr13 | hr757
          · have hr2_eq : r₂ = 13 := (Nat.prime_dvd_prime_iff_eq hr₂_prime (by norm_num)).mp hr13
            rw [hr2_eq] at hd2 hq_lt_2r₂
            have hq_183 : q ∣ 3 * 61 := by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by norm_num] using hd2
            rcases hq_prime.dvd_mul.mp hq_183 with hq3 | hq61
            · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq3; omega
            · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq61; omega
          · have hr2_eq : r₂ = 757 := (Nat.prime_dvd_prime_iff_eq hr₂_prime (by norm_num)).mp hr757
            rw [hr2_eq] at hd2 hq_lt_2r₂
            have hq_573 : q ∣ 3 * (13 * 14713) := by
              simpa only [show 757 ^ 2 + 757 + 1 = 3 * (13 * 14713) by norm_num] using hd2
            rcases hq_prime.dvd_mul.mp hq_573 with hq3 | hq_rest
            · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq3; omega
            · rcases hq_prime.dvd_mul.mp hq_rest with hq13 | hq14713
              · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq13; omega
              · have := (Nat.prime_dvd_prime_iff_eq hq_prime (by norm_num)).mp hq14713; omega
        · have ht5 : 5 ≤ t := by have := ht_prime.two_le; have := Nat.odd_iff.mp ht_odd; omega
          have h4r₂ : 4 * r₂ < 5 * t ^ 8 := by
            have hσ_pos : 0 < σ 1 (t ^ 8) := by
              rw [sigma_one_prime_pow ht_prime]
              exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            have hd : r₂ ∣ σ 1 (t ^ 8) := by simpa only [he_eq4] using hr₂_dvd_σt
            exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_dvd hσ_pos hd))
              (four_mul_sigma_prime_pow_lt_five_mul_rrt3 ht_prime ht5 8)
          have h2q : 2 * q < 5 * t ^ 8 := by omega
          have ht3_rad : t ^ 3 * radical n ≤ P.p * P.m := by
            have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' ht_mem
            have h1' : t ^ 3 * radical P.m ≤ P.m := by
              have hft : P.m.factorization t = 4 := he_eq4
              rwa [hft] at h1
            calc t ^ 3 * radical n = P.p * (t ^ 3 * radical P.m) := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1'
          have h64q6 : 64 * q ^ 6 < 15625 * (t ^ 3) ^ 16 := by
            have h6 := Nat.pow_lt_pow_left h2q (by decide : 6 ≠ 0)
            calc
              64 * q ^ 6 = (2 * q) ^ 6 := by ring
              _ < (5 * t ^ 8) ^ 6 := h6
              _ = 15625 * (t ^ 3) ^ 16 := by ring
          have hp3_t : 289 ^ 3 * 64 * P.p ^ 3 < 307 ^ 3 * 15625 * (t ^ 3) ^ 16 := by
            have h3 := Nat.pow_le_pow_left h289 3
            calc
              289 ^ 3 * 64 * P.p ^ 3 = 64 * (289 * P.p) ^ 3 := by ring
              _ ≤ 64 * (307 * q ^ 2) ^ 3 := Nat.mul_le_mul_left 64 h3
              _ = 307 ^ 3 * (64 * q ^ 6) := by ring
              _ < 307 ^ 3 * (15625 * (t ^ 3) ^ 16) := Nat.mul_lt_mul_of_pos_left h64q6 (by positivity)
              _ = 307 ^ 3 * 15625 * (t ^ 3) ^ 16 := by ring
          have hrad16 : 289 ^ 3 * 64 * (radical n) ^ 16 < 307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8 := by
            have hmul : P.p ^ 3 * (289 ^ 3 * 64 * (radical n) ^ 16) <
                P.p ^ 3 * (307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8) := by
              calc
                P.p ^ 3 * (289 ^ 3 * 64 * (radical n) ^ 16)
                  = (289 ^ 3 * 64 * P.p ^ 3) * (radical n) ^ 16 := by ring
                _ < (307 ^ 3 * 15625 * (t ^ 3) ^ 16) * (radical n) ^ 16 :=
                    Nat.mul_lt_mul_of_pos_right hp3_t (pow_pos hrad_pos 16)
                _ = 307 ^ 3 * 15625 * (t ^ 3 * radical n) ^ 16 := by ring
                _ ≤ 307 ^ 3 * 15625 * (P.p * P.m) ^ 16 :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht3_rad 16)
                _ = P.p ^ 3 * (307 ^ 3 * 15625 * P.p ^ 5 * (P.p * P.m ^ 2) ^ 8) := by ring
                _ = P.p ^ 3 * (307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8) := by rw [← hn1]
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hcube := Nat.pow_lt_pow_left hrad16 (by decide : 3 ≠ 0)
          have hp15 := Nat.pow_lt_pow_left h140 (by decide : 5 ≠ 0)
          set Lc : ℕ := 1402843 ^ 5 * (289 ^ 3 * 64) ^ 3
          set Rc : ℕ := (307 ^ 3 * 15625) ^ 3 * 7082 ^ 5
          have h48 : Lc * ((radical n) ^ 8) ^ 6 < Rc * n ^ 29 := by
            dsimp only [Lc, Rc]
            calc
              1402843 ^ 5 * (289 ^ 3 * 64) ^ 3 * ((radical n) ^ 8) ^ 6
                = 1402843 ^ 5 * (289 ^ 3 * 64 * (radical n) ^ 16) ^ 3 := by ring
              _ < 1402843 ^ 5 * (307 ^ 3 * 15625 * P.p ^ 5 * n ^ 8) ^ 3 :=
                  Nat.mul_lt_mul_of_pos_left hcube (by positivity)
              _ = (307 ^ 3 * 15625) ^ 3 * (1402843 * P.p ^ 3) ^ 5 * n ^ 24 := by ring
              _ < (307 ^ 3 * 15625) ^ 3 * (7082 * n) ^ 5 * n ^ 24 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp15 (by positivity))
                    (pow_pos hperf.2 24)
              _ = (307 ^ 3 * 15625) ^ 3 * 7082 ^ 5 * n ^ 29 := by ring
          have hc : 3072 ^ 6 * Rc ≤ Lc * n :=
            le_trans (by dsimp only [Lc, Rc]; norm_num : 3072 ^ 6 * Rc ≤ Lc * 10 ^ 17)
              (Nat.mul_le_mul_left Lc hn17)
          have h6 : Lc * (3072 * (radical n) ^ 8) ^ 6 < Lc * (n ^ 5) ^ 6 := by
            calc
              Lc * (3072 * (radical n) ^ 8) ^ 6 = 3072 ^ 6 * (Lc * ((radical n) ^ 8) ^ 6) := by ring
              _ < 3072 ^ 6 * (Rc * n ^ 29) := Nat.mul_lt_mul_of_pos_left h48 (by positivity)
              _ = (3072 ^ 6 * Rc) * n ^ 29 := by ring
              _ ≤ (Lc * n) * n ^ 29 := Nat.mul_le_mul_right _ hc
              _ = Lc * (n ^ 5) ^ 6 := by ring
          exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h6)
      · have he5 : 5 ≤ e := by omega
        have ht_rad : t ^ (e - 1) * radical n ≤ P.p * P.m := by
          have h1 := pow_pred_mul_radical_le_rrt3 hm_pos.ne' ht_mem
          calc t ^ (e - 1) * radical n = P.p * (t ^ (e - 1) * radical P.m) := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p h1
        have hq4_lt : q ^ 4 < 81 * (t ^ (e - 1)) ^ 10 := by
          have hsq := Nat.pow_lt_pow_left hq_lt_3t (by decide : 2 ≠ 0)
          have hle : t ^ (4 * e) ≤ t ^ (5 * (e - 1)) := Nat.pow_le_pow_right ht_prime.pos (by omega)
          have hq2 : q ^ 2 < 9 * (t ^ (e - 1)) ^ 5 := by
            calc q ^ 2 < (3 * t ^ (2 * e)) ^ 2 := hsq
              _ = 9 * t ^ (4 * e) := by rw [mul_pow, ← pow_mul, show 2 * e * 2 = 4 * e by ring]; ring
              _ ≤ 9 * t ^ (5 * (e - 1)) := Nat.mul_le_mul_left 9 hle
              _ = 9 * (t ^ (e - 1)) ^ 5 := by rw [mul_comm 5 (e - 1), pow_mul]
          have h4 := Nat.pow_lt_pow_left hq2 (by decide : 2 ≠ 0)
          calc q ^ 4 = (q ^ 2) ^ 2 := by ring
            _ < (9 * (t ^ (e - 1)) ^ 5) ^ 2 := h4
            _ = 81 * (t ^ (e - 1)) ^ 10 := by ring
        have hp2_t : 289 ^ 2 * P.p ^ 2 < 307 ^ 2 * 81 * (t ^ (e - 1)) ^ 10 := by
          have h2 := Nat.pow_le_pow_left h289 2
          calc
            289 ^ 2 * P.p ^ 2 = (289 * P.p) ^ 2 := by ring
            _ ≤ (307 * q ^ 2) ^ 2 := h2
            _ = 307 ^ 2 * q ^ 4 := by ring
            _ < 307 ^ 2 * (81 * (t ^ (e - 1)) ^ 10) := Nat.mul_lt_mul_of_pos_left hq4_lt (by positivity)
            _ = 307 ^ 2 * 81 * (t ^ (e - 1)) ^ 10 := by ring
        have hrad10 : 289 ^ 2 * (radical n) ^ 10 < 307 ^ 2 * 81 * P.p ^ 3 * n ^ 5 := by
          have hmul : P.p ^ 2 * (289 ^ 2 * (radical n) ^ 10) <
              P.p ^ 2 * (307 ^ 2 * 81 * P.p ^ 3 * n ^ 5) := by
            calc
              P.p ^ 2 * (289 ^ 2 * (radical n) ^ 10) = (289 ^ 2 * P.p ^ 2) * (radical n) ^ 10 := by ring
              _ < (307 ^ 2 * 81 * (t ^ (e - 1)) ^ 10) * (radical n) ^ 10 :=
                  Nat.mul_lt_mul_of_pos_right hp2_t (pow_pos hrad_pos 10)
              _ = 307 ^ 2 * 81 * (t ^ (e - 1) * radical n) ^ 10 := by ring
              _ ≤ 307 ^ 2 * 81 * (P.p * P.m) ^ 10 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_rad 10)
              _ = P.p ^ 2 * (307 ^ 2 * 81 * P.p ^ 3 * (P.p * P.m ^ 2) ^ 5) := by ring
              _ = P.p ^ 2 * (307 ^ 2 * 81 * P.p ^ 3 * n ^ 5) := by rw [← hn1]
          exact Nat.lt_of_mul_lt_mul_left hmul
        set L1 : ℕ := 289 ^ 2 * 1402843
        set R1 : ℕ := 307 ^ 2 * 81 * 7082
        have h10 : L1 * (radical n) ^ 10 < R1 * n ^ 6 := by
          dsimp only [L1, R1]
          calc
            289 ^ 2 * 1402843 * (radical n) ^ 10 = 1402843 * (289 ^ 2 * (radical n) ^ 10) := by ring
            _ < 1402843 * (307 ^ 2 * 81 * P.p ^ 3 * n ^ 5) := Nat.mul_lt_mul_of_pos_left hrad10 (by norm_num)
            _ = 307 ^ 2 * 81 * (1402843 * P.p ^ 3) * n ^ 5 := by ring
            _ < 307 ^ 2 * 81 * (7082 * n) * n ^ 5 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h140 (by positivity))
                  (pow_pos hperf.2 5)
            _ = 307 ^ 2 * 81 * 7082 * n ^ 6 := by ring
        have h4 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
        have hc : 3072 ^ 5 * R1 ^ 4 ≤ L1 ^ 4 * n :=
          le_trans (by dsimp only [L1, R1]; norm_num : 3072 ^ 5 * R1 ^ 4 ≤ L1 ^ 4 * 10 ^ 17)
            (Nat.mul_le_mul_left (L1 ^ 4) hn17)
        have h5 : L1 ^ 4 * (3072 * (radical n) ^ 8) ^ 5 < L1 ^ 4 * (n ^ 5) ^ 5 := by
          calc
            L1 ^ 4 * (3072 * (radical n) ^ 8) ^ 5 = 3072 ^ 5 * (L1 * (radical n) ^ 10) ^ 4 := by ring
            _ < 3072 ^ 5 * (R1 * n ^ 6) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ = (3072 ^ 5 * R1 ^ 4) * n ^ 24 := by ring
            _ ≤ (L1 ^ 4 * n) * n ^ 24 := Nat.mul_le_mul_right _ hc
            _ = L1 ^ 4 * (n ^ 5) ^ 5 := by ring
        exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h5)

private theorem dvd_prime_mul_of_dvd_prime_sq_mul_rrt3 {r h A : ℕ} (hr : r.Prime)
    (hdvd : h ∣ r ^ 2 * A) (hnot : ¬ (r ^ 2 ∣ h)) : h ∣ r * A := by
  by_cases hrh : r ∣ h
  · obtain ⟨h', hh'⟩ := hrh
    have hnot' : ¬ (r ∣ h') := fun hdiv ↦ hnot (by rw [sq, hh']; exact mul_dvd_mul_left r hdiv)
    have hdvd' : h' ∣ r * A := by
      have : r * h' ∣ r * (r * A) := by rw [← hh', ← mul_assoc, ← sq]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
    have hcop' : Nat.Coprime h' r := (hr.coprime_iff_not_dvd.mpr hnot').symm
    rw [hh']
    exact mul_dvd_mul_left r (hcop'.dvd_of_dvd_mul_left hdvd')
  · have hcop : Nat.Coprime h (r ^ 2) := (hr.coprime_iff_not_dvd.mpr hrh).symm.pow_right 2
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) r

private theorem prime_dvd_quad_pair_bounds_rrt3 {q r₁ r₂ : ℕ} (hq : q.Prime)
    (h1 : Odd r₁) (h2 : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    q ≤ r₁ + r₂ + 1 ∧ q < 2 * r₂ := by
  set δ : ℕ := r₂ - r₁
  have hr₂_eq : r₂ = r₁ + δ := (Nat.add_sub_of_le hlt.le).symm
  have hδ_pos : 0 < δ := by omega
  have hδ_ge2 : 2 ≤ δ := by have := Nat.odd_iff.mp h1; have := Nat.odd_iff.mp h2; omega
  have hid : (r₁ ^ 2 + r₁ + 1) + δ * (r₁ + r₂ + 1) = r₂ ^ 2 + r₂ + 1 := by rw [hr₂_eq]; ring
  have hq_mul : q ∣ δ * (r₁ + r₂ + 1) := (Nat.dvd_add_right hd1).mp (hid.symm ▸ hd2)
  have hq_le : q ≤ r₁ + r₂ + 1 := by
    rcases hq.dvd_mul.mp hq_mul with hqδ | hqsum
    · have : q ≤ δ := Nat.le_of_dvd hδ_pos hqδ
      omega
    · exact Nat.le_of_dvd (by omega) hqsum
  exact ⟨hq_le, by omega⟩

private theorem prime_dvd_finset_prod_rrt3 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private theorem prime_sq_dvd_finset_prod_rrt3 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) {q : ℕ} (hq : q.Prime) (hdvd : q ^ 2 ∣ ∏ i ∈ s, f i) :
    (∃ i ∈ s, q ^ 2 ∣ f i) ∨ (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ q ∣ f i ∧ q ∣ f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (dvd_trans (dvd_pow_self q (by decide)) hdvd) hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hqa : q ∣ f a
    · obtain ⟨t, ht⟩ := hqa
      have hq_rest : q ∣ t * ∏ i ∈ s, f i := by
        rw [sq, ht, mul_assoc] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
      rcases hq.dvd_mul.mp hq_rest with hqt | hqs
      · left
        refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        rw [sq, ht]; exact mul_dvd_mul_left q hqt
      · right
        obtain ⟨j, hj_mem, hqj⟩ := prime_dvd_finset_prod_rrt3 s f hq hqs
        exact ⟨a, Finset.mem_insert_self a s, j, Finset.mem_insert_of_mem hj_mem,
          fun heq ↦ ha (heq ▸ hj_mem), ⟨t, ht⟩, hqj⟩
    · have hcop : Nat.Coprime (q ^ 2) (f a) := (hq.coprime_iff_not_dvd.mpr hqa).pow_left 2
      rcases ih (hcop.dvd_of_dvd_mul_left hdvd) with ⟨i, hi, hqi⟩ | ⟨i, hi, j, hj, hne, hqi, hqj⟩
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hne, hqi, hqj⟩

private theorem exists_prime_dvd_sigma_of_dvd_index_rrt3 {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr_mem
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd hr_dvd_m 2
  obtain ⟨h', hh'⟩ := hr_h
  have hr_nh' : ¬ (r ∣ h') := fun h ↦ hr2_nh (by rw [sq, hh']; exact mul_dvd_mul_left r h)
  have hr_dvd_h'idx : r ∣ h' * P.index := by
    have h1 : r * r ∣ r * (h' * P.index) := by
      rw [← sq, ← mul_assoc, ← hh', ← hm2_eq]
      exact hr2_dvd_m2
    exact (Nat.mul_dvd_mul_iff_left hr_prime.pos).mp h1
  have hr_dvd_idx : r ∣ P.index :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_nh').dvd_of_dvd_mul_left hr_dvd_h'idx
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := by
    rw [hσm_eq]; exact dvd_mul_of_dvd_right hr_dvd_idx P.p
  have hσm_prod :
      σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [Nat.factorization_pow]
    simp only [smul_apply, smul_eq_mul]
  have hσm_split :
      σ 1 (P.m ^ 2) =
        σ 1 (r ^ (2 * P.m.factorization r)) *
          ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [hσm_prod, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hcop : Nat.Coprime r (σ 1 (r ^ (2 * P.m.factorization r))) :=
    coprime_prime_sigma_one_prime_pow hr_prime _
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    hcop.dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_rrt3 _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

private theorem c2_case_2d_fresh_t_3072_rrt3 {n q r₁ r₂ t : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (ht_mem : t ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (ht_neq : t ≠ q) (ht_ner₁ : t ≠ r₁) (ht_ner₂ : t ≠ r₂)
    (hq17 : 17 ≤ q) (h2p_q2 : 2 * P.p < 3 * q ^ 2) (hp_le_quad : P.p ≤ q ^ 2 + q + 1)
    (h140 : 1402843 * P.p ^ 3 < 7082 * n)
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2)) (hr₂_h : r₂ ∣ P.s * P.v ^ 2)
    (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2))
    (hq_lt_2r₂ : q < 2 * r₂) (h2q_lt_3r1 : 2 * q < 3 * r₁ ^ 2) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_σt : r₂ ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    3072 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt3 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_rrt3 hodd P ht_mem
  have he_ge1 : 1 ≤ P.m.factorization t :=
    (ht_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors ht_mem)
  set e : ℕ := P.m.factorization t
  by_cases he2 : 2 ≤ e
  · exact c2_2diii_et_ge_two_3072_rrt3 hodd hperf P hα1 hq_mem hr₂_mem ht_mem
      hq17 h2p_q2 hp_le_quad h140 hq_lt_2r₂ hd2 he2 hr₂_dvd_σt
  · have he1 : e = 1 := by omega
    have h2r₂_lt : 2 * r₂ < 3 * t ^ (2 * e) := by
      have hσ_pos : 0 < σ 1 (t ^ (2 * e)) := by
        rw [sigma_one_prime_pow ht_prime]
        exact Finset.sum_pos (fun i _ ↦ pow_pos ht_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hσ_pos hr₂_dvd_σt))
        (two_mul_sigma_prime_pow_lt_three_mul_rrt3 ht_prime ht_odd (2 * e))
    have h2r₂_t2 : 2 * r₂ < 3 * t ^ 2 := by simpa only [he1, mul_one] using h2r₂_lt
    have hq_3t2 : q < 3 * t ^ 2 := lt_trans hq_lt_2r₂ h2r₂_t2
    have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
      calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
        _ < (3 * q ^ 2) ^ 2 := hsq
        _ = 9 * q ^ 4 := by ring
    have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
    have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
    have hcop_qt : Nat.Coprime q t := (Nat.coprime_primes hq_prime ht_prime).mpr ht_neq.symm
    have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
    have hcop_r₁t : Nat.Coprime r₁ t := (Nat.coprime_primes hr₁_prime ht_prime).mpr ht_ner₁.symm
    have hcop_r₂t : Nat.Coprime r₂ t := (Nat.coprime_primes hr₂_prime ht_prime).mpr ht_ner₂.symm
    have hqr12t_dvd : q * r₁ * r₂ * t ∣ P.m := by
      have h1 : q * r₁ ∣ P.m := hcop_qr₁.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem)
      have h2 : q * r₁ * r₂ ∣ P.m := (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd h1
        (Nat.dvd_of_mem_primeFactors hr₂_mem)
      exact ((hcop_qt.mul_left hcop_r₁t).mul_left hcop_r₂t).mul_dvd_of_dvd_of_dvd h2
        (Nat.dvd_of_mem_primeFactors ht_mem)
    set c₁ : ℕ := P.m / (q * r₁ * r₂ * t)
    have hm_fac : P.m = q * r₁ * r₂ * t * c₁ := (Nat.mul_div_cancel' hqr12t_dvd).symm
    have hc₁_pos : 0 < c₁ := by
      rcases Nat.eq_zero_or_pos c₁ with h0 | hp
      · rw [h0, mul_zero] at hm_fac; omega
      · exact hp
    have hh_dvd_base : P.s * P.v ^ 2 ∣ r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) := by
      have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2)) := by
        have : P.m ^ 2 = q ^ 2 * (r₂ ^ 2 * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2)) := by rw [hm_fac]; ring
        rw [← this, hm2_eq]; exact dvd_mul_right _ _
      have hh_noq : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) :=
        ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
      exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt3 hr₂_prime hh_noq hr₂_sq_nh
    by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · by_cases ht_h : t ∣ P.s * P.v ^ 2
      · by_cases ht2_h : t ^ 2 ∣ P.s * P.v ^ 2
        · exfalso
          have hdvd_prod : r₁ * r₂ * t ^ 2 ∣ P.s * P.v ^ 2 := by
            have h1 : r₁ * r₂ ∣ P.s * P.v ^ 2 := hcop_r₁r₂.mul_dvd_of_dvd_of_dvd hr₁_h hr₂_h
            exact ((hcop_r₁t.pow_right 2).mul_left (hcop_r₂t.pow_right 2)).mul_dvd_of_dvd_of_dvd h1 ht2_h
          have hle : 2 * r₁ * r₂ * t ^ 2 ≤ q ^ 2 + q + 2 := by
            have := Nat.le_of_dvd hh_pos hdvd_prod; linarith
          have hq4 : q ^ 4 < 16 * r₂ ^ 4 := by
            have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 4 ≠ 0)
            calc q ^ 4 < (2 * r₂) ^ 4 := h
              _ = 16 * r₂ ^ 4 := by ring
          have h4r2sq : 4 * r₂ ^ 2 < 9 * t ^ 4 := by
            have h := Nat.pow_lt_pow_left h2r₂_t2 (by decide : 2 ≠ 0)
            calc 4 * r₂ ^ 2 = (2 * r₂) ^ 2 := by ring
              _ < (3 * t ^ 2) ^ 2 := h
              _ = 9 * t ^ 4 := by ring
          have hq5_lt : 2 * q ^ 5 < 27 * (q ^ 2 + q + 2) ^ 2 := by
            calc
              2 * q ^ 5 = (2 * q) * q ^ 4 := by ring
              _ < (3 * r₁ ^ 2) * (16 * r₂ ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h2q_lt_3r1 hq4
              _ = (12 * r₁ ^ 2 * r₂ ^ 2) * (4 * r₂ ^ 2) := by ring
              _ < (12 * r₁ ^ 2 * r₂ ^ 2) * (9 * t ^ 4) :=
                  Nat.mul_lt_mul_of_pos_left h4r2sq
                    (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr₁_prime.pos 2)) (pow_pos hr₂_prime.pos 2))
              _ = 27 * (2 * r₁ * r₂ * t ^ 2) ^ 2 := by ring
              _ ≤ 27 * (q ^ 2 + q + 2) ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hle 2)
          have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
          have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
            calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq17
              _ = q ^ 3 := by ring
          have hq4_ge : 17 * q ^ 3 ≤ q ^ 4 := by
            calc 17 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ hq17
              _ = q ^ 4 := by ring
          have hq5_ge : 17 * q ^ 4 ≤ q ^ 5 := by
            calc 17 * q ^ 4 ≤ q * q ^ 4 := Nat.mul_le_mul_right _ hq17
              _ = q ^ 5 := by ring
          have hexp : (q ^ 2 + q + 2) ^ 2 = q ^ 4 + 2 * q ^ 3 + 5 * q ^ 2 + 4 * q + 4 := by ring
          omega
        · by_cases hr₁2_h : r₁ ^ 2 ∣ P.s * P.v ^ 2
          · exfalso
            have hdvd_prod : r₁ ^ 2 * r₂ * t ∣ P.s * P.v ^ 2 := by
              have h1 : r₁ ^ 2 * r₂ ∣ P.s * P.v ^ 2 :=
                (hcop_r₁r₂.pow_left 2).mul_dvd_of_dvd_of_dvd hr₁2_h hr₂_h
              exact ((hcop_r₁t.pow_left 2).mul_left hcop_r₂t).mul_dvd_of_dvd_of_dvd h1 ht_h
            have hle : 2 * r₁ ^ 2 * r₂ * t ≤ q ^ 2 + q + 2 := by
              have := Nat.le_of_dvd hh_pos hdvd_prod; linarith
            have h4q2 : 4 * q ^ 2 < 9 * r₁ ^ 4 := by
              have h := Nat.pow_lt_pow_left h2q_lt_3r1 (by decide : 2 ≠ 0)
              calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
                _ < (3 * r₁ ^ 2) ^ 2 := h
                _ = 9 * r₁ ^ 4 := by ring
            have hq3 : q ^ 3 < 8 * r₂ ^ 3 := by
              have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 3 ≠ 0)
              calc q ^ 3 < (2 * r₂) ^ 3 := h
                _ = 8 * r₂ ^ 3 := by ring
            have hq5_lt : 4 * q ^ 5 < 27 * (q ^ 2 + q + 2) ^ 2 := by
              calc
                4 * q ^ 5 = (4 * q ^ 2) * q ^ 3 := by ring
                _ < (9 * r₁ ^ 4) * (8 * r₂ ^ 3) := Nat.mul_lt_mul_of_lt_of_lt h4q2 hq3
                _ = (36 * r₁ ^ 4 * r₂ ^ 2) * (2 * r₂) := by ring
                _ < (36 * r₁ ^ 4 * r₂ ^ 2) * (3 * t ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left h2r₂_t2
                      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hr₁_prime.pos 4)) (pow_pos hr₂_prime.pos 2))
                _ = 27 * (2 * r₁ ^ 2 * r₂ * t) ^ 2 := by ring
                _ ≤ 27 * (q ^ 2 + q + 2) ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hle 2)
            have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq17
            have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
              calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq17
                _ = q ^ 3 := by ring
            have hq4_ge : 17 * q ^ 3 ≤ q ^ 4 := by
              calc 17 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ hq17
                _ = q ^ 4 := by ring
            have hq5_ge : 17 * q ^ 4 ≤ q ^ 5 := by
              calc 17 * q ^ 4 ≤ q * q ^ 4 := Nat.mul_le_mul_right _ hq17
                _ = q ^ 5 := by ring
            have hexp : (q ^ 2 + q + 2) ^ 2 = q ^ 4 + 2 * q ^ 3 + 5 * q ^ 2 + 4 * q + 4 := by ring
            omega
          · have hh_r1 : P.s * P.v ^ 2 ∣ r₁ * (r₂ * t ^ 2 * c₁ ^ 2) := by
              have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) := by
                rwa [show r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) = r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) by ring]
                  at hh_dvd_base
              exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt3 hr₁_prime h1 hr₁2_h
            have hh_t : P.s * P.v ^ 2 ∣ t * (r₁ * r₂ * c₁ ^ 2) := by
              have h1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r₁ * r₂ * c₁ ^ 2) := by
                rwa [show r₁ * (r₂ * t ^ 2 * c₁ ^ 2) = t ^ 2 * (r₁ * r₂ * c₁ ^ 2) by ring] at hh_r1
              exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt3 ht_prime h1 ht2_h
            have hh_le : P.s * P.v ^ 2 ≤ t * (r₁ * r₂ * c₁ ^ 2) := Nat.le_of_dvd
              (Nat.mul_pos ht_prime.pos (Nat.mul_pos (Nat.mul_pos hr₁_prime.pos hr₂_prime.pos)
                (pow_pos hc₁_pos 2))) hh_t
            have hlin : q ^ 2 * r₁ * r₂ * t * P.p < 2 * P.m ^ 2 := by
              have hpos : 0 < q ^ 2 * r₁ * r₂ * t :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr₁_prime.pos)
                  hr₂_prime.pos) ht_prime.pos
              calc
                q ^ 2 * r₁ * r₂ * t * P.p < q ^ 2 * r₁ * r₂ * t * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                _ = 2 * q ^ 2 * r₁ * r₂ * t * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * q ^ 2 * r₁ * r₂ * t * (t * (r₁ * r₂ * c₁ ^ 2)) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (q * r₁ * r₂ * t * c₁) ^ 2 := by ring
                _ = 2 * P.m ^ 2 := by rw [← hm_fac]
            have hq4_lt : q ^ 4 < 18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2 := by
              have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
                have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
                calc q ^ 2 < (2 * r₂) ^ 2 := h
                  _ = 4 * r₂ ^ 2 := by ring
              have hmul : 2 * q ^ 4 < 2 * (18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) := by
                calc
                  2 * q ^ 4 = ((2 * q) * q ^ 2) * q := by ring
                  _ < ((3 * r₁ ^ 2) * (4 * r₂ ^ 2)) * (3 * t ^ 2) :=
                      Nat.mul_lt_mul_of_lt_of_lt
                        (Nat.mul_lt_mul_of_lt_of_lt h2q_lt_3r1 hq2_4r2) hq_3t2
                  _ = 2 * (18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hq8p2 : q ^ 8 * P.p ^ 2 < 72 * P.m ^ 4 := by
              have hsq := Nat.pow_lt_pow_left hlin (by decide : 2 ≠ 0)
              calc
                q ^ 8 * P.p ^ 2 = (q ^ 4 * P.p ^ 2) * q ^ 4 := by ring
                _ < (q ^ 4 * P.p ^ 2) * (18 * r₁ ^ 2 * r₂ ^ 2 * t ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hq4_lt
                      (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos P.hp_prime.pos 2))
                _ = 18 * (q ^ 2 * r₁ * r₂ * t * P.p) ^ 2 := by ring
                _ < 18 * (2 * P.m ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                _ = 72 * P.m ^ 4 := by ring
            have h16p4 : 16 * P.p ^ 4 < 81 * q ^ 8 := by
              have hsq := Nat.pow_lt_pow_left h4p2 (by decide : 2 ≠ 0)
              calc 16 * P.p ^ 4 = (4 * P.p ^ 2) ^ 2 := by ring
                _ < (9 * q ^ 4) ^ 2 := hsq
                _ = 81 * q ^ 8 := by ring
            have h2p6 : 2 * P.p ^ 6 < 729 * P.m ^ 4 := by
              have hmul : 8 * (2 * P.p ^ 6) < 8 * (729 * P.m ^ 4) := by
                calc
                  8 * (2 * P.p ^ 6) = (16 * P.p ^ 4) * P.p ^ 2 := by ring
                  _ < (81 * q ^ 8) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h16p4 (pow_pos P.hp_prime.pos 2)
                  _ = 81 * (q ^ 8 * P.p ^ 2) := by ring
                  _ < 81 * (72 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hq8p2 (by decide)
                  _ = 8 * (729 * P.m ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have h2p8 : 2 * P.p ^ 8 < 729 * n ^ 2 := by
              calc
                2 * P.p ^ 8 = (2 * P.p ^ 6) * P.p ^ 2 := by ring
                _ < (729 * P.m ^ 4) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h2p6 (pow_pos P.hp_prime.pos 2)
                _ = 729 * (P.p * P.m ^ 2) ^ 2 := by ring
                _ = 729 * n ^ 2 := by rw [← hn1]
            exact c_mul_rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt3 3072 hperf.2 h225 (by norm_num) h2p8
      · have hh_not : P.s * P.v ^ 2 ∣ r₂ * r₁ ^ 2 * c₁ ^ 2 := by
          have h1 : P.s * P.v ^ 2 ∣ t ^ 2 * (r₂ * r₁ ^ 2 * c₁ ^ 2) := by
            rwa [show r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) = t ^ 2 * (r₂ * r₁ ^ 2 * c₁ ^ 2) by ring]
              at hh_dvd_base
          exact ((ht_prime.coprime_iff_not_dvd.mpr ht_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
        have hh_le : P.s * P.v ^ 2 ≤ r₂ * r₁ ^ 2 * c₁ ^ 2 := Nat.le_of_dvd
          (Nat.mul_pos (Nat.mul_pos hr₂_prime.pos (pow_pos hr₁_prime.pos 2)) (pow_pos hc₁_pos 2)) hh_not
        have hlin : q ^ 2 * r₂ * t ^ 2 * P.p < 2 * P.m ^ 2 := by
          have hpos : 0 < q ^ 2 * r₂ * t ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr₂_prime.pos) (pow_pos ht_prime.pos 2)
          calc
            q ^ 2 * r₂ * t ^ 2 * P.p < q ^ 2 * r₂ * t ^ 2 * (P.p + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
            _ = 2 * q ^ 2 * r₂ * t ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
            _ ≤ 2 * q ^ 2 * r₂ * t ^ 2 * (r₂ * r₁ ^ 2 * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
            _ = 2 * (q * r₁ * r₂ * t * c₁) ^ 2 := by ring
            _ = 2 * P.m ^ 2 := by rw [← hm_fac]
        have hq2_6 : q ^ 2 < 6 * r₂ * t ^ 2 := by
          have hsq := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
          calc
            q ^ 2 < (2 * r₂) ^ 2 := hsq
            _ = (2 * r₂) * (2 * r₂) := by ring
            _ < (2 * r₂) * (3 * t ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h2r₂_t2 (Nat.mul_pos (by decide) hr₂_prime.pos)
            _ = 6 * r₂ * t ^ 2 := by ring
        have hq4p : q ^ 4 * P.p < 12 * P.m ^ 2 := by
          calc
            q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
            _ < (q ^ 2 * P.p) * (6 * r₂ * t ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hq2_6 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
            _ = 6 * (q ^ 2 * r₂ * t ^ 2 * P.p) := by ring
            _ < 6 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
            _ = 12 * P.m ^ 2 := by ring
        have hp3 : P.p ^ 3 < 27 * P.m ^ 2 := by
          have hmul : 4 * P.p ^ 3 < 4 * (27 * P.m ^ 2) := by
            calc
              4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
              _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
              _ = 9 * (q ^ 4 * P.p) := by ring
              _ < 9 * (12 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
              _ = 4 * (27 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hp4 : 1 * P.p ^ 4 < 27 * n := by
          calc
            1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
            _ < (27 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
            _ = 27 * (P.p * P.m ^ 2) := by ring
            _ = 27 * n := by rw [← hn1]
        exact c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072 hperf.2 h225 (by norm_num) hp4
    · have hh_nor1 : P.s * P.v ^ 2 ∣ r₂ * t ^ 2 * c₁ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) := by
          rwa [show r₂ * (r₁ ^ 2 * t ^ 2 * c₁ ^ 2) = r₁ ^ 2 * (r₂ * t ^ 2 * c₁ ^ 2) by ring]
            at hh_dvd_base
        exact ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₂ * t ^ 2 * c₁ ^ 2 := Nat.le_of_dvd
        (Nat.mul_pos (Nat.mul_pos hr₂_prime.pos (pow_pos ht_prime.pos 2)) (pow_pos hc₁_pos 2)) hh_nor1
      have hlin : q ^ 2 * r₁ ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₁ ^ 2 * r₂ :=
          Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₁_prime.pos 2)) hr₂_prime.pos
        calc
          q ^ 2 * r₁ ^ 2 * r₂ * P.p < q ^ 2 * r₁ ^ 2 * r₂ * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₁ ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₁ ^ 2 * r₂ * (r₂ * t ^ 2 * c₁ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * t * c₁) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_3 : q ^ 2 < 3 * r₁ ^ 2 * r₂ := by
        have hmul : 2 * q ^ 2 < 2 * (3 * r₁ ^ 2 * r₂) := by
          calc
            2 * q ^ 2 = (2 * q) * q := by ring
            _ < (3 * r₁ ^ 2) * (2 * r₂) := Nat.mul_lt_mul_of_lt_of_lt h2q_lt_3r1 hq_lt_2r₂
            _ = 2 * (3 * r₁ ^ 2 * r₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hq4p : q ^ 4 * P.p < 6 * P.m ^ 2 := by
        calc
          q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (3 * r₁ ^ 2 * r₂) :=
              Nat.mul_lt_mul_of_pos_left hq2_3 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 3 * (q ^ 2 * r₁ ^ 2 * r₂ * P.p) := by ring
          _ < 3 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 6 * P.m ^ 2 := by ring
      have h2p3 : 2 * P.p ^ 3 < 27 * P.m ^ 2 := by
        have hmul : 2 * (2 * P.p ^ 3) < 2 * (27 * P.m ^ 2) := by
          calc
            2 * (2 * P.p ^ 3) = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (6 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 2 * (27 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h2p4 : 2 * P.p ^ 4 < 27 * n := by
        calc
          2 * P.p ^ 4 = (2 * P.p ^ 3) * P.p := by ring
          _ < (27 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h2p3 P.hp_prime.pos
          _ = 27 * (P.p * P.m ^ 2) := by ring
          _ = 27 * n := by rw [← hn1]
      exact c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072 hperf.2 h225 (by norm_num) h2p4

private theorem case_C2_3072_rrt3
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q r₁ r₂ : ℕ} (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (h2p_lt : 2 * P.p < 3 * q ^ (2 * P.m.factorization q))
    (h140 : 1402843 * P.p ^ 3 < 7082 * n)
    (hq_ndvd_h : ¬ (q ∣ P.s * P.v ^ 2))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (_hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    3072 * (radical n) ^ 8 < n ^ 5 := by
  have hm_pos : 0 < P.m := m_pos_rrt3 P
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_rrt3 P hα1
  have h225 : 225 * (radical n) ^ 2 ≤ P.p * n := radical_sq_le_225_rrt3 hodd hperf P
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_rrt3 hodd hperf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_rrt3 hodd P hq_mem
  have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_rrt3 hodd P hr₁_mem
  have hr₁_ge3 : 3 ≤ r₁ := by have := hr₁_prime.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
  have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_rrt3 hodd P hr₂_mem
  have h2p_q2 : 2 * P.p < 3 * q ^ 2 := by rwa [he1, mul_one] at h2p_lt
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    have hσq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := by
      rw [he1, mul_one]; exact sigma_one_prime_sq_rrt3 hq_prime
    rwa [hσq] at hp_dvd_σq
  have hp_le_quad : P.p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hp_dvd_quad
  by_cases hq17 : q < 17
  · have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
      by_contra hnot
      have h915 : q = 9 ∨ q = 15 := by omega
      rcases h915 with rfl | rfl <;> exact absurd hq_prime (by norm_num)
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
      have hp4 : 1 * P.p ^ 4 < 1 * n := by rw [hp13]; omega
      exact c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072 hperf.2 h225 (by norm_num) hp4
    · have hp31 : P.p = 31 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_quad
      have := P.hp4; omega
    · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 7 ^ 2 + 7 + 1 = 3 * 19 by decide] using hp_dvd_quad) with h3 | h19
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
    · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 11 ^ 2 + 11 + 1 = 7 * 19 by decide] using hp_dvd_quad) with h7 | h19
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
    · rcases P.hp_prime.dvd_mul.mp (by simpa only [show 13 ^ 2 + 13 + 1 = 3 * 61 by decide] using hp_dvd_quad) with h3 | h61
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3; have := P.hp4; omega
      · have hp61 : P.p = 61 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h61
        have hp4 : 1 * P.p ^ 4 < 1 * n := by rw [hp61]; omega
        exact c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072 hperf.2 h225 (by norm_num) hp4
  have hq_ge17 : 17 ≤ q := by omega
  obtain ⟨hq_le_sum, hq_lt_2r₂⟩ := prime_dvd_quad_pair_bounds_rrt3 hq_prime hr₁_odd hr₂_odd hlt hd1 hd2
  have h2q_lt_3r1 : 2 * q < 3 * r₁ ^ 2 := by
    have h1 : q ≤ σ 1 (r₁ ^ 2) := by rw [sigma_one_prime_sq_rrt3 hr₁_prime]; exact Nat.le_of_dvd (by omega) hd1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) (two_mul_sigma_prime_pow_lt_three_mul_rrt3 hr₁_prime hr₁_odd 2)
  have h4p2 : 4 * P.p ^ 2 < 9 * q ^ 4 := by
    have hsq := Nat.pow_lt_pow_left h2p_q2 (by decide : 2 ≠ 0)
    calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
      _ < (3 * q ^ 2) ^ 2 := hsq
      _ = 9 * q ^ 4 := by ring
  have hcop_qr₁ : Nat.Coprime q r₁ := (Nat.coprime_primes hq_prime hr₁_prime).mpr hr₁_neq.symm
  have hcop_qr₂ : Nat.Coprime q r₂ := (Nat.coprime_primes hq_prime hr₂_prime).mpr hr₂_neq.symm
  have hcop_r₁r₂ : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr₁_prime hr₂_prime).mpr (ne_of_lt hlt)
  have hqr₁r₂_dvd : q * r₁ * r₂ ∣ P.m := by
    have h1 : q * r₁ ∣ P.m := hcop_qr₁.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem)
    exact (hcop_qr₂.mul_left hcop_r₁r₂).mul_dvd_of_dvd_of_dvd h1 (Nat.dvd_of_mem_primeFactors hr₂_mem)
  set c₀ : ℕ := P.m / (q * r₁ * r₂)
  have hm_fac : P.m = q * r₁ * r₂ * c₀ := (Nat.mul_div_cancel' hqr₁r₂_dvd).symm
  have hc₀_pos : 0 < c₀ := by
    rcases Nat.eq_zero_or_pos c₀ with h0 | hp
    · rw [h0, mul_zero] at hm_fac; omega
    · exact hp
  have hh_dvd_r12c : P.s * P.v ^ 2 ∣ r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 := by
    have hh_m2 : P.s * P.v ^ 2 ∣ q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by
      have : P.m ^ 2 = q ^ 2 * (r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2) := by rw [hm_fac]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right _ _
    exact ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_h).symm.pow_right 2).dvd_of_dvd_mul_left hh_m2
  by_cases hr₂_sq_h : r₂ ^ 2 ∣ P.s * P.v ^ 2
  · have hr₂_le_h : r₂ ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd hh_pos hr₂_sq_h
    have h4r₂_lt : 4 * r₂ < 3 * q := by
      have h16 : (4 * r₂) ^ 2 < (3 * q) ^ 2 := by
        have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
        have h2r2 : 2 * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by omega
        calc
          (4 * r₂) ^ 2 = 8 * (2 * r₂ ^ 2) := by ring
          _ ≤ 8 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 8 h2r2
          _ < 9 * q ^ 2 := by omega
          _ = (3 * q) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h16
    have hq_lt_6r₁ : q < 6 * r₁ := by omega
    by_cases hr₁_h : r₁ ∣ P.s * P.v ^ 2
    · exfalso
      have hr1r2_h : r₁ * r₂ ^ 2 ∣ P.s * P.v ^ 2 :=
        (hcop_r₁r₂.pow_right 2).mul_dvd_of_dvd_of_dvd hr₁_h hr₂_sq_h
      have hle : 2 * r₁ * r₂ ^ 2 ≤ q ^ 2 + q + 2 := by
        have := Nat.le_of_dvd hh_pos hr1r2_h; linarith
      have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      have hq3_lt : q ^ 3 < 12 * (q ^ 2 + q + 2) := by
        calc
          q ^ 3 = q * q ^ 2 := by ring
          _ < (6 * r₁) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq_lt_6r₁ hq2_4r2
          _ = 12 * (2 * r₁ * r₂ ^ 2) := by ring
          _ ≤ 12 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 12 hle
      have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
      have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
        calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq_ge17
          _ = q ^ 3 := by ring
      omega
    · have hh_nor1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * c₀ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := by
          simpa only [mul_assoc] using hh_dvd_r12c
        exact ((hr₁_prime.coprime_iff_not_dvd.mpr hr₁_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₂ ^ 2 * c₀ ^ 2 :=
        Nat.le_of_dvd (Nat.mul_pos (pow_pos hr₂_prime.pos 2) (pow_pos hc₀_pos 2)) hh_nor1
      have hlin : q ^ 2 * r₁ ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₁ ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₁_prime.pos 2)
        calc
          q ^ 2 * r₁ ^ 2 * P.p < q ^ 2 * r₁ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₁ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₁ ^ 2 * (r₂ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_36 : q ^ 2 < 36 * r₁ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_6r₁ (by decide : 2 ≠ 0)
        calc q ^ 2 < (6 * r₁) ^ 2 := h
          _ = 36 * r₁ ^ 2 := by ring
      have hq4p : q ^ 4 * P.p < 72 * P.m ^ 2 := by
        calc
          q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (36 * r₁ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hq2_36 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 36 * (q ^ 2 * r₁ ^ 2 * P.p) := by ring
          _ < 36 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 72 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 162 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (162 * P.m ^ 2) := by
          calc
            4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (72 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 4 * (162 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 162 * n := by
        calc
          1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (162 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 162 * (P.p * P.m ^ 2) := by ring
          _ = 162 * n := by rw [← hn1]
      exact c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072 hperf.2 h225 (by norm_num) hp4
  · by_cases hr₂_h : r₂ ∣ P.s * P.v ^ 2
    · have hh_dvd_r2 : P.s * P.v ^ 2 ∣ r₂ * (r₁ ^ 2 * c₀ ^ 2) := by
        have h1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by
          rwa [show r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) by ring] at hh_dvd_r12c
        exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt3 hr₂_prime h1 hr₂_sq_h
      have hh_le_r2 : P.s * P.v ^ 2 ≤ r₂ * (r₁ ^ 2 * c₀ ^ 2) :=
        Nat.le_of_dvd (Nat.mul_pos hr₂_prime.pos (Nat.mul_pos (pow_pos hr₁_prime.pos 2) (pow_pos hc₀_pos 2))) hh_dvd_r2
      have hlin_r2 : q ^ 2 * r₂ * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₂ := Nat.mul_pos (pow_pos hq_prime.pos 2) hr₂_prime.pos
        calc
          q ^ 2 * r₂ * P.p < q ^ 2 * r₂ * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ * (r₂ * (r₁ ^ 2 * c₀ ^ 2)) := Nat.mul_le_mul_left _ hh_le_r2
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq3p : q ^ 3 * P.p < 4 * P.m ^ 2 := by
        calc
          q ^ 3 * P.p = (q ^ 2 * P.p) * q := by ring
          _ < (q ^ 2 * P.p) * (2 * r₂) :=
              Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 2 * (q ^ 2 * r₂ * P.p) := by ring
          _ < 2 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin_r2 (by decide)
          _ = 4 * P.m ^ 2 := by ring
      obtain ⟨t, ht_mem, ht_ner₂, hr₂_dvd_σt⟩ :=
        exists_prime_dvd_sigma_of_dvd_index_rrt3 P hα1 hr₂_mem hr₂_h hr₂_sq_h
      by_cases ht_eq_q : t = q
      · rw [ht_eq_q] at hr₂_dvd_σt
        have hr₂_dvd_quad : r₂ ∣ q ^ 2 + q + 1 := by
          rwa [he1, mul_one, sigma_one_prime_sq_rrt3 hq_prime] at hr₂_dvd_σt
        have hr₂_nep : r₂ ≠ P.p := fun h ↦
          (omega_and_radical_eq_of_params n P).2.1 (h ▸ hr₂_mem)
        have hpr₂_dvd : P.p * r₂ ∣ q ^ 2 + q + 1 :=
          ((Nat.coprime_primes P.hp_prime hr₂_prime).mpr hr₂_nep.symm).mul_dvd_of_dvd_of_dvd
            hp_dvd_quad hr₂_dvd_quad
        have hpr₂_le : P.p * r₂ ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by omega) hpr₂_dvd
        have h2p_5q : 2 * P.p < 5 * q := by
          have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
          have hmul : q * (2 * P.p) < q * (5 * q) := by
            calc
              q * (2 * P.p) = (2 * P.p) * q := by ring
              _ < (2 * P.p) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ (Nat.mul_pos (by decide) P.hp_prime.pos)
              _ = 4 * (P.p * r₂) := by ring
              _ ≤ 4 * (q ^ 2 + q + 1) := Nat.mul_le_mul_left 4 hpr₂_le
              _ < 5 * q ^ 2 := by omega
              _ = q * (5 * q) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h2p4 : 2 * P.p ^ 4 < 125 * P.m ^ 2 := by
          have hcube := Nat.pow_lt_pow_left h2p_5q (by decide : 3 ≠ 0)
          have hmul : 4 * (2 * P.p ^ 4) < 4 * (125 * P.m ^ 2) := by
            calc
              4 * (2 * P.p ^ 4) = (2 * P.p) ^ 3 * P.p := by ring
              _ < (5 * q) ^ 3 * P.p := Nat.mul_lt_mul_of_pos_right hcube P.hp_prime.pos
              _ = 125 * (q ^ 3 * P.p) := by ring
              _ < 125 * (4 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq3p (by decide)
              _ = 4 * (125 * P.m ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
        have h10p4 : 10 * P.p ^ 4 < 125 * n := by
          calc
            10 * P.p ^ 4 = (2 * P.p ^ 4) * 5 := by ring
            _ ≤ (2 * P.p ^ 4) * P.p := Nat.mul_le_mul_left _ hp5
            _ < (125 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right h2p4 P.hp_prime.pos
            _ = 125 * (P.p * P.m ^ 2) := by ring
            _ = 125 * n := by rw [← hn1]
        exact c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072 hperf.2 h225 (by norm_num) h10p4
      · by_cases ht_eq_r₁ : t = r₁
        · rw [ht_eq_r₁] at hr₂_dvd_σt
          have hr₂_dvd_r1 : r₂ ∣ r₁ ^ 2 + r₁ + 1 := by
            rwa [hf₁1, mul_one, sigma_one_prime_sq_rrt3 hr₁_prime] at hr₂_dvd_σt
          have hqr₂_dvd : q * r₂ ∣ r₁ ^ 2 + r₁ + 1 :=
            hcop_qr₂.mul_dvd_of_dvd_of_dvd hd1 hr₂_dvd_r1
          have h2qr₂_lt : 2 * q * r₂ < 3 * r₁ ^ 2 := by
            have h1 : q * r₂ ≤ σ 1 (r₁ ^ 2) := by
              rw [sigma_one_prime_sq_rrt3 hr₁_prime]; exact Nat.le_of_dvd (by omega) hqr₂_dvd
            have h2 := two_mul_sigma_prime_pow_lt_three_mul_rrt3 hr₁_prime hr₁_odd 2
            calc 2 * q * r₂ = 2 * (q * r₂) := by ring
              _ ≤ 2 * σ 1 (r₁ ^ 2) := Nat.mul_le_mul_left 2 h1
              _ < 3 * r₁ ^ 2 := h2
          have hq2_3r1 : q ^ 2 < 3 * r₁ ^ 2 := by
            calc
              q ^ 2 = q * q := sq q
              _ < q * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_lt_2r₂ hq_prime.pos
              _ = 2 * q * r₂ := by ring
              _ < 3 * r₁ ^ 2 := h2qr₂_lt
          by_cases hr₁2_h : r₁ ^ 2 ∣ P.s * P.v ^ 2
          · exfalso
            have hr12r2 : r₁ ^ 2 * r₂ ∣ P.s * P.v ^ 2 :=
              (hcop_r₁r₂.pow_left 2).mul_dvd_of_dvd_of_dvd hr₁2_h hr₂_h
            have hle : 2 * r₁ ^ 2 * r₂ ≤ q ^ 2 + q + 2 := by
              have := Nat.le_of_dvd hh_pos hr12r2; linarith
            have hq3_lt : q ^ 3 < 3 * (q ^ 2 + q + 2) := by
              have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
                have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
                calc q ^ 2 < (2 * r₂) ^ 2 := h
                  _ = 4 * r₂ ^ 2 := by ring
              calc
                q ^ 3 = q * q ^ 2 := by ring
                _ < q * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_4r2 hq_prime.pos
                _ = (2 * q * r₂) * (2 * r₂) := by ring
                _ < (3 * r₁ ^ 2) * (2 * r₂) := Nat.mul_lt_mul_of_pos_right h2qr₂_lt (Nat.mul_pos (by decide) hr₂_prime.pos)
                _ = 3 * (2 * r₁ ^ 2 * r₂) := by ring
                _ ≤ 3 * (q ^ 2 + q + 2) := Nat.mul_le_mul_left 3 hle
            have hq2_ge : 17 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq_ge17
            have hq3_ge : 17 * q ^ 2 ≤ q ^ 3 := by
              calc 17 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq_ge17
                _ = q ^ 3 := by ring
            omega
          · have hh_r1r2 : P.s * P.v ^ 2 ∣ r₁ * (r₂ * c₀ ^ 2) := by
              have h1 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * (r₂ * c₀ ^ 2) := by
                rwa [show r₂ * (r₁ ^ 2 * c₀ ^ 2) = r₁ ^ 2 * (r₂ * c₀ ^ 2) by ring] at hh_dvd_r2
              exact dvd_prime_mul_of_dvd_prime_sq_mul_rrt3 hr₁_prime h1 hr₁2_h
            have hh_le : P.s * P.v ^ 2 ≤ r₁ * (r₂ * c₀ ^ 2) := Nat.le_of_dvd
              (Nat.mul_pos hr₁_prime.pos (Nat.mul_pos hr₂_prime.pos (pow_pos hc₀_pos 2))) hh_r1r2
            have hlin : q ^ 2 * r₁ * r₂ * P.p < 2 * P.m ^ 2 := by
              have hpos : 0 < q ^ 2 * r₁ * r₂ :=
                Nat.mul_pos (Nat.mul_pos (pow_pos hq_prime.pos 2) hr₁_prime.pos) hr₂_prime.pos
              calc
                q ^ 2 * r₁ * r₂ * P.p < q ^ 2 * r₁ * r₂ * (P.p + 1) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
                _ = 2 * q ^ 2 * r₁ * r₂ * (P.s * P.v ^ 2) := by rw [hp1]; ring
                _ ≤ 2 * q ^ 2 * r₁ * r₂ * (r₁ * (r₂ * c₀ ^ 2)) := Nat.mul_le_mul_left _ hh_le
                _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
                _ = 2 * P.m ^ 2 := by rw [← hm_fac]
            have hq4_12 : q ^ 4 < 12 * r₁ ^ 2 * r₂ ^ 2 := by
              have hq2_4r2 : q ^ 2 < 4 * r₂ ^ 2 := by
                have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
                calc q ^ 2 < (2 * r₂) ^ 2 := h
                  _ = 4 * r₂ ^ 2 := by ring
              calc
                q ^ 4 = q ^ 2 * q ^ 2 := by ring
                _ < (3 * r₁ ^ 2) * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hq2_3r1 hq2_4r2
                _ = 12 * r₁ ^ 2 * r₂ ^ 2 := by ring
            have hq8p2 : q ^ 8 * P.p ^ 2 < 48 * P.m ^ 4 := by
              have hsq := Nat.pow_lt_pow_left hlin (by decide : 2 ≠ 0)
              calc
                q ^ 8 * P.p ^ 2 = (q ^ 4 * P.p ^ 2) * q ^ 4 := by ring
                _ < (q ^ 4 * P.p ^ 2) * (12 * r₁ ^ 2 * r₂ ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hq4_12
                      (Nat.mul_pos (pow_pos hq_prime.pos 4) (pow_pos P.hp_prime.pos 2))
                _ = 12 * (q ^ 2 * r₁ * r₂ * P.p) ^ 2 := by ring
                _ < 12 * (2 * P.m ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                _ = 48 * P.m ^ 4 := by ring
            have h16p4 : 16 * P.p ^ 4 < 81 * q ^ 8 := by
              have hsq := Nat.pow_lt_pow_left h4p2 (by decide : 2 ≠ 0)
              calc 16 * P.p ^ 4 = (4 * P.p ^ 2) ^ 2 := by ring
                _ < (9 * q ^ 4) ^ 2 := hsq
                _ = 81 * q ^ 8 := by ring
            have hp6 : P.p ^ 6 < 243 * P.m ^ 4 := by
              have hmul : 16 * P.p ^ 6 < 16 * (243 * P.m ^ 4) := by
                calc
                  16 * P.p ^ 6 = (16 * P.p ^ 4) * P.p ^ 2 := by ring
                  _ < (81 * q ^ 8) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right h16p4 (pow_pos P.hp_prime.pos 2)
                  _ = 81 * (q ^ 8 * P.p ^ 2) := by ring
                  _ < 81 * (48 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hq8p2 (by decide)
                  _ = 16 * (243 * P.m ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hp8 : 1 * P.p ^ 8 < 243 * n ^ 2 := by
              calc
                1 * P.p ^ 8 = P.p ^ 6 * P.p ^ 2 := by ring
                _ < (243 * P.m ^ 4) * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right hp6 (pow_pos P.hp_prime.pos 2)
                _ = 243 * (P.p * P.m ^ 2) ^ 2 := by ring
                _ = 243 * n ^ 2 := by rw [← hn1]
            exact c_mul_rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt3 3072 hperf.2 h225 (by norm_num) hp8
        · exact c2_case_2d_fresh_t_3072_rrt3 hodd hperf P hα1 hq_mem hr₁_mem hr₂_mem ht_mem
            hr₁_neq hr₂_neq hlt ht_eq_q ht_eq_r₁ ht_ner₂ hq_ge17 h2p_q2 hp_le_quad h140
            hq_ndvd_h hr₂_h hr₂_sq_h hq_lt_2r₂ h2q_lt_3r1 hd2 hr₂_dvd_σt
    · have hh_nor2 : P.s * P.v ^ 2 ∣ r₁ ^ 2 * c₀ ^ 2 := by
        have h1 : P.s * P.v ^ 2 ∣ r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := by
          rwa [show r₁ ^ 2 * r₂ ^ 2 * c₀ ^ 2 = r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) by ring] at hh_dvd_r12c
        exact ((hr₂_prime.coprime_iff_not_dvd.mpr hr₂_h).symm.pow_right 2).dvd_of_dvd_mul_left h1
      have hh_le : P.s * P.v ^ 2 ≤ r₁ ^ 2 * c₀ ^ 2 :=
        Nat.le_of_dvd (Nat.mul_pos (pow_pos hr₁_prime.pos 2) (pow_pos hc₀_pos 2)) hh_nor2
      have hlin : q ^ 2 * r₂ ^ 2 * P.p < 2 * P.m ^ 2 := by
        have hpos : 0 < q ^ 2 * r₂ ^ 2 := Nat.mul_pos (pow_pos hq_prime.pos 2) (pow_pos hr₂_prime.pos 2)
        calc
          q ^ 2 * r₂ ^ 2 * P.p < q ^ 2 * r₂ ^ 2 * (P.p + 1) :=
              Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) hpos
          _ = 2 * q ^ 2 * r₂ ^ 2 * (P.s * P.v ^ 2) := by rw [hp1]; ring
          _ ≤ 2 * q ^ 2 * r₂ ^ 2 * (r₁ ^ 2 * c₀ ^ 2) := Nat.mul_le_mul_left _ hh_le
          _ = 2 * (q * r₁ * r₂ * c₀) ^ 2 := by ring
          _ = 2 * P.m ^ 2 := by rw [← hm_fac]
      have hq2_4 : q ^ 2 < 4 * r₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hq_lt_2r₂ (by decide : 2 ≠ 0)
        calc q ^ 2 < (2 * r₂) ^ 2 := h
          _ = 4 * r₂ ^ 2 := by ring
      have hq4p : q ^ 4 * P.p < 8 * P.m ^ 2 := by
        calc
          q ^ 4 * P.p = (q ^ 2 * P.p) * q ^ 2 := by ring
          _ < (q ^ 2 * P.p) * (4 * r₂ ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hq2_4 (Nat.mul_pos (pow_pos hq_prime.pos 2) P.hp_prime.pos)
          _ = 4 * (q ^ 2 * r₂ ^ 2 * P.p) := by ring
          _ < 4 * (2 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlin (by decide)
          _ = 8 * P.m ^ 2 := by ring
      have hp3 : P.p ^ 3 < 18 * P.m ^ 2 := by
        have hmul : 4 * P.p ^ 3 < 4 * (18 * P.m ^ 2) := by
          calc
            4 * P.p ^ 3 = (4 * P.p ^ 2) * P.p := by ring
            _ < (9 * q ^ 4) * P.p := Nat.mul_lt_mul_of_pos_right h4p2 P.hp_prime.pos
            _ = 9 * (q ^ 4 * P.p) := by ring
            _ < 9 * (8 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hq4p (by decide)
            _ = 4 * (18 * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp4 : 1 * P.p ^ 4 < 18 * n := by
        calc
          1 * P.p ^ 4 = P.p ^ 3 * P.p := by ring
          _ < (18 * P.m ^ 2) * P.p := Nat.mul_lt_mul_of_pos_right hp3 P.hp_prime.pos
          _ = 18 * (P.p * P.m ^ 2) := by ring
          _ = 18 * n := by rw [← hn1]
      exact c_mul_rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt3 3072 hperf.2 h225 (by norm_num) hp4

/-- **[Bloc 3 — Thm 6]** : Tout nombre parfait impair vérifie
`3072 * (radical n) ^ 8 < n ^ 5 ∧ 2048 * (radical n) ^ 8 < n ^ 5 ∧ 1024 * (radical n) ^ 8 < n ^ 5`. -/
theorem odd_perfect_radical_pow_eight_tight_v3
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    3072 * (radical n) ^ 8 < n ^ 5 ∧
    2048 * (radical n) ^ 8 < n ^ 5 ∧
    1024 * (radical n) ^ 8 < n ^ 5 := by
  have h3072 : 3072 * (radical n) ^ 8 < n ^ 5 := by
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · have hm_pos : 0 < P.m := m_pos_rrt3 P
      obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_rrt3 P hα1
      obtain ⟨q, hq_mem, hp_dvd_σq, _, _, h2p_lt, _, _⟩ :=
        alpha_one_unique_euler_generator n hodd hperf P hα1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have he_ge1 : 1 ≤ P.m.factorization q :=
        (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
      by_cases he2 : 2 ≤ P.m.factorization q
      · exact branch_H_3072_rrt3 n hodd hperf P hα1 hq_mem h2p_lt (Or.inl he2)
      · have he1 : P.m.factorization q = 1 := by omega
        have h140 : 1402843 * P.p ^ 3 < 7082 * n :=
          (alpha_one_euler_gen_exp_one_index_and_ratio_bounds hodd hperf P hα1 hq_mem he1 hp_dvd_σq).2.2.2.2.2.2
        by_cases hqh : q ∣ P.s * P.v ^ 2
        · exact False.elim (q_dvd_h_contra_rrt3 hodd P hα1 hq_mem he1 hp_dvd_σq hqh)
        · have hq2_dvd_m2 : q ^ 2 ∣ P.m ^ 2 :=
            pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq_mem) 2
          have hq2_dvd_d : q ^ 2 ∣ P.index :=
            ((hq_prime.coprime_iff_not_dvd.mpr hqh).pow_left 2).dvd_of_dvd_mul_left
              (hm2_eq ▸ hq2_dvd_m2)
          have hq2_dvd_σm : q ^ 2 ∣ σ 1 (P.m ^ 2) := by
            rw [hσm_eq]; exact dvd_mul_of_dvd_right hq2_dvd_d P.p
          have hσm_prod :
              σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
            rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
              Nat.primeFactors_pow P.m (by decide)]
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
          have hσm_split :
              σ 1 (P.m ^ 2) =
                σ 1 (q ^ (2 * P.m.factorization q)) *
                  ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) := by
            rw [hσm_prod, ← Finset.mul_prod_erase P.m.primeFactors
              (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_mem]
          have hq2_rest :
              q ^ 2 ∣ ∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r)) :=
            ((coprime_prime_sigma_one_prime_pow hq_prime _).pow_left 2).dvd_of_dvd_mul_left
              (hσm_split ▸ hq2_dvd_σm)
          rcases prime_sq_dvd_finset_prod_rrt3 (P.m.primeFactors.erase q)
              (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq_prime hq2_rest with
            ⟨r, hr_er, hq2_r⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hq_r₁, hq_r₂⟩
          · have hr_neq : r ≠ q := (Finset.mem_erase.mp hr_er).1
            have hr_mem : r ∈ P.m.primeFactors := (Finset.mem_erase.mp hr_er).2
            have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
            have hf_ge1 : 1 ≤ P.m.factorization r :=
              (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
            by_cases hf2 : 2 ≤ P.m.factorization r
            · exact branch_H_3072_rrt3 n hodd hperf P hα1 hq_mem h2p_lt
                (Or.inr ⟨he1, h140, r, hr_mem, hr_neq, hf2, dvd_trans (dvd_pow_self q (by decide)) hq2_r⟩)
            · have hC1 := odd_perfect_radical_five_eighths_of_case_C1 n hodd hperf P hα1 hq_mem he1
                hp_dvd_σq h2p_lt hqh hr_mem hr_neq (by omega) hq2_r
              exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 3072 ≤ 11250)) hC1
          · have hr₁_neq : r₁ ≠ q := (Finset.mem_erase.mp hr₁_er).1
            have hr₁_mem : r₁ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₁_er).2
            have hr₂_neq : r₂ ≠ q := (Finset.mem_erase.mp hr₂_er).1
            have hr₂_mem : r₂ ∈ P.m.primeFactors := (Finset.mem_erase.mp hr₂_er).2
            have hr₁_prime : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
            have hr₂_prime : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
            have hf₁_ge1 : 1 ≤ P.m.factorization r₁ :=
              (hr₁_prime.dvd_iff_one_le_factorization hm_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors hr₁_mem)
            have hf₂_ge1 : 1 ≤ P.m.factorization r₂ :=
              (hr₂_prime.dvd_iff_one_le_factorization hm_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors hr₂_mem)
            by_cases hf₁2 : 2 ≤ P.m.factorization r₁
            · exact branch_H_3072_rrt3 n hodd hperf P hα1 hq_mem h2p_lt
                (Or.inr ⟨he1, h140, r₁, hr₁_mem, hr₁_neq, hf₁2, hq_r₁⟩)
            · by_cases hf₂2 : 2 ≤ P.m.factorization r₂
              · exact branch_H_3072_rrt3 n hodd hperf P hα1 hq_mem h2p_lt
                  (Or.inr ⟨he1, h140, r₂, hr₂_mem, hr₂_neq, hf₂2, hq_r₂⟩)
              · have hf₁1 : P.m.factorization r₁ = 1 := by omega
                have hf₂1 : P.m.factorization r₂ = 1 := by omega
                have hd1 : q ∣ r₁ ^ 2 + r₁ + 1 := by
                  rwa [hf₁1, mul_one, sigma_one_prime_sq_rrt3 hr₁_prime] at hq_r₁
                have hd2 : q ∣ r₂ ^ 2 + r₂ + 1 := by
                  rwa [hf₂1, mul_one, sigma_one_prime_sq_rrt3 hr₂_prime] at hq_r₂
                rcases lt_or_gt_of_ne hne12 with hlt | hgt
                · exact case_C2_3072_rrt3 n hodd hperf P hα1 hq_mem he1
                    hp_dvd_σq h2p_lt h140 hqh hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2
                · exact case_C2_3072_rrt3 n hodd hperf P hα1 hq_mem he1
                    hp_dvd_σq h2p_lt h140 hqh hr₂_mem hr₁_mem hr₂_neq hr₁_neq hgt hf₂1 hf₁1 hd2 hd1
    · have h968 : 968877 * (radical n) ^ 2 ≤ n :=
        ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5).1
      have h4 := Nat.pow_le_pow_left h968 4
      have hn17 : 10 ^ 17 ≤ n := n_ge_10_pow_17_rrt3 hodd hperf
      calc
        3072 * (radical n) ^ 8 ≤ (968877 * (radical n) ^ 2) ^ 4 := by
          have : 3072 ≤ 968877 ^ 4 := by norm_num
          have hr : (968877 * (radical n) ^ 2) ^ 4 = 968877 ^ 4 * (radical n) ^ 8 := by ring
          rw [hr]; exact Nat.mul_le_mul_right _ this
        _ ≤ n ^ 4 := h4
        _ < n ^ 5 := by
          have : 1 < n := by omega
          calc n ^ 4 = n ^ 4 * 1 := by ring
            _ < n ^ 4 * n := Nat.mul_lt_mul_of_pos_left this (pow_pos hperf.2 4)
            _ = n ^ 5 := by ring
  exact ⟨h3072,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2048 ≤ 3072)) h3072,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 1024 ≤ 3072)) h3072⟩

private theorem even_perfect_decomp_rrt3 (n : ℕ) (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ k M : ℕ, 1 ≤ k ∧ M = 2 ^ (k + 1) - 1 ∧ n = 2 ^ k * M ∧
      σ 1 M = M + 1 ∧ radical n ≤ 2 * M := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp heven
  set k : ℕ := n.factorization 2
  have hk_ge1 : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2_dvd_n
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set m : ℕ := n / 2 ^ k
  have hn_eq : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · rw [h0, mul_zero] at hn_eq; omega
    · exact hp
  have h2_ndvd_m : ¬ (2 ∣ m) := by
    intro hdiv
    have h2k1 : 2 ^ (k + 1) ∣ n := by rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ k) hdiv
    have hle : k + 1 ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2k1
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m).pow_left k
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_mul : σ 1 (2 ^ k) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, ← hn_eq, hσn, hn_eq, pow_succ']; ring
  have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set M : ℕ := 2 ^ (k + 1) - 1
  have hσ2k : σ 1 (2 ^ k) = M := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two k
    simp only [Nat.reduceSub, one_mul] at hgeom; omega
  have hM_ge3 : 3 ≤ M := by omega
  have hM1 : M + 1 = 2 ^ (k + 1) := by omega
  have hMσ : M * σ 1 m = 2 ^ (k + 1) * m := by rwa [hσ2k] at hσ_mul
  have hM_odd : Odd M := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨2 ^ k - 1, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega
  have hcop_M : Nat.Coprime M (2 ^ (k + 1)) := hM_odd.coprime_two_right.pow_right (k + 1)
  have hM_dvd_m : M ∣ m := hcop_M.dvd_of_dvd_mul_left ⟨σ 1 m, hMσ.symm⟩
  set t : ℕ := m / M
  have hm_Mt : m = M * t := (Nat.mul_div_cancel' hM_dvd_m).symm
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · rw [h0, mul_zero] at hm_Mt; omega
    · exact hp
  have hσm : σ 1 m = m + t := by
    have hmul : M * σ 1 m = M * (m + t) := by
      calc M * σ 1 m = 2 ^ (k + 1) * m := hMσ
        _ = (M + 1) * (M * t) := by rw [← hM1, ← hm_Mt]
        _ = M * (M * t + t) := by ring
        _ = M * (m + t) := by rw [← hm_Mt]
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have ht1 : t = 1 := by
    by_contra hne1
    have ht_ge2 : 2 ≤ t := by omega
    have ht_lt_m : t < m := by have : 3 * t ≤ M * t := Nat.mul_le_mul_right t hM_ge3; omega
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨M, by rw [hm_Mt, mul_comm]⟩, hm_pos.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hsum_le : ∑ x ∈ ({1, t, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
    have hsum_eq : ∑ x ∈ ({1, t, m} : Finset ℕ), x = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]; ring
    omega
  have hm_eq_M : m = M := by rw [hm_Mt, ht1, mul_one]
  have hrad_le : radical n ≤ 2 * M := by
    have h1 := radical_mul_le (pow_ne_zero k (by decide : 2 ≠ 0)) hm_pos.ne'
    have h2 : radical (2 ^ k) ≤ 2 :=
      le_trans (radical_pow_le k) (Nat.le_of_dvd (by decide) (radical_dvd_self (by decide)).1)
    have h3 : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
    have h4 : radical n ≤ 2 * m := by rw [hn_eq]; exact le_trans h1 (Nat.mul_le_mul h2 h3)
    rwa [hm_eq_M] at h4
  exact ⟨k, M, hk_ge1, rfl, hm_eq_M ▸ hn_eq, by rw [hm_eq_M, ht1] at hσm; exact hσm, hrad_le⟩

private theorem sigma_gt_succ_of_proper_dvd_rrt3 {M d : ℕ} (hd1 : 1 < d) (hdM : d < M) (hdvd : d ∣ M) :
    M + 1 < σ 1 M := by
  have hM0 : M ≠ 0 := by omega
  have hsub : ({1, d, M} : Finset ℕ) ⊆ M.divisors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd M, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hM0⟩
  have hsum_le : ∑ x ∈ ({1, d, M} : Finset ℕ), x ≤ σ 1 M := by
    rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
  have hsum_eq : ∑ x ∈ ({1, d, M} : Finset ℕ), x = 1 + d + M := by
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair (by omega)]; ring
  omega

/-- **[Bloc 3 — Thm 7]** : Extension à tous les nombres parfaits (pairs et impairs) et optimalité exacte
du seuil `8128 < n` : `8192 * (radical n) ^ 8 < n ^ 5` pour tout parfait pair `> 8128`,
`3072 / 2048 / 1024 * (radical n) ^ 8 < n ^ 5` pour tout parfait `> 8128`, et `2 * 254^8 < 8128^5 < 3 * 254^8`. -/
theorem perfect_radical_pow_eight_tight_v3_all_perfect :
    (∀ k : ℕ, 13 ≤ k → Nat.Prime (2 ^ k - 1) →
      8192 * (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 8 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 5) ∧
    (∀ n : ℕ, Even n → Nat.Perfect n → 8128 < n → 8192 * (radical n) ^ 8 < n ^ 5) ∧
    (∀ n : ℕ, Nat.Perfect n → 8128 < n →
      3072 * (radical n) ^ 8 < n ^ 5 ∧ 2048 * (radical n) ^ 8 < n ^ 5 ∧ 1024 * (radical n) ^ 8 < n ^ 5) ∧
    (Nat.Perfect 8128 ∧ radical 8128 = 254 ∧
      2 * (radical 8128) ^ 8 < 8128 ^ 5 ∧ 8128 ^ 5 < 3 * (radical 8128) ^ 8) := by
  have heven_8192 : ∀ n : ℕ, Even n → Nat.Perfect n → 8128 < n → 8192 * (radical n) ^ 8 < n ^ 5 := by
    intro n hev hperf h8128
    obtain ⟨k, M, hk1, hM_eq, hn_eq, hσM, hrad_le⟩ := even_perfect_decomp_rrt3 n hev hperf
    have hk_ge12 : 12 ≤ k := by
      by_contra hlt12
      by_cases hk6 : k ≤ 6
      · have h2k : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk6
        have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_le : n ≤ 8128 := by
          calc n = 2 ^ k * M := hn_eq
            _ ≤ 2 ^ 6 * (2 ^ 7 - 1) := Nat.mul_le_mul h2k (by omega)
            _ = 8128 := by norm_num
        omega
      · have hk_cases : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl
        · have hM : M = 255 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_rrt3 (M := 255) (d := 3) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 511 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_rrt3 (M := 511) (d := 7) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 1023 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_rrt3 (M := 1023) (d := 3) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 2047 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_rrt3 (M := 2047) (d := 23) (by decide) (by norm_num) (by norm_num)
          omega
        · have hM : M = 4095 := by rw [hM_eq]; norm_num
          rw [hM] at hσM
          have := sigma_gt_succ_of_proper_dvd_rrt3 (M := 4095) (d := 3) (by decide) (by norm_num) (by norm_num)
          omega
    have hM_pos : 0 < M := by
      have : 2 ^ 13 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hM_lt : M < 2 ^ (k + 1) := by omega
    have hM3 : M ^ 3 < 2 ^ (3 * (k + 1)) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
      rwa [← pow_mul, mul_comm (k + 1) 3] at h
    have hexp_le : 21 + 3 * (k + 1) ≤ 5 * k := by omega
    calc
      8192 * (radical n) ^ 8 ≤ 8192 * (2 * M) ^ 8 := Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left hrad_le 8)
      _ = (2 ^ 21 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 21 * 2 ^ (3 * (k + 1))) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity)) (pow_pos hM_pos 5)
      _ = 2 ^ (21 + 3 * (k + 1)) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * k) * M ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ k * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm k 5]
      _ = n ^ 5 := by rw [← hn_eq]
  refine ⟨?_, heven_8192, ?_, ?_⟩
  · intro k hk hM_prime
    set M : ℕ := 2 ^ k - 1
    have hM_gt2 : 2 < M := by
      have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      dsimp only [M]; omega
    have hM_ne2 : M ≠ 2 := by omega
    have hrad_eq : radical (2 ^ (k - 1) * M) = 2 * M := by
      unfold radical
      rw [Nat.primeFactors_mul (pow_ne_zero _ (by decide)) hM_prime.ne_zero,
        Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hM_prime.primeFactors,
        Finset.prod_union (by simp only [Finset.disjoint_singleton]; exact hM_ne2.symm),
        Finset.prod_singleton, Finset.prod_singleton]
    rw [hrad_eq]
    have hM_lt : M < 2 ^ k := by dsimp only [M]; omega
    have hM3 : M ^ 3 < 2 ^ (3 * k) := by
      have h := Nat.pow_lt_pow_left hM_lt (by decide : 3 ≠ 0)
      rwa [← pow_mul, mul_comm k 3] at h
    have hexp_le : 21 + 3 * k ≤ 5 * (k - 1) := by omega
    calc
      8192 * (2 * M) ^ 8 = (2 ^ 21 * M ^ 3) * M ^ 5 := by ring
      _ < (2 ^ 21 * 2 ^ (3 * k)) * M ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hM3 (by positivity))
            (pow_pos hM_prime.pos 5)
      _ = 2 ^ (21 + 3 * k) * M ^ 5 := by rw [← pow_add]
      _ ≤ 2 ^ (5 * (k - 1)) * M ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      _ = (2 ^ (k - 1) * M) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm (k - 1) 5]
  · intro n hperf h8128
    rcases Nat.even_or_odd n with hev | hod
    · have h8192 := heven_8192 n hev hperf h8128
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 3072 ≤ 8192)) h8192,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 2048 ≤ 8192)) h8192,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : 1024 ≤ 8192)) h8192⟩
    · exact odd_perfect_radical_pow_eight_tight_v3 n hod hperf
  · have h127 : Nat.Prime 127 := by norm_num
    have h8128_eq : (8128 : ℕ) = 2 ^ 6 * 127 := by norm_num
    have hσ8128 : σ 1 8128 = 2 * 8128 := by
      have hcop : Nat.Coprime (2 ^ 6) 127 := by norm_num
      rw [h8128_eq, isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime_pow Nat.prime_two 6,
        show σ 1 127 = σ 1 (127 ^ 1) by norm_num, sigma_one_prime_pow h127 1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
    have hperf8128 : Nat.Perfect 8128 :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num : 0 < 8128)).mpr (by rwa [← sigma_one_apply])
    have hrad8128 : radical 8128 = 254 := by
      unfold radical
      have hpf : (8128 : ℕ).primeFactors = {2, 127} := by
        rw [h8128_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, h127.primeFactors]
        decide
      rw [hpf]; norm_num
    refine ⟨hperf8128, hrad8128, ?_, ?_⟩
    · rw [hrad8128]; norm_num
    · rw [hrad8128]; norm_num

/-! ### Bloc 4 — Certificats exacts du mur LP `5 / 8` dans `ℚ` & filtre anti-*spoof* `O(1)` -/

/-- **[Bloc 4 — Thm 8]** : Certificats primaux & duaux exacts dans `ℚ` du Mur LP à `5 / 8` (H2a & C1/C2). -/
theorem klurman_five_eighths_lp_wall_exact_certificates :
    ((∀ xp xq xr xrad : ℚ,
        2 * xrad + 2 * xr - xp ≤ 1 → xp ≤ 2 * xq → xq ≤ 4 * xr → 3 * xp ≤ 1 →
        xrad ≤ 5 / 8) ∧
     (∃ xp xm xq xr xrad : ℚ,
        0 ≤ xp ∧ 0 ≤ xm ∧ 0 ≤ xq ∧ 0 ≤ xr ∧ 0 ≤ xrad ∧ xp + 2 * xm = 1 ∧
        2 * xrad - xp ≤ 1 ∧ 2 * xrad + 2 * xr - xp ≤ 1 ∧ xp ≤ 2 * xq ∧ xq ≤ 4 * xr ∧
        3 * xp ≤ 1 ∧ xq + 2 * xr ≤ xm ∧ xp + xq + xr ≤ xrad ∧
        2 * (xp + xq) ≤ 1 ∧ 5 * xq ≤ 1 ∧ xrad = 5 / 8)) ∧
    ((∀ xp xq xr xrad : ℚ,
        2 * xrad - xp ≤ 1 → xp ≤ 2 * xq → xq ≤ xr → 2 * xq + 2 * xr + 2 * xp ≤ 1 →
        xrad ≤ 5 / 8) ∧
     (∃ xp xm xq xr xrad : ℚ,
        0 ≤ xp ∧ 0 ≤ xm ∧ 0 ≤ xq ∧ 0 ≤ xr ∧ 0 ≤ xrad ∧ xp + 2 * xm = 1 ∧
        2 * xrad - xp ≤ 1 ∧ xp ≤ 2 * xq ∧ xq ≤ xr ∧ 2 * xq + 2 * xr + 2 * xp ≤ 1 ∧
        3 * xp ≤ 1 ∧ xq + xr ≤ xm ∧ xp + xq + xr ≤ xrad ∧
        2 * (xp + xq) ≤ 1 ∧ 5 * xq ≤ 1 ∧ xrad = 5 / 8)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro xp xq xr xrad hW2 hW3 hW4 hW5; linarith
  · exact ⟨1 / 3, 1 / 3, 1 / 6, 1 / 24, 5 / 8, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro xp xq xr xrad hW1 hC1a hC1b hC1c; linarith
  · exact ⟨1 / 4, 3 / 8, 1 / 8, 1 / 8, 5 / 8, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- **[Bloc 4 — Thm 9]** : Filtre anti-*spoof* `O(1)` complet sur `descartesSpoof`. -/
theorem descartesSpoof_radical_regime_tight_v3_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (3 * 3003 ^ 2 < 403 * 22021 ^ 2 ∧
     614 * 3003 ^ 2 < 116467 * 22021 ^ 2 ∧
     7082 * 3003 ^ 2 < 1402843 * 22021 ^ 2) ∧
    (3072 * N ^ 5 < F ^ 8) ∧
    (N ^ 3 < 759375 * (radical N) ^ 5) ∧
    (radical N = 3480477 ∧ 3072 * (radical N) ^ 8 < N ^ 5 ∧ 1020 * (radical N) ^ 18 < N ^ 11) := by
  intro N F
  set a : ℕ := 3003
  set b : ℕ := 22021
  have hN : N = a * (a * b) := by
    dsimp only [N, a, b]; unfold descartesSpoof spoofValue; norm_num
  have hF : F = a * b := by
    dsimp only [F, a, b]; unfold descartesSpoof spoofFormalBaseProduct; norm_num
  have hradN : radical N = 3480477 := descartesSpoof_radical_regime_tight_v2_filter.2.1
  have hN_val : N = 198585576189 := by rw [hN]; dsimp only [a, b]
  have h3072_F : 3072 * N ^ 5 < F ^ 8 := by
    have hcore : 3072 * a ^ 2 < b ^ 3 := by dsimp only [a, b]; norm_num
    have hpos : 0 < a ^ 8 * b ^ 5 := by dsimp only [a, b]; positivity
    calc
      3072 * N ^ 5 = (a ^ 8 * b ^ 5) * (3072 * a ^ 2) := by rw [hN]; ring
      _ < (a ^ 8 * b ^ 5) * b ^ 3 := Nat.mul_lt_mul_of_pos_left hcore hpos
      _ = F ^ 8 := by rw [hF]; ring
  have hreg3_viol : N ^ 3 < 759375 * (radical N) ^ 5 := by
    rw [hradN, hN_val]
    have h1 : 198585576189 ^ 3 < (2 * 10 ^ 11) ^ 3 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    have h2 : (2 * 10 ^ 11) ^ 3 < 759375 * (34 * 10 ^ 5) ^ 5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 2 ^ 3 * 10 ^ 8 < 759375 * 34 ^ 5 := by norm_num
      calc
        2 ^ 3 * 10 ^ (11 * 3) = (2 ^ 3 * 10 ^ 8) * 10 ^ 25 := by ring
        _ < (759375 * 34 ^ 5) * 10 ^ 25 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 759375 * (34 ^ 5 * 10 ^ (5 * 5)) := by ring
    have h3 : 759375 * (34 * 10 ^ 5) ^ 5 < 759375 * 3480477 ^ 5 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    exact lt_trans (lt_trans h1 h2) h3
  have h3072_N : 3072 * (radical N) ^ 8 < N ^ 5 := by
    rw [hradN, hN_val]
    have h1 : 3072 * 3480477 ^ 8 < 3072 * (35 * 10 ^ 5) ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    have h2 : 3072 * (35 * 10 ^ 5) ^ 8 < (198 * 10 ^ 9) ^ 5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 3072 * 35 ^ 8 < 198 ^ 5 * 10 ^ 5 := by norm_num
      calc
        3072 * (35 ^ 8 * 10 ^ (5 * 8)) = (3072 * 35 ^ 8) * 10 ^ 40 := by ring
        _ < (198 ^ 5 * 10 ^ 5) * 10 ^ 40 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 5 * 10 ^ (9 * 5) := by ring
    have h3 : (198 * 10 ^ 9) ^ 5 < 198585576189 ^ 5 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  have h1020_N : 1020 * (radical N) ^ 18 < N ^ 11 := by
    rw [hradN, hN_val]
    have h1 : 1020 * 3480477 ^ 18 < 1020 * (35 * 10 ^ 5) ^ 18 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by norm_num) (by decide)) (by norm_num)
    have h2 : 1020 * (35 * 10 ^ 5) ^ 18 < (198 * 10 ^ 9) ^ 11 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hc : 1020 * 35 ^ 18 < 198 ^ 11 * 10 ^ 9 := by norm_num
      calc
        1020 * (35 ^ 18 * 10 ^ (5 * 18)) = (1020 * 35 ^ 18) * 10 ^ 90 := by ring
        _ < (198 ^ 11 * 10 ^ 9) * 10 ^ 90 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = 198 ^ 11 * 10 ^ (9 * 11) := by ring
    have h3 : (198 * 10 ^ 9) ^ 11 < 198585576189 ^ 11 := Nat.pow_lt_pow_left (by norm_num) (by decide)
    exact lt_trans (lt_trans h1 h2) h3
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, h3072_F, hreg3_viol, ⟨hradN, h3072_N, h1020_N⟩⟩

end Strategy.Proofs
end
