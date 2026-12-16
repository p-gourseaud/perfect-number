module

public import Strategy.MultiComponentABCTrack
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Tactic.NormNum.Prime

/-!
# Preuves de l'Axe 5 (`Strategy.MultiComponentABCTrack`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) tous les jalons de Niveau 1 de
l'Axe 5 :
1. `per_component_abc_bound` (`instance : GoalPerComponentABCBound K`) ;
2. `index_one_effective_q_bound` (`instance : GoalIndexOneEffectiveQBound K`) :
   `q ^ (10 * e_q - 16) < 128 * K (1 / 6) ^ 12` et `q ^ 4 < 128 * K (1 / 6) ^ 12` quand `d = 1` ;
3. `graph_indegree_radical_identity` (`instance : GoalGraphInDegreeRadicalIdentity`) ;
4. `global_multicomponent_abc_bound` (`instance : GoalGlobalMultiComponentABCBound K`) ;
5. `alpha_one_unique_euler_generator` (`instance : GoalAlphaOneUniqueEulerGenerator`) et
   `descartesSpoof_violates_unique_generator` ;
6. `alpha_one_dris_window` (`instance : GoalAlphaOneDrisWindow`) :
   `v < u`, `4 * s * v ^ 2 ≤ 3 * s * u ^ 2 + 3` et `2 * p < 3 * d + 2`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

private theorem odd_of_mem_m_primeFactors {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  rcases Nat.even_or_odd q with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
  · exact hod

private theorem factorization_n_eq_two_mul_m {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : n.factorization q = 2 * P.m.factorization q := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_nep : q ≠ P.p := by
    intro heq
    have hp_not := (omega_and_radical_eq_of_params n P).2.1
    exact hp_not (heq ▸ hq)
  have hfact_p0 : (P.p ^ P.α).factorization q = 0 := by
    have hp_q0 : P.p.factorization q = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hd
      exact hq_nep ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hd)
    rw [Nat.factorization_pow, smul_apply, hp_q0, smul_zero]
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul hpα0 hm20, add_apply, hfact_p0, zero_add, Nat.factorization_pow]
  simp

private theorem sigma_m_component_primeFactors_subset {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) :
    (σ 1 (q ^ (2 * P.m.factorization q))).primeFactors ⊆ n.primeFactors := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_mem_m_primeFactors hodd P hq
  have hq_in_n : q ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_of_mem hq
  have hσ_odd : Odd (σ 1 (q ^ (2 * P.m.factorization q))) := by
    rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_prime hq_odd]
    exact Nat.not_odd_iff_even.mpr (even_two_mul _)
  intro r hr
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ σ 1 (q ^ (2 * P.m.factorization q)) := Nat.dvd_of_mem_primeFactors hr
  have hr_odd : Odd r := by
    rcases Nat.even_or_odd r with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hσ_odd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hr_dvd))
    · exact hod
  have hr_dvd_n : r ∣ σ 1 (q ^ n.factorization q) := by
    rwa [factorization_n_eq_two_mul_m P hq]
  exact (graph_closure n q r hodd hperf hq_in_n hr_prime hr_odd hr_dvd_n).2.1

private theorem sigma_prime_pow_pos {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

/-- **[Axe 5.1 — Théorème 1 (Borne *abc* par composante primaire)]** :
Sous `EffectiveABCConjectureStmt K`, pour tout `q ∈ P.m.primeFactors` et `ε > 0`,
`q ^ (2 * e_q + 1) < K ε * (q * (q - 1) * rad(σ(q ^ (2 * e_q)))) ^ (1 + ε)` et
`q ^ (2 * e_q + 1) < K ε * ((q - 1) * rad(n)) ^ (1 + ε)`. -/
theorem per_component_abc_bound (K : ℝ → ℝ) : GoalPerComponentABCBoundStmt K := by
  intro hABC n hodd hperf P q hq ε hε
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_mem_m_primeFactors hodd P hq
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  set e : ℕ := P.m.factorization q
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos hq_prime (2 * e)
  have hb_pos : 0 < (q - 1) * σ 1 (q ^ (2 * e)) := Nat.mul_pos (by omega) hσ_pos
  have heq : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
  have ⟨hK_pos, hABC_all⟩ := hABC ε hε
  have habc_raw := hABC_all 1 ((q - 1) * σ 1 (q ^ (2 * e))) (q ^ (2 * e + 1))
    Nat.one_pos hb_pos heq (Nat.coprime_one_left _)
  have hrad_le1 : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
      q * (q - 1) * radical (σ 1 (q ^ (2 * e))) := by
    rw [one_mul]
    have h1 := radical_mul_le hb_pos.ne' (pow_ne_zero (2 * e + 1) hq_prime.ne_zero)
    have h2 := radical_mul_le (by omega : q - 1 ≠ 0) hσ_pos.ne'
    have hq1_le : radical (q - 1) ≤ q - 1 :=
      Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1
    have hqp_le : radical (q ^ (2 * e + 1)) ≤ q :=
      le_trans (radical_pow_le (2 * e + 1)) (Nat.le_of_dvd hq_prime.pos (radical_dvd_self hq_prime.ne_zero).1)
    calc
      radical ((q - 1) * σ 1 (q ^ (2 * e)) * q ^ (2 * e + 1))
        ≤ radical ((q - 1) * σ 1 (q ^ (2 * e))) * radical (q ^ (2 * e + 1)) := h1
      _ ≤ (radical (q - 1) * radical (σ 1 (q ^ (2 * e)))) * q := Nat.mul_le_mul h2 hqp_le
      _ ≤ ((q - 1) * radical (σ 1 (q ^ (2 * e)))) * q :=
          Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ hq1_le)
      _ = q * (q - 1) * radical (σ 1 (q ^ (2 * e))) := by ring
  have hrad_le2 : q * (q - 1) * radical (σ 1 (q ^ (2 * e))) ≤ (q - 1) * radical n := by
    have hq_not_mem : q ∉ (σ 1 (q ^ (2 * e))).primeFactors := by
      intro hmem
      have hdvd : q ∣ σ 1 (q ^ (2 * e)) := Nat.dvd_of_mem_primeFactors hmem
      have hcop := coprime_prime_sigma_one_prime_pow hq_prime (2 * e)
      exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
    have hsub : insert q (σ 1 (q ^ (2 * e))).primeFactors ⊆ n.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_σ
      · rw [(omega_and_radical_eq_of_params n P).1]
        exact Finset.mem_insert_of_mem hq
      · exact sigma_m_component_primeFactors_subset hodd hperf P hq hx_σ
    have hq_rad_le : q * radical (σ 1 (q ^ (2 * e))) ≤ radical n := by
      unfold radical
      have hprod_ins :
          ∏ p ∈ insert q (σ 1 (q ^ (2 * e))).primeFactors, p =
            q * ∏ p ∈ (σ 1 (q ^ (2 * e))).primeFactors, p :=
        Finset.prod_insert hq_not_mem
      rw [← hprod_ins]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun p hp _ ↦ (Nat.prime_of_mem_primeFactors hp).one_le)
    calc
      q * (q - 1) * radical (σ 1 (q ^ (2 * e)))
        = (q - 1) * (q * radical (σ 1 (q ^ (2 * e)))) := by ring
      _ ≤ (q - 1) * radical n := Nat.mul_le_mul_left (q - 1) hq_rad_le
  have h1_real : (q : ℝ) ^ (2 * e + 1) <
      K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε) := by
    have hpow_le :
        ((radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) : ℕ) : ℝ) ^ (1 + ε) ≤
          ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le1) (by linarith)
    calc
      (q : ℝ) ^ (2 * e + 1) = ((q ^ (2 * e + 1) : ℕ) : ℝ) := by push_cast; rfl
      _ < K ε * ((radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) : ℕ) : ℝ) ^ (1 + ε) :=
          habc_raw
      _ ≤ K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hpow_le hK_pos.le
  have h2_real : (q : ℝ) ^ (2 * e + 1) < K ε * (((q - 1) * radical n : ℕ) : ℝ) ^ (1 + ε) := by
    have hpow_le :
        ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + ε) ≤
          (((q - 1) * radical n : ℕ) : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le2) (by linarith)
    exact lt_of_lt_of_le h1_real (mul_le_mul_of_nonneg_left hpow_le hK_pos.le)
  exact ⟨h1_real, h2_real⟩

instance (K : ℝ → ℝ) : GoalPerComponentABCBound K := ⟨per_component_abc_bound K⟩

/-- **[Axe 5.1 — Théorème 2 (Borne *abc* effective sur `q` lorsque `d = 1`)]** :
Couplage direct de `index_one_forces_square_sigma_component` (Axe 2) et `per_component_abc_bound`
(Axe 5.1) à `ε = 1 / 6` donnant `q ^ (10 * e_q - 16) < 128 * K (1 / 6) ^ 12` et
`q ^ 4 < 128 * K (1 / 6) ^ 12`. -/
theorem index_one_effective_q_bound (K : ℝ → ℝ) : GoalIndexOneEffectiveQBoundStmt K := by
  intro hABC n hodd hperf P hd1
  obtain ⟨_, _, q, hq_mem, hq_odd, he_ge2, t, ht_ge1, hσ_eq⟩ :=
    index_one_forces_square_sigma_component n hodd P hd1
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have habc := (per_component_abc_bound K hABC n hodd hperf P q hq_mem (1 / 6) (by norm_num)).1
  have hrad_σ : radical (σ 1 (q ^ (2 * e))) = P.p := by
    rw [hσ_eq]
    unfold radical
    rw [Nat.primeFactors_prime_pow (by omega : 2 * t ≠ 0) P.hp_prime, Finset.prod_singleton]
  have hrad_bound : (q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) ≤ q ^ 2 * P.p := by
    rw [hrad_σ]
    have hq_sub : q - 1 ≤ q := Nat.sub_le q 1
    calc
      q * (q - 1) * P.p ≤ q * q * P.p := Nat.mul_le_mul_right P.p (Nat.mul_le_mul_left q hq_sub)
      _ = q ^ 2 * P.p := by ring
  have h1 : (q : ℝ) ^ (2 * e + 1) < K (1 / 6) * (((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (7 / 6 : ℝ)) := by
    have hcast_le :
        ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 * (P.p : ℝ) := by
      have : ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ≤ ((q ^ 2 * P.p : ℕ) : ℝ) := by
        exact_mod_cast hrad_bound
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    have hrpow_le :
        ((q * (q - 1) * radical (σ 1 (q ^ (2 * e))) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) ≤
          ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (7 / 6 : ℝ) := by
      have h76 : (1 + 1 / 6 : ℝ) = 7 / 6 := by norm_num
      rw [h76]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcast_le (by norm_num)
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow_le hK_pos.le)
  have hp2_lt : (P.p : ℝ) ^ 2 < 2 * (q : ℝ) ^ (2 * e) := by
    have hp2_le_σ : P.p ^ 2 ≤ σ 1 (q ^ (2 * e)) := by
      rw [hσ_eq]
      exact Nat.pow_le_pow_right P.hp_prime.pos (by omega)
    have hσ_lt : σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e) := by
      have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
      have hle : q ≤ 2 * (q - 1) := by omega
      have hmul : (q - 1) * σ 1 (q ^ (2 * e)) < (q - 1) * (2 * q ^ (2 * e)) := by
        calc
          (q - 1) * σ 1 (q ^ (2 * e)) < q * q ^ (2 * e) := hpred
          _ ≤ (2 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
          _ = (q - 1) * (2 * q ^ (2 * e)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hnat : P.p ^ 2 < 2 * q ^ (2 * e) := lt_of_le_of_lt hp2_le_σ hσ_lt
    exact_mod_cast hnat
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  have hpow12 : ((q : ℝ) ^ (2 * e + 1)) ^ 12 <
      (K (1 / 6) * (((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (7 / 6 : ℝ))) ^ 12 :=
    pow_lt_pow_left₀ h1 (by positivity) (by decide : 12 ≠ 0)
  have hLHS : ((q : ℝ) ^ (2 * e + 1)) ^ 12 = (q : ℝ) ^ (24 * e + 12) := by
    rw [← pow_mul]
    congr 1
    ring
  have hRHS_eq : (K (1 / 6) * (((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (7 / 6 : ℝ))) ^ 12 =
      K (1 / 6) ^ 12 * (q : ℝ) ^ 28 * ((P.p : ℝ) ^ 2) ^ 7 := by
    rw [mul_pow]
    have hbase_nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 * (P.p : ℝ) := by positivity
    have hrpow12 : (((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (7 / 6 : ℝ)) ^ (12 : ℕ) =
        ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (14 : ℕ) := by
      rw [← Real.rpow_natCast (((q : ℝ) ^ 2 * (P.p : ℝ)) ^ (7 / 6 : ℝ)) 12,
        ← Real.rpow_mul hbase_nn]
      have : (7 / 6 : ℝ) * (12 : ℕ) = (14 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hrpow12]
    ring
  have hp14_lt : ((P.p : ℝ) ^ 2) ^ 7 < 128 * (q : ℝ) ^ (14 * e) := by
    have h7 := pow_lt_pow_left₀ hp2_lt (by positivity) (by decide : 7 ≠ 0)
    have hcalc : (2 * (q : ℝ) ^ (2 * e)) ^ 7 = 128 * (q : ℝ) ^ (14 * e) := by
      rw [mul_pow, ← pow_mul]
      have h27 : (2 : ℝ) ^ 7 = 128 := by norm_num
      rw [h27]
      congr 2
      ring
    rwa [hcalc] at h7
  have hcomb : (q : ℝ) ^ (24 * e + 12) < 128 * K (1 / 6) ^ 12 * (q : ℝ) ^ (14 * e + 28) := by
    rw [hLHS, hRHS_eq] at hpow12
    have hmul_pos : (0 : ℝ) < K (1 / 6) ^ 12 * (q : ℝ) ^ 28 := by positivity
    have hstep := mul_lt_mul_of_pos_left hp14_lt hmul_pos
    have hcombine : K (1 / 6) ^ 12 * (q : ℝ) ^ 28 * (128 * (q : ℝ) ^ (14 * e)) =
        128 * K (1 / 6) ^ 12 * (q : ℝ) ^ (14 * e + 28) := by
      rw [pow_add]
      ring
    exact lt_trans hpow12 (hcombine ▸ hstep)
  have hexp_split : 24 * e + 12 = (10 * e - 16) + (14 * e + 28) := by omega
  have hmain : (q : ℝ) ^ (10 * e - 16) < 128 * K (1 / 6) ^ 12 := by
    rw [hexp_split, pow_add] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hq4 : (q : ℝ) ^ 4 < 128 * K (1 / 6) ^ 12 := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.one_le
    have hle : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ (10 * e - 16) :=
      pow_le_pow_right₀ hq_ge1 (by omega)
    exact lt_of_le_of_lt hle hmain
  exact ⟨q, hq_mem, he_ge2, hmain, hq4⟩

instance (K : ℝ → ℝ) : GoalIndexOneEffectiveQBound K := ⟨index_one_effective_q_bound K⟩

/-- **[Axe 5.1 — Théorème 3 (Identité exacte des degrés entrants dans `G(n)`)]** :
`∏ q ∈ P.m.primeFactors, radical (σ 1 (q ^ (2 * v_q(m)))) = ∏ r ∈ n.primeFactors, r ^ inDeg_m(r)`. -/
theorem graph_indegree_radical_identity : GoalGraphInDegreeRadicalIdentityStmt := by
  intro n hodd hperf P
  have hrewrite : ∀ q ∈ P.m.primeFactors,
      radical (σ 1 (q ^ (2 * P.m.factorization q))) =
        ∏ r ∈ n.primeFactors,
          if r ∣ σ 1 (q ^ (2 * P.m.factorization q)) then r else 1 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hσ_ne0 : σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 :=
      (sigma_prime_pow_pos hq_prime (2 * P.m.factorization q)).ne'
    have hsub := sigma_m_component_primeFactors_subset hodd hperf P hq
    have hfilt : n.primeFactors.filter (fun r ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))) =
        (σ 1 (q ^ (2 * P.m.factorization q))).primeFactors := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hr_p, _, _⟩, hr_dvd⟩
        exact ⟨hr_p, hr_dvd, hσ_ne0⟩
      · intro hr_σ
        have hr_in_n : r ∈ n.primeFactors := hsub (Nat.mem_primeFactors.mpr hr_σ)
        exact ⟨Nat.mem_primeFactors.mp hr_in_n, hr_σ.2.1⟩
    unfold radical
    rw [← Finset.prod_filter, hfilt]
  rw [Finset.prod_congr rfl hrewrite, Finset.prod_comm]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

instance : GoalGraphInDegreeRadicalIdentity := ⟨graph_indegree_radical_identity⟩

private theorem prod_lt_prod_pos_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
      simpa using hfa_lt

private theorem prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow hfa hfs, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **[Axe 5.1 — Théorème 4 (Inégalité globale *abc* multi-composantes)]** :
Produit des bornes *abc* sur toutes les composantes primaires de `m`, couplant `m ^ 2 * rad(m)`,
`K ε ^ ω(m)` et `∏_{r ∣ n} r ^ inDeg_m(r)`. -/
theorem global_multicomponent_abc_bound (K : ℝ → ℝ) : GoalGlobalMultiComponentABCBoundStmt K := by
  intro hABC n hodd hperf P ε hε
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hm_card_pos : 0 < P.m.primeFactors.card := by
    have h4 := four_le_omega n hodd hperf
    have heq := (omega_and_radical_eq_of_params n P).2.2.1
    change 0 < omega P.m
    omega
  have hne : P.m.primeFactors.Nonempty := Finset.card_pos.mp hm_card_pos
  have hprod_lt :
      ∏ q ∈ P.m.primeFactors, (q : ℝ) ^ (2 * P.m.factorization q + 1) <
        ∏ q ∈ P.m.primeFactors,
          (K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε)) := by
    refine prod_lt_prod_pos_real P.m.primeFactors _ _ hne
      (fun q hq ↦ pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) _)
      (fun q hq ↦ (per_component_abc_bound K hABC n hodd hperf P q hq ε hε).1)
  have hLHS : ∏ q ∈ P.m.primeFactors, (q : ℝ) ^ (2 * P.m.factorization q + 1) =
      ((P.m ^ 2 * radical P.m : ℕ) : ℝ) := by
    have hnat : ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q + 1) = P.m ^ 2 * radical P.m := by
      have hm2_prod : ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) = P.m ^ 2 := by
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
        rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← pow_mul, mul_comm]
      calc
        ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q + 1)
          = ∏ q ∈ P.m.primeFactors, (q ^ (2 * P.m.factorization q) * q) := by
              refine Finset.prod_congr rfl fun q _ ↦ pow_succ q _
        _ = (∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q)) * ∏ q ∈ P.m.primeFactors, q :=
              Finset.prod_mul_distrib
        _ = P.m ^ 2 * radical P.m := by rw [hm2_prod]; rfl
    rw [← hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    push_cast
    rfl
  have hRHS :
      ∏ q ∈ P.m.primeFactors,
          (K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε)) =
        K ε ^ omega P.m *
          ((radical P.m * (radical P.m).totient *
            ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    rw [← prod_rpow_nonneg P.m.primeFactors _ (1 + ε) (fun _ _ ↦ Nat.cast_nonneg _)]
    congr 1
    rw [← Nat.cast_prod]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← totient_radical_eq_prod_sub_one P.m,
      graph_indegree_radical_identity n hodd hperf P]
    rfl
  rwa [hLHS, hRHS] at hprod_lt

instance (K : ℝ → ℝ) : GoalGlobalMultiComponentABCBound K := ⟨global_multicomponent_abc_bound K⟩

private theorem prime_dvd_finset_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private theorem prime_dvd_finset_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    {r : ℕ} (hr : r.Prime) (hdvd : (r : ℤ) ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, (r : ℤ) ∣ f i := by
  classical
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr_int.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr_int.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

/-- **[Axe 5.2 — Théorème 5a (Unicité anti-*spoof* du premier générateur `q_*` pour `α = 1`)]** :
Pour tout nombre parfait impair avec `α = 1`, il existe un **unique** `q₀ ∈ P.m.primeFactors`
tel que `P.p ∣ σ 1 (q₀ ^ (2 * v_{q₀}(m)))`, avec `P.p ‖ σ 1 (q₀ ^ (2 * v_{q₀}(m)))`,
`2 * P.p < 3 * q₀ ^ (2 * v_{q₀}(m))`, `σ 1 (q ^ (2 * v_q(m))) ∣ P.index` pour tout `q ≠ q₀`,
et un facteur cyclotomique `Φ_c(q₀)` (`3 ≤ c`) divisible par `P.p`. -/
theorem alpha_one_unique_euler_generator : GoalAlphaOneUniqueEulerGeneratorStmt := by
  intro n hodd _ P hα1
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hσm_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]
    dsimp only [OddPerfectParams.index]
    ring
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Nat.factorization_pow]
    simp
  have hp_not_dvd_d : ¬ (P.p ∣ P.index) := by
    intro hpd
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      rw [← P.hgcd_eq]
      exact Nat.gcd_dvd_left _ _
    have hp_dvd_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow (dvd_trans hpd hd_dvd_m2)
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)
  have hp2_not_dvd_σm : ¬ (P.p ^ 2 ∣ σ 1 (P.m ^ 2)) := by
    intro hsq
    rw [hσm_eq, sq] at hsq
    exact hp_not_dvd_d ((Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hsq)
  have hp_dvd_prod : P.p ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← hσm_prod, hσm_eq]
    exact dvd_mul_right P.p P.index
  obtain ⟨q₀, hq₀_mem, hp_dvd_q₀⟩ :=
    prime_dvd_finset_prod_nat P.m.primeFactors _ P.hp_prime hp_dvd_prod
  have huniq : ∀ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q = q₀ := by
    intro q hq hp_dvd_q
    by_contra hne
    have hsub : ({q, q₀} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod_dvd :
        σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∣ σ 1 (P.m ^ 2) := by
      have hpair :
          ∏ x ∈ ({q, q₀} : Finset ℕ), σ 1 (x ^ (2 * P.m.factorization x)) =
            σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
        Finset.prod_pair hne
      rw [hσm_prod, ← hpair]
      exact Finset.prod_dvd_prod_of_subset {q, q₀} P.m.primeFactors _ hsub
    have hp2_dvd : P.p ^ 2 ∣ σ 1 (P.m ^ 2) := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hp_dvd_q hp_dvd_q₀) hprod_dvd
    exact hp2_not_dvd_σm hp2_dvd
  have hnot_sq_q₀ : ¬ (P.p ^ 2 ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) := by
    intro hsq
    have hq₀_dvd : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      exact Finset.dvd_prod_of_mem _ hq₀_mem
    exact hp2_not_dvd_σm (dvd_trans hsq hq₀_dvd)
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors hodd P hq₀_mem
  have hq₀_ge3 : 3 ≤ q₀ := by
    have := hq₀_prime.two_le
    have := Nat.odd_iff.mp hq₀_odd
    omega
  have h2p_lt : 2 * P.p < 3 * q₀ ^ (2 * P.m.factorization q₀) := by
    have hσ_pos := sigma_prime_pow_pos hq₀_prime (2 * P.m.factorization q₀)
    have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := Nat.le_of_dvd hσ_pos hp_dvd_q₀
    have hpred := pred_mul_sigma_one_prime_pow_lt hq₀_prime (2 * P.m.factorization q₀)
    have hle : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
    have hmul : (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * P.m.factorization q₀))) <
        (q₀ - 1) * (3 * q₀ ^ (2 * P.m.factorization q₀)) := by
      calc
        (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
          = 2 * ((q₀ - 1) * σ 1 (q₀ ^ (2 * P.m.factorization q₀))) := by ring
        _ < 2 * (q₀ * q₀ ^ (2 * P.m.factorization q₀)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (2 * q₀) * q₀ ^ (2 * P.m.factorization q₀) := by ring
        _ ≤ (3 * (q₀ - 1)) * q₀ ^ (2 * P.m.factorization q₀) := Nat.mul_le_mul_right _ hle
        _ = (q₀ - 1) * (3 * q₀ ^ (2 * P.m.factorization q₀)) := by ring
    have h2σ_lt := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hother_dvd : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
    intro q hq hne
    have hq_dvd_σm : σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p * P.index := by
      rw [← hσm_eq, hσm_prod]
      exact Finset.dvd_prod_of_mem _ hq
    have hp_not_dvd_q : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) := fun hd ↦ hne (huniq q hq hd)
    have hcop_pq : Nat.Coprime (σ 1 (q ^ (2 * P.m.factorization q))) P.p :=
      (P.hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_q).symm
    exact hcop_pq.dvd_of_dvd_mul_left hq_dvd_σm
  have hcyc : ∃ c ∈ (2 * P.m.factorization q₀ + 1).divisors,
      3 ≤ c ∧ (P.p : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (q₀ : ℤ) ∧
      (P.p % c = 1 ∨ (P.p ∣ c ∧ ∀ p' ∈ c.primeFactors, p' ≤ P.p)) := by
    have hp_dvd_Z : (P.p : ℤ) ∣ (σ 1 (q₀ ^ (2 * P.m.factorization q₀)) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hp_dvd_q₀
    rw [cyclotomic_sigma_factorization q₀ (2 * P.m.factorization q₀) hq₀_prime] at hp_dvd_Z
    obtain ⟨c, hc_mem, hp_dvd_phi⟩ :=
      prime_dvd_finset_prod_int _ _ P.hp_prime hp_dvd_Z
    have hc_ne1 : c ≠ 1 := (Finset.mem_erase.mp hc_mem).1
    have hc_div : c ∈ (2 * P.m.factorization q₀ + 1).divisors := Finset.mem_of_mem_erase hc_mem
    have hc_dvd_odd : c ∣ 2 * P.m.factorization q₀ + 1 := (Nat.mem_divisors.mp hc_div).1
    have hc_ne0 : c ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hc_dvd_odd; omega
    have hc_ne2 : c ≠ 2 := by
      intro h2; rw [h2] at hc_dvd_odd; omega
    have hc_ge3 : 3 ≤ c := by omega
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq₀_prime hq₀_odd hc_ge3 P.hp_prime
      hp_dvd_phi with hmod | ⟨hdvd_c, hmax_c, _⟩
    · exact ⟨c, hc_div, hc_ge3, hp_dvd_phi, Or.inl hmod⟩
    · exact ⟨c, hc_div, hc_ge3, hp_dvd_phi, Or.inr ⟨hdvd_c, hmax_c⟩⟩
  exact ⟨q₀, hq₀_mem, hp_dvd_q₀, huniq, hnot_sq_q₀, h2p_lt, hother_dvd, hcyc⟩

instance : GoalAlphaOneUniqueEulerGenerator := ⟨alpha_one_unique_euler_generator⟩

/-- **[Axe 5.2 — Théorème 5b (Test anti-*spoof* sur `descartesSpoof`)]** :
Contrairement à tout vrai nombre parfait impair avec `α = 1`, la base d'Euler formelle `22021` du
*spoof* de Descartes divise `∏_{q ∈ {3, 7, 11, 13}} σ(q ^ 2)` mais ne divise aucune composante
individuelle `σ(q ^ 2)` (car `22021 = 19 ^ 2 * 61` se répartit sur `σ(7 ^ 2)`, `σ(11 ^ 2)` et
`σ(13 ^ 2)`). -/
theorem descartesSpoof_violates_unique_generator :
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    22021 ∣ ∏ q ∈ ({3, 7, 11, 13} : Finset ℕ), σ 1 (q ^ 2) := by
  have h3 : σ 1 (3 ^ 2) = 13 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]; simp [sum_range_succ]
  have h7 : σ 1 (7 ^ 2) = 57 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; simp [sum_range_succ]
  have h11 : σ 1 (11 ^ 2) = 133 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; simp [sum_range_succ]
  have h13 : σ 1 (13 ^ 2) = 183 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; simp [sum_range_succ]
  constructor
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [h3]; omega
    · rw [h7]; omega
    · rw [h11]; omega
    · rw [h13]; omega
  · have hprod : ∏ q ∈ ({3, 7, 11, 13} : Finset ℕ), σ 1 (q ^ 2) = 13 * 57 * 133 * 183 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton, h3, h7, h11, h13]
      ring
    rw [hprod]
    exact ⟨819, by norm_num⟩

/-- **[Axe 5.2 — Théorème 6 (Resserrement de la fenêtre de Dris pour `α = 1`)]** :
Sous `AcquaahKonyaginUpperBoundStmt`, tout nombre parfait impair avec `α = 1` vérifie
`P.v < P.u`, `4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3` et `2 * P.p < 3 * P.index + 2`. -/
theorem alpha_one_dris_window : GoalAlphaOneDrisWindowStmt := by
  intro hAK n hodd hperf P hα1
  have ⟨hsq_lt, hlin_lt⟩ := alpha_one_euler_prime_sq_lt_three_m_sq hAK n hodd hperf P hα1
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  have hv_le_u : P.v ≤ P.u := by
    have hmul : (2 * P.s * P.v) * P.v ≤ (2 * P.s * P.v) * P.u := by
      have : 2 * P.s * P.v ^ 2 ≤ 2 * P.m := by omega
      calc
        (2 * P.s * P.v) * P.v = 2 * P.s * P.v ^ 2 := by ring
        _ ≤ 2 * P.m := this
        _ = (2 * P.s * P.v) * P.u := by dsimp only [OddPerfectParams.m]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos)
  have hv_ne_u : P.v ≠ P.u := by
    intro hvu
    have h2m : P.p + 1 = 2 * P.m := by
      rw [hp1_eq]
      dsimp only [OddPerfectParams.m]
      rw [hvu]
      ring
    have hm_le3 : P.m ≤ 3 := by
      by_contra hm_ge4
      have hge4 : 4 ≤ P.m := by omega
      have hcontra : 3 * P.m ^ 2 ≤ P.p ^ 2 := by nlinarith
      omega
    have hn_le : n ≤ 45 := by
      have hp_le5 : P.p ≤ 5 := by omega
      have hn_eq := P.hn_eq
      rw [hα1, pow_one] at hn_eq
      nlinarith
    exact no_odd_perfect_below_3185325 n (by omega) hodd hperf
  have hv_lt_u : P.v < P.u := lt_of_le_of_ne hv_le_u hv_ne_u
  have hsv2_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have h4sv2_lt : 4 * P.s * P.v ^ 2 < 3 * P.s * P.u ^ 2 + 4 := by
    have hexp_p : (P.p + 1) ^ 2 = P.p ^ 2 + 2 * P.p + 1 := by ring
    have hstep1 : 4 * (P.s * P.v ^ 2) ^ 2 <
        3 * (P.s * P.v ^ 2) * (P.s * P.u ^ 2) + 4 * (P.s * P.v ^ 2) := by
      have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by
        dsimp only [OddPerfectParams.m]; ring
      rw [hm2_eq] at hsq_lt
      nlinarith
    have hmul_lt : (4 * P.s * P.v ^ 2) * (P.s * P.v ^ 2) <
        (3 * P.s * P.u ^ 2 + 4) * (P.s * P.v ^ 2) := by
      calc
        (4 * P.s * P.v ^ 2) * (P.s * P.v ^ 2) = 4 * (P.s * P.v ^ 2) ^ 2 := by ring
        _ < 3 * (P.s * P.v ^ 2) * (P.s * P.u ^ 2) + 4 * (P.s * P.v ^ 2) := hstep1
        _ = (3 * P.s * P.u ^ 2 + 4) * (P.s * P.v ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have h4le : 4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3 := by omega
  have h2p_lt : 2 * P.p < 3 * P.index + 2 := by
    have h2p2 : 2 * P.p + 2 = 4 * P.s * P.v ^ 2 := by
      rw [← mul_add_one, hp1_eq]
      ring
    have h3d : 3 * P.index = 3 * P.s * P.u ^ 2 := by
      dsimp only [OddPerfectParams.index]
      ring
    omega
  exact ⟨hv_lt_u, h4le, h2p_lt⟩

instance : GoalAlphaOneDrisWindow := ⟨alpha_one_dris_window⟩

/-- **[Axe 5.2 — Corollaire inconditionnel de B2]** Pour tout nombre parfait impair avec `α = 1`,
on a inconditionnellement `P.v < P.u`, `4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3` et
`2 * P.p < 3 * P.index + 2` (déchargé via `Assumptions.Proofs.acquaah_konyagin_upper_bound`). -/
theorem alpha_one_dris_window_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.v < P.u ∧
    4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3 ∧
    2 * P.p < 3 * P.index + 2 :=
  alpha_one_dris_window acquaah_konyagin_upper_bound n hodd hperf P hα1

end Strategy.Proofs
