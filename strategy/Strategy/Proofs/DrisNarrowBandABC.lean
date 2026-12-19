module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.SylvesterOmega
public import Strategy.Proofs.MultiComponentABC
public import Strategy.Proofs.NagellLjunggren
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Caractérisation complète de la bande étroite de Dris (`α = 1`, `m < p`), corollaires `p < m` et finitude sous *abc*

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) :
1. **Bloc 1** : équivalence exacte `P.m < P.p ↔ P.u < 2 * P.v` (pour `α = 1`), obstruction
   `¬ (q ∣ P.s * P.v ^ 2)` sur l'unique premier générateur `q`, et identités exactes
   `P.index = q ^ (2 * e)`, `P.p = σ 1 (q ^ (2 * e))`, `P.s = 1`, `P.u = q ^ e`,
   `2 * P.v ^ 2 = P.p + 1`, `Nat.Coprime q P.v` et `σ 1 (P.v ^ 2) = q ^ (2 * e)` ;
2. **Bloc 2** : structure fine (`(2 * e + 1).Prime`, `7 ≤ q`, `2 ≤ e`, `Even (omega P.v)`,
   `4 ≤ omega P.v`, `6 ≤ omega n`, composantes impaires de `σ 1 (P.v ^ 2)`), borne radicale
   `(radical n) ^ 12 < 4 * n ^ 7` et caractérisation principale `dris_narrow_band_characterization` ;
3. **Bloc 3** : corollaires inconditionnels `P.p < P.m` lorsque `5 ≤ P.α ∨ P.s ≠ 1`, implication
   `P.m < P.p → P.α = 1 ∧ P.s = 1`, et test anti-*spoof* sur `descartesSpoof` ;
4. **Bloc 4** : triplet *abc* dédié `(q - 2) + q ^ (2 * e + 1) = 2 * (q - 1) * v ^ 2`, bornes
   effectives `(q : ℝ) ^ (2 * e) < K (1 / 12) ^ 12`, `(n : ℝ) < K (1 / 12) ^ 36` et finitude
   effective et non effective de l'ensemble des nombres parfaits impairs vérifiant `P.m < P.p`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Auxiliaires communs -/

private theorem odd_of_dvd_odd_nb {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_of_mem_m_primeFactors_nb {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  exact odd_of_dvd_odd_nb hodd hqdvd

private theorem sigma_prime_pow_pos_nb {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem coprime_prime_pred_nb {q : ℕ} (hq : q.Prime) : Nat.Coprime q (q - 1) := by
  refine Nat.coprime_of_dvd fun r hr hrq hrq1 ↦ ?_
  have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  rw [← h1] at hrq
  exact hr.not_dvd_one ((Nat.dvd_add_right hrq1).mp hrq)

private theorem alpha_one_p_add_one_eq {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
  exact h

private theorem alpha_one_sigma_m_sq_eq {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    σ 1 (P.m ^ 2) = P.p * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h, hα1, pow_one]
  dsimp only [OddPerfectParams.index]
  ring

/-! ### Bloc 1 — Équivalence de bande, `¬ (q ∣ P.s * P.v ^ 2)` et exactitude `d = q ^ (2 * e)` -/

/-- **[Bloc 1 — Théorème 1]** Pour tout nombre parfait impair avec `P.α = 1`, la condition de
petitesse `P.m < P.p` est exactement équivalente à la bande étroite `P.u < 2 * P.v`. -/
theorem dris_narrow_band_iff_u_lt_two_v (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.m < P.p ↔ P.u < 2 * P.v := by
  constructor
  · intro hm_lt
    have hm_lt' : P.m < P.p ^ P.α := by rwa [hα1, pow_one]
    exact large_euler_power_forces_small_u n hodd hperf P hm_lt'
  · intro hu2v
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := alpha_one_p_add_one_eq P hα1
    have hp5 : 5 ≤ P.p := by
      have := P.hp_prime.two_le
      have := P.hp4
      omega
    have hsv_ge2 : 2 ≤ P.s * P.v := by
      by_contra hlt
      have hs1 : P.s = 1 := by
        have hle : P.s * 1 ≤ P.s * P.v := Nat.mul_le_mul_left P.s P.hv_pos
        have := P.hs_pos
        omega
      have hv1 : P.v = 1 := by
        rw [hs1, one_mul] at hlt
        have := P.hv_pos
        omega
      rw [hs1, hv1] at hp1
      omega
    have hle : P.m + P.s * P.v ≤ P.p + 1 := by
      have hu1 : P.u + 1 ≤ 2 * P.v := hu2v
      calc
        P.m + P.s * P.v = P.s * (P.u + 1) * P.v := by dsimp only [OddPerfectParams.m]; ring
        _ ≤ P.s * (2 * P.v) * P.v :=
            Nat.mul_le_mul_right P.v (Nat.mul_le_mul_left P.s hu1)
        _ = 2 * P.s * P.v ^ 2 := by ring
        _ = P.p + 1 := hp1.symm
    omega

private theorem three_pow_odd_mod_five_ne_one (e : ℕ) : 3 ^ (2 * e + 1) % 5 ≠ 1 := by
  have hcases : 3 ^ (2 * e + 1) % 5 = 3 ∨ 3 ^ (2 * e + 1) % 5 = 2 := by
    induction e with
    | zero => exact Or.inl (by decide)
    | succ e ih =>
      have hsplit : 2 * (e + 1) + 1 = (2 * e + 1) + 2 := by omega
      rw [hsplit, pow_add, Nat.mul_mod]
      rcases ih with h3 | h2
      · rw [h3]; exact Or.inr (by decide)
      · rw [h2]; exact Or.inl (by decide)
  omega

private theorem generator_not_dvd_half_sigma_p {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hu2v : P.u < 2 * P.v)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    ¬ (q ∣ P.s * P.v ^ 2) := by
  intro hq_dvd_h
  set e : ℕ := P.m.factorization q
  set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
  set h : ℕ := P.s * P.v ^ 2
  set d : ℕ := P.index
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_nb hodd P hq_mem
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hd_pos : 0 < d := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hp1 : P.p + 1 = 2 * h := by
    have h1 := alpha_one_p_add_one_eq P hα1
    dsimp only [h]
    linarith
  have hhd_eq : h * d = P.m ^ 2 := by
    dsimp only [h, d, OddPerfectParams.index, OddPerfectParams.m]
    ring
  have hk_mul : k * P.p = σ 1 (q ^ (2 * e)) := Nat.div_mul_cancel hp_dvd_σq
  have hσq_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_nb hq_prime (2 * e)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, zero_mul] at hk_mul
    omega
  have hσq_odd : Odd (σ 1 (q ^ (2 * e))) := by
    rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_prime hq_odd]
    exact Nat.not_odd_iff_even.mpr (even_two_mul e)
  have hk_odd : Odd k := odd_of_dvd_odd_nb hσq_odd ⟨P.p, by rw [← hk_mul]⟩
  have hσq_dvd_σm : σ 1 (q ^ (2 * e)) ∣ P.p * d := by
    rw [← alpha_one_sigma_m_sq_eq P hα1]
    have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
    have hf : (P.m ^ 2).factorization q = 2 * e := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [sigma_one_eq_prod_primeFactors hm20, ← hf]
    exact Finset.dvd_prod_of_mem _ (by rwa [hpf])
  have hk_dvd_d : k ∣ d := by
    rw [← hk_mul, mul_comm] at hσq_dvd_σm
    exact (Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hσq_dvd_σm
  have hcop_kq : Nat.Coprime k q :=
    ((coprime_prime_sigma_one_prime_pow hq_prime (2 * e)).coprime_dvd_right
      ⟨P.p, by rw [← hk_mul]⟩).symm
  have hd_le : d ≤ 2 * P.p + 1 := by
    have hu2_lt : P.u ^ 2 < (2 * P.v) ^ 2 := Nat.pow_lt_pow_left hu2v (by decide)
    have hlt : d < 2 * P.p + 2 := by
      calc
        d = P.s * P.u ^ 2 := rfl
        _ < P.s * (2 * P.v) ^ 2 := Nat.mul_lt_mul_of_pos_left hu2_lt P.hs_pos
        _ = 2 * (2 * h) := by dsimp only [h]; ring
        _ = 2 * (P.p + 1) := by rw [← hp1]
        _ = 2 * P.p + 2 := by ring
    omega
  set a : ℕ := h.factorization q
  set b : ℕ := d.factorization q
  have ha1 : 1 ≤ a := (hq_prime.dvd_iff_one_le_factorization hh_pos.ne').mp hq_dvd_h
  have hab : a + b = 2 * e := by
    have h1 : (h * d).factorization q = (P.m ^ 2).factorization q := by rw [hhd_eq]
    rw [Nat.factorization_mul hh_pos.ne' hd_pos.ne', add_apply, Nat.factorization_pow,
      smul_apply, smul_eq_mul] at h1
    exact h1
  have hqa_dvd_h : q ^ a ∣ h := Nat.ordProj_dvd h q
  have hqa_dvd_p1 : q ^ a ∣ P.p + 1 := by
    rw [hp1]
    exact dvd_mul_of_dvd_right hqa_dvd_h 2
  have hqb_dvd_d : q ^ b ∣ d := Nat.ordProj_dvd d q
  have hqbk_le_d : q ^ b * k ≤ d := by
    have hdvd : q ^ b * k ∣ d := (hcop_kq.symm.pow_left b).mul_dvd_of_dvd_of_dvd hqb_dvd_d hk_dvd_d
    exact Nat.le_of_dvd hd_pos hdvd
  have hqbk_le : q ^ b * k ≤ 2 * P.p + 1 := le_trans hqbk_le_d hd_le
  have hgeom_a : 1 + (q - 1) * σ 1 (q ^ (a - 1)) = q ^ a := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq_prime (a - 1)
    rwa [Nat.sub_add_cancel ha1] at h1
  have hgeom_2e : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [hk_mul]
    exact one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
  have hadd_id : (q - 1) * (k + σ 1 (q ^ (a - 1))) + q ^ (2 * e + 1) =
      q ^ a + (q - 1) * k * (P.p + 1) := by
    rw [← hgeom_a, ← hgeom_2e]
    ring
  have hqa_dvd_sum : q ^ a ∣ k + σ 1 (q ^ (a - 1)) := by
    have hqa_dvd_2e1 : q ^ a ∣ q ^ (2 * e + 1) := pow_dvd_pow q (by omega)
    have hqa_dvd_rhs : q ^ a ∣ q ^ a + (q - 1) * k * (P.p + 1) :=
      dvd_add dvd_rfl (dvd_mul_of_dvd_right hqa_dvd_p1 _)
    have hqa_dvd_mul : q ^ a ∣ (q - 1) * (k + σ 1 (q ^ (a - 1))) := by
      rw [← hadd_id] at hqa_dvd_rhs
      exact (Nat.dvd_add_left hqa_dvd_2e1).mp hqa_dvd_rhs
    exact ((coprime_prime_pred_nb hq_prime).pow_left a).dvd_of_dvd_mul_left hqa_dvd_mul
  rcases hqa_dvd_sum with ⟨t, ht⟩
  rw [mul_comm] at ht
  have ht1 : 1 ≤ t := by
    by_contra ht0
    have htz : t = 0 := by omega
    rw [htz, zero_mul] at ht
    omega
  have hlin_id : (q - 1) * k + q ^ a = t * (q - 1) * q ^ a + 1 := by
    calc
      (q - 1) * k + q ^ a = (q - 1) * k + (1 + (q - 1) * σ 1 (q ^ (a - 1))) := by rw [hgeom_a]
      _ = 1 + (q - 1) * (k + σ 1 (q ^ (a - 1))) := by ring
      _ = 1 + (q - 1) * (t * q ^ a) := by rw [ht]
      _ = t * (q - 1) * q ^ a + 1 := by ring
  have hsub_ge1 : 1 ≤ t * (q - 1) := by
    have h1 : 1 * 2 ≤ t * (q - 1) := Nat.mul_le_mul ht1 (by omega)
    omega
  have hlt_k : (t * (q - 1) - 1) * q ^ a < (q - 1) * k := by
    have hstep : (t * (q - 1) - 1) * q ^ a + q ^ a = t * (q - 1) * q ^ a := by
      calc
        (t * (q - 1) - 1) * q ^ a + q ^ a = ((t * (q - 1) - 1) + 1) * q ^ a := by ring
        _ = t * (q - 1) * q ^ a := by rw [Nat.sub_add_cancel hsub_ge1]
    omega
  have h5_le : 5 * q ^ b * k ^ 2 ≤ 11 * σ 1 (q ^ (2 * e)) := by
    have h1 : 5 * q ^ b * k ^ 2 ≤ (2 * P.p + 1) * (5 * k) := by
      calc
        5 * q ^ b * k ^ 2 = (q ^ b * k) * (5 * k) := by ring
        _ ≤ (2 * P.p + 1) * (5 * k) := Nat.mul_le_mul_right (5 * k) hqbk_le
    have h2 : 5 * k ≤ k * P.p := by
      calc
        5 * k = k * 5 := mul_comm 5 k
        _ ≤ k * P.p := Nat.mul_le_mul_left k hp5
    calc
      5 * q ^ b * k ^ 2 ≤ (2 * P.p + 1) * (5 * k) := h1
      _ = 10 * (k * P.p) + 5 * k := by ring
      _ ≤ 10 * (k * P.p) + k * P.p := Nat.add_le_add_left h2 _
      _ = 11 * (k * P.p) := by ring
      _ = 11 * σ 1 (q ^ (2 * e)) := by rw [hk_mul]
  have hmain : 5 * (t * (q - 1) - 1) ^ 2 * q ^ (a - 1) < 11 * (q - 1) := by
    have hsq_lt : ((t * (q - 1) - 1) * q ^ a) ^ 2 < ((q - 1) * k) ^ 2 :=
      Nat.pow_lt_pow_left hlt_k (by decide)
    have hσ_lt : (q - 1) * σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1) := by
      have h1 := one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * e)
      omega
    have hpow_eq : q ^ b * (q ^ a) ^ 2 = q ^ (a - 1) * q ^ (2 * e + 1) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    have hbig : (5 * (t * (q - 1) - 1) ^ 2 * q ^ (a - 1)) * q ^ (2 * e + 1) <
        (11 * (q - 1)) * q ^ (2 * e + 1) := by
      calc
        (5 * (t * (q - 1) - 1) ^ 2 * q ^ (a - 1)) * q ^ (2 * e + 1)
          = 5 * (t * (q - 1) - 1) ^ 2 * (q ^ (a - 1) * q ^ (2 * e + 1)) := by ring
        _ = 5 * (t * (q - 1) - 1) ^ 2 * (q ^ b * (q ^ a) ^ 2) := by rw [← hpow_eq]
        _ = (5 * q ^ b) * ((t * (q - 1) - 1) * q ^ a) ^ 2 := by ring
        _ < (5 * q ^ b) * ((q - 1) * k) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hsq_lt (Nat.mul_pos (by decide) (pow_pos hq_prime.pos b))
        _ = (q - 1) ^ 2 * (5 * q ^ b * k ^ 2) := by ring
        _ ≤ (q - 1) ^ 2 * (11 * σ 1 (q ^ (2 * e))) := Nat.mul_le_mul_left _ h5_le
        _ = (11 * (q - 1)) * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ < (11 * (q - 1)) * q ^ (2 * e + 1) :=
            Nat.mul_lt_mul_of_pos_left hσ_lt (Nat.mul_pos (by decide) (by omega))
    exact Nat.lt_of_mul_lt_mul_right hbig
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · by_cases hq5 : 5 ≤ q
    · have ha2 : 2 ≤ a := by
        rcases ha_ev with ⟨j, hj⟩
        omega
      have hqa_ge5 : 5 ≤ q ^ (a - 1) := by
        calc
          5 ≤ q := hq5
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (a - 1) := Nat.pow_le_pow_right hq_prime.pos (by omega)
      set x : ℕ := q - 1
      have hx4 : 4 ≤ x := by omega
      have htx_ge : x - 1 ≤ t * x - 1 := by
        have h1 : 1 * x ≤ t * x := Nat.mul_le_mul_right x ht1
        omega
      have hsq_ge : 3 * (x - 1) ≤ (t * x - 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul (by omega) htx_ge
      have hlb : 75 * (x - 1) ≤ 5 * (t * x - 1) ^ 2 * q ^ (a - 1) := by
        calc
          75 * (x - 1) = (5 * (3 * (x - 1))) * 5 := by ring
          _ ≤ (5 * (t * x - 1) ^ 2) * q ^ (a - 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 5 hsq_ge) hqa_ge5
      omega
    · have hq_eq3 : q = 3 := by
        have := Nat.odd_iff.mp hq_odd
        omega
      by_cases ha4 : 4 ≤ a
      · have h3_ge : 27 ≤ q ^ (a - 1) := by
          rw [hq_eq3]
          calc
            27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h1_le : 1 ≤ (t * (q - 1) - 1) ^ 2 := by
          have : 1 ≤ t * (q - 1) - 1 := by
            have h1 : 1 * 2 ≤ t * (q - 1) := Nat.mul_le_mul ht1 (by omega)
            omega
          rw [sq]
          exact Nat.mul_le_mul this this
        have hlb : 135 ≤ 5 * (t * (q - 1) - 1) ^ 2 * q ^ (a - 1) := by
          calc
            135 = (5 * 1) * 27 := by decide
            _ ≤ (5 * (t * (q - 1) - 1) ^ 2) * q ^ (a - 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 5 h1_le) h3_ge
        omega
      · have ha_eq2 : a = 2 := by
          rcases ha_ev with ⟨j, hj⟩
          omega
        rw [hq_eq3, ha_eq2] at hmain hlin_id
        have hq3_pow : 3 ^ (2 - 1) = 3 := by decide
        have hq3_sub : 3 - 1 = 2 := by decide
        rw [hq3_pow, hq3_sub] at hmain
        have ht_eq1 : t = 1 := by
          by_contra ht_ne1
          have ht2 : 2 ≤ t := by omega
          have h3_le : 3 ≤ t * 2 - 1 := by omega
          have h9_le : 9 ≤ (t * 2 - 1) ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul h3_le h3_le
          omega
        rw [ht_eq1] at hlin_id
        have hk5 : k = 5 := by omega
        have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
        rw [hq_eq3, hk5] at hk_mul
        have h3pow : 3 ^ (2 * e + 1) = 1 + 5 * (2 * P.p) := by
          calc
            3 ^ (2 * e + 1) = 1 + (3 - 1) * σ 1 (3 ^ (2 * e)) := hgeom3.symm
            _ = 1 + 2 * (5 * P.p) := by rw [← hk_mul]
            _ = 1 + 5 * (2 * P.p) := by ring
        have hmod1 : 3 ^ (2 * e + 1) % 5 = 1 := by
          rw [h3pow, Nat.add_mul_mod_self_left]
        exact three_pow_odd_mod_five_ne_one e hmod1
  · have hσ_a_odd : Odd (σ 1 (q ^ (a - 1))) := by
      rw [← Nat.not_even_iff_odd, even_sigma_one_prime_pow_iff hq_prime hq_odd]
      rw [Nat.not_odd_iff_even]
      rcases ha_od with ⟨j, hj⟩
      exact ⟨j, by omega⟩
    have hsum_even : Even (t * q ^ a) := by
      rw [← ht]
      exact hk_odd.add_odd hσ_a_odd
    have ht_even : Even t := by
      rcases Nat.even_or_odd t with ht_ev | ht_od
      · exact ht_ev
      · exfalso
        exact (Nat.not_even_iff_odd.mpr (ht_od.mul (hq_odd.pow))) hsum_even
    have ht2 : 2 ≤ t := by
      rcases ht_even with ⟨j, hj⟩
      omega
    set x : ℕ := q - 1
    have hx2 : 2 ≤ x := by omega
    have htx_ge : 2 * x ≤ t * x := Nat.mul_le_mul_right x ht2
    have hsq_ge : 3 * x ≤ (t * x - 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hpow_ge1 : 1 ≤ q ^ (a - 1) := Nat.one_le_pow (a - 1) q hq_prime.pos
    have hlb : 15 * x ≤ 5 * (t * x - 1) ^ 2 * q ^ (a - 1) := by
      calc
        15 * x = (5 * (3 * x)) * 1 := by ring
        _ ≤ (5 * (t * x - 1) ^ 2) * q ^ (a - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 5 hsq_ge) hpow_ge1
    omega

private theorem generator_exact_index_and_euler_prime {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hu2v : P.u < 2 * P.v)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    P.index = q ^ (2 * P.m.factorization q) ∧
    P.p = σ 1 (q ^ (2 * P.m.factorization q)) ∧
    P.s = 1 ∧
    P.u = q ^ P.m.factorization q ∧
    2 * P.v ^ 2 = P.p + 1 ∧
    Nat.Coprime q P.v ∧
    σ 1 (P.v ^ 2) = q ^ (2 * P.m.factorization q) := by
  set e : ℕ := P.m.factorization q
  set k : ℕ := σ 1 (q ^ (2 * e)) / P.p
  set h : ℕ := P.s * P.v ^ 2
  set d : ℕ := P.index
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_nb hodd P hq_mem
  have hq3 : 3 ≤ q := by
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hd_pos : 0 < d := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have he1 : 1 ≤ e :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hp1 : P.p + 1 = 2 * h := by
    have h1 := alpha_one_p_add_one_eq P hα1
    dsimp only [h]
    linarith
  have hhd_eq : h * d = P.m ^ 2 := by
    dsimp only [h, d, OddPerfectParams.index, OddPerfectParams.m]
    ring
  have hq_ndvd_h : ¬ (q ∣ h) := generator_not_dvd_half_sigma_p hodd P hα1 hu2v hq_mem hp_dvd_σq
  have hd_fact_q : d.factorization q = 2 * e := by
    have h1 : (h * d).factorization q = (P.m ^ 2).factorization q := by rw [hhd_eq]
    rw [Nat.factorization_mul hh_pos.ne' hd_pos.ne', add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_h, zero_add,
      Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
    exact h1
  have hq2e_dvd_d : q ^ (2 * e) ∣ d := by
    rw [← hd_fact_q]
    exact Nat.ordProj_dvd d q
  rcases hq2e_dvd_d with ⟨t, ht_eq⟩
  rw [mul_comm] at ht_eq
  have hd_odd : Odd d := by
    have hd_dvd_n : d ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨h, by rw [← hhd_eq, mul_comm]⟩ _
    exact odd_of_dvd_odd_nb hodd hd_dvd_n
  have ht_odd : Odd t := odd_of_dvd_odd_nb hd_odd ⟨q ^ (2 * e), ht_eq⟩
  have ht_pos : 1 ≤ t := by
    rcases ht_odd with ⟨j, hj⟩
    omega
  have hq_ndvd_t : ¬ (q ∣ t) := by
    intro hqt
    have hpow_dvd : q ^ (2 * e + 1) ∣ d := by
      rw [ht_eq, pow_succ']
      rcases hqt with ⟨w, hw⟩
      exact ⟨w, by rw [hw]; ring⟩
    have hle := (hq_prime.pow_dvd_iff_le_factorization hd_pos.ne').mp hpow_dvd
    omega
  have hk_mul : k * P.p = σ 1 (q ^ (2 * e)) := Nat.div_mul_cancel hp_dvd_σq
  have hσq_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_prime_pow_pos_nb hq_prime (2 * e)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, zero_mul] at hk_mul
    omega
  have hσq_dvd_σm : σ 1 (q ^ (2 * e)) ∣ P.p * d := by
    rw [← alpha_one_sigma_m_sq_eq P hα1]
    have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
    have hf : (P.m ^ 2).factorization q = 2 * e := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [sigma_one_eq_prod_primeFactors hm20, ← hf]
    exact Finset.dvd_prod_of_mem _ (by rwa [hpf])
  have hk_dvd_d : k ∣ d := by
    rw [← hk_mul, mul_comm] at hσq_dvd_σm
    exact (Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hσq_dvd_σm
  have hcop_kq : Nat.Coprime k q :=
    ((coprime_prime_sigma_one_prime_pow hq_prime (2 * e)).coprime_dvd_right
      ⟨P.p, by rw [← hk_mul]⟩).symm
  have hk_dvd_t : k ∣ t := by
    rw [ht_eq] at hk_dvd_d
    exact (hcop_kq.pow_right (2 * e)).dvd_of_dvd_mul_right hk_dvd_d
  have hk_le_t : k ≤ t := Nat.le_of_dvd (by omega) hk_dvd_t
  have hd_le : d ≤ 2 * P.p + 1 := by
    have hu2_lt : P.u ^ 2 < (2 * P.v) ^ 2 := Nat.pow_lt_pow_left hu2v (by decide)
    have hlt : d < 2 * P.p + 2 := by
      calc
        d = P.s * P.u ^ 2 := rfl
        _ < P.s * (2 * P.v) ^ 2 := Nat.mul_lt_mul_of_pos_left hu2_lt P.hs_pos
        _ = 2 * (2 * h) := by dsimp only [h]; ring
        _ = 2 * (P.p + 1) := by rw [← hp1]
        _ = 2 * P.p + 2 := by ring
    omega
  have h2σ_lt : 2 * σ 1 (q ^ (2 * e)) < 3 * q ^ (2 * e) := by
    have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
    have hle : 2 * q ≤ 3 * (q - 1) := by omega
    have hmul : (q - 1) * (2 * σ 1 (q ^ (2 * e))) < (q - 1) * (3 * q ^ (2 * e)) := by
      calc
        (q - 1) * (2 * σ 1 (q ^ (2 * e))) = 2 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ < 2 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (2 * q) * q ^ (2 * e) := by ring
        _ ≤ (3 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
        _ = (q - 1) * (3 * q ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h10kt : 10 * k * t < 33 := by
    have h5k : 5 * k ≤ k * P.p := by
      calc
        5 * k = k * 5 := mul_comm 5 k
        _ ≤ k * P.p := Nat.mul_le_mul_left k hp5
    have hmul : (10 * k * t) * q ^ (2 * e) < 33 * q ^ (2 * e) := by
      calc
        (10 * k * t) * q ^ (2 * e) = (t * q ^ (2 * e)) * (10 * k) := by ring
        _ = d * (10 * k) := by rw [← ht_eq]
        _ ≤ (2 * P.p + 1) * (10 * k) := Nat.mul_le_mul_right (10 * k) hd_le
        _ = 20 * (k * P.p) + 2 * (5 * k) := by ring
        _ ≤ 20 * (k * P.p) + 2 * (k * P.p) := Nat.add_le_add_left (Nat.mul_le_mul_left 2 h5k) _
        _ = 11 * (2 * σ 1 (q ^ (2 * e))) := by rw [← hk_mul]; ring
        _ < 11 * (3 * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2σ_lt (by decide)
        _ = 33 * q ^ (2 * e) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hk_eq1 : k = 1 := by
    by_contra hk_ne1
    have hk2 : 2 ≤ k := by omega
    have hkt : 4 ≤ k * t := Nat.mul_le_mul hk2 (le_trans hk2 hk_le_t)
    have : 40 ≤ 10 * k * t := by
      calc
        40 = 10 * 4 := by decide
        _ ≤ 10 * (k * t) := Nat.mul_le_mul_left 10 hkt
        _ = 10 * k * t := by ring
    omega
  have hp_eq_σq : P.p = σ 1 (q ^ (2 * e)) := by
    rw [hk_eq1, one_mul] at hk_mul
    exact hk_mul
  rw [hk_eq1, mul_one] at h10kt
  have ht_cases : t = 1 ∨ t = 3 := by
    have := Nat.odd_iff.mp ht_odd
    omega
  have ht_eq1 : t = 1 := by
    rcases ht_cases with rfl | rfl
    · rfl
    · exfalso
      have hq_ne3 : q ≠ 3 := fun h3 ↦ hq_ndvd_t (h3 ▸ dvd_rfl)
      have hq5 : 5 ≤ q := by
        have := Nat.odd_iff.mp hq_odd
        omega
      have h4σ_lt : 4 * σ 1 (q ^ (2 * e)) < 5 * q ^ (2 * e) := by
        have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
        have hle : 4 * q ≤ 5 * (q - 1) := by omega
        have hmul : (q - 1) * (4 * σ 1 (q ^ (2 * e))) < (q - 1) * (5 * q ^ (2 * e)) := by
          calc
            (q - 1) * (4 * σ 1 (q ^ (2 * e))) = 4 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
            _ < 4 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
            _ = (4 * q) * q ^ (2 * e) := by ring
            _ ≤ (5 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
            _ = (q - 1) * (5 * q ^ (2 * e)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h6_lt : 6 * q ^ (2 * e) < 5 * q ^ (2 * e) + 2 := by
        calc
          6 * q ^ (2 * e) = 2 * d := by rw [ht_eq]; ring
          _ ≤ 2 * (2 * P.p + 1) := Nat.mul_le_mul_left 2 hd_le
          _ = 4 * σ 1 (q ^ (2 * e)) + 2 := by rw [hp_eq_σq]; ring
          _ < 5 * q ^ (2 * e) + 2 := Nat.add_lt_add_right h4σ_lt 2
      have hq2e_ge : 5 ≤ q ^ (2 * e) := by
        calc
          5 ≤ q := hq5
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (2 * e) := Nat.pow_le_pow_right hq_prime.pos (by omega)
      omega
  have hd_eq : P.index = q ^ (2 * e) := by
    change d = q ^ (2 * e)
    rw [ht_eq, ht_eq1, one_mul]
  have hs_eq1 : P.s = 1 := by
    have hs_dvd : P.s ∣ q ^ (2 * e) := ⟨P.u ^ 2, hd_eq.symm⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq_prime).mp hs_dvd
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero] at hj
      exact hj
    · exfalso
      apply hq_ndvd_h
      have hq_dvd_s : q ∣ P.s := by
        rw [hj]
        exact dvd_pow_self q hj0
      exact dvd_mul_of_dvd_left hq_dvd_s (P.v ^ 2)
  have hu_eq : P.u = q ^ e := by
    have hsq : P.u ^ 2 = (q ^ e) ^ 2 := by
      calc
        P.u ^ 2 = 1 * P.u ^ 2 := (one_mul _).symm
        _ = P.index := by dsimp only [OddPerfectParams.index]; rw [hs_eq1]
        _ = q ^ (2 * e) := hd_eq
        _ = (q ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  have h2v2 : 2 * P.v ^ 2 = P.p + 1 := by
    rw [hp1]
    dsimp only [h]
    rw [hs_eq1, one_mul]
  have hcop_qv : Nat.Coprime q P.v := by
    refine hq_prime.coprime_iff_not_dvd.mpr fun hqv ↦ hq_ndvd_h ?_
    dsimp only [h]
    exact dvd_mul_of_dvd_right (dvd_pow hqv (by decide)) P.s
  have hσv2 : σ 1 (P.v ^ 2) = q ^ (2 * e) := by
    have hm2_split : P.m ^ 2 = q ^ (2 * e) * P.v ^ 2 := by
      dsimp only [OddPerfectParams.m]
      rw [hs_eq1, hu_eq, one_mul, mul_pow, ← pow_mul, mul_comm e 2]
    have hmul : P.p * σ 1 (P.v ^ 2) = P.p * q ^ (2 * e) := by
      calc
        P.p * σ 1 (P.v ^ 2) = σ 1 (q ^ (2 * e)) * σ 1 (P.v ^ 2) := by rw [hp_eq_σq]
        _ = σ 1 (q ^ (2 * e) * P.v ^ 2) :=
            (isMultiplicative_sigma.map_mul_of_coprime (hcop_qv.pow (2 * e) 2)).symm
        _ = σ 1 (P.m ^ 2) := by rw [← hm2_split]
        _ = P.p * P.index := alpha_one_sigma_m_sq_eq P hα1
        _ = P.p * q ^ (2 * e) := by rw [hd_eq]
    exact Nat.mul_left_cancel P.hp_prime.pos hmul
  exact ⟨hd_eq, hp_eq_σq, hs_eq1, hu_eq, h2v2, hcop_qv, hσv2⟩

/-! ### Bloc 2 — Structure fine, borne radicale `12/7` et caractérisation principale -/

private theorem prime_two_mul_add_one_of_sigma_prime {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (hσp : (σ 1 (q ^ (2 * e))).Prime) : (2 * e + 1).Prime := by
  by_contra hnotp
  obtain ⟨d, hd_prime, hd_dvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * e + 1 ≠ 1)
  have hd_lt : d < 2 * e + 1 :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) fun h ↦ hnotp (h ▸ hd_prime)
  rcases hd_dvd with ⟨k, hk⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hklt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [mul_zero] at hk; omega
    · rw [mul_one] at hk; omega
  have h1 : 1 + (q - 1) * σ 1 (q ^ (d - 1)) = q ^ d := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq (d - 1)
    rwa [Nat.sub_add_cancel hd_prime.one_le] at h
  have hqd_sub : q ^ d - 1 = (q - 1) * σ 1 (q ^ (d - 1)) := by omega
  have h2 : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  set S : ℕ := ∑ j ∈ Finset.range k, (q ^ d) ^ j
  have h3 : 1 + (q ^ d - 1) * S = (q ^ d) ^ k := by
    have h := one_add_pred_mul_geom_sum (Nat.one_le_pow d q hq.pos) (k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  rw [hqd_sub, ← pow_mul, ← hk] at h3
  have hmul : σ 1 (q ^ (2 * e)) = σ 1 (q ^ (d - 1)) * S := by
    have hq_sub_pos : 0 < q - 1 := by have := hq.two_le; omega
    have hmul' : (q - 1) * σ 1 (q ^ (2 * e)) = (q - 1) * (σ 1 (q ^ (d - 1)) * S) := by
      have heq : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = 1 + (q - 1) * (σ 1 (q ^ (d - 1)) * S) := by
        rw [h2, ← h3]
        ring
      omega
    exact Nat.mul_left_cancel hq_sub_pos hmul'
  have hσd_gt1 : 1 < σ 1 (q ^ (d - 1)) := by
    rw [sigma_one_prime_pow hq, Nat.sub_add_cancel hd_prime.one_le]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      have := hd_prime.two_le
      omega
    have hle : ∑ i ∈ ({0, 1} : Finset ℕ), q ^ i ≤ ∑ i ∈ Finset.range d, q ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
    have := hq.two_le
    omega
  have hS_gt1 : 1 < S := by
    dsimp only [S]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    have hle : ∑ j ∈ ({0, 1} : Finset ℕ), (q ^ d) ^ j ≤ ∑ j ∈ Finset.range k, (q ^ d) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
    have hqd_ge2 : 2 ≤ q ^ d := le_trans hq.two_le (by
      calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hd_prime.one_le)
    omega
  rcases hσp.eq_one_or_self_of_dvd _ ⟨S, hmul⟩ with h1' | hself
  · omega
  · rw [hself] at hmul
    have hS1 : S = 1 :=
      (Nat.mul_left_cancel hσp.pos (by rw [mul_one, ← hmul])).symm
    omega

private theorem even_sum_iff_even_card_of_odd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hodd : ∀ x ∈ s, Odd (f x)) :
    Even (∑ x ∈ s, f x) ↔ Even s.card := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.card_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : Odd (f a) := hodd a (Finset.mem_insert_self a s)
    have hih := ih fun x hx ↦ hodd x (Finset.mem_insert_of_mem hx)
    rw [Nat.even_add, Nat.even_add_one, hih]
    have hnot : ¬ Even (f a) := Nat.not_even_iff_odd.mpr hfa
    tauto

private theorem sigma_v_sq_components_and_bounds {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q)))
    (hs1 : P.s = 1) (hu_eq : P.u = q ^ P.m.factorization q)
    (h2v2 : 2 * P.v ^ 2 = P.p + 1) (hcop_qv : Nat.Coprime q P.v)
    (hσv2 : σ 1 (P.v ^ 2) = q ^ (2 * P.m.factorization q)) :
    7 ≤ q ∧
    (∀ r ∈ P.v.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c) ∧
    Even (omega P.v) ∧
    4 ≤ omega P.v ∧
    6 ≤ omega n ∧
    2 ≤ P.m.factorization q := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_nb hodd P hq_mem
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have he1 : 1 ≤ e :=
    (hq_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hv_gt1 : 1 < P.v := by
    by_contra hvle
    have hv1 : P.v = 1 := by have := P.hv_pos; omega
    rw [hv1] at h2v2
    omega
  have hv_ne : P.v.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hv_gt1
  have hr_props : ∀ r ∈ P.v.primeFactors,
      r.Prime ∧ Odd r ∧ 3 ≤ r ∧ 1 ≤ P.v.factorization r := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_n : r ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have hr_dvd_m : r ∣ P.m := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _
      exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide)) _
    have hr_odd : Odd r := odd_of_dvd_odd_nb hodd hr_dvd_n
    have hr3 : 3 ≤ r := by
      have := hr_prime.two_le
      have := Nat.odd_iff.mp hr_odd
      omega
    have hf1 : 1 ≤ P.v.factorization r :=
      (hr_prime.dvd_iff_one_le_factorization P.hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    exact ⟨hr_prime, hr_odd, hr3, hf1⟩
  have hσv2_prod :
      ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)) = q ^ (2 * e) := by
    have hv20 : P.v ^ 2 ≠ 0 := pow_ne_zero 2 P.hv_pos.ne'
    rw [← hσv2, sigma_one_eq_prod_primeFactors hv20, Nat.primeFactors_pow P.v (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hcomp_pow : ∀ r ∈ P.v.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c := by
    intro r hr
    obtain ⟨hr_prime, _, hr3, hf1⟩ := hr_props r hr
    have hdvd : σ 1 (r ^ (2 * P.v.factorization r)) ∣ q ^ (2 * e) := by
      rw [← hσv2_prod]
      exact Finset.dvd_prod_of_mem _ hr
    obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvd
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      rw [hcz, pow_zero] at hc
      have hlt : r ^ (2 * P.v.factorization r) < σ 1 (r ^ (2 * P.v.factorization r)) := by
        rw [sigma_one_prime_pow hr_prime, Finset.sum_range_succ]
        have hpos : 0 < ∑ i ∈ Finset.range (2 * P.v.factorization r), r ^ i :=
          Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
        omega
      have hge1 : 1 ≤ r ^ (2 * P.v.factorization r) := Nat.one_le_pow _ r hr_prime.pos
      omega
    exact ⟨c, hc1, hc⟩
  have hq7 : 7 ≤ q := by
    obtain ⟨r, hr⟩ := hv_ne
    obtain ⟨hr_prime, hr_odd, _, hf1⟩ := hr_props r hr
    obtain ⟨c, _, hc⟩ := hcomp_pow r hr
    set d : ℕ := 2 * P.v.factorization r + 1
    have hd3 : 3 ≤ d := by omega
    obtain ⟨w, hw_prime, hw_dvd_phi, hw_mod⟩ := zsigmondy_primitive_divisor r d hr_prime hr_odd hd3
    have hphi_dvd : (Polynomial.cyclotomic d ℤ).eval (r : ℤ) ∣ ((q ^ c : ℕ) : ℤ) := by
      rw [← hc, cyclotomic_sigma_factorization r (2 * P.v.factorization r) hr_prime]
      refine Finset.dvd_prod_of_mem _ ?_
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨by omega, dvd_rfl, by omega⟩
    have hw_dvd_qc : w ∣ q ^ c := Int.natCast_dvd_natCast.mp (dvd_trans hw_dvd_phi hphi_dvd)
    have hw_eq_q : w = q :=
      (Nat.prime_dvd_prime_iff_eq hw_prime hq_prime).mp (hw_prime.dvd_of_dvd_pow hw_dvd_qc)
    rw [hw_eq_q] at hw_mod
    set m : ℕ := q / d
    have hdiv_add : d * m + 1 = q := by
      have h := Nat.div_add_mod q d
      rwa [hw_mod] at h
    have hm_ne0 : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add] at hdiv_add
      exact hq_prime.ne_one hdiv_add.symm
    have hm_even : m % 2 = 0 := by
      have hq_m2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
      have hd_m2 : d % 2 = 1 := by omega
      have hprod_m2 : (d * m) % 2 = 0 := by omega
      rw [Nat.mul_mod, hd_m2, one_mul] at hprod_m2
      omega
    rcases Nat.dvd_of_mod_eq_zero hm_even with ⟨j, hj⟩
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ hm_ne0 (by rw [hj, hj0, mul_zero])
    have hm_ge2 : 2 ≤ m := by omega
    have hmul : 3 * 2 ≤ d * m := Nat.mul_le_mul hd3 hm_ge2
    omega
  have hcomp_odd : ∀ r ∈ P.v.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c := by
    intro r hr
    obtain ⟨hr_prime, hr_odd, hr3, hf1⟩ := hr_props r hr
    obtain ⟨c, hc1, hc⟩ := hcomp_pow r hr
    refine ⟨c, hc1, ?_, hc⟩
    by_contra hnot_odd
    rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨t, ht⟩
    have hc2t : c = 2 * t := by omega
    have hsq : σ 1 (r ^ (2 * P.v.factorization r)) = (q ^ t) ^ 2 := by
      rw [hc, hc2t, mul_comm 2 t, pow_mul]
    by_cases hr5 : 5 ≤ r
    · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_prime hr5
        ⟨P.v.factorization r, rfl⟩ (by omega : 3 ≤ 2 * P.v.factorization r + 1)
        (by simpa only [Nat.add_sub_cancel] using hsq)
    · have hr_eq3 : r = 3 := by
        have := Nat.odd_iff.mp hr_odd
        omega
      rw [hr_eq3] at hsq hf1
      rcases sq_sigma_three_pow_even_iff.mp hsq with ⟨hf0, _⟩ | ⟨_, hqt11⟩
      · omega
      · have ht1 : 1 ≤ t := by omega
        have hq_dvd_11 : q ∣ 11 := by
          rw [← hqt11]
          exact dvd_pow_self q (by omega)
        have hq_eq11 : q = 11 :=
          (Nat.prime_dvd_prime_iff_eq hq_prime (by decide : Nat.Prime 11)).mp hq_dvd_11
        have h3_dvd_v : 3 ∣ P.v := hr_eq3 ▸ Nat.dvd_of_mem_primeFactors hr
        have hgeom11 : 1 + 10 * P.p = 11 ^ (2 * e + 1) := by
          rw [hp_eq, hq_eq11]
          exact one_add_pred_mul_sigma_one_prime_pow (by decide : Nat.Prime 11) (2 * e)
        have h3_dvd_pow : 3 ∣ 11 ^ (2 * e + 1) := by
          have hid : 11 ^ (2 * e + 1) = 2 * P.v ^ 2 + 3 * (3 * P.p) := by
            rw [h2v2, ← hgeom11]
            ring
          rw [hid]
          exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h3_dvd_v (by decide)) 2) (dvd_mul_right 3 _)
        have h3_dvd_11 : 3 ∣ 11 := Nat.prime_three.dvd_of_dvd_pow h3_dvd_pow
        exact absurd h3_dvd_11 (by decide)
  have hsum_eq :
      ∑ r ∈ P.v.primeFactors, (σ 1 (r ^ (2 * P.v.factorization r))).factorization q = 2 * e := by
    have hprod_fact :
        (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r))).factorization q =
          (q ^ (2 * e)).factorization q := congrArg (fun x ↦ x.factorization q) hσv2_prod
    rw [Nat.factorization_prod_apply (fun r hr ↦ (sigma_prime_pow_pos_nb (hr_props r hr).1 _).ne'),
      hq_prime.factorization_pow, Finsupp.single_eq_same] at hprod_fact
    exact hprod_fact
  have hsummand_props : ∀ r ∈ P.v.primeFactors,
      1 ≤ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q ∧
      Odd ((σ 1 (r ^ (2 * P.v.factorization r))).factorization q) := by
    intro r hr
    obtain ⟨c, hc1, hc_odd, hc_eq⟩ := hcomp_odd r hr
    rw [hc_eq, hq_prime.factorization_pow, Finsupp.single_eq_same]
    exact ⟨hc1, hc_odd⟩
  have hωv_even : Even (omega P.v) := by
    unfold omega
    rw [← even_sum_iff_even_card_of_odd P.v.primeFactors _ (fun r hr ↦ (hsummand_props r hr).2),
      hsum_eq]
    exact even_two_mul e
  have hωv_le_2e : omega P.v ≤ 2 * e := by
    unfold omega
    rw [Finset.card_eq_sum_ones, ← hsum_eq]
    exact Finset.sum_le_sum fun r hr ↦ (hsummand_props r hr).1
  have hωn_eq : omega n = omega P.v + 2 := by
    have hm_eq : P.m = q ^ e * P.v := by
      dsimp only [OddPerfectParams.m]
      rw [hs1, hu_eq, one_mul]
    have hmpf : P.m.primeFactors = insert q P.v.primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero e hq_prime.ne_zero) P.hv_pos.ne',
        Nat.primeFactors_prime_pow (by omega : e ≠ 0) hq_prime, Finset.singleton_union]
    have hq_not_v : q ∉ P.v.primeFactors := fun hqv ↦
      (hq_prime.coprime_iff_not_dvd.mp hcop_qv) (Nat.dvd_of_mem_primeFactors hqv)
    have hωm : omega P.m = omega P.v + 1 := by
      unfold omega
      rw [hmpf, Finset.card_insert_of_notMem hq_not_v]
    have hωn_m := (omega_and_radical_eq_of_params n P).2.2.1
    omega
  have hωn_ge5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hωv_ge4 : 4 ≤ omega P.v := by
    rcases hωv_even with ⟨k, hk⟩
    omega
  have hωn_ge6 : 6 ≤ omega n := by omega
  have he2 : 2 ≤ e := by omega
  exact ⟨hq7, hcomp_odd, hωv_even, hωv_ge4, hωn_ge6, he2⟩

private theorem narrow_band_radical_pow_twelve_lt_four_pow_seven {n q : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (hq7 : 7 ≤ q) (he2 : 2 ≤ P.m.factorization q)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q)))
    (hs1 : P.s = 1) (hu_eq : P.u = q ^ P.m.factorization q)
    (h2v2 : 2 * P.v ^ 2 = P.p + 1) (hcop_qv : Nat.Coprime q P.v) :
    (radical n) ^ 12 < 4 * n ^ 7 ∧ 8 * (radical n) ^ 12 < 81 * n ^ 7 := by
  set e : ℕ := P.m.factorization q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm_eq : P.m = q ^ e * P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs1, hu_eq, one_mul]
  have hn_eq : n = P.p * q ^ (2 * e) * P.v ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * q ^ (2 * e) * P.v ^ 2
    rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2, mul_assoc]
  have hrad_le : radical n ≤ P.p * q * P.v := by
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hmpf : P.m.primeFactors = insert q P.v.primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero e hq_prime.ne_zero) P.hv_pos.ne',
        Nat.primeFactors_prime_pow (by omega : e ≠ 0) hq_prime, Finset.singleton_union]
    have hq_not_v : q ∉ P.v.primeFactors := fun hqv ↦
      (hq_prime.coprime_iff_not_dvd.mp hcop_qv) (Nat.dvd_of_mem_primeFactors hqv)
    have hrad_m : radical P.m = q * radical P.v := by
      unfold radical
      rw [hmpf, Finset.prod_insert hq_not_v]
    have hrad_v_le : radical P.v ≤ P.v :=
      Nat.le_of_dvd P.hv_pos (radical_dvd_self P.hv_pos.ne').1
    rw [hrad_n, hrad_m, ← mul_assoc]
    exact Nat.mul_le_mul_left (P.p * q) hrad_v_le
  have h6p_lt : 6 * P.p < 7 * q ^ (2 * e) := by
    rw [hp_eq]
    have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
    have hle : 6 * q ≤ 7 * (q - 1) := by omega
    have hmul : (q - 1) * (6 * σ 1 (q ^ (2 * e))) < (q - 1) * (7 * q ^ (2 * e)) := by
      calc
        (q - 1) * (6 * σ 1 (q ^ (2 * e))) = 6 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ < 6 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (6 * q) * q ^ (2 * e) := by ring
        _ ≤ (7 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
        _ = (q - 1) * (7 * q ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp4_lt : P.p ^ 4 < 2 * q ^ (8 * e) := by
    have hpow4 : (6 * P.p) ^ 4 < (7 * q ^ (2 * e)) ^ 4 := Nat.pow_lt_pow_left h6p_lt (by decide)
    have h1296 : 1296 * P.p ^ 4 < 1296 * (2 * q ^ (8 * e)) := by
      have hcoef : 2401 ≤ 2592 := by decide
      calc
        1296 * P.p ^ 4 = (6 * P.p) ^ 4 := by ring
        _ < (7 * q ^ (2 * e)) ^ 4 := hpow4
        _ = 2401 * q ^ (8 * e) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2592 * q ^ (8 * e) := Nat.mul_le_mul_right _ hcoef
        _ = 1296 * (2 * q ^ (8 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1296
  have hp4_q12_lt : P.p ^ 4 * q ^ 12 < 2 * q ^ (14 * e) := by
    have hexp : q ^ (8 * e + 12) ≤ q ^ (14 * e) :=
      Nat.pow_le_pow_right hq_prime.pos (by omega)
    calc
      P.p ^ 4 * q ^ 12 < (2 * q ^ (8 * e)) * q ^ 12 :=
          Nat.mul_lt_mul_of_pos_right hp4_lt (pow_pos hq_prime.pos 12)
      _ = 2 * (q ^ (8 * e) * q ^ 12) := by ring
      _ = 2 * q ^ (8 * e + 12) := by rw [← pow_add]
      _ ≤ 2 * q ^ (14 * e) := Nat.mul_le_mul_left 2 hexp
  have hp5_q12_lt : P.p ^ 5 * q ^ 12 < 4 * q ^ (14 * e) * P.v ^ 2 := by
    have hp_lt_2v2 : P.p < 2 * P.v ^ 2 := by omega
    have hmul2 : 2 * (P.p ^ 5 * q ^ 12) < 2 * (4 * q ^ (14 * e) * P.v ^ 2) := by
      calc
        2 * (P.p ^ 5 * q ^ 12) = (2 * P.p) * (P.p ^ 4 * q ^ 12) := by ring
        _ < (2 * P.p) * (2 * q ^ (14 * e)) :=
            Nat.mul_lt_mul_of_pos_left hp4_q12_lt (Nat.mul_pos (by decide) P.hp_prime.pos)
        _ = (4 * q ^ (14 * e)) * P.p := by ring
        _ < (4 * q ^ (14 * e)) * (2 * P.v ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hp_lt_2v2 (Nat.mul_pos (by decide) (pow_pos hq_prime.pos _))
        _ = 2 * (4 * q ^ (14 * e) * P.v ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul2
  have hmain : (radical n) ^ 12 < 4 * n ^ 7 := by
    have hrad12 : (radical n) ^ 12 ≤ (P.p * q * P.v) ^ 12 := Nat.pow_le_pow_left hrad_le 12
    have hpow_pos : 0 < P.p ^ 7 * P.v ^ 12 :=
      Nat.mul_pos (pow_pos P.hp_prime.pos 7) (pow_pos P.hv_pos 12)
    have hstrict : (P.p * q * P.v) ^ 12 < 4 * n ^ 7 := by
      calc
        (P.p * q * P.v) ^ 12 = (P.p ^ 5 * q ^ 12) * (P.p ^ 7 * P.v ^ 12) := by ring
        _ < (4 * q ^ (14 * e) * P.v ^ 2) * (P.p ^ 7 * P.v ^ 12) :=
            Nat.mul_lt_mul_of_pos_right hp5_q12_lt hpow_pos
        _ = 4 * (P.p ^ 7 * (q ^ (2 * e)) ^ 7 * (P.v ^ 2) ^ 7) := by
            rw [← pow_mul q (2 * e) 7]
            have h14 : 2 * e * 7 = 14 * e := by ring
            rw [h14]
            ring
        _ = 4 * (P.p * q ^ (2 * e) * P.v ^ 2) ^ 7 := by ring
        _ = 4 * n ^ 7 := by rw [← hn_eq]
    exact lt_of_le_of_lt hrad12 hstrict
  have h81 : 8 * (radical n) ^ 12 < 81 * n ^ 7 := by
    calc
      8 * (radical n) ^ 12 < 8 * (4 * n ^ 7) := Nat.mul_lt_mul_of_pos_left hmain (by decide)
      _ = 32 * n ^ 7 := by ring
      _ ≤ 81 * n ^ 7 := Nat.mul_le_mul_right _ (by decide)
  exact ⟨hmain, h81⟩

/-- **[Bloc 2 — Théorème principal (Caractérisation complète de la bande étroite de Dris)]** :
Tout nombre parfait impair vérifiant `P.α = 1` et `P.m < P.p` satisfait `P.s = 1`, `P.v < P.u < 2 * P.v`,
`Even (omega P.v)`, `4 ≤ omega P.v`, `6 ≤ omega n`, `(radical n) ^ 12 < 4 * n ^ 7`, et possède un
premier générateur `q ∈ P.m.primeFactors` (`7 ≤ q`, `2 ≤ e`, `(2 * e + 1).Prime`) tel que
`P.u = q ^ e`, `P.index = q ^ (2 * e)`, `P.p = σ 1 (q ^ (2 * e))`, `2 * P.v ^ 2 = P.p + 1`,
`Nat.Coprime q P.v`, `σ 1 (P.v ^ 2) = q ^ (2 * e)` et toutes les composantes primaires de
`σ 1 (P.v ^ 2)` sont des puissances impaires de `q`. -/
theorem dris_narrow_band_characterization
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    P.s = 1 ∧ P.v < P.u ∧ P.u < 2 * P.v ∧
    Even (omega P.v) ∧ 4 ≤ omega P.v ∧ 6 ≤ omega n ∧
    (radical n) ^ 12 < 4 * n ^ 7 ∧ 8 * (radical n) ^ 12 < 81 * n ^ 7 ∧
    ∃ q ∈ P.m.primeFactors,
      7 ≤ q ∧ 2 ≤ P.m.factorization q ∧ (2 * P.m.factorization q + 1).Prime ∧
      P.u = q ^ P.m.factorization q ∧ P.index = q ^ (2 * P.m.factorization q) ∧
      P.p = σ 1 (q ^ (2 * P.m.factorization q)) ∧ 2 * P.v ^ 2 = P.p + 1 ∧
      Nat.Coprime q P.v ∧ σ 1 (P.v ^ 2) = q ^ (2 * P.m.factorization q) ∧
      (∀ r ∈ P.v.primeFactors,
        ∃ c : ℕ, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q ^ c) := by
  have hu2v : P.u < 2 * P.v := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mp hm_lt
  have hvu : P.v < P.u := (alpha_one_dris_window_unconditional n hodd hperf P hα1).1
  obtain ⟨q, hq_mem, hp_dvd_σq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  obtain ⟨hd_eq, hp_eq, hs1, hu_eq, h2v2, hcop_qv, hσv2⟩ :=
    generator_exact_index_and_euler_prime hodd P hα1 hu2v hq_mem hp_dvd_σq
  obtain ⟨hq7, hcomp_odd, hωv_even, hωv_ge4, hωn_ge6, he2⟩ :=
    sigma_v_sq_components_and_bounds hodd hperf P hq_mem hp_eq hs1 hu_eq h2v2 hcop_qv hσv2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have h2e1_prime : (2 * P.m.factorization q + 1).Prime :=
    prime_two_mul_add_one_of_sigma_prime hq_prime (by omega) (hp_eq ▸ P.hp_prime)
  obtain ⟨hrad12, hrad81⟩ := narrow_band_radical_pow_twelve_lt_four_pow_seven P hα1 hq_mem hq7 he2
    hp_eq hs1 hu_eq h2v2 hcop_qv
  exact ⟨hs1, hvu, hu2v, hωv_even, hωv_ge4, hωn_ge6, hrad12, hrad81,
    q, hq_mem, hq7, he2, h2e1_prime, hu_eq, hd_eq, hp_eq, h2v2, hcop_qv, hσv2, hcomp_odd⟩

/-! ### Bloc 3 — Corollaires inconditionnels `P.p < P.m` et test anti-*spoof* -/

/-- **[Bloc 3 — Corollaire 1]** Pour tout nombre parfait impair avec `5 ≤ P.α`, la borne de Dris
inconditionnelle (`3 * p ^ α < 2 * m ^ 2`) entraîne `P.p ^ ((P.α - 1) / 2) < P.m`,
`P.p ^ 2 < P.m` et `P.p < P.m`. -/
theorem euler_prime_lt_m_of_alpha_ge_five (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    P.p ^ ((P.α - 1) / 2) < P.m ∧ P.p ^ 2 < P.m ∧ P.p < P.m := by
  have h3p : 3 * P.p ^ P.α < 2 * P.m ^ 2 := dris_two_thirds_bound n hodd hperf P
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  set k : ℕ := (P.α - 1) / 2
  have hk2 : 2 ≤ k := by have := P.hα4; omega
  have hα_eq : P.α = 2 * k + 1 := by have := P.hα4; omega
  have hpow_eq : P.p * (P.p ^ k) ^ 2 = P.p ^ P.α := by
    rw [hα_eq, pow_succ' P.p (2 * k), mul_comm 2 k, pow_mul]
  have hsq_lt : (P.p ^ k) ^ 2 < P.m ^ 2 := by
    have h2_lt : 2 * (P.p ^ k) ^ 2 < 2 * P.m ^ 2 := by
      have h15 : 2 * (P.p ^ k) ^ 2 ≤ 3 * (5 * (P.p ^ k) ^ 2) := by omega
      calc
        2 * (P.p ^ k) ^ 2 ≤ 3 * (5 * (P.p ^ k) ^ 2) := h15
        _ ≤ 3 * (P.p * (P.p ^ k) ^ 2) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hp5)
        _ = 3 * P.p ^ P.α := by rw [hpow_eq]
        _ < 2 * P.m ^ 2 := h3p
    exact Nat.lt_of_mul_lt_mul_left h2_lt
  have hpk_lt : P.p ^ k < P.m := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
  have hp2_lt : P.p ^ 2 < P.m :=
    lt_of_le_of_lt (Nat.pow_le_pow_right P.hp_prime.pos hk2) hpk_lt
  have hp_lt : P.p < P.m := by
    have h1 : P.p ≤ P.p ^ 2 := by
      calc
        P.p = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ 2 := Nat.pow_le_pow_right P.hp_prime.pos (by decide)
    exact lt_of_le_of_lt h1 hp2_lt
  exact ⟨hpk_lt, hp2_lt, hp_lt⟩

/-- **[Bloc 3 — Corollaire 2]** Dès que `5 ≤ P.α` ou `P.s ≠ 1`, on a inconditionnellement
`P.p < P.m`. -/
theorem euler_prime_lt_m_of_alpha_ge_five_or_s_ne_one (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (h : 5 ≤ P.α ∨ P.s ≠ 1) :
    P.p < P.m := by
  rcases h with hα5 | hs_ne1
  · exact (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.2
  · have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hcases with hα1 | hα5
    · by_contra hle
      have hne : P.p ≠ P.m := by
        have := euler_power_ne_square_root n P
        rwa [hα1, pow_one] at this
      have hm_lt : P.m < P.p := by omega
      have hs1 : P.s = 1 := (dris_narrow_band_characterization n hodd hperf P hα1 hm_lt).1
      exact hs_ne1 hs1
    · exact (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.2

/-- **[Bloc 3 — Corollaire 3]** La condition `P.m < P.p` force inconditionnellement
`P.α = 1` et `P.s = 1`. -/
theorem small_m_forces_alpha_one_and_s_eq_one (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hm_lt : P.m < P.p) :
    P.α = 1 ∧ P.s = 1 := by
  have hα1 : P.α = 1 := by
    by_contra hne1
    have hα5 : 5 ≤ P.α := by have := P.hα4; omega
    have hp_lt : P.p < P.m := (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.2
    omega
  have hs1 : P.s = 1 := (dris_narrow_band_characterization n hodd hperf P hα1 hm_lt).1
  exact ⟨hα1, hs1⟩


end Strategy.Proofs
