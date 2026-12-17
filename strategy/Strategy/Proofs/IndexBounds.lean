module

public import Strategy.Proofs.DrisNarrowBandABC
import Mathlib.Tactic.NormNum.Prime

/-!
# Bornes inconditionnelles sur l'indice `d`, minoration de `m` et degrés entrants dans `G(N)`

Démontre intégralement en Lean 4 (100 % sur `ℕ` / `ZMod`, **zéro `ℝ`**, zéro `sorry`, zéro `axiom`)
les trois volets suivants :

1. **Bloc 1 — Théorème de Chen–Chen (2012) pour tous `α`** :
   - `alpha_one_index_not_squarefree` (`α = 1 → ¬ Squarefree P.index`) ;
   - `index_not_prime` (`¬ P.index.Prime`, couplant le cas `α = 1` et une descente de
     Nagell–Ljunggren dans `ZMod r` pour `5 ≤ α`) ;
   - `index_ne_prime_sq` (`P.index ≠ q ^ 2` pour tout premier `q`) ;
   - `fifteen_le_index` (`15 ≤ P.index`, borne inconditionnelle de Chen–Chen) ;
   - `fifteen_mul_euler_pow_lt_two_mul_m_sq` (`15 * P.p ^ P.α < 2 * P.m ^ 2`).
2. **Bloc 2 — Régime `α = 1` & minoration de `m`** :
   - `alpha_one_index_ne_prime_pow_odd` (`P.index ≠ q ^ (2 * b + 1)` pour `α = 1`) ;
   - `alpha_one_n_lt_two_mul_index_cube` (`4 * n < 5 * P.index ^ 3` et `n < 2 * P.index ^ 3`) ;
   - `m_ge_6435` (`6435 ≤ P.m`, couplant Sylvester `ω(n) ≥ 5`, `105 ∤ n` et Steuerwald) ;
   - `alpha_one_index_ge_7431` (`7431 ≤ P.index` et `7431 * P.p < 2 * P.m ^ 2` pour `α = 1`).
3. **Bloc 3 — Axe 5.1 : contrôle des degrés entrants dans `G(N)` pour tous `α`** :
   - `primeFactorInDegreeFromM_le_factorization_sigma_m` ;
   - `primeFactorInDegreeFromM_euler_prime_bounds` (`1 ≤ inDeg_m(p) ≤ α`) ;
   - `alpha_one_primeFactorInDegreeFromM_euler_prime` (`α = 1 → inDeg_m(p) = 1`) ;
   - `primeFactorInDegreeFromM_le_index_factorization` (`inDeg_m(r) ≤ v_r(d)` et
     `1 ≤ inDeg_m(r) ↔ r ∣ d` pour `r ≠ p`) ;
   - `prod_primeFactorInDegreeFromM_dvd_index` (`∏_{r ∣ m} r ^ inDeg_m(r) ∣ d`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés communs -/

private theorem odd_of_dvd_odd_ib {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem m_pos_ib {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_ib {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_odd {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_ib hodd hd_dvd_n

private theorem euler_prime_not_dvd_index_ib {n : ℕ} (P : OddPerfectParams n) :
    ¬ (P.p ∣ P.index) := by
  intro hpd
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hp_dvd_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow (dvd_trans hpd hd_dvd_m2)
  exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)

private theorem sigma_m_sq_eq_pow_mul_index_ib {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
  have h := P.hsigma_m
  change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
  rw [h]
  dsimp only [OddPerfectParams.index]
  ring

private theorem two_mul_m_sq_eq_index_mul_sigma_p_ib {n : ℕ} (P : OddPerfectParams n) :
    2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
  rw [P.hsigma_p]
  dsimp only [OddPerfectParams.m, OddPerfectParams.index]
  ring

private theorem sigma_m_sq_eq_prod_components_ib {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_ib P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem prime_pow_lt_sigma_ib {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_pos_ib {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_mod_self_ib {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    σ 1 (q ^ e) % q = 1 := by
  rw [sigma_one_prime_pow hq]
  have hsplit : e + 1 = (e - 1) + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ', pow_zero]
  have hdvd : q ∣ ∑ i ∈ Finset.range (e - 1 + 1), q ^ (i + 1) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [pow_succ']
    exact dvd_mul_right q _
  rcases hdvd with ⟨c, hc⟩
  rw [hc, add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hq.one_lt

private theorem prime_dvd_finset_prod_ib {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem add_one_dvd_pow_add_one_of_odd {p k : ℕ} (hk : Odd k) :
    p + 1 ∣ p ^ k + 1 := by
  rcases hk with ⟨j, rfl⟩
  cases p with
  | zero => exact one_dvd _
  | succ q =>
    induction j with
    | zero =>
      rw [mul_zero, zero_add, pow_one]
    | succ j ih =>
      have hid : (q + 1) ^ (2 * (j + 1) + 1) + 1 =
          (q + 1 + 1) * ((q + 1) ^ (2 * j + 1) * q) + ((q + 1) ^ (2 * j + 1) + 1) := by
        have hpow : (q + 1) ^ (2 * (j + 1) + 1) = (q + 1) ^ (2 * j + 1) * (q + 1) ^ 2 := by
          rw [← pow_add]
          congr 1
        rw [hpow]
        ring
      rw [hid]
      exact dvd_add (dvd_mul_right _ _) ih

private theorem even_factorization_left_of_coprime_mul_eq_sq {A B v : ℕ}
    (hcop : Nat.Coprime A B) (hposA : 0 < A) (hposB : 0 < B) (hmul : A * B = v ^ 2) (q : ℕ) :
    Even (A.factorization q) := by
  by_cases hqA : A.factorization q = 0
  · rw [hqA]; exact ⟨0, rfl⟩
  · have hq_prime : q.Prime := by
      by_contra hnp
      exact hqA (Nat.factorization_eq_zero_of_not_prime A hnp)
    have hq_dvd_A : q ∣ A := (hq_prime.dvd_iff_one_le_factorization hposA.ne').mpr (by omega)
    have hq_ndvd_B : ¬ (q ∣ B) := fun hqB ↦
      hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hq_dvd_A hqB)
    have hqB : B.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_ndvd_B
    have hsum : A.factorization q + B.factorization q = 2 * v.factorization q := by
      have h1 : (A * B).factorization q = (v ^ 2).factorization q := by rw [hmul]
      rw [Nat.factorization_mul hposA.ne' hposB.ne', add_apply, Nat.factorization_pow,
        smul_apply, smul_eq_mul] at h1
      exact h1
    rw [hqB, add_zero] at hsum
    exact ⟨v.factorization q, by omega⟩

private theorem exists_sq_of_coprime_mul_eq_sq_ib {A B v : ℕ}
    (hcop : Nat.Coprime A B) (hposA : 0 < A) (hposB : 0 < B) (hmul : A * B = v ^ 2) :
    ∃ x y : ℕ, A = x ^ 2 ∧ B = y ^ 2 ∧ v = x * y := by
  have hA_even : ∀ q : ℕ, Even (A.factorization q) :=
    even_factorization_left_of_coprime_mul_eq_sq hcop hposA hposB hmul
  have hB_even : ∀ q : ℕ, Even (B.factorization q) :=
    even_factorization_left_of_coprime_mul_eq_sq hcop.symm hposB hposA (mul_comm B A ▸ hmul)
  let x : ℕ := ∏ q ∈ A.primeFactors, q ^ (A.factorization q / 2)
  let y : ℕ := ∏ q ∈ B.primeFactors, q ^ (B.factorization q / 2)
  have hx : A = x ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hposA.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [x]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
    congr 1
    rcases hA_even q with ⟨r, hr⟩
    omega
  have hy : B = y ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hposB.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [y]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
    congr 1
    rcases hB_even q with ⟨r, hr⟩
    omega
  have hxy : v = x * y := by
    have hsq : v ^ 2 = (x * y) ^ 2 := by
      calc
        v ^ 2 = A * B := hmul.symm
        _ = x ^ 2 * y ^ 2 := by rw [hx, hy]
        _ = (x * y) ^ 2 := by ring
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  exact ⟨x, y, hx, hy, hxy⟩

private theorem sigma_one_prime_pow_factor_half_ib {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    σ 1 (p ^ (2 * k - 1)) = σ 1 (p ^ (k - 1)) * (p ^ k + 1) := by
  have h1 : 1 + (p - 1) * σ 1 (p ^ (2 * k - 1)) = p ^ (2 * k) := by
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    simpa only [hsub] using one_add_pred_mul_sigma_one_prime_pow hp (2 * k - 1)
  have h2 : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ k := by
    have hsub : k - 1 + 1 = k := by omega
    simpa only [hsub] using one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
  have hpow2k : p ^ (2 * k) = p ^ k * p ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hadd : (p - 1) * σ 1 (p ^ (2 * k - 1)) + (p ^ k + 1) =
      (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + (p ^ k + 1) := by
    calc
      (p - 1) * σ 1 (p ^ (2 * k - 1)) + (p ^ k + 1)
        = (1 + (p - 1) * σ 1 (p ^ (2 * k - 1))) + p ^ k := by ring
      _ = p ^ (2 * k) + p ^ k := by rw [h1]
      _ = p ^ k * (p ^ k + 1) := by rw [hpow2k]; ring
      _ = (1 + (p - 1) * σ 1 (p ^ (k - 1))) * (p ^ k + 1) := by rw [← h2]
      _ = (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + (p ^ k + 1) := by ring
  have hmul : (p - 1) * σ 1 (p ^ (2 * k - 1)) = (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) :=
    Nat.add_right_cancel hadd
  have hp_gt1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  exact Nat.mul_left_cancel hp_gt1 hmul

/-! ### Bloc 1 — Théorème de Chen–Chen (2012) pour tous `α` -/

/-- **[Bloc 1 — Théorème 1]** Pour tout nombre parfait impair avec `P.α = 1`, l'indice `P.index`
n'est jamais sans facteur carré (car `P.u ^ 2 ∣ P.index` et `1 ≤ P.v < P.u`). -/
theorem alpha_one_index_not_squarefree (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) : ¬ Squarefree P.index := by
  intro hsf
  have hu2_dvd : P.u * P.u ∣ P.index := by
    dsimp only [OddPerfectParams.index]
    exact ⟨P.s, by ring⟩
  have hu1 : P.u = 1 := Nat.isUnit_iff.mp (hsf P.u hu2_dvd)
  have hvu : P.v < P.u := (alpha_one_dris_window_unconditional n hodd hperf P hα1).1
  have hv_pos := P.hv_pos
  omega

private theorem not_sigma_even_pow_eq_prime_pow_of_dvd_pow_add_one
    {p r e k b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hr : r.Prime) (hr_odd : Odd r)
    (he : 1 ≤ e) (hr_dvd : r ∣ p ^ k + 1) (hσ_eq : σ 1 (r ^ (2 * e)) = p ^ b) : False := by
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    have := Nat.odd_iff.mp hr_odd
    omega
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hbz : b = 0 := by omega
    rw [hbz, pow_zero] at hσ_eq
    have hlt := prime_pow_lt_sigma_ib hr (by omega : 1 ≤ 2 * e)
    have hge1 := Nat.one_le_pow (2 * e) r hr.pos
    omega
  have hb_even : Even b := by
    by_contra hb_not_ev
    have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb_not_ev
    have : Fact r.Prime := ⟨hr⟩
    have hpk_zmod : (p : ZMod r) ^ k = -1 := by
      have h0 : ((p ^ k + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_dvd
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hpb_zmod : (p : ZMod r) ^ b = 1 := by
      have hmod : p ^ b % r = 1 := by
        rw [← hσ_eq]
        exact sigma_prime_pow_mod_self_ib hr (by omega)
      have hdvd : r ∣ p ^ b - 1 := by
        refine ⟨p ^ b / r, ?_⟩
        have hdiv := Nat.div_add_mod (p ^ b) r
        omega
      have h0 : ((p ^ b - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
      have h1 : 1 ≤ p ^ b := Nat.one_le_pow b p hp.pos
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hneg1_eq1 : (-1 : ZMod r) = 1 := by
      calc
        (-1 : ZMod r) = (-1 : ZMod r) ^ b := hb_odd.neg_one_pow.symm
        _ = ((p : ZMod r) ^ k) ^ b := by rw [hpk_zmod]
        _ = ((p : ZMod r) ^ b) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = (1 : ZMod r) ^ k := by rw [hpb_zmod]
        _ = 1 := one_pow k
    have h2_zero : ((2 : ℕ) : ZMod r) = 0 := by
      calc
        ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 := by norm_num
        _ = 1 + (-1) := by rw [hneg1_eq1]
        _ = 0 := add_neg_cancel 1
    have hr_dvd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2_zero
    have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_dvd2
    omega
  rcases hb_even with ⟨t, ht⟩
  have hb2t : b = 2 * t := by omega
  have ht1 : 1 ≤ t := by omega
  have hsq : σ 1 (r ^ (2 * e)) = (p ^ t) ^ 2 := by
    rw [hσ_eq, hb2t, mul_comm 2 t, pow_mul]
  by_cases hr5 : 5 ≤ r
  · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr hr5 ⟨e, rfl⟩
      (by omega : 3 ≤ 2 * e + 1) (by simpa only [Nat.add_sub_cancel] using hsq)
  · have hr_eq3 : r = 3 := by
      have := Nat.odd_iff.mp hr_odd
      omega
    rw [hr_eq3] at hsq
    rcases sq_sigma_three_pow_even_iff.mp hsq with ⟨he0, _⟩ | ⟨_, hpt11⟩
    · omega
    · have hp_dvd11 : p ∣ 11 := by
        rw [← hpt11]
        exact dvd_pow_self p (by omega)
      have hp_eq11 : p = 11 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp hp_dvd11
      omega

private theorem prime_index_alpha_ge_five_false {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hq : P.index.Prime) : False := by
  set q : ℕ := P.index
  have hq_odd : Odd q := index_odd hodd P
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hu1 : P.u = 1 := by
    have hu2_dvd : P.u * P.u ∣ q := by
      dsimp only [q, OddPerfectParams.index]
      exact ⟨P.s, by ring⟩
    exact Nat.isUnit_iff.mp (hq.squarefree P.u hu2_dvd)
  have hs_eq_q : P.s = q := by
    have hq_def : q = P.s * P.u ^ 2 := rfl
    rw [hu1, one_pow, mul_one] at hq_def
    exact hq_def.symm
  have hm_eq : P.m = q * P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs_eq_q, hu1, mul_one]
  have hσm_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * q := sigma_m_sq_eq_pow_mul_index_ib P
  have hσp_eq : σ 1 (P.p ^ P.α) = 2 * q * P.v ^ 2 := by
    rw [P.hsigma_p, hs_eq_q]
  have hq_ne_p : q ≠ P.p := fun h ↦ euler_prime_not_dvd_index_ib P (h ▸ dvd_rfl)
  set k : ℕ := (P.α + 1) / 2
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk3 : 3 ≤ k := by have := P.hα4; omega
  have hα_eq : P.α = 2 * k - 1 := by have := P.hα4; omega
  have hfac : σ 1 (P.p ^ P.α) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    rw [hα_eq]
    exact sigma_one_prime_pow_factor_half_ib P.hp_prime (by omega)
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  obtain ⟨B, hB_eq⟩ := even_iff_two_dvd.mp hp_odd.pow.add_one
  set A : ℕ := σ 1 (P.p ^ (k - 1))
  have hAB_eq : A * B = q * P.v ^ 2 := by
    have h2 : 2 * (A * B) = 2 * (q * P.v ^ 2) := by
      calc
        2 * (A * B) = A * (2 * B) := by ring
        _ = A * (P.p ^ k + 1) := by rw [← hB_eq]
        _ = σ 1 (P.p ^ P.α) := hfac.symm
        _ = 2 * (q * P.v ^ 2) := by rw [hσp_eq]; ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  have hA_pos : 0 < A := sigma_prime_pow_pos_ib P.hp_prime (k - 1)
  have hB_pos : 0 < B := by
    have hpk_pos : 1 ≤ P.p ^ k := Nat.one_le_pow k P.p P.hp_prime.pos
    omega
  have hA_odd : Odd A := by
    have hk1_ev : Even (k - 1) := by
      rcases hk_odd with ⟨j, hj⟩
      exact ⟨j, by omega⟩
    rw [← Nat.not_even_iff_odd]
    dsimp only [A]
    rw [even_sigma_one_prime_pow_iff P.hp_prime hp_odd]
    exact Nat.not_odd_iff_even.mpr hk1_ev
  have hgeom_A : 1 + (P.p - 1) * A = P.p ^ k := by
    have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have hcop_AB : Nat.Coprime A B := by
    refine Nat.coprime_of_dvd fun r hr hrA hrB ↦ ?_
    have hr_odd : Odd r := odd_of_dvd_odd_ib hA_odd hrA
    have h2B_eq : (P.p - 1) * A + 2 = 2 * B := by omega
    have hr_dvd2 : r ∣ 2 := by
      have hr_rhs : r ∣ (P.p - 1) * A + 2 := by
        rw [h2B_eq]
        exact dvd_mul_of_dvd_right hrB 2
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hrA (P.p - 1))).mp hr_rhs
    have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_dvd2
    rw [hr_eq2] at hr_odd
    exact (Nat.not_odd_iff_even.mpr even_two) hr_odd
  rcases hq.dvd_mul.mp ⟨P.v ^ 2, hAB_eq⟩ with hqA | hqB
  · rcases hqA with ⟨A', hA'⟩
    have hA'_pos : 0 < A' := by
      by_contra h0
      have hA'0 : A' = 0 := by omega
      rw [hA'0, mul_zero] at hA'
      omega
    have hA'B_eq : A' * B = P.v ^ 2 := by
      have hmul : q * (A' * B) = q * P.v ^ 2 := by
        calc
          q * (A' * B) = (q * A') * B := by ring
          _ = A * B := by rw [← hA']
          _ = q * P.v ^ 2 := hAB_eq
      exact Nat.mul_left_cancel hq.pos hmul
    have hcop_A'B : Nat.Coprime A' B := hcop_AB.coprime_dvd_left ⟨q, by rw [hA', mul_comm]⟩
    obtain ⟨x, y, hx, hy, hv_xy⟩ :=
      exists_sq_of_coprime_mul_eq_sq_ib hcop_A'B hA'_pos hB_pos hA'B_eq
    have hx_pos : 0 < x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      rw [hx0, zero_pow (by decide)] at hx
      omega
    have hpk_ge5 : 5 ≤ P.p ^ k := by
      calc
        5 ≤ P.p := hp5
        _ = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
    have h2y2 : P.p ^ k + 1 = 2 * y ^ 2 := by rw [hB_eq, hy]
    have hy_ge2 : 2 ≤ y := by
      by_contra hlt
      have hy1 : y ≤ 1 := by omega
      have hsq1 : y ^ 2 ≤ 1 := by
        rw [sq]
        exact Nat.mul_le_mul hy1 hy1
      omega
    have hy_pos : 0 < y := by omega
    have hm_split : P.m = (q * x) * y := by
      rw [hm_eq, hv_xy]
      ring
    have hcop_qxy : Nat.Coprime (q * x) y := by
      have h1 : q * x ∣ A := ⟨x, by rw [hA', hx]; ring⟩
      have h2 : y ∣ B := ⟨y, by rw [hy, sq]⟩
      exact (hcop_AB.coprime_dvd_left h1).coprime_dvd_right h2
    have hq_dvd_comp : ∀ r ∈ y.primeFactors, q ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd_y : r ∣ y := Nat.dvd_of_mem_primeFactors hr
      have hr_dvd_m : r ∣ P.m := by
        rw [hm_split]
        exact dvd_mul_of_dvd_right hr_dvd_y (q * x)
      have hr_mem_m : r ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, (m_pos_ib P).ne'⟩
      have hr_odd : Odd r := by
        have hr_dvd_n : r ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide)) _
        exact odd_of_dvd_odd_ib hodd hr_dvd_n
      have he_r1 : 1 ≤ P.m.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization (m_pos_ib P).ne').mp hr_dvd_m
      by_contra hq_ndvd
      have hσr_dvd : σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.p ^ P.α * q := by
        rw [← hσm_eq, sigma_m_sq_eq_prod_components_ib P]
        exact Finset.dvd_prod_of_mem _ hr_mem_m
      have hcop_σq : Nat.Coprime (σ 1 (r ^ (2 * P.m.factorization r))) q :=
        (hq.coprime_iff_not_dvd.mpr hq_ndvd).symm
      have hσr_dvd_pα : σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.p ^ P.α :=
        hcop_σq.dvd_of_dvd_mul_right hσr_dvd
      obtain ⟨b, _, hb_eq⟩ := (Nat.dvd_prime_pow P.hp_prime).mp hσr_dvd_pα
      have hr_dvd_pk1 : r ∣ P.p ^ k + 1 := by
        rw [h2y2]
        exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_y (by decide)) 2
      exact not_sigma_even_pow_eq_prime_pow_of_dvd_pow_add_one P.hp_prime P.hp4 hr_prime hr_odd
        he_r1 hr_dvd_pk1 hb_eq
    obtain ⟨r₀, hr₀_mem⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < y)
    have hr₀_prime : r₀.Prime := Nat.prime_of_mem_primeFactors hr₀_mem
    have hy_pf_eq : y.primeFactors = {r₀} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hne
        have hr_mem_m : r ∈ P.m.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, ?_, (m_pos_ib P).ne'⟩
          rw [hm_split]
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) (q * x)
        have hr₀_mem_m : r₀ ∈ P.m.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨hr₀_prime, ?_, (m_pos_ib P).ne'⟩
          rw [hm_split]
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr₀_mem) (q * x)
        have hsub : ({r, r₀} : Finset ℕ) ⊆ P.m.primeFactors := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hpair_dvd :
            σ 1 (r ^ (2 * P.m.factorization r)) * σ 1 (r₀ ^ (2 * P.m.factorization r₀)) ∣
              P.p ^ P.α * q := by
          have hpair :
              ∏ z ∈ ({r, r₀} : Finset ℕ), σ 1 (z ^ (2 * P.m.factorization z)) =
                σ 1 (r ^ (2 * P.m.factorization r)) * σ 1 (r₀ ^ (2 * P.m.factorization r₀)) :=
            Finset.prod_pair hne
          rw [← hσm_eq, sigma_m_sq_eq_prod_components_ib P, ← hpair]
          exact Finset.prod_dvd_prod_of_subset {r, r₀} P.m.primeFactors _ hsub
        have hq2_dvd : q ^ 2 ∣ P.p ^ P.α * q := by
          rw [sq]
          exact dvd_trans (mul_dvd_mul (hq_dvd_comp r hr) (hq_dvd_comp r₀ hr₀_mem)) hpair_dvd
        have hq_dvd_pα : q ∣ P.p ^ P.α := by
          rw [sq, mul_comm (P.p ^ P.α) q] at hq2_dvd
          exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2_dvd
        have hq_eq_p : q = P.p :=
          (Nat.prime_dvd_prime_iff_eq hq P.hp_prime).mp (hq.dvd_of_dvd_pow hq_dvd_pα)
        exact hq_ne_p hq_eq_p
      · rintro rfl
        exact hr₀_mem
    set f : ℕ := y.factorization r₀
    have hf1 : 1 ≤ f :=
      (hr₀_prime.dvd_iff_one_le_factorization hy_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr₀_mem)
    have hy_eq : y = r₀ ^ f := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hy_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization, hy_pf_eq, Finset.prod_singleton]
    have hm_fact_r₀ : P.m.factorization r₀ = f := by
      have hr₀_ndvd_qx : ¬ (r₀ ∣ q * x) := fun h ↦
        hr₀_prime.not_dvd_one
          (by rw [← hcop_qxy.gcd_eq_one]; exact Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hr₀_mem))
      rw [hm_split, Nat.factorization_mul (Nat.mul_pos hq.pos hx_pos).ne' hy_pos.ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd hr₀_ndvd_qx, zero_add]
    have hr₀_mem_m : r₀ ∈ P.m.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨hr₀_prime, ?_, (m_pos_ib P).ne'⟩
      rw [hm_split]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr₀_mem) (q * x)
    have hr₀_odd : Odd r₀ := by
      have hdvd : r₀ ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr₀_mem_m) (by decide)) _
      exact odd_of_dvd_odd_ib hodd hdvd
    have hr₀_ge3 : 3 ≤ r₀ := by
      have := hr₀_prime.two_le
      have := Nat.odd_iff.mp hr₀_odd
      omega
    have hq_dvd_r₀ : q ∣ σ 1 (r₀ ^ (2 * f)) := by
      rw [← hm_fact_r₀]
      exact hq_dvd_comp r₀ hr₀_mem
    rcases hq_dvd_r₀ with ⟨w, hw⟩
    have hw_dvd_pα : w ∣ P.p ^ P.α := by
      have hσ_dvd : σ 1 (r₀ ^ (2 * f)) ∣ P.p ^ P.α * q := by
        rw [← hm_fact_r₀, ← hσm_eq, sigma_m_sq_eq_prod_components_ib P]
        exact Finset.dvd_prod_of_mem _ hr₀_mem_m
      rw [hw, mul_comm (P.p ^ P.α) q] at hσ_dvd
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hσ_dvd
    obtain ⟨c, _, hc_eq⟩ := (Nat.dvd_prime_pow P.hp_prime).mp hw_dvd_pα
    have hσ_r₀_eq : σ 1 (r₀ ^ (2 * f)) = q * P.p ^ c := by rw [hw, hc_eq]
    have h2r₀2f : 2 * r₀ ^ (2 * f) = P.p ^ k + 1 := by
      rw [h2y2, hy_eq, ← pow_mul, mul_comm f 2]
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      rw [hcz, pow_zero, mul_one] at hσ_r₀_eq
      have hq_le_A : q ≤ A := by
        rw [hA', hx]
        have hx2 : 1 ≤ x ^ 2 := pow_pos hx_pos 2
        exact Nat.le_mul_of_pos_right q hx2
      have h4q_lt_pk : 4 * q < P.p ^ k := by
        have h1 : 4 * q ≤ (P.p - 1) * A := Nat.mul_le_mul (by omega) hq_le_A
        omega
      have hr₀_lt_q : r₀ ^ (2 * f) < q := by
        rw [← hσ_r₀_eq]
        exact prime_pow_lt_sigma_ib hr₀_prime (by omega)
      omega
    have hp_add_two_le_r₀ : P.p + 2 ≤ r₀ := by
      have hgeom : 1 + (r₀ - 1) * (q * P.p ^ c) = r₀ * r₀ ^ (2 * f) := by
        have h := one_add_pred_mul_sigma_one_prime_pow hr₀_prime (2 * f)
        rwa [hσ_r₀_eq, pow_succ'] at h
      have hlin : (r₀ - 2) + r₀ * P.p ^ k = 2 * (r₀ - 1) * q * P.p ^ c := by
        have hr₀_split : (r₀ - 2) + 2 = r₀ := by omega
        have h2 : 2 + 2 * (r₀ - 1) * q * P.p ^ c = 2 + ((r₀ - 2) + r₀ * P.p ^ k) := by
          calc
            2 + 2 * (r₀ - 1) * q * P.p ^ c
              = 2 * (1 + (r₀ - 1) * (q * P.p ^ c)) := by ring
            _ = 2 * (r₀ * r₀ ^ (2 * f)) := by rw [hgeom]
            _ = r₀ * (2 * r₀ ^ (2 * f)) := by ring
            _ = r₀ * (P.p ^ k + 1) := by rw [h2r₀2f]
            _ = r₀ + r₀ * P.p ^ k := by ring
            _ = ((r₀ - 2) + 2) + r₀ * P.p ^ k := by rw [hr₀_split]
            _ = 2 + ((r₀ - 2) + r₀ * P.p ^ k) := by ring
        omega
      have hp_dvd_pk : P.p ∣ r₀ * P.p ^ k :=
        dvd_mul_of_dvd_right (dvd_pow_self P.p (by omega)) r₀
      have hp_dvd_rhs : P.p ∣ 2 * (r₀ - 1) * q * P.p ^ c :=
        dvd_mul_of_dvd_right (dvd_pow_self P.p (by omega)) _
      have hp_dvd_sub : P.p ∣ r₀ - 2 := by
        rw [← hlin] at hp_dvd_rhs
        exact (Nat.dvd_add_left hp_dvd_pk).mp hp_dvd_rhs
      have hle : P.p ≤ r₀ - 2 := Nat.le_of_dvd (by omega) hp_dvd_sub
      omega
    have h2r₀_le : 2 * r₀ ≤ P.p + 1 := by
      have hp1_dvd : P.p + 1 ∣ 2 * r₀ ^ (2 * f) := by
        rw [h2r₀2f]
        exact add_one_dvd_pow_add_one_of_odd hk_odd
      set M : ℕ := (P.p + 1) / 2
      have h2M : 2 * M = P.p + 1 := by
        have := P.hp4
        omega
      have hM_ge3 : 3 ≤ M := by omega
      have hM_dvd : M ∣ r₀ ^ (2 * f) := by
        rw [← h2M] at hp1_dvd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hp1_dvd
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hr₀_prime).mp hM_dvd
      have ht1 : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0, pow_zero] at ht
        omega
      have hr₀_le_M : r₀ ≤ M := by
        calc
          r₀ = r₀ ^ 1 := (pow_one r₀).symm
          _ ≤ r₀ ^ t := Nat.pow_le_pow_right hr₀_prime.pos ht1
          _ = M := ht.symm
      omega
    omega
  · rcases hqB with ⟨B', hB'⟩
    have hB'_pos : 0 < B' := by
      by_contra h0
      have hB'0 : B' = 0 := by omega
      rw [hB'0, mul_zero] at hB'
      omega
    have hAB'_eq : A * B' = P.v ^ 2 := by
      have hmul : q * (A * B') = q * P.v ^ 2 := by
        calc
          q * (A * B') = A * (q * B') := by ring
          _ = A * B := by rw [← hB']
          _ = q * P.v ^ 2 := hAB_eq
      exact Nat.mul_left_cancel hq.pos hmul
    have hcop_AB' : Nat.Coprime A B' := hcop_AB.coprime_dvd_right ⟨q, by rw [hB', mul_comm]⟩
    obtain ⟨x, _, hx, _, _⟩ :=
      exists_sq_of_coprime_mul_eq_sq_ib hcop_AB' hA_pos hB'_pos hAB'_eq
    exact no_sq_sigma_prime_pow_even_of_prime_ge_five P.hp_prime hp5 hk_odd hk3 hx

/-- **[Bloc 1 — Théorème 2 (Chen–Chen 2012, cas premier)]** L'indice `P.index` d'un nombre
parfait impair n'est jamais un nombre premier (pour tout `α`). -/
theorem index_not_prime (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : ¬ P.index.Prime := by
  intro hq
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by
    have := P.hα4
    omega
  rcases hcases with hα1 | hα5
  · exact alpha_one_index_not_squarefree n hodd hperf P hα1 hq.squarefree
  · exact prime_index_alpha_ge_five_false hodd P hα5 hq

/-- **[Bloc 1 — Théorème 3 (Chen–Chen 2012, cas carré premier)]** L'indice `P.index` d'un nombre
parfait impair n'est jamais le carré d'un nombre premier `q ^ 2` (pour tout `α`). -/
theorem index_ne_prime_sq (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (q : ℕ) (hq : q.Prime) : P.index ≠ q ^ 2 := by
  intro hd_eq
  have hs_dvd : P.s ∣ q ^ 2 := ⟨P.u ^ 2, hd_eq.symm⟩
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq).mp hs_dvd
  have hs1 : P.s = 1 := by
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · rw [pow_zero] at hj_eq
      exact hj_eq
    · exfalso
      rw [pow_one] at hj_eq
      have hu2_eq : P.u ^ 2 = q := by
        have hmul : q * P.u ^ 2 = q * q := by
          calc
            q * P.u ^ 2 = P.s * P.u ^ 2 := by rw [hj_eq]
            _ = q ^ 2 := hd_eq
            _ = q * q := sq q
        exact Nat.mul_left_cancel hq.pos hmul
      have hu_dvd_q : P.u ∣ q := ⟨P.u, by rw [← sq, hu2_eq]⟩
      rcases hq.eq_one_or_self_of_dvd P.u hu_dvd_q with hu1 | huq
      · rw [hu1, one_pow] at hu2_eq
        exact hq.ne_one hu2_eq.symm
      · rw [huq, sq] at hu2_eq
        have hlt : q < q * q := lt_mul_of_one_lt_right hq.pos hq.one_lt
        omega
    · exfalso
      have hq2_dvd : q * q ∣ P.s := by
        rw [hj_eq, sq]
      exact hq.not_isUnit (P.hs_squarefree q hq2_dvd)
  have hu_eq : P.u = q := by
    have hsq : P.u ^ 2 = q ^ 2 := by
      have hd_def : P.s * P.u ^ 2 = q ^ 2 := hd_eq
      rwa [hs1, one_mul] at hd_def
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by
    have := P.hα4
    omega
  rcases hcases with hα1 | hα5
  · have hv_lt_q : P.v < q := by
      have hv_lt_u := (alpha_one_dris_window_unconditional n hodd hperf P hα1).1
      rwa [hu_eq] at hv_lt_u
    have hcop_qv : Nat.Coprime q P.v :=
      hq.coprime_iff_not_dvd.mpr fun hqv ↦ by
        have hle := Nat.le_of_dvd P.hv_pos hqv
        omega
    have hm_eq : P.m = q * P.v := by
      dsimp only [OddPerfectParams.m]
      rw [hs1, hu_eq, one_mul]
    have hσm : σ 1 (q ^ 2) * σ 1 (P.v ^ 2) = P.p * q ^ 2 := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime (hcop_qv.pow 2 2), ← mul_pow, ← hm_eq,
        sigma_m_sq_eq_pow_mul_index_ib P, hα1, pow_one, hd_eq]
    have hcop_σq : Nat.Coprime (σ 1 (q ^ 2)) (q ^ 2) :=
      ((coprime_prime_sigma_one_prime_pow hq 2).pow_left 2).symm
    have hσq_dvd_p : σ 1 (q ^ 2) ∣ P.p :=
      hcop_σq.dvd_of_dvd_mul_right ⟨σ 1 (P.v ^ 2), hσm.symm⟩
    have hσq_val : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one]
      ring
    have hp_eq : P.p = q ^ 2 + q + 1 := by
      rcases P.hp_prime.eq_one_or_self_of_dvd _ hσq_dvd_p with h1 | hself
      · have hq2 := hq.two_le
        have hsq_pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq.pos
        omega
      · rw [← hself, hσq_val]
    have h2v2 : 2 * P.v ^ 2 = q ^ 2 + q + 2 := by
      have hp1 := P.hsigma_p
      rw [hα1, pow_one, hs1, mul_one, sigma_one_apply, P.hp_prime.divisors,
        Finset.sum_pair P.hp_prime.ne_one.symm, add_comm, hp_eq] at hp1
      omega
    have hu_lt_2v : P.u < 2 * P.v := by
      have hsq_lt : P.u ^ 2 < (2 * P.v) ^ 2 := by
        have hv2_pos : 0 < P.v ^ 2 := pow_pos P.hv_pos 2
        have h4 : (2 * P.v) ^ 2 = 4 * P.v ^ 2 := by ring
        rw [hu_eq, h4]
        omega
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
    have hm_lt_p : P.m < P.p :=
      (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu_lt_2v
    obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, _, he'2, _, hu_q', _⟩ :=
      dris_narrow_band_characterization n hodd hperf P hα1 hm_lt_p
    have hq'_prime : q'.Prime := Nat.prime_of_mem_primeFactors hq'_mem
    have hq'_eq_q : q' = q := by
      have hdvd : q' ∣ q := by
        rw [← hu_eq, hu_q']
        exact dvd_pow_self q' (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hq'_prime hq).mp hdvd
    have hsq_le : q ^ 2 ≤ q := by
      calc
        q ^ 2 = q' ^ 2 := by rw [hq'_eq_q]
        _ ≤ q' ^ P.m.factorization q' := Nat.pow_le_pow_right hq'_prime.pos he'2
        _ = P.u := hu_q'.symm
        _ = q := hu_eq
    have hlt : q < q * q := lt_mul_of_one_lt_right hq.pos hq.one_lt
    rw [sq] at hsq_le
    omega
  · exact no_odd_perfect_alpha_ge_five_squarefree_one n P hα5 hs1

/-- **[Bloc 1 — Théorème 4 (Chen–Chen 2012, minoration inconditionnelle)]** Pour tout nombre
parfait impair `n`, l'indice fondamental vérifie `15 ≤ P.index`. -/
theorem fifteen_le_index (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 15 ≤ P.index := by
  have hd_odd : Odd P.index := index_odd hodd P
  have hd3 : 3 ≤ P.index :=
    (dris_two_thirds_equivalences n hodd P).1.mp (dris_two_thirds_bound n hodd hperf P)
  by_contra hlt
  have hmod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
  have hcases : P.index = 3 ∨ P.index = 5 ∨ P.index = 7 ∨ P.index = 9 ∨
      P.index = 11 ∨ P.index = 13 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact index_not_prime n hodd hperf P (by rw [h]; norm_num)
  · exact index_not_prime n hodd hperf P (by rw [h]; norm_num)
  · exact index_not_prime n hodd hperf P (by rw [h]; norm_num)
  · exact index_ne_prime_sq n hodd hperf P 3 Nat.prime_three (by rw [h]; norm_num)
  · exact index_not_prime n hodd hperf P (by rw [h]; norm_num)
  · exact index_not_prime n hodd hperf P (by rw [h]; norm_num)

/-- **[Bloc 1 — Théorème 5 (Renforcement de la borne de Dris par Chen–Chen)]** Pour tout nombre
parfait impair `n`, on a inconditionnellement `15 * P.p ^ P.α < 2 * P.m ^ 2`. -/
theorem fifteen_mul_euler_pow_lt_two_mul_m_sq (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 15 * P.p ^ P.α < 2 * P.m ^ 2 := by
  have hd15 : 15 ≤ P.index := fifteen_le_index n hodd hperf P
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_ib P.hp_prime hα1
  rw [two_mul_m_sq_eq_index_mul_sigma_p_ib P]
  calc
    15 * P.p ^ P.α < 15 * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hσ_gt (by decide)
    _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ hd15

/-! ### Bloc 2 — Régime `α = 1` & minoration de `m` -/

/-- **[Bloc 2 — Théorème 6]** Lorsque `P.α = 1`, l'indice `P.index` ne peut être une puissance
impaire `q ^ (2 * b + 1)` d'un nombre premier `q`. -/
theorem alpha_one_index_ne_prime_pow_odd (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (q b : ℕ) (hq : q.Prime) :
    P.index ≠ q ^ (2 * b + 1) := by
  intro hd_eq
  have hs_dvd : P.s ∣ q ^ (2 * b + 1) := ⟨P.u ^ 2, hd_eq.symm⟩
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hq).mp hs_dvd
  have hj_le1 : j ≤ 1 := by
    by_contra hgt
    have hj2 : 2 ≤ j := by omega
    have hq2_dvd : q * q ∣ P.s := by
      rw [hj_eq, ← sq]
      exact pow_dvd_pow q hj2
    exact hq.not_isUnit (P.hs_squarefree q hq2_dvd)
  have hs_eq : P.s = q := by
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · exfalso
      rw [pow_zero] at hj_eq
      have hu2_eq : P.u ^ 2 = q ^ (2 * b + 1) := by
        have hd_def : P.s * P.u ^ 2 = q ^ (2 * b + 1) := hd_eq
        rwa [hj_eq, one_mul] at hd_def
      have hfact : (P.u ^ 2).factorization q = (q ^ (2 * b + 1)).factorization q := by rw [hu2_eq]
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hq.factorization_pow,
        Finsupp.single_eq_same] at hfact
      omega
    · rwa [pow_one] at hj_eq
  have hu_eq : P.u = q ^ b := by
    have hsq : P.u ^ 2 = (q ^ b) ^ 2 := by
      have hmul : q * P.u ^ 2 = q * (q ^ b) ^ 2 := by
        calc
          q * P.u ^ 2 = P.s * P.u ^ 2 := by rw [hs_eq]
          _ = q ^ (2 * b + 1) := hd_eq
          _ = q * (q ^ b) ^ 2 := by rw [pow_succ', mul_comm 2 b, pow_mul]
      exact Nat.mul_left_cancel hq.pos hmul
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  have hq_odd : Odd q := odd_of_dvd_odd_ib (index_odd hodd P) (hs_eq ▸ ⟨P.u ^ 2, rfl⟩)
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  have hqb1_dvd_m : q ^ (b + 1) ∣ P.m := by
    dsimp only [OddPerfectParams.m]
    rw [hs_eq, hu_eq, ← pow_succ']
    exact dvd_mul_right (q ^ (b + 1)) P.v
  set e : ℕ := P.m.factorization q
  have hb1_le_e : b + 1 ≤ e :=
    (hq.pow_dvd_iff_le_factorization (m_pos_ib P).ne').mp hqb1_dvd_m
  have hq_mem_m : q ∈ P.m.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, (m_pos_ib P).ne'⟩
    exact dvd_trans (dvd_pow_self q (Nat.succ_ne_zero b)) hqb1_dvd_m
  have hσm_eq : σ 1 (P.m ^ 2) = P.p * q ^ (2 * b + 1) := by
    rw [sigma_m_sq_eq_pow_mul_index_ib P, hα1, pow_one, hd_eq]
  have hσq_dvd_σm : σ 1 (q ^ (2 * e)) ∣ P.p * q ^ (2 * b + 1) := by
    rw [← hσm_eq, sigma_m_sq_eq_prod_components_ib P]
    exact Finset.dvd_prod_of_mem _ hq_mem_m
  have hcop_σq : Nat.Coprime (σ 1 (q ^ (2 * e))) (q ^ (2 * b + 1)) :=
    ((coprime_prime_sigma_one_prime_pow hq (2 * e)).pow_left (2 * b + 1)).symm
  have hσq_dvd_p : σ 1 (q ^ (2 * e)) ∣ P.p := hcop_σq.dvd_of_dvd_mul_right hσq_dvd_σm
  have hq2e_lt_σq : q ^ (2 * e) < σ 1 (q ^ (2 * e)) := prime_pow_lt_sigma_ib hq (by omega)
  have hp_eq : P.p = σ 1 (q ^ (2 * e)) := by
    rcases P.hp_prime.eq_one_or_self_of_dvd _ hσq_dvd_p with h1 | hself
    · have hge1 := Nat.one_le_pow (2 * e) q hq.pos
      omega
    · exact hself.symm
  have hv_lt_qb : P.v < q ^ b := by
    have hvu := (alpha_one_dris_window_unconditional n hodd hperf P hα1).1
    rwa [hu_eq] at hvu
  have hv2_lt : P.v ^ 2 < q ^ (2 * b) := by
    have hlt := Nat.pow_lt_pow_left hv_lt_qb (by decide : 2 ≠ 0)
    rwa [← pow_mul, mul_comm b 2] at hlt
  have hp1_eq : P.p + 1 = 2 * q * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, hs_eq, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  have hchain : q ^ (2 * b + 2) < q ^ (2 * b + 2) := by
    calc
      q ^ (2 * b + 2) ≤ q ^ (2 * e) := Nat.pow_le_pow_right hq.pos (by omega)
      _ < σ 1 (q ^ (2 * e)) := hq2e_lt_σq
      _ = P.p := hp_eq.symm
      _ < P.p + 1 := Nat.lt_succ_self P.p
      _ = 2 * q * P.v ^ 2 := hp1_eq
      _ < 2 * q * q ^ (2 * b) :=
          Nat.mul_lt_mul_of_pos_left hv2_lt (Nat.mul_pos (by decide) hq.pos)
      _ = 2 * q ^ (2 * b + 1) := by rw [mul_assoc, ← pow_succ']
      _ < q * q ^ (2 * b + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega : 2 < q) (pow_pos hq.pos (2 * b + 1))
      _ = q ^ (2 * b + 2) := by rw [← pow_succ']
  exact lt_irrefl _ hchain

/-- **[Bloc 2 — Théorème 7]** Pour tout nombre parfait impair avec `P.α = 1`, on a
inconditionnellement `4 * n < 5 * P.index ^ 3` et `n < 2 * P.index ^ 3`. -/
theorem alpha_one_n_lt_two_mul_index_cube (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    4 * n < 5 * P.index ^ 3 ∧ n < 2 * P.index ^ 3 := by
  set d : ℕ := P.index
  have ⟨_, h4sv2, h2p⟩ := alpha_one_dris_window_unconditional n hodd hperf P hα1
  have h4sv2' : 4 * P.s * P.v ^ 2 ≤ 3 * d + 3 := by
    dsimp only [d, OddPerfectParams.index]
    linarith
  have h2p' : 2 * P.p ≤ 3 * d + 1 := by omega
  have h8n_eq : 8 * n = (2 * P.p) * (4 * P.s * P.v ^ 2) * d := by
    conv_lhs => rw [P.hn_eq]
    rw [hα1, pow_one]
    dsimp only [d, OddPerfectParams.index]
    ring
  have h8n_le : 8 * n ≤ 9 * d ^ 3 + 12 * d ^ 2 + 3 * d := by
    calc
      8 * n = (2 * P.p) * (4 * P.s * P.v ^ 2) * d := h8n_eq
      _ ≤ (3 * d + 1) * (3 * d + 3) * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul h2p' h4sv2')
      _ = 9 * d ^ 3 + 12 * d ^ 2 + 3 * d := by ring
  have hd15 : 15 ≤ d := fifteen_le_index n hodd hperf P
  have hd_lt_sq : d < d ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  have htail_lt : 12 * d ^ 2 + 3 * d < d ^ 3 := by
    calc
      12 * d ^ 2 + 3 * d < 12 * d ^ 2 + 3 * d ^ 2 :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hd_lt_sq (by decide)) _
      _ = 15 * d ^ 2 := by ring
      _ ≤ d * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hd15
      _ = d ^ 3 := by ring
  have h8n_lt : 8 * n < 10 * d ^ 3 := by omega
  exact ⟨by omega, by omega⟩

private theorem pairwise_lt_sort_ib (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem prime_ge_5_of_gt_3_ib {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  by_contra hlt
  have h4 : p = 4 := by omega
  subst h4
  exact absurd hp (by norm_num)

private theorem prime_ge_7_of_gt_5_ib {p : ℕ} (hp : p.Prime) (h : 5 < p) : 7 ≤ p := by
  by_contra hlt
  have h6 : p = 6 := by omega
  subst h6
  exact absurd hp (by norm_num)

private theorem prime_ge_11_of_gt_7_ib {p : ℕ} (hp : p.Prime) (h : 7 < p) : 11 ≤ p := by
  by_contra hlt
  have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by norm_num)

private theorem prime_ge_13_of_gt_11_ib {p : ℕ} (hp : p.Prime) (h : 11 < p) : 13 ≤ p := by
  by_contra hlt
  have h12 : p = 12 := by omega
  subst h12
  exact absurd hp (by norm_num)

/-- **[Bloc 2 — Théorème 8 (Minoration inconditionnelle de `m`)]** Pour tout nombre parfait
impair `n`, on a `6435 ≤ P.m` (couplant Sylvester `ω(n) ≥ 5`, `105 ∤ n` et Steuerwald
`3 * rad(m) ≤ m`). -/
theorem m_ge_6435 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 6435 ≤ P.m := by
  have hωn5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hm_card4 : 4 ≤ P.m.primeFactors.card := by
    change 4 ≤ omega P.m
    omega
  have h3rad : 3 * radical P.m ≤ P.m := (radical_bounds_of_steuerwald n hodd hperf P).1
  set Lm : List ℕ := P.m.primeFactors.sort (· ≤ ·)
  have hLm_len : 4 ≤ Lm.length := by
    rw [Finset.length_sort]
    exact hm_card4
  have hLm_lt : Lm.Pairwise (· < ·) := pairwise_lt_sort_ib P.m.primeFactors
  have hLm_info : ∀ i (hi : i < Lm.length), Lm[i].Prime ∧ Odd Lm[i] ∧ 3 ≤ Lm[i] ∧ Lm[i] ∣ n := by
    intro i hi
    have hmem : Lm[i] ∈ P.m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hp : Lm[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd_m : Lm[i] ∣ P.m := Nat.dvd_of_mem_primeFactors hmem
    have hdvd_n : Lm[i] ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hdvd_m (by decide)) _
    have hodd_i : Odd Lm[i] := odd_of_dvd_odd_ib hodd hdvd_n
    have := hp.two_le
    have := Nat.odd_iff.mp hodd_i
    exact ⟨hp, hodd_i, by omega, hdvd_n⟩
  set a : ℕ := Lm[0]'(by omega)
  set b : ℕ := Lm[1]'(by omega)
  set c : ℕ := Lm[2]'(by omega)
  set d : ℕ := Lm[3]'(by omega)
  have hab : a < b := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
  have hbc : b < c := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
  have hcd : c < d := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
  have ha := hLm_info 0 (by omega)
  have hb := hLm_info 1 (by omega)
  have hc := hLm_info 2 (by omega)
  have hd := hLm_info 3 (by omega)
  have habcd_le_rad : a * b * c * d ≤ radical P.m := by
    unfold radical
    have hsub : ({a, b, c, d} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hprod_eq : ∏ q ∈ ({a, b, c, d} : Finset ℕ), q = a * b * c * d := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_pair (by omega)]
      ring
    rw [← hprod_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
  have h3abcd_le_m : 3 * (a * b * c * d) ≤ P.m :=
    le_trans (Nat.mul_le_mul_left 3 habcd_le_rad) h3rad
  have hprod_ge : 2145 ≤ a * b * c * d := by
    by_cases h3 : 3 ∣ n
    · by_cases h5 : 5 ∣ n
      · have h7 : ¬ (7 ∣ n) := by
          intro h7_dvd
          have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
          have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_dvd
          exact sylvester_not_dvd_105 n hodd hperf h105
        have ha3 : 3 ≤ a := ha.2.2.1
        have hb5 : 5 ≤ b := prime_ge_5_of_gt_3_ib hb.1 (by omega)
        have hc_ne7 : c ≠ 7 := fun h ↦ h7 (h ▸ hc.2.2.2)
        have hc11 : 11 ≤ c := by
          have hc7 : 7 ≤ c := prime_ge_7_of_gt_5_ib hc.1 (by omega)
          exact prime_ge_11_of_gt_7_ib hc.1 (by omega)
        have hd13 : 13 ≤ d := prime_ge_13_of_gt_11_ib hd.1 (by omega)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha3 hb5) hc11) hd13
      · have ha3 : 3 ≤ a := ha.2.2.1
        have hb_ne5 : b ≠ 5 := fun h ↦ h5 (h ▸ hb.2.2.2)
        have hb7 : 7 ≤ b := by
          have hb5 : 5 ≤ b := prime_ge_5_of_gt_3_ib hb.1 (by omega)
          exact prime_ge_7_of_gt_5_ib hb.1 (by omega)
        have hc11 : 11 ≤ c := prime_ge_11_of_gt_7_ib hc.1 (by omega)
        have hd13 : 13 ≤ d := prime_ge_13_of_gt_11_ib hd.1 (by omega)
        have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha3 hb7) hc11) hd13
        omega
    · have ha_ne3 : a ≠ 3 := fun h ↦ h3 (h ▸ ha.2.2.2)
      have ha5 : 5 ≤ a := prime_ge_5_of_gt_3_ib ha.1 (by omega)
      have hb7 : 7 ≤ b := prime_ge_7_of_gt_5_ib hb.1 (by omega)
      have hc11 : 11 ≤ c := prime_ge_11_of_gt_7_ib hc.1 (by omega)
      have hd13 : 13 ≤ d := prime_ge_13_of_gt_11_ib hd.1 (by omega)
      have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha5 hb7) hc11) hd13
      omega
  omega

/-- **[Bloc 2 — Théorème 9 (Minoration forte de l'indice pour `α = 1`)]** Pour tout nombre
parfait impair avec `P.α = 1`, on a inconditionnellement `7431 ≤ P.index` et
`7431 * P.p < 2 * P.m ^ 2`. -/
theorem alpha_one_index_ge_7431 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    7431 ≤ P.index ∧ 7431 * P.p < 2 * P.m ^ 2 := by
  have hm_ge : 6435 ≤ P.m := m_ge_6435 n hodd hperf P
  have h4sv2 := (alpha_one_dris_window_unconditional n hodd hperf P hα1).2.1
  have h4m2_eq : 4 * P.m ^ 2 = (4 * P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have h4sv2' : 4 * P.s * P.v ^ 2 ≤ 3 * P.index + 3 := by
    dsimp only [OddPerfectParams.index]
    linarith
  have hlb : 4 * 6435 ^ 2 ≤ 3 * P.index ^ 2 + 3 * P.index := by
    calc
      4 * 6435 ^ 2 ≤ 4 * P.m ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm_ge 2)
      _ = (4 * P.s * P.v ^ 2) * P.index := h4m2_eq
      _ ≤ (3 * P.index + 3) * P.index := Nat.mul_le_mul_right P.index h4sv2'
      _ = 3 * P.index ^ 2 + 3 * P.index := by ring
  have hd_odd : Odd P.index := index_odd hodd P
  have hd_ge : 7431 ≤ P.index := by
    by_contra hlt
    have hmod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
    have hd_le : P.index ≤ 7429 := by omega
    have hsq_le : P.index ^ 2 ≤ 7429 ^ 2 := Nat.pow_le_pow_left hd_le 2
    have hub : 3 * P.index ^ 2 + 3 * P.index ≤ 3 * 7429 ^ 2 + 3 * 7429 :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 hsq_le) (Nat.mul_le_mul_left 3 hd_le)
    have hnum : 3 * 7429 ^ 2 + 3 * 7429 < 4 * 6435 ^ 2 := by norm_num
    omega
  have hp_lt_σp : P.p < σ 1 (P.p ^ P.α) := by
    have h := prime_pow_lt_sigma_ib P.hp_prime (by omega : 1 ≤ P.α)
    conv_lhs at h => rw [hα1, pow_one]
    exact h
  have hprod_lt : 7431 * P.p < 2 * P.m ^ 2 := by
    rw [two_mul_m_sq_eq_index_mul_sigma_p_ib P]
    calc
      7431 * P.p < 7431 * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hp_lt_σp (by decide)
      _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ hd_ge
  exact ⟨hd_ge, hprod_lt⟩

/-! ### Bloc 3 — Axe 5.1 : degrés entrants dans `G(N)`, tous `α` -/

/-- **[Bloc 3 — Théorème 10]** Pour tout premier `r`, le degré entrant `primeFactorInDegreeFromM P r`
est majoré par la valuation `r`-adique de `σ 1 (P.m ^ 2)`. -/
theorem primeFactorInDegreeFromM_le_factorization_sigma_m
    (n : ℕ) (P : OddPerfectParams n) (r : ℕ) (hr : r.Prime) :
    primeFactorInDegreeFromM P r ≤ (σ 1 (P.m ^ 2)).factorization r := by
  have hfact_sum :
      (σ 1 (P.m ^ 2)).factorization r =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization r := by
    rw [sigma_m_sq_eq_prod_components_ib P,
      Nat.factorization_prod_apply fun q hq ↦
        (sigma_prime_pow_pos_ib (Nat.prime_of_mem_primeFactors hq) _).ne']
  unfold primeFactorInDegreeFromM
  set S : Finset ℕ := P.m.primeFactors.filter fun q ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))
  calc
    S.card = ∑ _q ∈ S, 1 := Finset.card_eq_sum_ones S
    _ ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * P.m.factorization q))).factorization r := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq_mem : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
        have hr_dvd : r ∣ σ 1 (q ^ (2 * P.m.factorization q)) := (Finset.mem_filter.mp hq).2
        have hσ_ne0 : σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 :=
          (sigma_prime_pow_pos_ib (Nat.prime_of_mem_primeFactors hq_mem) _).ne'
        exact (hr.dvd_iff_one_le_factorization hσ_ne0).mp hr_dvd
    _ ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
    _ = (σ 1 (P.m ^ 2)).factorization r := hfact_sum.symm

/-- **[Bloc 3 — Théorème 11]** Le degré entrant issu de `m` vers le premier d'Euler `P.p` est
toujours encadré par `1 ≤ primeFactorInDegreeFromM P P.p ≤ P.α`. -/
theorem primeFactorInDegreeFromM_euler_prime_bounds
    (n : ℕ) (P : OddPerfectParams n) :
    1 ≤ primeFactorInDegreeFromM P P.p ∧ primeFactorInDegreeFromM P P.p ≤ P.α := by
  have hfact_p : (σ 1 (P.m ^ 2)).factorization P.p = P.α := by
    rw [sigma_m_sq_eq_pow_mul_index_ib P,
      Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (index_pos_ib P).ne', add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (euler_prime_not_dvd_index_ib P), add_zero]
  have hle : primeFactorInDegreeFromM P P.p ≤ P.α := by
    rw [← hfact_p]
    exact primeFactorInDegreeFromM_le_factorization_sigma_m n P P.p P.hp_prime
  have hge1 : 1 ≤ primeFactorInDegreeFromM P P.p := by
    have hα_pos : 1 ≤ P.α := by have := P.hα4; omega
    have hp_dvd : P.p ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [← sigma_m_sq_eq_prod_components_ib P, sigma_m_sq_eq_pow_mul_index_ib P]
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) P.index
    obtain ⟨q, hq_mem, hp_dvd_q⟩ :=
      prime_dvd_finset_prod_ib P.m.primeFactors _ P.hp_prime hp_dvd
    unfold primeFactorInDegreeFromM
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hp_dvd_q⟩⟩
  exact ⟨hge1, hle⟩

/-- **[Bloc 3 — Théorème 12]** Lorsque `P.α = 1`, le premier d'Euler a exactement un antécédent
dans `P.m.primeFactors` (`primeFactorInDegreeFromM P P.p = 1`). -/
theorem alpha_one_primeFactorInDegreeFromM_euler_prime
    (n : ℕ) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    primeFactorInDegreeFromM P P.p = 1 := by
  have ⟨h1, h2⟩ := primeFactorInDegreeFromM_euler_prime_bounds n P
  omega

/-- **[Bloc 3 — Théorème 13]** Pour tout nombre premier `r ≠ P.p`, le degré entrant
`primeFactorInDegreeFromM P r` est majoré par `P.index.factorization r`, et vaut `≥ 1` si et
seulement si `r ∣ P.index`. -/
theorem primeFactorInDegreeFromM_le_index_factorization
    (n : ℕ) (P : OddPerfectParams n) (r : ℕ) (hr : r.Prime) (hrp : r ≠ P.p) :
    primeFactorInDegreeFromM P r ≤ P.index.factorization r ∧
    (1 ≤ primeFactorInDegreeFromM P r ↔ r ∣ P.index) := by
  have hr_ndvd_pα : ¬ (r ∣ P.p ^ P.α) := fun h ↦
    hrp ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow h))
  have hfact_eq : (σ 1 (P.m ^ 2)).factorization r = P.index.factorization r := by
    rw [sigma_m_sq_eq_pow_mul_index_ib P,
      Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (index_pos_ib P).ne', add_apply,
      Nat.factorization_eq_zero_of_not_dvd hr_ndvd_pα, zero_add]
  have hle : primeFactorInDegreeFromM P r ≤ P.index.factorization r := by
    rw [← hfact_eq]
    exact primeFactorInDegreeFromM_le_factorization_sigma_m n P r hr
  refine ⟨hle, ?_, ?_⟩
  · intro h1
    exact (hr.dvd_iff_one_le_factorization (index_pos_ib P).ne').mpr (le_trans h1 hle)
  · intro hr_dvd_d
    have hr_dvd_prod : r ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [← sigma_m_sq_eq_prod_components_ib P, sigma_m_sq_eq_pow_mul_index_ib P]
      exact dvd_mul_of_dvd_right hr_dvd_d _
    obtain ⟨q, hq_mem, hr_dvd_q⟩ := prime_dvd_finset_prod_ib P.m.primeFactors _ hr hr_dvd_prod
    unfold primeFactorInDegreeFromM
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hr_dvd_q⟩⟩

/-- **[Bloc 3 — Théorème 14]** Le produit pondéré des degrés entrants sur `P.m.primeFactors`
divise toujours l'indice fondamental `P.index` :
`(∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ P.index`. -/
theorem prod_primeFactorInDegreeFromM_dvd_index
    (n : ℕ) (P : OddPerfectParams n) :
    (∏ r ∈ P.m.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ P.index := by
  have hd_sub : P.index.primeFactors ⊆ P.m.primeFactors := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_d : r ∣ P.index := Nat.dvd_of_mem_primeFactors hr
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    have hr_dvd_m : r ∣ P.m := hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_d hd_dvd_m2)
    exact Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, (m_pos_ib P).ne'⟩
  have hprod_eq_d : ∏ r ∈ P.m.primeFactors, r ^ P.index.factorization r = P.index := by
    have hsub_eq :
        ∏ r ∈ P.index.primeFactors, r ^ P.index.factorization r =
          ∏ r ∈ P.m.primeFactors, r ^ P.index.factorization r := by
      refine Finset.prod_subset hd_sub fun r _ hr_not ↦ ?_
      have h0 : P.index.factorization r = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hr_not
        exact hr_not
      rw [h0, pow_zero]
    rw [← hsub_eq]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (index_pos_ib P).ne']
    rw [Finsupp.prod, Nat.support_factorization]
  rw [← hprod_eq_d]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrp : r ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hr)
  exact pow_dvd_pow r (primeFactorInDegreeFromM_le_index_factorization n P r hr_prime hrp).1

end Strategy.Proofs
