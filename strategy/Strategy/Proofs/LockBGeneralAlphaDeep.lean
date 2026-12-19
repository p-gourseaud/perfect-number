module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.AssemblyStatusV7

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verrou B général (`5 ≤ α`) & Percée Réciprocité Cyclotomique — `LockBGeneralAlphaDeep.lean` (`T19`)

Formalisation intégrale en Lean 4 (`v4.37.0`, preuve complète sans trous ni axiomes additionnels,
zéro `instance` [`IMP-06`], strictement anti-`IMP-12`) des théorèmes de `T19` :

- **Bloc 1 (`Thm 1–3`, 100 % pur `ℕ`)** : Réciprocité Cyclotomique Quadratique sans hypothèse
  `3 ∤ Q` (`¬ (Q ^ 2 ∣ q ^ 2 + q + 1)` pour tout `Q ≥ 2, q ∣ Q ^ 2 ± Q + 1`), demi-équations
  `q ∣ (Q + 1) / 2` et `q ∣ (Q - 1) / 4`, et corollaire universel pour tout `5 ≤ P.α` ;
- **Bloc 2 (`Thm 4–7`, moteurs *abc* paramétriques, `0 Poly = 0`)** : Euler-*abc* `(4 * P.v) ^ (N + 1)`,
  préimages `(B1) + (B2)` paramétrique, Réciprocité-*abc* unifiée `3 + X ^ 2 = 4 * L * p ^ a`
  absorbée dans `3 ^ 75 * K (1 / 24) ^ 144 ≤ B`, et Nagell–Ljunggren `q ^ 2 + q + 1 = P.p ^ k` ;
- **Bloc 3 (`Thm 8–11`, resserrage Volet A)** : `α = 5` (`p ^ 2 ∤ Φ₃(q)` sur `s * v`, kill `(2, 3)`),
  `ResLockBNot3V7` (`3 ≤ |S_p|`, `77 * v_p < 29 * α + 77`), `ResLockBAlphaGe17V7` (`4 ≤ |S_p|`,
  `3 * v_p ≤ α - 2`), et `5 ≤ |S_p|` pour `p ≡ 2 [MOD 3]` dès `17 ≤ α` ;
- **Bloc 4 (`Thm 12–15`)** : upgrade Volet B JRB (`(p^α)^7 < m^4` / `(p^α)^11 < m^6`,
  `0` nouveau `Poly = 0`), finitude 4-variantes, pont `AssemblyStatusV7`, et filtre anti-*spoof*.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_lbga`) -/

private theorem m_pos_lbga {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_pp_pos_lbga {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem radical_dvd_of_prime_dvd_lbga {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
          Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ ?_
          have hne : M.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
          exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact dvd_trans hdvd hself

private theorem rpow_one_add_inv_pow_lbga {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    (x ^ (1 + (1 : ℝ) / (N : ℝ))) ^ N = x ^ (N + 1) := by
  have hNne : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast (x ^ _) N, ← Real.rpow_mul hx]
  have hexp : (1 + (1 : ℝ) / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hexp, Real.rpow_natCast]

private theorem sigma_prime_pow_dvd_sigma_m_sq_lbga {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq]
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_lbga P).ne'
  have hprod : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  exact Finset.dvd_prod_of_mem _ hq

private theorem prime_mod_three_ne_two_of_dvd_phi3_lbga {p q : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ q ^ 2 + q + 1) : p % 3 ≠ 2 := by
  intro hp32
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((q : ZMod p) ^ 2 + (q : ZMod p) + 1) = 0 := by
    have hcast : ((q ^ 2 + q + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (q ^ 2 + q + 1) p).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hcast
  have hq3 : (q : ZMod p) ^ 3 = 1 := by
    have hdiff : (q : ZMod p) ^ 3 - 1 = ((q : ZMod p) - 1) * ((q : ZMod p) ^ 2 + (q : ZMod p) + 1) := by
      ring
    rw [h0, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro hqz
    rw [hqz] at h0
    norm_num at h0
  have hq_ne1 : (q : ZMod p) ≠ 1 := by
    intro hq1
    rw [hq1] at h0
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      simpa only [one_pow, show (1 : ZMod p) + 1 + 1 = ((3 : ℕ) : ZMod p) by norm_num] using h0
    have hp_dvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have := Nat.le_of_dvd (by decide) hp_dvd3
    omega
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne0
  have hsplit : p - 1 = 3 * ((p - 1) / 3) + 1 := by omega
  rw [hsplit, pow_add, pow_mul, hq3, one_pow, one_mul, pow_one] at hfermat
  exact hq_ne1 hfermat

private theorem n_lt_p3a_lbga {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) :
    (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
  have hn_nat : n < P.p ^ (3 * P.α) := by
    have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
    calc
      n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos P.α)
      _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  exact_mod_cast hn_nat

/-! ### Bloc 1 — Réciprocité Cyclotomique Quadratique en `100 % ℕ` (`0` *abc*, `0` `m < p^α`) -/

/-- **[Bloc 1 — Thm 1 : Réciprocité Cyclotomique Quadratique pure `ℕ`]** :
Pour **tout** `Q ≥ 2` (**même si `3 ∣ Q`**) et tout diviseur `q ∣ Q ^ 2 ± Q + 1`, on a
`¬ (Q ^ 2 ∣ q ^ 2 + q + 1)`. -/
theorem quadratic_cyclotomic_reciprocity_not_sq_dvd
    (Q q : ℕ) (hQ2 : 2 ≤ Q)
    (hq : q ∣ Q ^ 2 - Q + 1 ∨ q ∣ Q ^ 2 + Q + 1) :
    ¬ (Q ^ 2 ∣ q ^ 2 + q + 1) := by
  intro hQ2_dvd
  have hQ_le_Q2 : Q ≤ Q ^ 2 := by nlinarith
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · rcases hq with h1 | h2
      · have := zero_dvd_iff.mp h1; omega
      · have := zero_dvd_iff.mp h2; omega
    · exact hpos
  have hsmall_case : q ≤ Q + 1 → False := by
    intro hle
    rcases (by omega : q ≤ Q - 1 ∨ q = Q ∨ q = Q + 1) with hlt | hqeq | hqeq
    · have hq1 : q + 1 ≤ Q := by omega
      have h1 : q ^ 2 + q + 1 < Q ^ 2 := by nlinarith
      have h2 : Q ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hQ2_dvd
      omega
    · rw [hqeq] at hQ2_dvd
      have h1 : Q ^ 2 < Q ^ 2 + Q + 1 := by omega
      have h2 : Q ^ 2 + Q + 1 < 2 * Q ^ 2 := by nlinarith
      obtain ⟨t, ht⟩ := hQ2_dvd
      rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
      · omega
      · omega
      · have : 2 * Q ^ 2 ≤ Q ^ 2 * t := by nlinarith
        omega
    · rw [hqeq] at hQ2_dvd
      rcases (by omega : Q = 2 ∨ Q = 3 ∨ 4 ≤ Q) with rfl | rfl | hQ4
      · revert hQ2_dvd; decide
      · revert hQ2_dvd; decide
      · have h1 : Q ^ 2 < (Q + 1) ^ 2 + (Q + 1) + 1 := by nlinarith
        have h2 : (Q + 1) ^ 2 + (Q + 1) + 1 < 2 * Q ^ 2 := by nlinarith
        obtain ⟨t, ht⟩ := hQ2_dvd
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
        · omega
        · omega
        · have : 2 * Q ^ 2 ≤ Q ^ 2 * t := by nlinarith
          omega
  rcases hq with ⟨M, hMq⟩ | ⟨M, hMq⟩
  · have hM_pos : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · rw [mul_zero] at hMq; omega
      · exact hpos
    by_cases hMQ : Q ≤ M
    · apply hsmall_case
      have hmul : Q * q ≤ Q ^ 2 - Q + 1 := by
        calc
          Q * q ≤ M * q := Nat.mul_le_mul_right q hMQ
          _ = q * M := mul_comm M q
          _ = Q ^ 2 - Q + 1 := hMq.symm
      zify [hQ_le_Q2] at hmul
      have : (q : ℤ) ≤ (Q : ℤ) + 1 := by nlinarith
      exact_mod_cast this
    · have hM_lt : M ≤ Q - 1 := by omega
      have hQ2_dvd_M : (Q : ℤ) ^ 2 ∣ (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
        obtain ⟨t, ht⟩ := hQ2_dvd
        refine ⟨(M : ℤ) ^ 2 * (t : ℤ), ?_⟩
        have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) ^ 2 * (t : ℤ) := by exact_mod_cast ht
        rw [htZ]; ring
      have hMqZ : (M : ℤ) * (q : ℤ) = (Q : ℤ) ^ 2 - (Q : ℤ) + 1 := by
        have h1 : M * q = Q ^ 2 - Q + 1 := by rw [mul_comm, ← hMq]
        zify [hQ_le_Q2] at h1; exact h1
      have hid : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
          (Q : ℤ) ^ 2 * ((Q : ℤ) ^ 2 - 2 * (Q : ℤ) + ((M : ℤ) + 3)) +
            (-((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1)) := by
        have h1 : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            ((M : ℤ) * (q : ℤ)) ^ 2 + (M : ℤ) * ((M : ℤ) * (q : ℤ)) + (M : ℤ) ^ 2 := by ring
        rw [h1, hMqZ]; ring
      rw [hid] at hQ2_dvd_M
      have hQ2_rem : (Q : ℤ) ^ 2 ∣ -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
        (Int.dvd_add_right (dvd_mul_right ((Q : ℤ) ^ 2) _)).mp hQ2_dvd_M
      have hQ_dvd_MM : (Q : ℤ) ∣ (M : ℤ) ^ 2 + (M : ℤ) + 1 := by
        have hQ_rem : (Q : ℤ) ∣ -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
          dvd_trans ⟨(Q : ℤ), by ring⟩ hQ2_rem
        exact (Int.dvd_add_right (dvd_mul_left (Q : ℤ) _)).mp hQ_rem
      obtain ⟨L, hL⟩ := hQ_dvd_MM
      have hL_pos : 1 ≤ L := by nlinarith
      have hL_le_M : L ≤ (M : ℤ) := by
        have h1 : (M : ℤ) ^ 2 + (M : ℤ) + 1 ≤ (M : ℤ) * (Q : ℤ) + 1 := by nlinarith
        have hne : L * (Q : ℤ) ≠ (M : ℤ) * (Q : ℤ) + 1 := by
          intro heq
          have hdvd1 : (Q : ℤ) ∣ 1 := ⟨L - (M : ℤ), by linarith⟩
          have := Int.le_of_dvd (by decide) hdvd1
          omega
        nlinarith
      have hQ_dvd_diff : (Q : ℤ) ∣ L - (M : ℤ) - 2 := by
        have hsub : -((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) =
            (Q : ℤ) * (L - (M : ℤ) - 2) := by rw [hL]; ring
        rw [hsub] at hQ2_rem
        obtain ⟨k, hk⟩ := hQ2_rem
        refine ⟨k, ?_⟩
        have hQne : (Q : ℤ) ≠ 0 := by omega
        apply mul_left_cancel₀ hQne
        calc
          (Q : ℤ) * (L - (M : ℤ) - 2) = (Q : ℤ) ^ 2 * k := hk
          _ = (Q : ℤ) * ((Q : ℤ) * k) := by ring
      obtain ⟨k, hk⟩ := hQ_dvd_diff
      have hk_eq : k = -1 := by
        have hlo : -(Q : ℤ) ≤ L - (M : ℤ) - 2 := by omega
        have hhi : L - (M : ℤ) - 2 ≤ -2 := by omega
        nlinarith
      rw [hk_eq] at hk
      have hL1 : L = 1 := by omega
      have hMQ1 : (M : ℤ) = (Q : ℤ) - 1 := by omega
      rw [hL1, hMQ1] at hL
      nlinarith
  · have hM_pos : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · rw [mul_zero] at hMq; omega
      · exact hpos
    by_cases hMQ : Q ≤ M
    · apply hsmall_case
      have hmul : Q * q ≤ Q ^ 2 + Q + 1 := by
        calc
          Q * q ≤ M * q := Nat.mul_le_mul_right q hMQ
          _ = q * M := mul_comm M q
          _ = Q ^ 2 + Q + 1 := hMq.symm
      nlinarith
    · have hM_lt : M ≤ Q - 1 := by omega
      have hQ2_dvd_M : (Q : ℤ) ^ 2 ∣ (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
        obtain ⟨t, ht⟩ := hQ2_dvd
        refine ⟨(M : ℤ) ^ 2 * (t : ℤ), ?_⟩
        have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) ^ 2 * (t : ℤ) := by exact_mod_cast ht
        rw [htZ]; ring
      have hMqZ : (M : ℤ) * (q : ℤ) = (Q : ℤ) ^ 2 + (Q : ℤ) + 1 := by
        have h1 : M * q = Q ^ 2 + Q + 1 := by rw [mul_comm, ← hMq]
        exact_mod_cast h1
      have hid : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
          (Q : ℤ) ^ 2 * ((Q : ℤ) ^ 2 + 2 * (Q : ℤ) + ((M : ℤ) + 3)) +
            (((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1)) := by
        have h1 : (M : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            ((M : ℤ) * (q : ℤ)) ^ 2 + (M : ℤ) * ((M : ℤ) * (q : ℤ)) + (M : ℤ) ^ 2 := by ring
        rw [h1, hMqZ]; ring
      rw [hid] at hQ2_dvd_M
      have hQ2_rem : (Q : ℤ) ^ 2 ∣ ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
        (Int.dvd_add_right (dvd_mul_right ((Q : ℤ) ^ 2) _)).mp hQ2_dvd_M
      have hQ_dvd_MM : (Q : ℤ) ∣ (M : ℤ) ^ 2 + (M : ℤ) + 1 := by
        have hQ_rem : (Q : ℤ) ∣ ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) :=
          dvd_trans ⟨(Q : ℤ), by ring⟩ hQ2_rem
        exact (Int.dvd_add_right (dvd_mul_left (Q : ℤ) _)).mp hQ_rem
      obtain ⟨L, hL⟩ := hQ_dvd_MM
      have hL_pos : 1 ≤ L := by nlinarith
      have hL_le_M : L ≤ (M : ℤ) := by
        have h1 : (M : ℤ) ^ 2 + (M : ℤ) + 1 ≤ (M : ℤ) * (Q : ℤ) + 1 := by nlinarith
        have hne : L * (Q : ℤ) ≠ (M : ℤ) * (Q : ℤ) + 1 := by
          intro heq
          have hdvd1 : (Q : ℤ) ∣ 1 := ⟨L - (M : ℤ), by linarith⟩
          have := Int.le_of_dvd (by decide) hdvd1
          omega
        nlinarith
      have hQ_dvd_sum : (Q : ℤ) ∣ (M : ℤ) + L + 2 := by
        have hsum : ((M : ℤ) + 2) * (Q : ℤ) + ((M : ℤ) ^ 2 + (M : ℤ) + 1) =
            (Q : ℤ) * ((M : ℤ) + L + 2) := by rw [hL]; ring
        rw [hsum] at hQ2_rem
        obtain ⟨k, hk⟩ := hQ2_rem
        refine ⟨k, ?_⟩
        have hQne : (Q : ℤ) ≠ 0 := by omega
        apply mul_left_cancel₀ hQne
        calc
          (Q : ℤ) * ((M : ℤ) + L + 2) = (Q : ℤ) ^ 2 * k := hk
          _ = (Q : ℤ) * ((Q : ℤ) * k) := by ring
      obtain ⟨k, hk⟩ := hQ_dvd_sum
      have hk_cases : k = 1 ∨ k = 2 := by
        have hlo : 4 ≤ (M : ℤ) + L + 2 := by omega
        have hhi : (M : ℤ) + L + 2 ≤ 2 * (Q : ℤ) := by omega
        have hk_pos : 1 ≤ k := by nlinarith
        have hk_le2 : k ≤ 2 := by nlinarith
        omega
      rcases hk_cases with rfl | rfl
      · have hL_eq : L = (Q : ℤ) - (M : ℤ) - 2 := by linarith
        have hsq : (2 * (M : ℤ) + (Q : ℤ) + 1) ^ 2 = 5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3 := by
          rw [hL_eq] at hL; linarith [show (2 * (M : ℤ) + (Q : ℤ) + 1) ^ 2 -
            (5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3) =
            4 * ((M : ℤ) ^ 2 + (M : ℤ) + 1 - (Q : ℤ) * ((Q : ℤ) - (M : ℤ) - 2)) by ring]
        set X : ℤ := 2 * (M : ℤ) + (Q : ℤ) + 1
        set a : ℤ := X % 9
        set b : ℤ := (Q : ℤ) % 9
        have hdivX : 9 * (X / 9) + a = X := Int.mul_ediv_add_emod X 9
        have hdivQ : 9 * ((Q : ℤ) / 9) + b = (Q : ℤ) := Int.mul_ediv_add_emod (Q : ℤ) 9
        have h9dvd : (9 : ℤ) ∣ a ^ 2 - (5 * b ^ 2 - 6 * b - 3) := by
          refine ⟨5 * ((Q : ℤ) / 9) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) / 9) - (X / 9) * (X + a), ?_⟩
          have h1 : X ^ 2 - a ^ 2 = 9 * ((X / 9) * (X + a)) := by
            have : X - a = 9 * (X / 9) := by linarith
            calc X ^ 2 - a ^ 2 = (X - a) * (X + a) := by ring
              _ = 9 * (X / 9) * (X + a) := by rw [this]
              _ = 9 * ((X / 9) * (X + a)) := by ring
          have h2 : (5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3) - (5 * b ^ 2 - 6 * b - 3) =
              9 * (5 * ((Q : ℤ) / 9) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) / 9)) := by
            have : (Q : ℤ) - b = 9 * ((Q : ℤ) / 9) := by linarith
            calc (5 * (Q : ℤ) ^ 2 - 6 * (Q : ℤ) - 3) - (5 * b ^ 2 - 6 * b - 3)
                = 5 * ((Q : ℤ) - b) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) - b) := by ring
              _ = 5 * (9 * ((Q : ℤ) / 9)) * ((Q : ℤ) + b) - 6 * (9 * ((Q : ℤ) / 9)) := by rw [this]
              _ = 9 * (5 * ((Q : ℤ) / 9) * ((Q : ℤ) + b) - 6 * ((Q : ℤ) / 9)) := by ring
          linarith
        have ha_lo : 0 ≤ a := Int.emod_nonneg X (by decide)
        have ha_hi : a < 9 := Int.emod_lt_of_pos X (by decide)
        have hb_lo : 0 ≤ b := Int.emod_nonneg (Q : ℤ) (by decide)
        have hb_hi : b < 9 := Int.emod_lt_of_pos (Q : ℤ) (by decide)
        interval_cases a <;> interval_cases b <;> revert h9dvd <;> decide
      · have hMQ1 : (M : ℤ) = (Q : ℤ) - 1 := by omega
        have hLQ1 : L = (Q : ℤ) - 1 := by omega
        rw [hMQ1, hLQ1] at hL
        nlinarith

/-- **[Bloc 1 — Thm 2 : Réciprocité pure `ℕ` sur `(Q + 1) / 2` et `(Q - 1) / 4`]** :
Pour tous `Q ≥ 5` impair et `q ≥ 3` impair :
- `q ∣ (Q + 1) / 2 → ¬ (Q ∣ q ^ 2 + q + 1)` ;
- `4 ∣ Q - 1 → q ∣ (Q - 1) / 4 → (Q ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = Q)`. -/
theorem odd_div_half_add_one_and_sub_one_phi3_reciprocity
    (Q q : ℕ) (hQ_odd : Odd Q) (hQ5 : 5 ≤ Q) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    (q ∣ (Q + 1) / 2 → ¬ (Q ∣ q ^ 2 + q + 1)) ∧
    (4 ∣ Q - 1 → q ∣ (Q - 1) / 4 → (Q ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = Q)) := by
  constructor
  · intro hq_dvd hQ_dvd
    have h2Q : 2 * ((Q + 1) / 2) = Q + 1 := by obtain ⟨t, rfl⟩ := hQ_odd; omega
    obtain ⟨M, hM⟩ := hq_dvd
    have h2Mq : 2 * M * q = Q + 1 := by
      calc 2 * M * q = 2 * (q * M) := by ring
        _ = 2 * ((Q + 1) / 2) := by rw [← hM]
        _ = Q + 1 := h2Q
    have hM_pos : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with rfl | hp
      · rw [mul_zero, zero_mul] at h2Mq; omega
      · exact hp
    rcases (by obtain ⟨t, rfl⟩ := hq_odd; omega : q = 3 ∨ q = 5 ∨ 7 ≤ q) with rfl | rfl | hq7
    · have hQ13 : Q ∣ 13 := by simpa using hQ_dvd
      have hQ_eq : Q = 13 := ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd Q hQ13).resolve_left (by omega)
      omega
    · have hQ31 : Q ∣ 31 := by simpa using hQ_dvd
      have hQ_eq : Q = 31 := ((by decide : Nat.Prime 31).eq_one_or_self_of_dvd Q hQ31).resolve_left (by omega)
      omega
    · have hid : 4 * M ^ 2 * (q ^ 2 + q + 1) = Q ^ 2 + 2 * (M + 1) * Q + (4 * M ^ 2 + 2 * M + 1) := by
        calc 4 * M ^ 2 * (q ^ 2 + q + 1) = (2 * M * q) ^ 2 + 2 * M * (2 * M * q) + 4 * M ^ 2 := by ring
          _ = (Q + 1) ^ 2 + 2 * M * (Q + 1) + 4 * M ^ 2 := by rw [h2Mq]
          _ = Q ^ 2 + 2 * (M + 1) * Q + (4 * M ^ 2 + 2 * M + 1) := by ring
      have hQ_dvd_4M : Q ∣ 4 * M ^ 2 + 2 * M + 1 := by
        have hd1 : Q ∣ Q ^ 2 + 2 * (M + 1) * Q + (4 * M ^ 2 + 2 * M + 1) :=
          hid ▸ dvd_mul_of_dvd_right hQ_dvd (4 * M ^ 2)
        have hd2 : Q ∣ Q ^ 2 + 2 * (M + 1) * Q := ⟨Q + 2 * (M + 1), by ring⟩
        exact (Nat.dvd_add_right hd2).mp hd1
      have h4M_ge : Q ≤ 4 * M ^ 2 + 2 * M + 1 := Nat.le_of_dvd (by positivity) hQ_dvd_4M
      have h14M : 14 * M ≤ Q + 1 := by
        calc 14 * M = 2 * M * 7 := by ring
          _ ≤ 2 * M * q := Nat.mul_le_mul_left (2 * M) hq7
          _ = Q + 1 := h2Mq
      have hlt2Q : q ^ 2 + q + 1 < 2 * Q := by
        have hmul : 4 * M ^ 2 * (q ^ 2 + q + 1) < 4 * M ^ 2 * (2 * Q) := by
          rw [hid]
          nlinarith
        exact Nat.lt_of_mul_lt_mul_left hmul
      obtain ⟨t, ht⟩ := hQ_dvd
      have ht1 : t = 1 := by
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
        · omega
        · rfl
        · nlinarith
      rw [ht1, mul_one] at ht
      have hq_dvd_Q1 : q ∣ Q + 1 := ⟨2 * M, by linarith⟩
      have hq_dvd_2 : q ∣ 2 := by
        have hsum : Q + 1 = q * (q + 1) + 2 := by linarith
        rw [hsum] at hq_dvd_Q1
        exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp hq_dvd_Q1
      have := Nat.le_of_dvd (by decide) hq_dvd_2
      omega
  · intro h4Q hq_dvd
    refine ⟨fun hQ_dvd ↦ ?_, fun heq ↦ heq ▸ dvd_rfl⟩
    obtain ⟨M, hM⟩ := hq_dvd
    set L0 : ℕ := 4 * M
    have h4eq : 4 * ((Q - 1) / 4) = Q - 1 := Nat.mul_div_cancel' h4Q
    have hL0q : L0 * q = Q - 1 := by
      calc L0 * q = 4 * (q * M) := by dsimp only [L0]; ring
        _ = 4 * ((Q - 1) / 4) := by rw [← hM]
        _ = Q - 1 := h4eq
    have hL0_pos : 1 ≤ L0 := by
      rcases Nat.eq_zero_or_pos L0 with h0 | hp
      · rw [h0, zero_mul] at hL0q; omega
      · exact hp
    have hid : L0 ^ 2 * (q ^ 2 + q + 1) + (2 * Q + L0) = Q ^ 2 + L0 * Q + L0 ^ 2 + 1 := by
      have h1 : L0 * q + 1 = Q := by omega
      zify at h1 ⊢
      have h3 : (L0 : ℤ) * (q : ℤ) = (Q : ℤ) - 1 := by linarith
      have h2Z : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
          ((L0 : ℤ) * (q : ℤ)) ^ 2 + (L0 : ℤ) * ((L0 : ℤ) * (q : ℤ)) + (L0 : ℤ) ^ 2 := by ring
      rw [h2Z, h3]; ring
    have hsub : L0 ≤ L0 ^ 2 := by nlinarith
    have hQ_dvd_L0 : Q ∣ L0 ^ 2 - L0 + 1 := by
      have hZ : (Q : ℤ) ∣ (L0 : ℤ) ^ 2 - (L0 : ℤ) + 1 := by
        have hd : (Q : ℤ) ∣ (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
          obtain ⟨t, ht⟩ := hQ_dvd
          refine ⟨(L0 : ℤ) ^ 2 * (t : ℤ), ?_⟩
          have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (Q : ℤ) * (t : ℤ) := by exact_mod_cast ht
          rw [htZ]; ring
        have hidZ : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            (Q : ℤ) * ((Q : ℤ) + (L0 : ℤ) - 2) + ((L0 : ℤ) ^ 2 - (L0 : ℤ) + 1) := by
          have hcast : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) + (2 * (Q : ℤ) + (L0 : ℤ)) =
              (Q : ℤ) ^ 2 + (L0 : ℤ) * (Q : ℤ) + (L0 : ℤ) ^ 2 + 1 := by exact_mod_cast hid
          linarith
        rw [hidZ] at hd
        exact (Int.dvd_add_right (dvd_mul_right (Q : ℤ) _)).mp hd
      have hZnat : ((Q : ℕ) : ℤ) ∣ (((L0 ^ 2 - L0 + 1 : ℕ) : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_one]
        exact hZ
      exact Int.ofNat_dvd.mp hZnat
    have hL0_ge : Q ≤ L0 ^ 2 - L0 + 1 := Nat.le_of_dvd (by omega) hQ_dvd_L0
    have hlt2Q : q ^ 2 + q + 1 < 2 * Q := by
      have hmul : L0 ^ 2 * (q ^ 2 + q + 1) < L0 ^ 2 * (2 * Q) := by
        zify [hsub] at hL0_ge
        zify at hid ⊢
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left hmul
    obtain ⟨t, ht⟩ := hQ_dvd
    have ht1 : t = 1 := by
      rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
      · omega
      · rfl
      · nlinarith
    rw [ht1, mul_one] at ht
    exact ht

/-- **[Bloc 1 — Thm 3 : Corollaire pur `ℕ` universel pour `5 ≤ P.α` (Verrou B & Verrou C)]** :
Pour tout nombre parfait impair à `5 ≤ P.α` et tout premier `q ∣ P.s * P.v`, avec `k = (P.α + 1) / 2` :
1. `3 ∣ k → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)` ;
2. `q ∣ (P.p ^ k + 1) / 2 → ¬ (P.p ^ k ∣ q ^ 2 + q + 1)` ;
3. `q ∣ σ 1 (P.p ^ (k - 1)) → (P.p ^ k ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = P.p ^ k)` ;
4. `¬ (P.p ^ (k + 1) ∣ q ^ 2 + q + 1)`. -/
theorem alpha_ge_five_sigma_p_divisors_phi3_pure_nat
    {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hq : q.Prime) (hq_sv : q ∣ P.s * P.v) :
    let k := (P.α + 1) / 2
    (3 ∣ k → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧
    (q ∣ (P.p ^ k + 1) / 2 → ¬ (P.p ^ k ∣ q ^ 2 + q + 1)) ∧
    (q ∣ σ 1 (P.p ^ (k - 1)) → (P.p ^ k ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = P.p ^ k)) ∧
    ¬ (P.p ^ (k + 1) ∣ q ^ 2 + q + 1) := by
  intro k
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hq_odd : Odd q := by
    have hq_m : q ∣ P.m := by
      have hm_eq : P.m = P.s * P.v * P.u := by dsimp only [OddPerfectParams.m]; ring
      exact hm_eq ▸ dvd_mul_of_dvd_left hq_sv P.u
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hq_m (by decide)) _
    have hq_ne2 : q ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hq_n))
    exact hq.odd_of_ne_two hq_ne2
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hpk_odd : Odd (P.p ^ k) := (P.hp_prime.odd_of_ne_two (by omega)).pow
  have hpk5 : 5 ≤ P.p ^ k := by
    calc 5 ≤ P.p := hp5
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
  have hpk4 : 4 ∣ P.p ^ k - 1 := by
    have hmod : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
    omega
  have hrec := odd_div_half_add_one_and_sub_one_phi3_reciprocity (P.p ^ k) q hpk_odd hpk5 hq_odd hq3
  have hσ_split : 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    have h1 : (P.p - 1) * (2 * (P.s * P.v ^ 2)) = (P.p - 1) * (σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1)) := by
      have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      have hpow : P.p ^ (P.α + 1) = P.p ^ k * P.p ^ k := by rw [← pow_add, show k + k = P.α + 1 by omega]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hg2
      rw [show 2 * (P.s * P.v ^ 2) = 2 * P.s * P.v ^ 2 by ring, ← P.hsigma_p]
      have hge1 : 1 ≤ P.p ^ k := by omega
      have hge2 : 1 ≤ P.p ^ (P.α + 1) := by omega
      zify [hge1, hge2] at hg1 hg2 hpow ⊢
      have ha : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ P.α) : ℤ) = (P.p : ℤ) ^ (P.α + 1) - 1 := by
        have h1le : 1 ≤ P.p := by omega
        zify [h1le] at hg1; linarith
      have hb : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (k - 1)) : ℤ) = (P.p : ℤ) ^ k - 1 := by
        have h1le : 1 ≤ P.p := by omega
        zify [h1le] at hg2; linarith
      have h1le : 1 ≤ P.p := by omega
      rw [Nat.cast_sub h1le, Nat.cast_one]
      calc ((P.p : ℤ) - 1) * (σ 1 (P.p ^ P.α) : ℤ)
          = (P.p : ℤ) ^ (P.α + 1) - 1 := ha
        _ = (P.p : ℤ) ^ k * (P.p : ℤ) ^ k - 1 := by exact_mod_cast (by rw [hpow] : (P.p ^ (P.α + 1) : ℤ) - 1 = (P.p ^ k * P.p ^ k : ℤ) - 1)
        _ = ((P.p : ℤ) ^ k - 1) * ((P.p : ℤ) ^ k + 1) := by ring
        _ = (((P.p : ℤ) - 1) * (σ 1 (P.p ^ (k - 1)) : ℤ)) * ((P.p : ℤ) ^ k + 1) := by rw [← hb]
        _ = ((P.p : ℤ) - 1) * ((σ 1 (P.p ^ (k - 1)) : ℤ) * ((P.p : ℤ) ^ k + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1) h1
  have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := by obtain ⟨t, ht⟩ := hpk_odd; omega
  have hsv2_split : P.s * P.v ^ 2 = σ 1 (P.p ^ (k - 1)) * ((P.p ^ k + 1) / 2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have hmul : σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) =
        σ 1 (P.p ^ (k - 1)) * (2 * ((P.p ^ k + 1) / 2)) := congrArg (σ 1 (P.p ^ (k - 1)) * ·) h2pk.symm
    linarith [hσ_split, hmul]
  have hσ_dvd_q4 : σ 1 (P.p ^ (k - 1)) ∣ (P.p ^ k - 1) / 4 := by
    have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at hg2
    have h4p : 4 ∣ P.p - 1 := by have := P.hp4; omega
    refine ⟨(P.p - 1) / 4, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    rw [Nat.mul_div_cancel' hpk4]
    have h4p_eq : 4 * ((P.p - 1) / 4) = P.p - 1 := Nat.mul_div_cancel' h4p
    have hmul : (P.p - 1) * σ 1 (P.p ^ (k - 1)) = 4 * ((P.p - 1) / 4) * σ 1 (P.p ^ (k - 1)) :=
      congrArg (· * σ 1 (P.p ^ (k - 1))) h4p_eq.symm
    linarith [show P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1)) by omega, hmul]
  refine ⟨?_, hrec.1, fun hqA ↦ hrec.2 hpk4 (dvd_trans hqA hσ_dvd_q4), ?_⟩
  · intro hk3_dvd
    set r : ℕ := k / 3
    have h3r : 3 * r = k := Nat.mul_div_cancel' hk3_dvd
    have hr1 : 1 ≤ r := by omega
    have h2r_eq : (P.α + 1) / 3 = r * 2 := by omega
    rw [h2r_eq, pow_mul]
    set Q : ℕ := P.p ^ r
    have hQ5 : 5 ≤ Q := by
      calc 5 ≤ P.p := hp5
        _ = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr1
    have hQ_odd : Odd Q := (P.hp_prime.odd_of_ne_two (by omega)).pow
    have h2Q1 : 2 * ((Q + 1) / 2) = Q + 1 := by obtain ⟨t, ht⟩ := hQ_odd; omega
    have hfac6 : P.s * P.v ^ 2 = σ 1 (P.p ^ (r - 1)) * ((Q + 1) / 2) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (P.p - 1))
      have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1)
      have hr_s : r - 1 + 1 = r := by omega
      rw [hr_s] at hg2
      have hQ_le : Q ≤ Q ^ 2 := by nlinarith
      have h1p : 1 ≤ P.p := by omega
      have hpow6 : P.p ^ (P.α + 1) = Q ^ 6 := by
        dsimp only [Q]; rw [← pow_mul]; congr 1; omega
      have hlhs : 2 * (P.p - 1) * (P.s * P.v ^ 2) = P.p ^ (P.α + 1) - 1 := by
        have h1 : 2 * (P.p - 1) * (P.s * P.v ^ 2) = (P.p - 1) * σ 1 (P.p ^ P.α) := by
          rw [P.hsigma_p]; ring
        rw [h1]
        exact Nat.eq_sub_of_add_eq (by linarith [hg1])
      rw [hlhs, hpow6]
      have h1Q6 : 1 ≤ Q ^ 6 := pow_pos (by omega : 0 < Q) 6
      have hQ1Z : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ) = (Q : ℤ) - 1 := by
        have hg2Z : 1 + ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ) = (Q : ℤ) := by
          dsimp only [Q]; zify [h1p] at hg2; exact hg2
        linarith
      have h2Q1Z : 2 * (((Q + 1) / 2 : ℕ) : ℤ) = (Q : ℤ) + 1 := by exact_mod_cast h2Q1
      zify [hQ_le, h1p, h1Q6]
      calc (Q : ℤ) ^ 6 - 1
          = ((Q : ℤ) - 1) * ((Q : ℤ) + 1) * ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by ring
        _ = (((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ)) * (2 * (((Q + 1) / 2 : ℕ) : ℤ)) *
              ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by rw [← hQ1Z, ← h2Q1Z]
        _ = 2 * ((P.p : ℤ) - 1) * ((σ 1 (P.p ^ (r - 1)) : ℤ) * (((Q + 1) / 2 : ℕ) : ℤ) *
              ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1)) := by ring
    have hq_sv2 : q ∣ P.s * P.v ^ 2 := by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v
    rw [hfac6] at hq_sv2
    rcases hq.dvd_mul.mp hq_sv2 with h123 | h4
    · rcases hq.dvd_mul.mp h123 with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h1 | h2
        · intro hQ2_dvd
          have hσ_lt : σ 1 (P.p ^ (r - 1)) < Q := by
            have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1)
            have hr_s : r - 1 + 1 = r := by omega
            rw [hr_s] at hg2
            have h4le : 4 ≤ P.p - 1 := by omega
            have hmul : 4 * σ 1 (P.p ^ (r - 1)) ≤ (P.p - 1) * σ 1 (P.p ^ (r - 1)) :=
              Nat.mul_le_mul_right _ h4le
            dsimp only [Q]; omega
          have hq_le : q ≤ Q - 1 := by
            have := Nat.le_of_dvd (by
              rw [sigma_one_prime_pow P.hp_prime]
              exact Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩) h1
            omega
          have hlt : q ^ 2 + q + 1 < Q ^ 2 := by
            have : q + 1 ≤ Q := by omega
            nlinarith
          have hle : Q ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hQ2_dvd
          omega
        · intro hQ2_dvd
          have hq_le : q ≤ (Q + 1) / 2 := Nat.le_of_dvd (by omega) h2
          have hlt : q ^ 2 + q + 1 < Q ^ 2 := by nlinarith
          have hle : Q ^ 2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hQ2_dvd
          omega
      · exact quadratic_cyclotomic_reciprocity_not_sq_dvd Q q (by omega) (Or.inl h3)
    · exact quadratic_cyclotomic_reciprocity_not_sq_dvd Q q (by omega) (Or.inr h4)
  · intro hpk1_dvd
    have hpk_dvd : P.p ^ k ∣ q ^ 2 + q + 1 := dvd_trans (pow_dvd_pow P.p (by omega)) hpk1_dvd
    have hq_sv2 : q ∣ P.s * P.v ^ 2 := by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v
    rw [hsv2_split] at hq_sv2
    rcases hq.dvd_mul.mp hq_sv2 with hqA | hqB
    · have heq := (hrec.2 hpk4 (dvd_trans hqA hσ_dvd_q4)).mp hpk_dvd
      have hle : P.p ^ (k + 1) ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hpk1_dvd
      rw [heq, pow_succ] at hle
      have : P.p ^ k * 5 ≤ P.p ^ k * P.p := Nat.mul_le_mul_left _ hp5
      omega
    · exact hrec.1 hqB hpk_dvd

/-! ### Bloc 2 — Moteurs *abc* paramétriques universels pour tout `5 ≤ P.α` (`0 Poly = 0`) -/

/-- **[Bloc 2 — Thm 4 : Euler-*abc* paramétrique universel pour `5 ≤ P.α` et `1 ≤ N`]** :
`(4 * P.v) ^ (N + 1) < K (1 / N) ^ N * P.p ^ (P.α + N + 2)` et, si `2 * N + 4 ≤ (N - 1) * P.α`,
`8 ^ (N + 1) * P.p ^ ((N - 1) * P.α - (2 * N + 4)) < K (1 / N) ^ (2 * N) * P.s ^ (N + 1)`. -/
theorem alpha_ge_five_euler_abc_four_v_param
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (_hα5 : 5 ≤ P.α)
    (N : ℕ) (hN : 1 ≤ N) :
    (4 * (P.v : ℝ)) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2) ∧
    (2 * N + 4 ≤ (N - 1) * P.α →
      (8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N - 1) * P.α - (2 * N + 4)) <
        K (1 / (N : ℝ)) ^ (2 * N) * (P.s : ℝ) ^ (N + 1)) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hv_rpos : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  have hs_rpos : (0 : ℝ) < (P.s : ℝ) := Nat.cast_pos.mpr P.hs_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have habc := hbound 1 ((P.p - 1) * (2 * P.s * P.v ^ 2)) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1))
  have h4_dvd_p1 : 4 ∣ P.p - 1 := by have := P.hp4; omega
  have hR_le : 4 * P.v * R < P.p ^ (P.α + 2) := by
    set q4 : ℕ := (P.p - 1) / 4
    have hq4_eq : 4 * q4 = P.p - 1 := Nat.mul_div_cancel' h4_dvd_p1
    have hq4_pos : 0 < q4 := by omega
    have hMpos : 0 < 2 * q4 * P.s * P.v * P.p :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq4_pos) P.hs_pos) P.hv_pos) P.hp_prime.pos
    have hR_dvd : R ≤ 2 * q4 * P.s * P.v * P.p := by
      refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lbga hMpos fun r hr hr_d ↦ ?_)
      rw [one_mul] at hr_d
      rcases hr.dvd_mul.mp hr_d with hrb | hrp
      · rcases hr.dvd_mul.mp hrb with hrp1 | hr2sv
        · rw [← hq4_eq] at hrp1
          rcases hr.dvd_mul.mp hrp1 with hr4 | hrq4
          · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 q4) P.s) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq4 2) P.s) P.v) P.p
        · rcases hr.dvd_mul.mp hr2sv with hr2s | hrv2
          · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 q4) P.s) P.v) P.p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs (2 * q4)) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrv2) (2 * q4 * P.s)) P.p
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) _
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
    calc
      4 * P.v * R ≤ 4 * P.v * (2 * q4 * P.s * P.v * P.p) := Nat.mul_le_mul_left _ hR_dvd
      _ = (4 * q4) * (2 * P.s * P.v ^ 2) * P.p := by ring
      _ = (P.p - 1) * (2 * P.s * P.v ^ 2) * P.p := by rw [hq4_eq]
      _ < P.p ^ (P.α + 1) * P.p := Nat.mul_lt_mul_of_pos_right hsub P.hp_prime.pos
      _ = P.p ^ (P.α + 2) := by rw [← pow_succ]
  have habcN : (P.p : ℝ) ^ (N * (P.α + 1)) < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
    have h1 : (P.p : ℝ) ^ (P.α + 1) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : N ≠ 0)
    rw [← pow_mul, mul_comm (P.α + 1) N, mul_pow, rpow_one_add_inv_pow_lbga (Nat.cast_nonneg R) hN] at hpow
    exact hpow
  have h4vR : (4 * (P.v : ℝ) * (R : ℝ)) ^ (N + 1) < ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast hR_le) (by positivity) (by omega)
  have hcomb : (4 * (P.v : ℝ)) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1)) <
      K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) := by
    calc
      (4 * (P.v : ℝ)) ^ (N + 1) * (P.p : ℝ) ^ (N * (P.α + 1))
          < (4 * (P.v : ℝ)) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
            mul_lt_mul_of_pos_left habcN (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (4 * (P.v : ℝ) * (R : ℝ)) ^ (N + 1) := by rw [mul_pow]; ring
      _ < K (1 / (N : ℝ)) ^ N * ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left h4vR (by positivity)
      _ = K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) := by rw [← pow_mul]
  have hR_split : K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((P.α + 2) * (N + 1)) =
      (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2)) * (P.p : ℝ) ^ (N * (P.α + 1)) := by
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [hR_split] at hcomb
  have h4v_bd : (4 * (P.v : ℝ)) ^ (N + 1) < K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2) :=
    lt_of_mul_lt_mul_right hcomb (by positivity)
  refine ⟨h4v_bd, fun h_exp ↦ ?_⟩
  have hpα_lt_σ : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
    rw [← P.hsigma_p, sigma_one_prime_pow P.hp_prime]
    have hsplit : P.p ^ P.α < ∑ i ∈ Finset.range (P.α + 1), P.p ^ i := by
      have h0 : 0 ∈ Finset.range P.α := Finset.mem_range.mpr (by omega)
      have h1 : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, h0⟩
      rw [Finset.sum_range_succ]
      omega
    exact hsplit
  have h8p_lt : 8 * P.p ^ P.α < P.s * (4 * P.v) ^ 2 := by
    calc 8 * P.p ^ P.α < 8 * (2 * P.s * P.v ^ 2) := Nat.mul_lt_mul_of_pos_left hpα_lt_σ (by decide)
      _ = P.s * (4 * P.v) ^ 2 := by ring
  have h8p_pow : (8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * P.α) <
      (P.s : ℝ) ^ (N + 1) * ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 2 := by
    have hnat : (8 * P.p ^ P.α) ^ (N + 1) < (P.s * (4 * P.v) ^ 2) ^ (N + 1) :=
      Nat.pow_lt_pow_left h8p_lt (by omega)
    have hr : (8 * (P.p : ℝ) ^ P.α) ^ (N + 1) < ((P.s : ℝ) * (4 * (P.v : ℝ)) ^ 2) ^ (N + 1) := by
      exact_mod_cast hnat
    rw [mul_pow, mul_pow] at hr
    conv_lhs at hr => rw [← pow_mul, mul_comm P.α (N + 1)]
    conv_rhs at hr => rw [← pow_mul, mul_comm 2 (N + 1), pow_mul]
    exact hr
  have h4v_sq : ((4 * (P.v : ℝ)) ^ (N + 1)) ^ 2 <
      (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2)) ^ 2 :=
    pow_lt_pow_left₀ h4v_bd (by positivity) (by decide : 2 ≠ 0)
  have hR_sq : (P.s : ℝ) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (P.α + N + 2)) ^ 2 =
      (K (1 / (N : ℝ)) ^ (2 * N) * (P.s : ℝ) ^ (N + 1)) * (P.p : ℝ) ^ (2 * P.α + 2 * N + 4) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [show N * 2 = 2 * N by ring, show (P.α + N + 2) * 2 = 2 * P.α + 2 * N + 4 by ring]
    ring
  have hL_split : (8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N + 1) * P.α) =
      ((8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((N - 1) * P.α - (2 * N + 4))) *
        (P.p : ℝ) ^ (2 * P.α + 2 * N + 4) := by
    rw [mul_assoc, ← pow_add]; congr 2
    zify [hN, h_exp]
    ring
  have hfinal := lt_trans h8p_pow (mul_lt_mul_of_pos_left h4v_sq (by positivity))
  rw [hL_split, hR_sq] at hfinal
  exact lt_of_mul_lt_mul_right hfinal (by positivity)

/-- **[Bloc 2 — Thm 5 : Préimages `(B1) + (B2)` paramétrique universel (`5 ≤ P.α`, `1 ≤ N`)]** :
Pour tout `q ∈ P.m.primeFactors`, `P.m < P.p ^ P.α`, `1 ≤ a`, `P.p ^ a ∣ σ 1 (q ^ (2 * e))`,
et tout `1 ≤ N`, on a `(P.p : ℝ) ^ ((a - 1) * ((3 * N + 1) * e - N - 2)) < K (1 / N) ^ (3 * N * e) * P.p ^ ((P.α + 1) * (N + 2 * e + 2))`. -/
theorem alpha_ge_five_preimage_eq1_abc_param
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q a : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α)
    (hq : q ∈ P.m.primeFactors) (ha1 : 1 ≤ a)
    (ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (N : ℕ) (hN : 1 ≤ N) :
    let e := P.m.factorization q
    (P.p : ℝ) ^ ((a - 1) * ((3 * N + 1) * e - N - 2)) <
      K (1 / (N : ℝ)) ^ (3 * N * e) * (P.p : ℝ) ^ ((P.α + 1) * (N + 2 * e + 2)) := by
  intro e
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : 2 ≤ q := hq_p.two_le
  have he_pos : 1 ≤ e :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_lbga P).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_pp_pos_lbga hq_p (2 * e)
  obtain ⟨D, hD_eq⟩ := ha_dvd
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [mul_zero] at hD_eq; exact (hσ_pos.ne' hD_eq).elim
    · exact hD
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_p.pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε
  have heq : 1 + (q - 1) * (P.p ^ a * D) = q ^ (2 * e + 1) := by
    rw [← hD_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_p (2 * e)
  have hb_pos : 0 < (q - 1) * (P.p ^ a * D) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos P.hp_prime.pos a) hD_pos)
  have habc := hbound 1 ((q - 1) * (P.p ^ a * D)) (q ^ (2 * e + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((q - 1) * (P.p ^ a * D)) * q ^ (2 * e + 1))
  have hR_le_1 : R ≤ (q - 1) * P.p * D * q := by
    have hMpos : 0 < (q - 1) * P.p * D * q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hD_pos) hq_p.pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lbga hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) D) q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) D) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrD ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  set M' : ℕ := P.m / q ^ e
  have hqe_dvd_m : q ^ e ∣ P.m := Nat.ordProj_dvd P.m q
  have hm_split : q ^ e * M' = P.m := Nat.mul_div_cancel' hqe_dvd_m
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd (m_pos_lbga P) hqe_dvd_m) (pow_pos hq_p.pos e)
  have hR_le_2 : R ≤ (q - 1) * P.p * M' * q := by
    have hMpos : 0 < (q - 1) * P.p * M' * q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hM'_pos) hq_p.pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lbga hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) M') q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
        · have hr_σ : r ∣ σ 1 (q ^ (2 * e)) := by rw [hD_eq]; exact dvd_mul_of_dvd_right hrD _
          rcases hr.dvd_mul.mp (dvd_trans hr_σ (sigma_prime_pow_dvd_sigma_m_sq_lbga P hq)) with hrp | hrd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
          · have hd_m2 : P.index ∣ P.m ^ 2 :=
              ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            have hr_m : r ∣ P.m := hr.dvd_of_dvd_pow (dvd_trans hrd hd_m2)
            have hr_ne_q : r ≠ q := fun heq_rq ↦ by
              have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * e)
              exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (heq_rq ▸ dvd_rfl) hr_σ)
            have hr_M' : r ∣ M' :=
              (((Nat.coprime_primes hr hq_p).mpr hr_ne_q).pow_right e).dvd_of_dvd_mul_left (hm_split.symm ▸ hr_m)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_M' ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  have habcN : (q : ℝ) ^ (N * (2 * e + 1)) < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
    have h1 : (q : ℝ) ^ (2 * e + 1) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : N ≠ 0)
    rw [← pow_mul, mul_comm (2 * e + 1) N, mul_pow, rpow_one_add_inv_pow_lbga (Nat.cast_nonneg R) hN] at hpow
    exact hpow
  have hB1 : (P.p : ℝ) ^ ((N + 1) * (a - 1)) < K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 2 * e + 2) := by
    have hpR_nat : P.p ^ (a - 1) * R < q ^ (2 * e + 2) := by
      have hpa_eq : P.p ^ (a - 1) * P.p = P.p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha1]
      have hsub_lt : (q - 1) * (P.p ^ a * D) < q ^ (2 * e + 1) := by omega
      calc
        P.p ^ (a - 1) * R ≤ P.p ^ (a - 1) * ((q - 1) * P.p * D * q) := Nat.mul_le_mul_left _ hR_le_1
        _ = (q - 1) * ((P.p ^ (a - 1) * P.p) * D) * q := by ring
        _ = (q - 1) * (P.p ^ a * D) * q := by rw [hpa_eq]
        _ < q ^ (2 * e + 1) * q := Nat.mul_lt_mul_of_pos_right hsub_lt hq_p.pos
        _ = q ^ (2 * e + 2) := by rw [← pow_succ]
    have hpR_r : ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ (N + 1) < ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) :=
      pow_lt_pow_left₀ (by exact_mod_cast hpR_nat) (by positivity) (by omega)
    have hcomb : ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) <
        K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) := by
      calc
        ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1))
            < ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
              mul_lt_mul_of_pos_left habcN (by positivity)
        _ = K (1 / (N : ℝ)) ^ N * ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ (N + 1) := by rw [mul_pow]; ring
        _ < K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left hpR_r (by positivity)
    have hL : ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) =
        (P.p : ℝ) ^ ((N + 1) * (a - 1)) * (q : ℝ) ^ (N * (2 * e + 1)) := by
      rw [← pow_mul, mul_comm (a - 1) (N + 1)]
    have hR : K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) =
        (K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 2 * e + 2)) * (q : ℝ) ^ (N * (2 * e + 1)) := by
      rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hB2 : (q : ℝ) ^ ((3 * N + 1) * e - N - 2) <
      K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((N + 1) * (P.α + 1)) := by
    have hqR_nat : q ^ e * R < q ^ 2 * P.p ^ (P.α + 1) := by
      have hq1_lt : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq_p.pos
      calc
        q ^ e * R ≤ q ^ e * ((q - 1) * P.p * M' * q) := Nat.mul_le_mul_left _ hR_le_2
        _ = ((q - 1) * q) * (P.p * (q ^ e * M')) := by ring
        _ = ((q - 1) * q) * (P.p * P.m) := by rw [hm_split]
        _ < q ^ 2 * (P.p * P.p ^ P.α) :=
            Nat.mul_lt_mul_of_lt_of_lt hq1_lt (Nat.mul_lt_mul_of_pos_left hm_lt P.hp_prime.pos)
        _ = q ^ 2 * P.p ^ (P.α + 1) := by rw [pow_succ' P.p P.α]
    have hqR_r : ((q : ℝ) ^ e * (R : ℝ)) ^ (N + 1) < ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) :=
      pow_lt_pow_left₀ (by exact_mod_cast hqR_nat) (by positivity) (by omega)
    have hcomb : ((q : ℝ) ^ e) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) <
        K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) := by
      calc
        ((q : ℝ) ^ e) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1))
            < ((q : ℝ) ^ e) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
              mul_lt_mul_of_pos_left habcN (by positivity)
        _ = K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ e * (R : ℝ)) ^ (N + 1) := by rw [mul_pow]; ring
        _ < K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left hqR_r (by positivity)
    have hL : ((q : ℝ) ^ e) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) =
        (q : ℝ) ^ ((3 * N + 1) * e - N - 2) * (q : ℝ) ^ (2 * (N + 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
      have h1 : e * (N + 1) + N * (2 * e + 1) = (3 * N + 1) * e + N := by ring
      have h2 : N + 2 ≤ (3 * N + 1) * e := by
        have : (3 * N + 1) * 1 ≤ (3 * N + 1) * e := Nat.mul_le_mul_left _ he_pos
        omega
      omega
    have hR : K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) =
        (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((N + 1) * (P.α + 1))) * (q : ℝ) ^ (2 * (N + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (P.α + 1) (N + 1)]; ring
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  set A : ℕ := (3 * N + 1) * e - N - 2
  set B : ℕ := N + 2 * e + 2
  have hA_pos : 0 < A := by
    have : (3 * N + 1) * 1 ≤ (3 * N + 1) * e := Nat.mul_le_mul_left _ he_pos
    omega
  have hB_pos : 0 < B := by omega
  have hAB_sum : A + B = 3 * (N + 1) * e := by
    have hsub : N + 2 ≤ (3 * N + 1) * e := by
      have : (3 * N + 1) * 1 ≤ (3 * N + 1) * e := Nat.mul_le_mul_left _ he_pos
      omega
    dsimp only [A, B]
    have h1 : (3 * N + 1) * e - N - 2 = (3 * N + 1) * e - (N + 2) := Nat.sub_sub _ _ _
    rw [h1]
    zify [hsub]
    ring
  have hB1_pow := pow_lt_pow_left₀ hB1 (by positivity) hA_pos.ne'
  have hB2_pow := pow_lt_pow_left₀ hB2 (by positivity) hB_pos.ne'
  have hprod := mul_lt_mul'' hB1_pow hB2_pow (by positivity) (by positivity)
  have hL_p : ((P.p : ℝ) ^ ((N + 1) * (a - 1))) ^ A * ((q : ℝ) ^ A) ^ B =
      ((P.p : ℝ) ^ ((a - 1) * A)) ^ (N + 1) * (q : ℝ) ^ (A * B) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 2; ring
  have hR_p : (K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ B) ^ A *
      (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((N + 1) * (P.α + 1))) ^ B =
      (K (1 / (N : ℝ)) ^ (3 * N * e) * (P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) * (q : ℝ) ^ (A * B) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hK_exp : K (1 / (N : ℝ)) ^ (N * A) * K (1 / (N : ℝ)) ^ (N * B) =
        (K (1 / (N : ℝ)) ^ (3 * N * e)) ^ (N + 1) := by
      rw [← pow_add, ← pow_mul]; congr 1
      calc N * A + N * B = N * (A + B) := by ring
        _ = N * (3 * (N + 1) * e) := by rw [hAB_sum]
        _ = 3 * N * e * (N + 1) := by ring
    have hp_exp : (P.p : ℝ) ^ ((N + 1) * (P.α + 1) * B) =
        ((P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) := by rw [← pow_mul]; congr 1; ring
    have hq_exp : (q : ℝ) ^ (B * A) = (q : ℝ) ^ (A * B) := by rw [mul_comm]
    calc
      K (1 / (N : ℝ)) ^ (N * A) * (q : ℝ) ^ (B * A) *
          (K (1 / (N : ℝ)) ^ (N * B) * (P.p : ℝ) ^ ((N + 1) * (P.α + 1) * B))
          = (K (1 / (N : ℝ)) ^ (N * A) * K (1 / (N : ℝ)) ^ (N * B)) *
              (P.p : ℝ) ^ ((N + 1) * (P.α + 1) * B) * (q : ℝ) ^ (B * A) := by ring
      _ = (K (1 / (N : ℝ)) ^ (3 * N * e)) ^ (N + 1) *
            ((P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) * (q : ℝ) ^ (A * B) := by
              rw [hK_exp, hp_exp, hq_exp]
      _ = (K (1 / (N : ℝ)) ^ (3 * N * e) * (P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) *
            (q : ℝ) ^ (A * B) := by rw [mul_pow]
  rw [hL_p, hR_p] at hprod
  have hpow_lt := lt_of_mul_lt_mul_right hprod (by positivity)
  exact lt_of_pow_lt_pow_left₀ (N + 1) (by positivity) hpow_lt

private theorem thirteen_add_one_sq_lt_lbga (Q : ℕ) (hQ : 6 ≤ Q) :
    13 * (Q + 1) ^ 2 < 18 * Q ^ 2 := by nlinarith

private theorem nine_sq_three_prod_sq_le_lbga (A B : ℕ) (hBA : B ≤ A) :
    9 * A ^ 2 + 3 * B * A + B ^ 2 ≤ 13 * A ^ 2 := by nlinarith

private theorem reciprocity_ternary_abc_core_lbga
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {p a L X : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hL_pos : 0 < L) (hX_pos : 0 < X)
    (heq : 3 + X ^ 2 = 4 * L * p ^ a)
    (N : ℕ) (hN : 1 ≤ N) :
    (4 : ℝ) ^ (2 * N) * (p : ℝ) ^ (2 * N * a) <
      K (1 / (N : ℝ)) ^ (2 * N) * 144 ^ (N + 1) * (L : ℝ) ^ (N + 3) * (p : ℝ) ^ ((N + 1) * (a + 2)) := by
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε
  have hstep : ((4 * L * p ^ a : ℕ) : ℝ) <
      K (1 / (N : ℝ)) * ((6 * X * L * p : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
    by_cases h3X : 3 ∣ X
    · obtain ⟨W, hW⟩ := h3X
      have hW_pos : 0 < W := by omega
      have h3_dvd_rhs : 3 ∣ 4 * L * p ^ a := by
        rw [← heq, hW]; exact ⟨1 + 3 * W ^ 2, by ring⟩
      have h3_not_p : ¬ 3 ∣ p := fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
        omega
      have h3_dvd_L : 3 ∣ L := by
        have hcop : Nat.Coprime 3 (4 * p ^ a) :=
          (by decide : Nat.Coprime 3 4).mul_right (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3_not_p).pow_right a)
        exact hcop.dvd_of_dvd_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using h3_dvd_rhs)
      obtain ⟨L', hL'⟩ := h3_dvd_L
      have hL'_pos : 0 < L' := by omega
      have heq' : 1 + 3 * W ^ 2 = 4 * L' * p ^ a := by
        have h3eq : 3 * (1 + 3 * W ^ 2) = 3 * (4 * L' * p ^ a) := by
          calc 3 * (1 + 3 * W ^ 2) = 3 + (3 * W) ^ 2 := by ring
            _ = 3 + X ^ 2 := by rw [← hW]
            _ = 4 * L * p ^ a := heq
            _ = 4 * (3 * L') * p ^ a := by rw [hL']
            _ = 3 * (4 * L' * p ^ a) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3eq
      have habc := hbound 1 (3 * W ^ 2) (4 * L' * p ^ a)
        Nat.zero_lt_one (by positivity) heq' (Nat.coprime_one_left _)
      set R' : ℕ := radical (1 * (3 * W ^ 2) * (4 * L' * p ^ a))
      have hMpos : 0 < 6 * W * L' * p := by positivity
      have hR'_le : R' ≤ 6 * W * L' * p := by
        refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lbga hMpos fun r hr hr_d ↦ ?_)
        rw [one_mul] at hr_d
        rcases hr.dvd_mul.mp hr_d with hr3W | hr4Lp
        · rcases hr.dvd_mul.mp hr3W with hr3 | hrW2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr3 (by decide : 3 ∣ 6)) W) L') p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrW2) 6) L') p
        · rcases hr.dvd_mul.mp hr4Lp with hr4L | hrpa
          · rcases hr.dvd_mul.mp hr4L with hr4 | hrL'
            · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr2 (by decide : 2 ∣ 6)) W) L') p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrL' (6 * W)) p
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrpa) _
      have h3R'_le : 3 * R' ≤ 6 * X * L * p := by
        have h1 : 3 * (6 * W * L' * p) = 2 * X * L * p := by rw [hW, hL']; ring
        nlinarith
      have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
        calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
          _ ≤ (3 : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hcast_eq : ((4 * L * p ^ a : ℕ) : ℝ) = 3 * ((4 * L' * p ^ a : ℕ) : ℝ) := by
        rw [hL']; push_cast; ring
      rw [hcast_eq]
      calc
        3 * ((4 * L' * p ^ a : ℕ) : ℝ)
            < 3 * (K (1 / (N : ℝ)) * (R' : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ))) :=
              mul_lt_mul_of_pos_left habc (by norm_num)
        _ = K (1 / (N : ℝ)) * ((3 : ℝ) * (R' : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ))) := by ring
        _ ≤ K (1 / (N : ℝ)) * ((3 : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) * (R' : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3_le (by positivity)) hK_pos.le
        _ = K (1 / (N : ℝ)) * ((3 * (R' : ℝ)) ^ (1 + (1 : ℝ) / (N : ℝ))) := by
              rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg R')]
        _ ≤ K (1 / (N : ℝ)) * ((6 * X * L * p : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hK_pos.le
              exact_mod_cast h3R'_le
    · have hcop : Nat.Coprime 3 (X ^ 2) :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3X).pow_right 2
      have habc := hbound 3 (X ^ 2) (4 * L * p ^ a)
        (by decide) (by positivity) heq hcop
      set R : ℕ := radical (3 * X ^ 2 * (4 * L * p ^ a))
      have hMpos : 0 < 6 * X * L * p := by positivity
      have hR_le : R ≤ 6 * X * L * p := by
        refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lbga hMpos fun r hr hr_d ↦ ?_)
        rcases hr.dvd_mul.mp hr_d with hr3X | hr4Lp
        · rcases hr.dvd_mul.mp hr3X with hr3 | hrX2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr3 (by decide : 3 ∣ 6)) X) L) p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrX2) 6) L) p
        · rcases hr.dvd_mul.mp hr4Lp with hr4L | hrpa
          · rcases hr.dvd_mul.mp hr4L with hr4 | hrL
            · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hr2 (by decide : 2 ∣ 6)) X) L) p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrL (6 * X)) p
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrpa) _
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg R) (by exact_mod_cast hR_le) (by positivity)) hK_pos.le)
  have hpowN := pow_lt_pow_left₀ hstep (by positivity) (by omega : N ≠ 0)
  rw [mul_pow, rpow_one_add_inv_pow_lbga (by positivity) hN] at hpowN
  have hsq := pow_lt_pow_left₀ hpowN (by positivity) (by decide : 2 ≠ 0)
  have hX2_lt : (X : ℝ) ^ 2 < 4 * (L : ℝ) * (p : ℝ) ^ a := by
    have : X ^ 2 < 4 * L * p ^ a := by omega
    exact_mod_cast this
  have h6_sq : (((6 * X * L * p : ℕ) : ℝ) ^ (N + 1)) ^ 2 <
      (144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ (N + 1) := by
    rw [← pow_mul, mul_comm (N + 1) 2, pow_mul]
    refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
    have hL1 : (((6 * X * L * p : ℕ) : ℝ)) ^ 2 = 36 * (X : ℝ) ^ 2 * (L : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
      push_cast; ring
    rw [hL1]
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hX2_lt (by norm_num : (0 : ℝ) < 36))
      (by positivity : (0 : ℝ) < (L : ℝ) ^ 2 * (p : ℝ) ^ 2)
    calc
      36 * (X : ℝ) ^ 2 * (L : ℝ) ^ 2 * (p : ℝ) ^ 2
          = 36 * (X : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (p : ℝ) ^ 2) := by ring
      _ < 36 * (4 * (L : ℝ) * (p : ℝ) ^ a) * ((L : ℝ) ^ 2 * (p : ℝ) ^ 2) := hmul
      _ = 144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2) := by rw [pow_add]; ring
  have hcomb : (((4 * L * p ^ a : ℕ) : ℝ) ^ N) ^ 2 <
      (K (1 / (N : ℝ)) ^ N) ^ 2 * (144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ (N + 1) := by
    rw [mul_pow] at hsq
    exact lt_trans hsq (mul_lt_mul_of_pos_left h6_sq (by positivity))
  have hL_rew : (((4 * L * p ^ a : ℕ) : ℝ) ^ N) ^ 2 =
      ((4 : ℝ) ^ (2 * N) * (p : ℝ) ^ (2 * N * a)) * (L : ℝ) ^ (2 * N) := by
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul]
    rw [show a * (N * 2) = 2 * N * a by ring, show N * 2 = 2 * N by ring]
    ring
  have hR_rew : (K (1 / (N : ℝ)) ^ N) ^ 2 * (144 * (L : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ (N + 1) =
      (K (1 / (N : ℝ)) ^ (2 * N) * 144 ^ (N + 1) * (L : ℝ) ^ (N + 3) * (p : ℝ) ^ ((N + 1) * (a + 2))) *
        (L : ℝ) ^ (2 * N) := by
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [show N * 2 = 2 * N by ring, show (a + 2) * (N + 1) = (N + 1) * (a + 2) by ring]
    have hLexp : (L : ℝ) ^ (3 * (N + 1)) = (L : ℝ) ^ (N + 3) * (L : ℝ) ^ (2 * N) := by
      rw [← pow_add]; congr 1; ring
    rw [hLexp]; ring
  rw [hL_rew, hR_rew] at hcomb
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem reciprocity_abc_n_lt_three75_K144_lbga
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n a : ℕ} (P : OddPerfectParams n) (_hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (ha_thresh : 29 * P.α + 77 ≤ 77 * a)
    (hrec_abc : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a) <
      (3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (54 * ((P.α + 1) / 2) + 50)) :
    (n : ℝ) < (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := by
  have hK7 : (7 : ℝ) < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  have hK1 : (1 : ℝ) < K (1 / 24) := by linarith
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hk_eq : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
  have h54k : 54 * ((P.α + 1) / 2) + 50 = 27 * P.α + 77 := by omega
  rw [h54k] at hrec_abc
  have hp2a : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α) < (3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 := by
    have hsplit : (P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77) ≤ (P.p : ℝ) ^ (77 * a) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by omega)
    have h1 : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77) <
        ((3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48) * (P.p : ℝ) ^ (27 * P.α + 77) := by
      calc (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77)
          = (2 : ℝ) ^ 23 * ((P.p : ℝ) ^ (2 * P.α) * (P.p : ℝ) ^ (27 * P.α + 77)) := by ring
        _ ≤ (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a) := mul_le_mul_of_nonneg_left hsplit (by positivity)
        _ < (3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (27 * P.α + 77) := hrec_abc
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hn2_lt : (n : ℝ) ^ 2 < ((P.p : ℝ) ^ (2 * P.α)) ^ 3 := by
    have hnat : n ^ 2 < (P.p ^ (2 * P.α)) ^ 3 := by
      have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      have hn3 : n < (P.p ^ P.α) ^ 3 := by
        calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
          _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos P.α)
          _ = (P.p ^ P.α) ^ 3 := by ring
      calc n ^ 2 < ((P.p ^ P.α) ^ 3) ^ 2 := Nat.pow_lt_pow_left hn3 (by decide)
        _ = (P.p ^ (2 * P.α)) ^ 3 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    exact_mod_cast hnat
  have hcube := pow_lt_pow_left₀ hp2a (by positivity) (by decide : 3 ≠ 0)
  have h2_69 : (2 : ℝ) ^ 69 * (n : ℝ) ^ 2 < (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144 := by
    have hL : ((2 : ℝ) ^ 23 * (P.p : ℝ) ^ (2 * P.α)) ^ 3 = (2 : ℝ) ^ 69 * ((P.p : ℝ) ^ (2 * P.α)) ^ 3 := by
      rw [mul_pow, ← pow_mul]
    have hR : ((3 : ℝ) ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48) ^ 3 = (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144 := by
      ring
    rw [hL, hR] at hcube
    exact lt_trans (mul_lt_mul_of_pos_left hn2_lt (by positivity)) hcube
  have h7_le : (7 : ℝ) ^ 81 ≤ (2 : ℝ) ^ 69 * K (1 / 24) ^ 144 := by
    have h1 : (7 : ℝ) ^ 81 < K (1 / 24) ^ 81 := pow_lt_pow_left₀ hK7 (by norm_num) (by decide)
    have h2 : K (1 / 24) ^ 81 ≤ K (1 / 24) ^ 144 := pow_le_pow_right₀ hK1.le (by decide)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ 69 := one_le_pow₀ (by norm_num)
    calc (7 : ℝ) ^ 81 ≤ K (1 / 24) ^ 144 := le_trans h1.le h2
      _ = 1 * K (1 / 24) ^ 144 := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ 69 * K (1 / 24) ^ 144 := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hfinal2 : (2 : ℝ) ^ 69 * (n : ℝ) ^ 2 < (2 : ℝ) ^ 69 * ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 := by
    have hR : (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144 ≤
        (2 : ℝ) ^ 69 * ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h7_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ 150 * K (1 / 24) ^ 144)
      calc (3 : ℝ) ^ 150 * 7 ^ 81 * K (1 / 24) ^ 144
          = (3 : ℝ) ^ 150 * K (1 / 24) ^ 144 * 7 ^ 81 := by ring
        _ ≤ (3 : ℝ) ^ 150 * K (1 / 24) ^ 144 * ((2 : ℝ) ^ 69 * K (1 / 24) ^ 144) := hmul
        _ = (2 : ℝ) ^ 69 * ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 := by ring
    exact lt_of_lt_of_le h2_69 hR
  have hn2_final : (n : ℝ) ^ 2 < ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) ^ 2 :=
    lt_of_mul_lt_mul_left hfinal2 (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hn2_final

/-- **[Bloc 2 — Thm 6 : Percée Réciprocité-*abc* unifiée sur `3 + X ^ 2 = 4 * L * p ^ a` (`0` facteur `3` parasite)]** :
Pour tout `5 ≤ P.α`, `q ∣ P.s * P.v`, `1 ≤ a ≤ (P.α + 1) / 2`, `P.p ^ a ∣ q ^ 2 + q + 1`,
et tout `N ≥ 1` :
- `(2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) * P.p ^ ((3 * N + 5) * a) < 144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / N) ^ (2 * N) * P.p ^ ((2 * N + 6) * k + (2 * N + 2))` ;
- à `N = 24` : `(2 : ℝ) ^ 23 * P.p ^ (77 * a) < 3 ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * P.p ^ (54 * k + 50)` ;
- si de plus `P.m < P.p ^ P.α` et `29 * P.α + 77 ≤ 77 * a`, alors `(n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144`. -/
theorem alpha_ge_five_reciprocity_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q a : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hq : q.Prime) (hq_sv : q ∣ P.s * P.v)
    (_ha1 : 1 ≤ a) (ha_le : a ≤ (P.α + 1) / 2)
    (ha_dvd : P.p ^ a ∣ q ^ 2 + q + 1) :
    let k := (P.α + 1) / 2
    (∀ N : ℕ, 1 ≤ N →
      (2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) * (P.p : ℝ) ^ ((3 * N + 5) * a) <
        144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) *
          (P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2))) ∧
    ((2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a) <
      3 ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (54 * k + 50)) ∧
    (P.m < P.p ^ P.α → 29 * P.α + 77 ≤ 77 * a → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144) := by
  intro k
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hq_odd : Odd q := by
    have hq_m : q ∣ P.m := by
      have hm_eq : P.m = P.s * P.v * P.u := by dsimp only [OddPerfectParams.m]; ring
      exact hm_eq ▸ dvd_mul_of_dvd_left hq_sv P.u
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hq_m (by decide)) _
    have hq_ne2 : q ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hq_n))
    exact hq.odd_of_ne_two hq_ne2
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hpk_odd : Odd (P.p ^ k) := (P.hp_prime.odd_of_ne_two (by omega)).pow
  have hpk6 : 6 ≤ P.p ^ k := by
    have h125 : 125 ≤ P.p ^ 3 := by
      calc 125 = 5 ^ 3 := by decide
        _ ≤ P.p ^ 3 := Nat.pow_le_pow_left hp5 3
    exact le_trans (by decide : 6 ≤ 125) (le_trans h125 (Nat.pow_le_pow_right P.hp_prime.pos hk3))
  have hpk4 : 4 ∣ P.p ^ k - 1 := by
    have hmod : P.p ^ k % 4 = 1 := by rw [Nat.pow_mod, P.hp4, one_pow]; decide
    omega
  have hσ_split : 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    have h1 : (P.p - 1) * (2 * (P.s * P.v ^ 2)) = (P.p - 1) * (σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1)) := by
      have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      have hpow : P.p ^ (P.α + 1) = P.p ^ k * P.p ^ k := by rw [← pow_add, show k + k = P.α + 1 by omega]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hg2
      rw [show 2 * (P.s * P.v ^ 2) = 2 * P.s * P.v ^ 2 by ring, ← P.hsigma_p]
      have hge1 : 1 ≤ P.p ^ k := by omega
      have hge2 : 1 ≤ P.p ^ (P.α + 1) := by omega
      zify [hge1, hge2] at hg1 hg2 hpow ⊢
      have ha : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ P.α) : ℤ) = (P.p : ℤ) ^ (P.α + 1) - 1 := by
        have h1le : 1 ≤ P.p := by omega
        zify [h1le] at hg1; linarith
      have hb : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (k - 1)) : ℤ) = (P.p : ℤ) ^ k - 1 := by
        have h1le : 1 ≤ P.p := by omega
        zify [h1le] at hg2; linarith
      have h1le : 1 ≤ P.p := by omega
      rw [Nat.cast_sub h1le, Nat.cast_one]
      calc ((P.p : ℤ) - 1) * (σ 1 (P.p ^ P.α) : ℤ)
          = (P.p : ℤ) ^ (P.α + 1) - 1 := ha
        _ = (P.p : ℤ) ^ k * (P.p : ℤ) ^ k - 1 := by exact_mod_cast (by rw [hpow] : (P.p ^ (P.α + 1) : ℤ) - 1 = (P.p ^ k * P.p ^ k : ℤ) - 1)
        _ = ((P.p : ℤ) ^ k - 1) * ((P.p : ℤ) ^ k + 1) := by ring
        _ = (((P.p : ℤ) - 1) * (σ 1 (P.p ^ (k - 1)) : ℤ)) * ((P.p : ℤ) ^ k + 1) := by rw [← hb]
        _ = ((P.p : ℤ) - 1) * ((σ 1 (P.p ^ (k - 1)) : ℤ) * ((P.p : ℤ) ^ k + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1) h1
  have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := by obtain ⟨t, ht⟩ := hpk_odd; omega
  have hsv2_split : P.s * P.v ^ 2 = σ 1 (P.p ^ (k - 1)) * ((P.p ^ k + 1) / 2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have hmul : σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) =
        σ 1 (P.p ^ (k - 1)) * (2 * ((P.p ^ k + 1) / 2)) := congrArg (σ 1 (P.p ^ (k - 1)) * ·) h2pk.symm
    linarith [hσ_split, hmul]
  have hσ_dvd_q4 : σ 1 (P.p ^ (k - 1)) ∣ (P.p ^ k - 1) / 4 := by
    have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at hg2
    have h4p : 4 ∣ P.p - 1 := by have := P.hp4; omega
    refine ⟨(P.p - 1) / 4, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    rw [Nat.mul_div_cancel' hpk4]
    have h4p_eq : 4 * ((P.p - 1) / 4) = P.p - 1 := Nat.mul_div_cancel' h4p
    have hmul : (P.p - 1) * σ 1 (P.p ^ (k - 1)) = 4 * ((P.p - 1) / 4) * σ 1 (P.p ^ (k - 1)) :=
      congrArg (· * σ 1 (P.p ^ (k - 1))) h4p_eq.symm
    linarith [show P.p ^ k - 1 = (P.p - 1) * σ 1 (P.p ^ (k - 1)) by omega, hmul]
  have hpa_dvd_pk : P.p ^ a ∣ P.p ^ k := pow_dvd_pow P.p ha_le
  have hpa_le_phi : P.p ^ a ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) ha_dvd
  have hq_sv2 : q ∣ P.s * P.v ^ 2 := by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v
  rw [hsv2_split] at hq_sv2
  have hLX : ∃ L X : ℕ, 0 < L ∧ 0 < X ∧ 3 + X ^ 2 = 4 * L * P.p ^ a ∧ 2 * L * P.p ^ (2 * a) < 7 * P.p ^ (2 * k) := by
    rcases hq.dvd_mul.mp hq_sv2 with hqA | hqB
    · obtain ⟨M, hM⟩ := dvd_trans hqA hσ_dvd_q4
      set L0 : ℕ := 4 * M
      have h4eq : 4 * ((P.p ^ k - 1) / 4) = P.p ^ k - 1 := Nat.mul_div_cancel' hpk4
      have hL0q : L0 * q = P.p ^ k - 1 := by
        calc L0 * q = 4 * (q * M) := by dsimp only [L0]; ring
          _ = 4 * ((P.p ^ k - 1) / 4) := by rw [← hM]
          _ = P.p ^ k - 1 := h4eq
      have hL0_ge4 : 4 ≤ L0 := by
        rcases Nat.eq_zero_or_pos M with rfl | hMp
        · dsimp only [L0] at hL0q; rw [mul_zero, zero_mul] at hL0q; omega
        · dsimp only [L0]; omega
      have hid : L0 ^ 2 * (q ^ 2 + q + 1) + (2 * P.p ^ k + L0) =
          (P.p ^ k) ^ 2 + L0 * P.p ^ k + L0 ^ 2 + 1 := by
        have h1 : L0 * q + 1 = P.p ^ k := by omega
        zify at h1 ⊢
        have h3 : (L0 : ℤ) * (q : ℤ) = (P.p ^ k : ℤ) - 1 := by linarith
        have h2Z : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
            ((L0 : ℤ) * (q : ℤ)) ^ 2 + (L0 : ℤ) * ((L0 : ℤ) * (q : ℤ)) + (L0 : ℤ) ^ 2 := by ring
        rw [h2Z, h3]; ring
      have hsub : L0 ≤ L0 ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L0 (by omega)
      have hpa_dvd_L0 : P.p ^ a ∣ L0 ^ 2 - L0 + 1 := by
        have hZ : (P.p ^ a : ℤ) ∣ (L0 : ℤ) ^ 2 - (L0 : ℤ) + 1 := by
          have hd : (P.p ^ a : ℤ) ∣ (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) := by
            obtain ⟨t, ht⟩ := ha_dvd
            refine ⟨(L0 : ℤ) ^ 2 * (t : ℤ), ?_⟩
            have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (P.p ^ a : ℤ) * (t : ℤ) := by exact_mod_cast ht
            rw [htZ]; ring
          have hidZ : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) =
              (P.p ^ k : ℤ) * ((P.p ^ k : ℤ) + (L0 : ℤ) - 2) + ((L0 : ℤ) ^ 2 - (L0 : ℤ) + 1) := by
            have hcast : (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) + (2 * (P.p ^ k : ℤ) + (L0 : ℤ)) =
                (P.p ^ k : ℤ) ^ 2 + (L0 : ℤ) * (P.p ^ k : ℤ) + (L0 : ℤ) ^ 2 + 1 := by exact_mod_cast hid
            linarith
          rw [hidZ] at hd
          have hpa_pkZ : (P.p ^ a : ℤ) ∣ (P.p ^ k : ℤ) := by exact_mod_cast hpa_dvd_pk
          exact (Int.dvd_add_right (dvd_mul_of_dvd_left hpa_pkZ _)).mp hd
        have hZnat : ((P.p ^ a : ℕ) : ℤ) ∣ (((L0 ^ 2 - L0 + 1 : ℕ) : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_one]
          exact hZ
        exact Int.ofNat_dvd.mp hZnat
      obtain ⟨L, hL⟩ := hpa_dvd_L0
      have hL_pos : 0 < L := by
        rcases Nat.eq_zero_or_pos L with rfl | hpL
        · rw [mul_zero] at hL; omega
        · exact hpL
      set X : ℕ := 2 * L0 - 1
      have hX_pos : 0 < X := by omega
      have heq3 : 3 + X ^ 2 = 4 * L * P.p ^ a := by
        have h1 : 3 + X ^ 2 = 4 * (L0 ^ 2 - L0 + 1) := by
          dsimp only [X]; zify [hsub, (by omega : 1 ≤ 2 * L0)]; ring
        rw [h1, hL]; ring
      have h3L0 : 3 * L0 < P.p ^ k := by
        calc 3 * L0 = L0 * 3 := by ring
          _ ≤ L0 * q := Nat.mul_le_mul_left L0 hq3
          _ = P.p ^ k - 1 := hL0q
          _ < P.p ^ k := by omega
      have hL02_phi : L0 ^ 2 * (q ^ 2 + q + 1) < 2 * P.p ^ (2 * k) := by
        have hlhs : 9 * (L0 ^ 2 * (q ^ 2 + q + 1)) =
            9 * (P.p ^ k - 1) ^ 2 + 3 * (3 * L0) * (P.p ^ k - 1) + (3 * L0) ^ 2 := by
          have h1 : L0 * q = P.p ^ k - 1 := hL0q
          calc 9 * (L0 ^ 2 * (q ^ 2 + q + 1))
              = 9 * (L0 * q) ^ 2 + 9 * L0 * (L0 * q) + 9 * L0 ^ 2 := by ring
            _ = 9 * (P.p ^ k - 1) ^ 2 + 3 * (3 * L0) * (P.p ^ k - 1) + (3 * L0) ^ 2 := by rw [h1]; ring
        have hlt13 : 9 * (L0 ^ 2 * (q ^ 2 + q + 1)) < 13 * P.p ^ (2 * k) := by
          have h2k : (P.p ^ k) ^ 2 = P.p ^ (2 * k) := by rw [← pow_mul, mul_comm]
          have hpk_sub : P.p ^ k - 1 < P.p ^ k := by omega
          have hsq1 : 9 * (P.p ^ k - 1) ^ 2 < 9 * P.p ^ (2 * k) := by
            rw [← h2k]
            exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpk_sub (by decide)) (by decide)
          have hm1 : 3 * (3 * L0) * (P.p ^ k - 1) < 3 * P.p ^ (2 * k) := by
            rw [← h2k, sq]
            calc 3 * (3 * L0) * (P.p ^ k - 1)
                ≤ 3 * (P.p ^ k - 1) * (P.p ^ k - 1) := by
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega))
              _ < 3 * (P.p ^ k * P.p ^ k) := by
                  rw [mul_assoc]
                  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hpk_sub hpk_sub) (by decide)
          have hs2 : (3 * L0) ^ 2 < P.p ^ (2 * k) := by
            rw [← h2k]; exact Nat.pow_lt_pow_left h3L0 (by decide)
          omega
        omega
      have hL_lt_L02 : L * P.p ^ a < L0 ^ 2 := by
        rw [mul_comm L (P.p ^ a), ← hL]; omega
      have h2L_lt : 2 * L * P.p ^ (2 * a) < 7 * P.p ^ (2 * k) := by
        calc 2 * L * P.p ^ (2 * a)
            = 2 * ((L * P.p ^ a) * P.p ^ a) := by rw [show 2 * a = a + a by omega, pow_add]; ring
          _ < 2 * (L0 ^ 2 * (q ^ 2 + q + 1)) := by
              refine Nat.mul_lt_mul_of_pos_left ?_ (by decide)
              exact Nat.mul_lt_mul_of_lt_of_le' hL_lt_L02 hpa_le_phi (pow_pos P.hp_prime.pos a)
          _ < 2 * (2 * P.p ^ (2 * k)) := Nat.mul_lt_mul_of_pos_left hL02_phi (by decide)
          _ ≤ 7 * P.p ^ (2 * k) := by omega
      exact ⟨L, X, hL_pos, hX_pos, heq3, h2L_lt⟩
    · obtain ⟨M, hM⟩ := hqB
      have h2Mq : 2 * M * q = P.p ^ k + 1 := by
        calc 2 * M * q = 2 * (q * M) := by ring
          _ = 2 * ((P.p ^ k + 1) / 2) := by rw [← hM]
          _ = P.p ^ k + 1 := h2pk
      have hM_pos : 1 ≤ M := by
        rcases Nat.eq_zero_or_pos M with rfl | hpM
        · rw [mul_zero, zero_mul] at h2Mq; omega
        · exact hpM
      have hid : 4 * M ^ 2 * (q ^ 2 + q + 1) =
          (P.p ^ k) ^ 2 + 2 * (M + 1) * P.p ^ k + (4 * M ^ 2 + 2 * M + 1) := by
        calc 4 * M ^ 2 * (q ^ 2 + q + 1)
            = (2 * M * q) ^ 2 + 2 * M * (2 * M * q) + 4 * M ^ 2 := by ring
          _ = (P.p ^ k + 1) ^ 2 + 2 * M * (P.p ^ k + 1) + 4 * M ^ 2 := by rw [h2Mq]
          _ = (P.p ^ k) ^ 2 + 2 * (M + 1) * P.p ^ k + (4 * M ^ 2 + 2 * M + 1) := by ring
      have hpa_dvd_4M : P.p ^ a ∣ 4 * M ^ 2 + 2 * M + 1 := by
        have hd1 : P.p ^ a ∣ (P.p ^ k) ^ 2 + 2 * (M + 1) * P.p ^ k + (4 * M ^ 2 + 2 * M + 1) :=
          hid ▸ dvd_mul_of_dvd_right ha_dvd (4 * M ^ 2)
        have hd2 : P.p ^ a ∣ (P.p ^ k) ^ 2 + 2 * (M + 1) * P.p ^ k := by
          rw [sq]; exact dvd_add (dvd_mul_of_dvd_left hpa_dvd_pk _) (dvd_mul_of_dvd_right hpa_dvd_pk _)
        exact (Nat.dvd_add_right hd2).mp hd1
      obtain ⟨L, hL⟩ := hpa_dvd_4M
      have hL_pos : 0 < L := by
        rcases Nat.eq_zero_or_pos L with rfl | hpL
        · rw [mul_zero] at hL; omega
        · exact hpL
      set X : ℕ := 4 * M + 1
      have hX_pos : 0 < X := by omega
      have heq3 : 3 + X ^ 2 = 4 * L * P.p ^ a := by
        have h1 : 3 + X ^ 2 = 4 * (4 * M ^ 2 + 2 * M + 1) := by dsimp only [X]; ring
        rw [h1, hL]; ring
      have h6M : 6 * M ≤ P.p ^ k + 1 := by
        calc 6 * M = 2 * M * 3 := by ring
          _ ≤ 2 * M * q := Nat.mul_le_mul_left (2 * M) hq3
          _ = P.p ^ k + 1 := h2Mq
      have h4M2_phi : 4 * M ^ 2 * (q ^ 2 + q + 1) < 2 * P.p ^ (2 * k) := by
        have h13 : 9 * (4 * M ^ 2 * (q ^ 2 + q + 1)) ≤ 13 * (P.p ^ k + 1) ^ 2 := by
          calc 9 * (4 * M ^ 2 * (q ^ 2 + q + 1))
              = 9 * ((2 * M * q) ^ 2 + 2 * M * (2 * M * q) + 4 * M ^ 2) := by ring
            _ = 9 * ((P.p ^ k + 1) ^ 2 + 2 * M * (P.p ^ k + 1) + 4 * M ^ 2) := by rw [h2Mq]
            _ = 9 * (P.p ^ k + 1) ^ 2 + 3 * (6 * M) * (P.p ^ k + 1) + (6 * M) ^ 2 := by ring
            _ ≤ 13 * (P.p ^ k + 1) ^ 2 := nine_sq_three_prod_sq_le_lbga (P.p ^ k + 1) (6 * M) h6M
        have h18 : 13 * (P.p ^ k + 1) ^ 2 < 18 * P.p ^ (2 * k) := by
          have h2k : (P.p ^ k) ^ 2 = P.p ^ (2 * k) := by rw [← pow_mul, mul_comm]
          rw [← h2k]
          exact thirteen_add_one_sq_lt_lbga (P.p ^ k) hpk6
        omega
      have hL_le_7M2 : L * P.p ^ a ≤ 7 * M ^ 2 := by
        rw [mul_comm L (P.p ^ a), ← hL]
        have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
        omega
      have h2L_lt : 2 * L * P.p ^ (2 * a) < 7 * P.p ^ (2 * k) := by
        have h4L : 4 * L * P.p ^ (2 * a) < 14 * P.p ^ (2 * k) := by
          calc 4 * L * P.p ^ (2 * a)
              = 4 * ((L * P.p ^ a) * P.p ^ a) := by rw [show 2 * a = a + a by omega, pow_add]; ring
            _ ≤ 4 * (7 * M ^ 2 * (q ^ 2 + q + 1)) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul hL_le_7M2 hpa_le_phi)
            _ = 7 * (4 * M ^ 2 * (q ^ 2 + q + 1)) := by ring
            _ < 7 * (2 * P.p ^ (2 * k)) := Nat.mul_lt_mul_of_pos_left h4M2_phi (by decide)
            _ = 14 * P.p ^ (2 * k) := by ring
        have h2_eq : 2 * (2 * L * P.p ^ (2 * a)) = 4 * L * P.p ^ (2 * a) := by ring
        have h14_eq : 2 * (7 * P.p ^ (2 * k)) = 14 * P.p ^ (2 * k) := by ring
        omega
      exact ⟨L, X, hL_pos, hX_pos, heq3, h2L_lt⟩
  rcases hLX with ⟨L, X, hL_pos, hX_pos, heq3, h2L_lt⟩
  have hparam : ∀ N : ℕ, 1 ≤ N →
      (2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) * (P.p : ℝ) ^ ((3 * N + 5) * a) <
        144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) *
          (P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2)) := by
    intro N hN
    have hcore := reciprocity_ternary_abc_core_lbga K hABC P.hp_prime hp5 hL_pos hX_pos heq3 N hN
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hmul := mul_lt_mul_of_pos_left hcore
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (N + 3) * (P.p : ℝ) ^ (2 * (N + 3) * a))
    have h2L_r : (2 * (L : ℝ) * (P.p : ℝ) ^ (2 * a)) ^ (N + 3) < (7 * (P.p : ℝ) ^ (2 * k)) ^ (N + 3) :=
      pow_lt_pow_left₀ (by exact_mod_cast h2L_lt) (by positivity) (by omega)
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    have hL_rew : ((2 : ℝ) ^ (N + 3) * (P.p : ℝ) ^ (2 * (N + 3) * a)) *
        ((4 : ℝ) ^ (2 * N) * (P.p : ℝ) ^ (2 * N * a)) =
        ((2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) * (P.p : ℝ) ^ ((3 * N + 5) * a)) *
          (P.p : ℝ) ^ ((N + 1) * a) := by
      have hp_eq : (P.p : ℝ) ^ (2 * (N + 3) * a) * (P.p : ℝ) ^ (2 * N * a) =
          (P.p : ℝ) ^ ((3 * N + 5) * a) * (P.p : ℝ) ^ ((N + 1) * a) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      calc ((2 : ℝ) ^ (N + 3) * (P.p : ℝ) ^ (2 * (N + 3) * a)) *
            ((4 : ℝ) ^ (2 * N) * (P.p : ℝ) ^ (2 * N * a))
          = (2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) *
              ((P.p : ℝ) ^ (2 * (N + 3) * a) * (P.p : ℝ) ^ (2 * N * a)) := by ring
        _ = (2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) *
              ((P.p : ℝ) ^ ((3 * N + 5) * a) * (P.p : ℝ) ^ ((N + 1) * a)) := by rw [hp_eq]
        _ = ((2 : ℝ) ^ (N + 3) * 4 ^ (2 * N) * (P.p : ℝ) ^ ((3 * N + 5) * a)) *
              (P.p : ℝ) ^ ((N + 1) * a) := by ring
    have hR_rew : ((2 : ℝ) ^ (N + 3) * (P.p : ℝ) ^ (2 * (N + 3) * a)) *
        (K (1 / (N : ℝ)) ^ (2 * N) * 144 ^ (N + 1) * (L : ℝ) ^ (N + 3) *
          (P.p : ℝ) ^ ((N + 1) * (a + 2))) =
        144 ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (2 * (L : ℝ) * (P.p : ℝ) ^ (2 * a)) ^ (N + 3) *
          (P.p : ℝ) ^ ((N + 1) * (a + 2)) := by
      rw [mul_pow, mul_pow, ← pow_mul, show 2 * a * (N + 3) = 2 * (N + 3) * a by ring]; ring
    have hR_bd : 144 ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (2 * (L : ℝ) * (P.p : ℝ) ^ (2 * a)) ^ (N + 3) *
          (P.p : ℝ) ^ ((N + 1) * (a + 2)) <
        (144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) *
          (P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2))) * (P.p : ℝ) ^ ((N + 1) * a) := by
      have h1 := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left h2L_r (by positivity : (0 : ℝ) < 144 ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N)))
        (by positivity : (0 : ℝ) < (P.p : ℝ) ^ ((N + 1) * (a + 2)))
      have hp_eq : (P.p : ℝ) ^ (2 * k * (N + 3)) * (P.p : ℝ) ^ ((N + 1) * (a + 2)) =
          (P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2)) * (P.p : ℝ) ^ ((N + 1) * a) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have hR_simp : 144 ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (7 * (P.p : ℝ) ^ (2 * k)) ^ (N + 3) *
          (P.p : ℝ) ^ ((N + 1) * (a + 2)) =
          (144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) *
            (P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2))) * (P.p : ℝ) ^ ((N + 1) * a) := by
        rw [mul_pow, ← pow_mul]
        calc 144 ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (7 ^ (N + 3) * (P.p : ℝ) ^ (2 * k * (N + 3))) *
              (P.p : ℝ) ^ ((N + 1) * (a + 2))
            = 144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) *
                ((P.p : ℝ) ^ (2 * k * (N + 3)) * (P.p : ℝ) ^ ((N + 1) * (a + 2))) := by ring
          _ = 144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) *
                ((P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2)) * (P.p : ℝ) ^ ((N + 1) * a)) := by rw [hp_eq]
          _ = (144 ^ (N + 1) * 7 ^ (N + 3) * K (1 / (N : ℝ)) ^ (2 * N) *
                (P.p : ℝ) ^ ((2 * N + 6) * k + (2 * N + 2))) * (P.p : ℝ) ^ ((N + 1) * a) := by ring
      rwa [hR_simp] at h1
    rw [hL_rew] at hmul
    rw [hR_rew] at hmul
    exact lt_of_mul_lt_mul_right (lt_trans hmul hR_bd) (by positivity)
  have h24 : (2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a) <
      3 ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (54 * k + 50) := by
    have h := hparam 24 (by decide)
    have hL24 : (2 : ℝ) ^ (24 + 3) * 4 ^ (2 * 24) * (P.p : ℝ) ^ ((3 * 24 + 5) * a) =
        (2 : ℝ) ^ 100 * ((2 : ℝ) ^ 23 * (P.p : ℝ) ^ (77 * a)) := by
      have h4 : (4 : ℝ) ^ (2 * 24) = (2 : ℝ) ^ 96 := by norm_num
      rw [h4, show (3 * 24 + 5) * a = 77 * a by ring]
      ring
    have hR24 : (144 : ℝ) ^ (24 + 1) * 7 ^ (24 + 3) * K (1 / ((24 : ℕ) : ℝ)) ^ (2 * 24) *
          (P.p : ℝ) ^ ((2 * 24 + 6) * k + (2 * 24 + 2)) =
        (2 : ℝ) ^ 100 * (3 ^ 50 * 7 ^ 27 * K (1 / 24) ^ 48 * (P.p : ℝ) ^ (54 * k + 50)) := by
      have h144 : (144 : ℝ) ^ (24 + 1) = (2 : ℝ) ^ 100 * 3 ^ 50 := by norm_num
      rw [h144, show (24 + 3 : ℕ) = 27 by decide, show (2 * 24 : ℕ) = 48 by decide,
        show (2 * 24 + 6) * k + (2 * 24 + 2) = 54 * k + 50 by ring, Nat.cast_ofNat]
      ring
    rw [hL24, hR24] at h
    exact lt_of_mul_lt_mul_left h (by positivity)
  exact ⟨hparam, h24, fun hm_lt ha_th ↦
    reciprocity_abc_n_lt_three75_K144_lbga K hABC P hα5 hm_lt ha_th h24⟩

/-- **[Bloc 2 — Thm 7 : Nagell–Ljunggren `q ^ 2 + q + 1 = P.p ^ k` sous `EffectiveABC` (`N = 24`)]** :
`(P.p : ℝ) ^ (11 * k - 25) < 2 ^ 11 * K (1 / 24) ^ 24`, et pour `P.m < P.p ^ P.α`,
`(n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144`. -/
theorem alpha_ge_five_nagell_ljunggren_k_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q : ℕ} (P : OddPerfectParams n) (_hα5 : 5 ≤ P.α)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (heq_nl : q ^ 2 + q + 1 = P.p ^ ((P.α + 1) / 2)) :
    let k := (P.α + 1) / 2
    (P.p : ℝ) ^ (11 * k - 25) < 2 ^ 11 * K (1 / 24) ^ 24 ∧
    (P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144) := by
  intro k
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hK_gt7 : (7 : ℝ) < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  have hK_gt1 : (1 : ℝ) < K (1 / 24) := by linarith
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 24) (by norm_num)
  have htri : 1 + (q - 1) * P.p ^ k = q ^ 3 := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq 2
    have hσ2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_prime_pow hq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    rwa [hσ2, heq_nl] at h1
  have habc := hbound 1 ((q - 1) * P.p ^ k) (q ^ 3)
    Nat.zero_lt_one (Nat.mul_pos (by omega) (pow_pos P.hp_prime.pos k)) htri (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((q - 1) * P.p ^ k) * q ^ 3)
  have hR_lt : R < q ^ 2 * P.p := by
    have hMpos : 0 < (q - 1) * P.p * q := Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hq.pos
    have hR_le : R ≤ (q - 1) * P.p * q := by
      refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_lbga hMpos fun r hr hr_d ↦ ?_)
      rw [one_mul] at hr_d
      rcases hr.dvd_mul.mp hr_d with hrb | hrq
      · rcases hr.dvd_mul.mp hrb with hrq1 | hrpk
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrq1 P.p) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrpk) (q - 1)) q
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
    have hq1 : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos
    calc R ≤ (q - 1) * P.p * q := hR_le
      _ = ((q - 1) * q) * P.p := by ring
      _ < q ^ 2 * P.p := Nat.mul_lt_mul_of_pos_right hq1 P.hp_prime.pos
  have habc24 : (q : ℝ) ^ 72 < K (1 / 24) ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ 25 := by
    have h1 : (q : ℝ) ^ 3 < K (1 / 24) * (R : ℝ) ^ (1 + (1 : ℝ) / 24) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
    have hR25 : ((R : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 24 = (R : ℝ) ^ 25 := by
      have := rpow_one_add_inv_pow_lbga (Nat.cast_nonneg R) (by decide : 1 ≤ 24)
      simpa only [Nat.cast_ofNat] using this
    rw [← pow_mul, mul_pow, hR25] at hpow
    have hR_lt_r : (R : ℝ) ^ 25 < ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ 25 :=
      pow_lt_pow_left₀ (by exact_mod_cast hR_lt) (by positivity) (by decide)
    exact lt_trans hpow (mul_lt_mul_of_pos_left hR_lt_r (by positivity))
  have hq22 : (q : ℝ) ^ 22 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ 25 := by
    have hL : (q : ℝ) ^ 72 = (q : ℝ) ^ 22 * (q : ℝ) ^ 50 := by rw [← pow_add]
    have hR : K (1 / 24) ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ 25 =
        (K (1 / 24) ^ 24 * (P.p : ℝ) ^ 25) * (q : ℝ) ^ 50 := by rw [mul_pow, ← pow_mul]; ring
    rw [hL, hR] at habc24
    exact lt_of_mul_lt_mul_right habc24 (by positivity)
  have hpk_lt : (P.p : ℝ) ^ k < 2 * (q : ℝ) ^ 2 := by
    have : P.p ^ k < 2 * q ^ 2 := by rw [← heq_nl]; nlinarith
    exact_mod_cast this
  have hq22k := pow_lt_pow_left₀ hq22 (by positivity) (by omega : k ≠ 0)
  have hpk25 : ((P.p : ℝ) ^ 25) ^ k < (2 * (q : ℝ) ^ 2) ^ 25 := by
    rw [← pow_mul, mul_comm 25 k, pow_mul]
    exact pow_lt_pow_left₀ hpk_lt (by positivity) (by decide)
  have hq_bd : (q : ℝ) ^ (22 * k - 50) < 2 ^ 25 * K (1 / 24) ^ (24 * k) := by
    rw [← pow_mul, mul_pow, ← pow_mul] at hq22k
    have h1 : (q : ℝ) ^ (22 * k) < K (1 / 24) ^ (24 * k) * (2 * (q : ℝ) ^ 2) ^ 25 :=
      lt_trans hq22k (mul_lt_mul_of_pos_left hpk25 (by positivity))
    have hL : (q : ℝ) ^ (22 * k) = (q : ℝ) ^ (22 * k - 50) * (q : ℝ) ^ 50 := by
      rw [← pow_add]; congr 1; omega
    have hR : K (1 / 24) ^ (24 * k) * (2 * (q : ℝ) ^ 2) ^ 25 =
        (2 ^ 25 * K (1 / 24) ^ (24 * k)) * (q : ℝ) ^ 50 := by rw [mul_pow, ← pow_mul]; ring
    rw [hL, hR] at h1
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hpk_pow : ((P.p : ℝ) ^ (11 * k - 25)) ^ k < (2 ^ 11 * K (1 / 24) ^ 24) ^ k := by
    have he1 : 2 * (11 * k - 25) = 22 * k - 50 := by omega
    have hpk1 := pow_lt_pow_left₀ hpk_lt (by positivity) (by omega : 11 * k - 25 ≠ 0)
    rw [← pow_mul, mul_comm k (11 * k - 25), mul_pow, ← pow_mul, he1] at hpk1
    have h2 : ((P.p : ℝ) ^ (11 * k - 25)) ^ k < 2 ^ (11 * k - 25) * (2 ^ 25 * K (1 / 24) ^ (24 * k)) :=
      lt_trans (by simpa only [← pow_mul] using hpk1) (mul_lt_mul_of_pos_left hq_bd (by positivity))
    have hR : 2 ^ (11 * k - 25) * (2 ^ 25 * K (1 / 24) ^ (24 * k)) =
        (2 ^ 11 * K (1 / 24) ^ 24) ^ k := by
      rw [← mul_assoc, ← pow_add, show 11 * k - 25 + 25 = 11 * k by omega, mul_pow, ← pow_mul, ← pow_mul]
    rwa [hR] at h2
  have hmain : (P.p : ℝ) ^ (11 * k - 25) < 2 ^ 11 * K (1 / 24) ^ 24 :=
    lt_of_pow_lt_pow_left₀ k (by positivity) hpk_pow
  refine ⟨hmain, fun hm_lt ↦ ?_⟩
  have hn_lt_p3a : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := n_lt_p3a_lbga P hm_lt
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  rcases (by have := P.hα4; dsimp only [k] at hk_eq ⊢; omega : k = 3 ∨ 5 ≤ k) with hk3_eq | hk5
  · have hα5_eq : P.α = 5 := by omega
    rw [hk3_eq, show 11 * 3 - 25 = 8 by decide] at hmain
    have hsq := pow_lt_pow_left₀ hmain (by positivity) (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hsq
    have hle1 : (P.p : ℝ) ^ (3 * P.α) ≤ (P.p : ℝ) ^ (8 * 2) :=
      pow_le_pow_right₀ hp1_r (by omega)
    have hle2 : (2 : ℝ) ^ (11 * 2) * K (1 / 24) ^ (24 * 2) ≤ 3 ^ 75 * K (1 / 24) ^ 144 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hK_gt1.le (by decide)) (by positivity) (by positivity)
    exact lt_of_lt_of_le (lt_of_lt_of_le hn_lt_p3a hle1) (le_trans hsq.le hle2)
  · have hle1 : (P.p : ℝ) ^ (3 * P.α) ≤ (P.p : ℝ) ^ (11 * k - 25) :=
      pow_le_pow_right₀ hp1_r (by dsimp only [k] at hk_eq hk5 ⊢; omega)
    have hle2 : (2 : ℝ) ^ 11 * K (1 / 24) ^ 24 ≤ 3 ^ 75 * K (1 / 24) ^ 144 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hK_gt1.le (by decide)) (by positivity) (by positivity)
    exact lt_of_lt_of_le (lt_of_lt_of_le hn_lt_p3a hle1) (le_trans hmain.le hle2)

private theorem preimage_e_ge2_3a_ge_alpha_add1_n_lt_K144_lbga
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n a e : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (he2 : 2 ≤ e) (h3a : P.α + 1 ≤ 3 * a)
    (hpre : (P.p : ℝ) ^ ((a - 1) * (73 * e - 26)) <
      K (1 / 24) ^ (72 * e) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 26))) :
    (n : ℝ) < (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := by
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hexp : 2 * (P.α + 1) * (2 * e + 26) + 3 * e * P.α ≤ 2 * (a - 1) * (73 * e - 26) := by
    have hα_cases : P.α = 9 ∨ P.α = 13 ∨ 17 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with h9 | h13 | h17
    · have ha4 : 4 ≤ a := by omega
      have hmul : 2 * 3 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [h9]; omega
    · have ha5 : 5 ≤ a := by omega
      have hmul : 2 * 4 * (73 * e - 26) ≤ 2 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [h13]; omega
    · set ep : ℕ := e - 2
      have he_eq : e = 2 + ep := by omega
      have hmul3 : 2 * (P.α - 2) * (73 * e - 26) ≤ 3 * (2 * (a - 1) * (73 * e - 26)) := by
        have h3a1 : P.α - 2 ≤ 3 * (a - 1) := by omega
        calc 2 * (P.α - 2) * (73 * e - 26) ≤ 2 * (3 * (a - 1)) * (73 * e - 26) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3a1)
          _ = 3 * (2 * (a - 1) * (73 * e - 26)) := by ring
      have hkey : 3 * (2 * (P.α + 1) * (2 * e + 26) + 3 * e * P.α) ≤ 2 * (P.α - 2) * (73 * e - 26) := by
        rw [he_eq]
        have hsub1 : 2 ≤ P.α := by omega
        have hsub2 : 26 ≤ 73 * (2 + ep) := by omega
        zify [hsub1, hsub2]
        nlinarith
      omega
  have hsq := pow_lt_pow_left₀ hpre (by positivity) (by decide : 2 ≠ 0)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hsq
  have hp3ea : (P.p : ℝ) ^ (3 * e * P.α) < K (1 / 24) ^ (144 * e) := by
    have hsplit : (P.p : ℝ) ^ (3 * e * P.α) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 26) * 2) ≤
        (P.p : ℝ) ^ ((a - 1) * (73 * e - 26) * 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by linarith [hexp])
    have h1 := lt_of_le_of_lt hsplit hsq
    rw [show 72 * e * 2 = 144 * e by ring] at h1
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hpow_pa : ((P.p : ℝ) ^ P.α) ^ (3 * e) < (K (1 / 24) ^ 48) ^ (3 * e) := by
    rw [← pow_mul, ← pow_mul]
    simpa only [show P.α * (3 * e) = 3 * e * P.α by ring, show 48 * (3 * e) = 144 * e by ring] using hp3ea
  have hpa_lt : (P.p : ℝ) ^ P.α < K (1 / 24) ^ 48 :=
    lt_of_pow_lt_pow_left₀ (3 * e) (by positivity) hpow_pa
  have hn_lt : (n : ℝ) < ((P.p : ℝ) ^ P.α) ^ 3 := by
    simpa only [← pow_mul, mul_comm P.α 3] using n_lt_p3a_lbga P hm_lt
  have hn_K144 : (n : ℝ) < K (1 / 24) ^ 144 := by
    have h3 := pow_lt_pow_left₀ hpa_lt (by positivity) (by decide : 3 ≠ 0)
    conv_rhs at h3 => rw [← pow_mul]
    exact lt_trans hn_lt h3
  have h1le3 : (1 : ℝ) ≤ (3 : ℝ) ^ 75 := one_le_pow₀ (by norm_num)
  calc (n : ℝ) < K (1 / 24) ^ 144 := hn_K144
    _ = 1 * K (1 / 24) ^ 144 := (one_mul _).symm
    _ ≤ (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := mul_le_mul_of_nonneg_right h1le3 (by positivity)

private theorem euler_uv_e1_abc_bound_lbga
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q a : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (hq : q.Prime) (hq_uv : q ∣ P.u * P.v) (ha_dvd : P.p ^ a ∣ q ^ 2 + q + 1) :
    (4 : ℝ) ^ 25 * (P.p : ℝ) ^ (25 * a) < K (1 / 24) ^ 48 * (P.p : ℝ) ^ (2 * P.α + 52) ∧
    (3 * P.α + 52 ≤ 25 * a → (n : ℝ) < (3 : ℝ) ^ 75 * K (1 / 24) ^ 144) := by
  have hu_lt_2v : P.u < 2 * P.v := by
    have hpα_lt_σ : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
      rw [sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
      have h0 : 0 ∈ Finset.range P.α := Finset.mem_range.mpr (by omega)
      have h1 : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, h0⟩
      omega
    have hmul : P.s * P.v * P.u < P.s * P.v * (2 * P.v) := by
      calc P.s * P.v * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
        _ < P.p ^ P.α := hm_lt
        _ < σ 1 (P.p ^ P.α) := hpα_lt_σ
        _ = 2 * P.s * P.v ^ 2 := P.hsigma_p
        _ = P.s * P.v * (2 * P.v) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq_lt_2v : q < 2 * P.v := by
    rcases hq.dvd_mul.mp hq_uv with hqu | hqv
    · exact lt_of_le_of_lt (Nat.le_of_dvd P.hu_pos hqu) hu_lt_2v
    · exact lt_of_le_of_lt (Nat.le_of_dvd P.hv_pos hqv) (by have := P.hv_pos; omega)
  have hp_lt_4v2 : 4 * P.p ^ a < (4 * P.v) ^ 2 := by
    have h1 : P.p ^ a ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) ha_dvd
    have h2 : q ^ 2 + q + 1 < 4 * P.v ^ 2 := by nlinarith [P.hv_pos]
    nlinarith
  have h4v_abc := (alpha_ge_five_euler_abc_four_v_param K hABC P hα5 24 (by decide)).1
  have h4v_50 : ((4 * (P.v : ℝ)) ^ 2) ^ 25 < K (1 / 24) ^ 48 * (P.p : ℝ) ^ (2 * P.α + 52) := by
    have h2 := pow_lt_pow_left₀ h4v_abc (by positivity) (by decide : 2 ≠ 0)
    conv_lhs at h2 => rw [← pow_mul, show (24 + 1) * 2 = 2 * 25 by decide, pow_mul]
    conv_rhs at h2 =>
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.cast_ofNat,
        show 24 * 2 = 48 by decide, show (P.α + 24 + 2) * 2 = 2 * P.α + 52 by ring]
    exact h2
  have h4pa_25 : (4 : ℝ) ^ 25 * (P.p : ℝ) ^ (25 * a) < ((4 * (P.v : ℝ)) ^ 2) ^ 25 := by
    have h1 : (4 * (P.p : ℝ) ^ a) ^ 25 < ((4 * (P.v : ℝ)) ^ 2) ^ 25 :=
      pow_lt_pow_left₀ (by exact_mod_cast hp_lt_4v2) (by positivity) (by decide)
    rw [mul_pow, ← pow_mul, mul_comm a 25] at h1
    exact h1
  have hmain : (4 : ℝ) ^ 25 * (P.p : ℝ) ^ (25 * a) < K (1 / 24) ^ 48 * (P.p : ℝ) ^ (2 * P.α + 52) :=
    lt_trans h4pa_25 h4v_50
  refine ⟨hmain, fun h3a ↦ ?_⟩
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hpα_lt : (P.p : ℝ) ^ P.α < K (1 / 24) ^ 48 := by
    have hL : (P.p : ℝ) ^ P.α * (P.p : ℝ) ^ (2 * P.α + 52) ≤ (4 : ℝ) ^ 25 * (P.p : ℝ) ^ (25 * a) := by
      have h1 : (P.p : ℝ) ^ (P.α + (2 * P.α + 52)) ≤ (P.p : ℝ) ^ (25 * a) :=
        pow_le_pow_right₀ hp1_r (by omega)
      rw [pow_add] at h1
      calc (P.p : ℝ) ^ P.α * (P.p : ℝ) ^ (2 * P.α + 52)
          = 1 * ((P.p : ℝ) ^ P.α * (P.p : ℝ) ^ (2 * P.α + 52)) := (one_mul _).symm
        _ ≤ (4 : ℝ) ^ 25 * (P.p : ℝ) ^ (25 * a) :=
            mul_le_mul (one_le_pow₀ (by norm_num)) h1 (by positivity) (by positivity)
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hmain) (by positivity)
  have hn_lt : (n : ℝ) < K (1 / 24) ^ 144 := by
    have h3 := pow_lt_pow_left₀ hpα_lt (by positivity) (by decide : 3 ≠ 0)
    conv_rhs at h3 => rw [← pow_mul]
    have hn_p : (n : ℝ) < ((P.p : ℝ) ^ P.α) ^ 3 := by
      simpa only [← pow_mul, mul_comm P.α 3] using n_lt_p3a_lbga P hm_lt
    exact lt_trans hn_p h3
  have h1le3 : (1 : ℝ) ≤ (3 : ℝ) ^ 75 := one_le_pow₀ (by norm_num)
  calc (n : ℝ) < K (1 / 24) ^ 144 := hn_lt
    _ = 1 * K (1 / 24) ^ 144 := (one_mul _).symm
    _ ≤ (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := mul_le_mul_of_nonneg_right h1le3 (by positivity)

/-! ### Bloc 3 — Resserrage complet Volet A des 3 verrous Verrou B (`0 Poly = 0`) -/

/-- **[Bloc 3 — Thm 8 : Upgrade sharp Volet A à `P.α = 5` (`p ^ 2 ∤ q ^ 2 + q + 1` sur `s * v` & kill `(2, 3)`)]** :
1. Pur `ℕ` : `q ∣ P.s * P.v → ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1)` ;
2. Pour toute préimage `q ∈ S_p` à `e_q = 1, v_p = 2`, on a `q ∣ P.u ∧ ¬ (q ∣ P.s * P.v)` ;
3. Sous `EffectiveABC`, soit `n < K (1 / 24) ^ 3240 ∧ n < K (1 / 48) ^ 133`, soit `v_p = 2 → e_q ≤ 2`. -/
theorem alpha_five_preimages_sharp_volet_a_upgrade
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) :
    (∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1)) ∧
    (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 →
      (σ 1 (q ^ 2)).factorization P.p = 2 → q ∣ P.u ∧ ¬ (q ∣ P.s * P.v)) ∧
    (((n : ℝ) < K (1 / 24) ^ 3240 ∧ (n : ℝ) < K (1 / 48) ^ 133) ∨
      (∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 →
          P.m.factorization q ≤ 2)) := by
  have hpur : ∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1) := by
    intro q hq hq_sv
    have h3 := (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P (by omega) hq hq_sv).1
      (by rw [hα5])
    rw [hα5] at h3; exact h3
  have hu_only : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 →
      (σ 1 (q ^ 2)).factorization P.p = 2 → q ∣ P.u ∧ ¬ (q ∣ P.s * P.v) := by
    intro q hq_S he1 ha2
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have hσ2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_prime_pow hq_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hp2_dvd : P.p ^ 2 ∣ q ^ 2 + q + 1 := by
      have hdvd := Nat.ordProj_dvd (σ 1 (q ^ 2)) P.p
      rwa [ha2, hσ2] at hdvd
    have hnsv : ¬ (q ∣ P.s * P.v) := fun hsv ↦ hpur q hq_p hsv hp2_dvd
    have hq_m' : q ∣ (P.s * P.v) * P.u := by
      have : P.m = (P.s * P.v) * P.u := by dsimp only [OddPerfectParams.m]; ring
      exact this ▸ Nat.dvd_of_mem_primeFactors hq_m
    have hqu : q ∣ P.u := (hq_p.dvd_mul.mp hq_m').resolve_left hnsv
    exact ⟨hqu, hnsv⟩
  refine ⟨hpur, hu_only, ?_⟩
  by_cases h23 : ∃ q ∈ eulerPreimages P,
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧ 3 ≤ P.m.factorization q
  · left
    obtain ⟨q, hq_S, ha2, he3⟩ := h23
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
    set e : ℕ := P.m.factorization q
    have ha_dvd : P.p ^ 2 ∣ σ 1 (q ^ (2 * e)) := by
      have hdvd := Nat.ordProj_dvd (σ 1 (q ^ (2 * e))) P.p
      rwa [ha2] at hdvd
    have hK24_gt1 : 1 < K (1 / 24) := by
      have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
      linarith
    have hK48_gt1 : 1 < K (1 / 48) := by
      have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 48 (by decide)
      linarith
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
    have hm_lt' : P.m < P.p ^ P.α := hα5.symm ▸ hm_lt
    have hn_lt_p15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
      simpa only [hα5] using n_lt_p3a_lbga P hm_lt'
    have hpre24 := alpha_ge_five_preimage_eq1_abc_param K hABC P hm_lt' hq_m (by decide) ha_dvd 24 (by decide)
    have hpre48 := alpha_ge_five_preimage_eq1_abc_param K hABC P hm_lt' hq_m (by decide) ha_dvd 48 (by decide)
    dsimp only at hpre24 hpre48
    rw [hα5] at hpre24 hpre48
    rcases (by omega : e = 3 ∨ 4 ≤ e) with he_eq3 | he4
    · have he_f : P.m.factorization q = 3 := he_eq3
      rw [he_f] at hpre24 hpre48
      have hp24 : (P.p : ℝ) < K (1 / 24) ^ 216 := by
        have hL : (P.p : ℝ) * (P.p : ℝ) ^ ((5 + 1) * (24 + 2 * 3 + 2)) ≤
            (P.p : ℝ) ^ ((2 - 1) * ((3 * 24 + 1) * 3 - 24 - 2)) := by
          conv_lhs => arg 1; rw [← pow_one (P.p : ℝ)]
          rw [← pow_add]
        have h1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hpre24) (by positivity)
        simpa only [show 3 * 24 * 3 = 216 by decide, Nat.cast_ofNat] using h1
      have hn24 : (n : ℝ) < K (1 / 24) ^ 3240 := by
        have h15 := pow_lt_pow_left₀ hp24 hp_rpos.le (by decide : 15 ≠ 0)
        rw [← pow_mul] at h15
        exact lt_trans hn_lt_p15 h15
      have hp48 : (P.p : ℝ) ^ 49 < K (1 / 48) ^ 432 := by
        have hL : (P.p : ℝ) ^ 49 * (P.p : ℝ) ^ ((5 + 1) * (48 + 2 * 3 + 2)) ≤
            (P.p : ℝ) ^ ((2 - 1) * ((3 * 48 + 1) * 3 - 48 - 2)) := by
          rw [← pow_add]
        have h1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hpre48) (by positivity)
        simpa only [show 3 * 48 * 3 = 432 by decide, Nat.cast_ofNat] using h1
      have hn48 : (n : ℝ) < K (1 / 48) ^ 133 := by
        have hn49 : (n : ℝ) ^ 49 < (K (1 / 48) ^ 133) ^ 49 := by
          have h1 : (n : ℝ) ^ 49 < ((P.p : ℝ) ^ 49) ^ 15 := by
            have := pow_lt_pow_left₀ hn_lt_p15 (Nat.cast_nonneg n) (by decide : 49 ≠ 0)
            simpa only [← pow_mul, show 15 * 49 = 49 * 15 by decide] using this
          have h2 : ((P.p : ℝ) ^ 49) ^ 15 < (K (1 / 48) ^ 432) ^ 15 :=
            pow_lt_pow_left₀ hp48 (by positivity) (by decide)
          have h3 : (K (1 / 48) ^ 432) ^ 15 ≤ (K (1 / 48) ^ 133) ^ 49 := by
            rw [← pow_mul, ← pow_mul]
            exact pow_le_pow_right₀ hK48_gt1.le (by decide)
          exact lt_of_lt_of_le (lt_trans h1 h2) h3
        exact lt_of_pow_lt_pow_left₀ 49 (by positivity) hn49
      exact ⟨hn24, hn48⟩
    · have hp24 : (P.p : ℝ) < K (1 / 24) ^ 36 := by
        have hexp : 2 * e + (5 + 1) * (24 + 2 * e + 2) ≤ (2 - 1) * ((3 * 24 + 1) * e - 24 - 2) := by
          omega
        have hL : (P.p : ℝ) ^ (2 * e) * (P.p : ℝ) ^ ((5 + 1) * (24 + 2 * e + 2)) ≤
            (P.p : ℝ) ^ ((2 - 1) * ((3 * 24 + 1) * e - 24 - 2)) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hp1_r hexp
        have h1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hpre24) (by positivity)
        have hpow : (P.p : ℝ) ^ (2 * e) < (K (1 / 24) ^ 36) ^ (2 * e) := by
          rw [← pow_mul, show 36 * (2 * e) = 3 * 24 * e by ring]
          simpa only [Nat.cast_ofNat] using h1
        exact lt_of_pow_lt_pow_left₀ (2 * e) (by positivity) hpow
      have hn24 : (n : ℝ) < K (1 / 24) ^ 3240 := by
        have h15 := pow_lt_pow_left₀ hp24 hp_rpos.le (by decide : 15 ≠ 0)
        rw [← pow_mul] at h15
        have hle := pow_le_pow_right₀ hK24_gt1.le (by decide : 36 * 15 ≤ 3240)
        exact lt_of_lt_of_le (lt_trans hn_lt_p15 h15) hle
      have hp48 : (P.p : ℝ) ^ 15 < K (1 / 48) ^ 48 := by
        have hexp : 45 * e + (5 + 1) * (48 + 2 * e + 2) ≤ (2 - 1) * ((3 * 48 + 1) * e - 48 - 2) := by
          omega
        have hL : (P.p : ℝ) ^ (45 * e) * (P.p : ℝ) ^ ((5 + 1) * (48 + 2 * e + 2)) ≤
            (P.p : ℝ) ^ ((2 - 1) * ((3 * 48 + 1) * e - 48 - 2)) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hp1_r hexp
        have h1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hpre48) (by positivity)
        have hpow : ((P.p : ℝ) ^ 15) ^ (3 * e) < (K (1 / 48) ^ 48) ^ (3 * e) := by
          rw [← pow_mul, ← pow_mul, show 15 * (3 * e) = 45 * e by ring,
            show 48 * (3 * e) = 3 * 48 * e by ring]
          simpa only [Nat.cast_ofNat] using h1
        exact lt_of_pow_lt_pow_left₀ (3 * e) (by positivity) hpow
      have hn48 : (n : ℝ) < K (1 / 48) ^ 133 :=
        lt_of_lt_of_le (lt_trans hn_lt_p15 hp48) (pow_le_pow_right₀ hK48_gt1.le (by decide))
      exact ⟨hn24, hn48⟩
  · right
    intro q hq_S ha2
    by_contra hgt
    exact h23 ⟨q, hq_S, ha2, by omega⟩

/-- **[Bloc 3 — Thm 9 : Resserrage complet Volet A de `ResLockBNot3V7` (`0` hausse `B`, `0 Poly = 0`)]** :
Pour `9 ≤ P.α` et `P.m < P.p ^ P.α`, soit `(n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144`, soit :
1. `∀ q ∈ S_p, 77 * v_p(σ(q^(2e))) < 29 * P.α + 77` et `v_p ≤ (P.α - 1) / 2` ;
2. `3 ≤ |S_p| ≤ P.α` ;
3. `2 ≤ e_q → 3 * v_p ≤ P.α` ;
4. `e_q = 1 ∧ q ∣ P.u * P.v → 25 * v_p(σ(q^2)) < 3 * P.α + 52` ;
5. `P.p % 3 = 2 → (∀ q ∈ S_p, 2 ≤ e_q) ∧ (13 ≤ P.α → ¬ (3 ∣ P.α) → 4 ≤ |S_p|)`. -/
theorem lock_b_not3_preimages_volet_a_tight
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα9 : 9 ≤ P.α)
    (hm_lt : P.m < P.p ^ P.α) :
    (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144 ∨
    ((∀ q ∈ eulerPreimages P, 77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p < 29 * P.α + 77) ∧
     (∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ (P.α - 1) / 2) ∧
     (3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧
     (∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q →
       3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α) ∧
     (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u * P.v →
       25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52) ∧
     (P.p % 3 = 2 → (∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q) ∧
       (13 ≤ P.α → ¬ (3 ∣ P.α) → 4 ≤ (eulerPreimages P).card))) := by
  by_cases hn_lt : (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144
  · exact Or.inl hn_lt
  · right
    have hα5 : 5 ≤ P.α := by omega
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have hS := eulerPreimages_sum_factorization_and_card_bounds P
    have h77 : ∀ q ∈ eulerPreimages P,
        77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p < 29 * P.α + 77 := by
      intro q hq_S
      by_contra hge
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
      set e : ℕ := P.m.factorization q
      set a : ℕ := (σ 1 (q ^ (2 * e))).factorization P.p
      have he_pos : 1 ≤ e :=
        (hq_p.dvd_iff_one_le_factorization (m_pos_lbga P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
      have ha_pos : 1 ≤ a := (P.hp_prime.dvd_iff_one_le_factorization
        (sigma_pp_pos_lbga hq_p (2 * e)).ne').mp (Finset.mem_filter.mp hq_S).2
      have ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * e)) := Nat.ordProj_dvd _ P.p
      have h77_ge : 29 * P.α + 77 ≤ 77 * a := by omega
      rcases (by omega : e = 1 ∨ 2 ≤ e) with he1 | he2
      · have hσ2 : σ 1 (q ^ (2 * e)) = q ^ 2 + q + 1 := by
          rw [he1, mul_one, sigma_one_prime_pow hq_p]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
        have ha_dvd' : P.p ^ a ∣ q ^ 2 + q + 1 := hσ2 ▸ ha_dvd
        have hq_m' : q ∣ P.s * (P.u * P.v) := by
          have : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
          exact this ▸ Nat.dvd_of_mem_primeFactors hq_m
        rcases hq_p.dvd_mul.mp hq_m' with hqs | hquv
        · have hqsv : q ∣ P.s * P.v := dvd_mul_of_dvd_left hqs P.v
          have hnot_k1 := (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5 hq_p hqsv).2.2.2
          have ha_le_k : a ≤ (P.α + 1) / 2 := by
            by_contra hgt
            exact hnot_k1 (dvd_trans (pow_dvd_pow P.p (by omega)) ha_dvd')
          exact hn_lt ((alpha_ge_five_reciprocity_abc_bound K hABC hodd P hα5 hq_p hqsv
            ha_pos ha_le_k ha_dvd').2.2 hm_lt h77_ge)
        · have h25a : 3 * P.α + 52 ≤ 25 * a := by omega
          exact hn_lt ((euler_uv_e1_abc_bound_lbga K hABC P hα5 hm_lt hq_p hquv ha_dvd').2 h25a)
      · have h3a : P.α + 1 ≤ 3 * a := by omega
        have hpre := alpha_ge_five_preimage_eq1_abc_param K hABC P hm_lt hq_m ha_pos ha_dvd 24 (by decide)
        dsimp only at hpre
        rw [show 3 * 24 + 1 = 73 by decide, show 3 * 24 * e = 72 * e by ring,
          show 24 + 2 * e + 2 = 2 * e + 26 by ring,
          show (73 * e - 24 - 2 : ℕ) = 73 * e - 26 by omega, Nat.cast_ofNat] at hpre
        exact hn_lt (preimage_e_ge2_3a_ge_alpha_add1_n_lt_K144_lbga K hABC P hα9 hm_lt he2 h3a hpre)
    have hhalf : ∀ q ∈ eulerPreimages P,
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ (P.α - 1) / 2 := by
      intro q hq_S
      have := h77 q hq_S
      omega
    have hcard3 : 3 ≤ (eulerPreimages P).card := by
      have h2sum : 2 * P.α ≤ (eulerPreimages P).card * (P.α - 1) := by
        conv_lhs => rw [← hS.1, Finset.mul_sum]
        calc ∑ q ∈ eulerPreimages P, 2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            ≤ ∑ _q ∈ eulerPreimages P, (P.α - 1) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have := hhalf q hq; omega
          _ = (eulerPreimages P).card * (P.α - 1) := by
              simp only [Finset.sum_const, smul_eq_mul]
      by_contra hlt3
      have hle2 : (eulerPreimages P).card ≤ 2 := by omega
      have h1 : (eulerPreimages P).card * (P.α - 1) ≤ 2 * (P.α - 1) := Nat.mul_le_mul_right _ hle2
      omega
    have he2_3a : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q →
        3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α := by
      intro q hq_S he2
      by_contra hgt
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
      set e : ℕ := P.m.factorization q
      set a : ℕ := (σ 1 (q ^ (2 * e))).factorization P.p
      have ha_pos : 1 ≤ a := (P.hp_prime.dvd_iff_one_le_factorization
        (sigma_pp_pos_lbga hq_p (2 * e)).ne').mp (Finset.mem_filter.mp hq_S).2
      have ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * e)) := Nat.ordProj_dvd _ P.p
      have hpre := alpha_ge_five_preimage_eq1_abc_param K hABC P hm_lt hq_m ha_pos ha_dvd 24 (by decide)
      dsimp only at hpre
      rw [show 3 * 24 + 1 = 73 by decide, show 3 * 24 * e = 72 * e by ring,
        show 24 + 2 * e + 2 = 2 * e + 26 by ring,
        show (73 * e - 24 - 2 : ℕ) = 73 * e - 26 by omega, Nat.cast_ofNat] at hpre
      exact hn_lt (preimage_e_ge2_3a_ge_alpha_add1_n_lt_K144_lbga K hABC P hα9 hm_lt he2 (by omega) hpre)
    have huv_e1 : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u * P.v →
        25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52 := by
      intro q hq_S he1 hquv
      by_contra hge
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
      have hσ2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
        rw [sigma_one_prime_pow hq_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have ha_dvd : P.p ^ (σ 1 (q ^ 2)).factorization P.p ∣ q ^ 2 + q + 1 :=
        hσ2 ▸ Nat.ordProj_dvd _ P.p
      exact hn_lt ((euler_uv_e1_abc_bound_lbga K hABC P hα5 hm_lt hq_p hquv ha_dvd).2 (by omega))
    have hmod3 : P.p % 3 = 2 → (∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q) ∧
        (13 ≤ P.α → ¬ (3 ∣ P.α) → 4 ≤ (eulerPreimages P).card) := by
      intro hp32
      have hall2 : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
        intro q hq_S
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
        have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        have he_pos : 1 ≤ P.m.factorization q :=
          (hq_p.dvd_iff_one_le_factorization (m_pos_lbga P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
        by_contra hlt2
        have he1 : P.m.factorization q = 1 := by omega
        have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
          have h := (Finset.mem_filter.mp hq_S).2
          rw [he1, mul_one, sigma_one_prime_pow hq_p] at h
          simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            add_comm, add_left_comm, add_assoc] using h
        exact prime_mod_three_ne_two_of_dvd_phi3_lbga P.hp_prime hp5 hp_dvd hp32
      refine ⟨hall2, fun _h13 h3nd ↦ ?_⟩
      have h3sum : 3 * P.α ≤ (eulerPreimages P).card * (P.α - 1) := by
        conv_lhs => rw [← hS.1, Finset.mul_sum]
        calc ∑ q ∈ eulerPreimages P, 3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            ≤ ∑ _q ∈ eulerPreimages P, (P.α - 1) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have h3le := he2_3a q hq (hall2 q hq)
              have hne : 3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≠ P.α := fun heq ↦
                h3nd ⟨(σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p, heq.symm⟩
              omega
          _ = (eulerPreimages P).card * (P.α - 1) := by simp only [Finset.sum_const, smul_eq_mul]
      by_contra hlt4
      have hle3 : (eulerPreimages P).card ≤ 3 := by omega
      have h1 : (eulerPreimages P).card * (P.α - 1) ≤ 3 * (P.α - 1) := Nat.mul_le_mul_right _ hle3
      omega
    exact ⟨h77, hhalf, ⟨hcard3, hS.2.2.1⟩, he2_3a, huv_e1, hmod3⟩

/-- **[Bloc 3 — Thm 10 : Resserrage complet Volet A de `ResLockBAlphaGe17V7` (`0` hausse `B`, `0 Poly = 0`)]** :
Pour `17 ≤ P.α`, `3 ∣ (P.α + 1) / 2` et `P.m < P.p ^ P.α`, soit `(n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144`, soit :
1. `∀ q ∈ S_p, 3 * v_p(σ(q^(2e))) ≤ P.α - 2` ;
2. `4 ≤ |S_p| ≤ P.α` ;
3. `e_q = 1 → q ∣ P.s * P.v → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)` (pur `ℕ`) ;
4. `e_q = 1 → q ∣ P.u → 25 * v_p(σ(q^2)) < 3 * P.α + 52` ;
5. `P.p % 3 = 2 → ∀ q ∈ S_p, 2 ≤ e_q`. -/
theorem lock_b_alpha_ge17_preimages_volet_a_tight
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα17 : 17 ≤ P.α)
    (hk3 : 3 ∣ (P.α + 1) / 2) (hm_lt : P.m < P.p ^ P.α) :
    (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144 ∨
    ((∀ q ∈ eulerPreimages P,
        3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 2) ∧
     (4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧
     (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v →
        ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧
     (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u →
        25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52) ∧
     (P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q)) := by
  by_cases hn_lt : (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144
  · exact Or.inl hn_lt
  · right
    have hα5 : 5 ≤ P.α := by omega
    have hα9 : 9 ≤ P.α := by omega
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have h3_dvd_a1 : 3 ∣ P.α + 1 := by
      have : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
      rcases hk3 with ⟨r, hr⟩
      exact ⟨2 * r, by omega⟩
    have hS := eulerPreimages_sum_factorization_and_card_bounds P
    have hpur_sv : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v →
        ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1) := by
      intro q hq_S _ hqsv
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_S).1
      exact (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5 hq_p hqsv).1 hk3
    have h3a_le : ∀ q ∈ eulerPreimages P,
        3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 2 := by
      intro q hq_S
      by_contra hgt
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
      set e : ℕ := P.m.factorization q
      set a : ℕ := (σ 1 (q ^ (2 * e))).factorization P.p
      have ha_pos : 1 ≤ a := (P.hp_prime.dvd_iff_one_le_factorization
        (sigma_pp_pos_lbga hq_p (2 * e)).ne').mp (Finset.mem_filter.mp hq_S).2
      have ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * e)) := Nat.ordProj_dvd _ P.p
      have h3a : P.α + 1 ≤ 3 * a := by rcases h3_dvd_a1 with ⟨r, hr⟩; omega
      have he_pos : 1 ≤ e :=
        (hq_p.dvd_iff_one_le_factorization (m_pos_lbga P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
      rcases (by omega : e = 1 ∨ 2 ≤ e) with he1 | he2
      · have hσ2 : σ 1 (q ^ (2 * e)) = q ^ 2 + q + 1 := by
          rw [he1, mul_one, sigma_one_prime_pow hq_p]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
        have ha_dvd' : P.p ^ a ∣ q ^ 2 + q + 1 := hσ2 ▸ ha_dvd
        have hq_m' : q ∣ P.s * (P.u * P.v) := by
          have : P.m = P.s * (P.u * P.v) := by dsimp only [OddPerfectParams.m]; ring
          exact this ▸ Nat.dvd_of_mem_primeFactors hq_m
        rcases hq_p.dvd_mul.mp hq_m' with hqs | hquv
        · have hqsv : q ∣ P.s * P.v := dvd_mul_of_dvd_left hqs P.v
          have hdiv3 : (P.α + 1) / 3 ≤ a := by rcases h3_dvd_a1 with ⟨r, hr⟩; omega
          exact hpur_sv q hq_S he1 hqsv (dvd_trans (pow_dvd_pow P.p hdiv3) ha_dvd')
        · have h25a : 3 * P.α + 52 ≤ 25 * a := by omega
          exact hn_lt ((euler_uv_e1_abc_bound_lbga K hABC P hα5 hm_lt hq_p hquv ha_dvd').2 h25a)
      · have hpre := alpha_ge_five_preimage_eq1_abc_param K hABC P hm_lt hq_m ha_pos ha_dvd 24 (by decide)
        dsimp only at hpre
        rw [show 3 * 24 + 1 = 73 by decide, show 3 * 24 * e = 72 * e by ring,
          show 24 + 2 * e + 2 = 2 * e + 26 by ring,
          show (73 * e - 24 - 2 : ℕ) = 73 * e - 26 by omega, Nat.cast_ofNat] at hpre
        exact hn_lt (preimage_e_ge2_3a_ge_alpha_add1_n_lt_K144_lbga K hABC P hα9 hm_lt he2 h3a hpre)
    have hcard4 : 4 ≤ (eulerPreimages P).card := by
      have h3sum : 3 * P.α ≤ (eulerPreimages P).card * (P.α - 2) := by
        conv_lhs => rw [← hS.1, Finset.mul_sum]
        calc ∑ q ∈ eulerPreimages P, 3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            ≤ ∑ _q ∈ eulerPreimages P, (P.α - 2) := Finset.sum_le_sum h3a_le
          _ = (eulerPreimages P).card * (P.α - 2) := by simp only [Finset.sum_const, smul_eq_mul]
      by_contra hlt4
      have hle3 : (eulerPreimages P).card ≤ 3 := by omega
      have h1 : (eulerPreimages P).card * (P.α - 2) ≤ 3 * (P.α - 2) := Nat.mul_le_mul_right _ hle3
      omega
    have hu_e1 : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u →
        25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52 := by
      intro q hq_S he1 hqu
      by_contra hge
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
      have hσ2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
        rw [sigma_one_prime_pow hq_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have ha_dvd : P.p ^ (σ 1 (q ^ 2)).factorization P.p ∣ q ^ 2 + q + 1 :=
        hσ2 ▸ Nat.ordProj_dvd _ P.p
      exact hn_lt ((euler_uv_e1_abc_bound_lbga K hABC P hα5 hm_lt hq_p
        (dvd_mul_of_dvd_left hqu P.v) ha_dvd).2 (by omega))
    have hmod3 : P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
      intro hp32 q hq_S
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
      have he_pos : 1 ≤ P.m.factorization q :=
        (hq_p.dvd_iff_one_le_factorization (m_pos_lbga P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
      by_contra hlt2
      have he1 : P.m.factorization q = 1 := by omega
      have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
        have h := (Finset.mem_filter.mp hq_S).2
        rw [he1, mul_one, sigma_one_prime_pow hq_p] at h
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          add_comm, add_left_comm, add_assoc] using h
      exact prime_mod_three_ne_two_of_dvd_phi3_lbga P.hp_prime hp5 hp_dvd hp32
    exact ⟨h3a_le, ⟨hcard4, hS.2.2.1⟩, hpur_sv, hu_e1, hmod3⟩


/-- **[Bloc 3 — Thm 11 : `P.p % 3 = 2` force `4 ≤ |S_p|` (`13 ≤ α`) et `5 ≤ |S_p|` (`17 ≤ α`)]** :
Lorsque `P.p % 3 = 2` et `P.m < P.p ^ P.α` :
- pour `13 ≤ P.α` (y compris `α = 21`) : `(n : ℝ) < K (1 / 48) ^ 432 ∨ 4 ≤ (eulerPreimages P).card` ;
- pour `17 ≤ P.α` (`4 ∤ P.α` toujours !) : `(n : ℝ) < K (1 / 96) ^ 864 ∨ 5 ≤ (eulerPreimages P).card`. -/
theorem lock_b_p_mod_three_eq_two_card_ge_four_five_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α)
    (hp32 : P.p % 3 = 2) :
    (13 ≤ P.α → (n : ℝ) < K (1 / 48) ^ 432 ∨ 4 ≤ (eulerPreimages P).card) ∧
    (17 ≤ P.α → (n : ℝ) < K (1 / 96) ^ 864 ∨ 5 ≤ (eulerPreimages P).card) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hS := eulerPreimages_sum_factorization_and_card_bounds P
  have hall2 : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
    intro q hq_S
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have he_pos : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization (m_pos_lbga P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
    by_contra hlt2
    have he1 : P.m.factorization q = 1 := by omega
    have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by
      have h := (Finset.mem_filter.mp hq_S).2
      rw [he1, mul_one, sigma_one_prime_pow hq_p] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        add_comm, add_left_comm, add_assoc] using h
    exact prime_mod_three_ne_two_of_dvd_phi3_lbga P.hp_prime hp5 hp_dvd hp32
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hn_lt_p3a : (n : ℝ) < ((P.p : ℝ) ^ P.α) ^ 3 := by
    simpa only [← pow_mul, mul_comm P.α 3] using n_lt_p3a_lbga P hm_lt
  constructor
  · intro hα13
    by_cases hn_lt : (n : ℝ) < K (1 / 48) ^ 432
    · exact Or.inl hn_lt
    · right
      have h3a_lt : ∀ q ∈ eulerPreimages P,
          3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 1 := by
        intro q hq_S
        by_contra hge
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
        have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        set e : ℕ := P.m.factorization q
        set a : ℕ := (σ 1 (q ^ (2 * e))).factorization P.p
        have he2 : 2 ≤ e := hall2 q hq_S
        have ha_pos : 1 ≤ a := (P.hp_prime.dvd_iff_one_le_factorization
          (sigma_pp_pos_lbga hq_p (2 * e)).ne').mp (Finset.mem_filter.mp hq_S).2
        have ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * e)) := Nat.ordProj_dvd _ P.p
        have hpre48 := alpha_ge_five_preimage_eq1_abc_param K hABC P hm_lt hq_m ha_pos ha_dvd 48 (by decide)
        dsimp only at hpre48
        rw [show 3 * 48 + 1 = 145 by decide, show 3 * 48 * e = 144 * e by ring,
          show 48 + 2 * e + 2 = 2 * e + 50 by ring,
          show (145 * e - 48 - 2 : ℕ) = 145 * e - 50 by omega, Nat.cast_ofNat] at hpre48
        have hexp : e * P.α + (P.α + 1) * (2 * e + 50) ≤ (a - 1) * (145 * e - 50) := by
          rcases (by have := P.hα4; omega : P.α = 13 ∨ 17 ≤ P.α) with h13 | h17
          · have ha5 : 5 ≤ a := by omega
            have hmul : 4 * (145 * e - 50) ≤ (a - 1) * (145 * e - 50) := Nat.mul_le_mul_right _ (by omega)
            rw [h13]; omega
          · set ep : ℕ := e - 2
            have he_eq : e = 2 + ep := by omega
            have hmul3 : (P.α - 3) * (145 * e - 50) ≤ 3 * ((a - 1) * (145 * e - 50)) := by
              have h1 : P.α - 3 ≤ 3 * (a - 1) := by omega
              calc (P.α - 3) * (145 * e - 50) ≤ (3 * (a - 1)) * (145 * e - 50) :=
                    Nat.mul_le_mul_right _ h1
                _ = 3 * ((a - 1) * (145 * e - 50)) := by ring
            have hkey : 3 * (e * P.α + (P.α + 1) * (2 * e + 50)) ≤ (P.α - 3) * (145 * e - 50) := by
              rw [he_eq]
              have hsub1 : 3 ≤ P.α := by omega
              have hsub2 : 50 ≤ 145 * (2 + ep) := by omega
              zify [hsub1, hsub2]
              nlinarith
            omega
        have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
        have hpea : (P.p : ℝ) ^ (e * P.α) < K (1 / 48) ^ (144 * e) := by
          have hsplit : (P.p : ℝ) ^ (e * P.α) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 50)) ≤
              (P.p : ℝ) ^ ((a - 1) * (145 * e - 50)) := by
            rw [← pow_add]; exact pow_le_pow_right₀ hp1_r hexp
          exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hsplit hpre48) (by positivity)
        have hpow : ((P.p : ℝ) ^ P.α) ^ e < (K (1 / 48) ^ 144) ^ e := by
          rw [← pow_mul, ← pow_mul]
          simpa only [mul_comm P.α e, show 144 * e = 144 * e from rfl] using hpea
        have hpa : (P.p : ℝ) ^ P.α < K (1 / 48) ^ 144 :=
          lt_of_pow_lt_pow_left₀ e (by positivity) hpow
        have h3 := pow_lt_pow_left₀ hpa (by positivity) (by decide : 3 ≠ 0)
        conv_rhs at h3 => rw [← pow_mul]
        exact hn_lt (lt_trans hn_lt_p3a h3)
      have h3sum : 3 * P.α ≤ (eulerPreimages P).card * (P.α - 1) := by
        conv_lhs => rw [← hS.1, Finset.mul_sum]
        calc ∑ q ∈ eulerPreimages P, 3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            ≤ ∑ _q ∈ eulerPreimages P, (P.α - 1) := Finset.sum_le_sum h3a_lt
          _ = (eulerPreimages P).card * (P.α - 1) := by simp only [Finset.sum_const, smul_eq_mul]
      by_contra hlt4
      have hle3 : (eulerPreimages P).card ≤ 3 := by omega
      have h1 : (eulerPreimages P).card * (P.α - 1) ≤ 3 * (P.α - 1) := Nat.mul_le_mul_right _ hle3
      omega
  · intro hα17
    by_cases hn_lt : (n : ℝ) < K (1 / 96) ^ 864
    · exact Or.inl hn_lt
    · right
      have h4a_lt : ∀ q ∈ eulerPreimages P,
          4 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 1 := by
        intro q hq_S
        by_contra hge
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_S).1
        have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        set e : ℕ := P.m.factorization q
        set a : ℕ := (σ 1 (q ^ (2 * e))).factorization P.p
        have he2 : 2 ≤ e := hall2 q hq_S
        have ha_pos : 1 ≤ a := (P.hp_prime.dvd_iff_one_le_factorization
          (sigma_pp_pos_lbga hq_p (2 * e)).ne').mp (Finset.mem_filter.mp hq_S).2
        have ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * e)) := Nat.ordProj_dvd _ P.p
        have h4a : P.α + 3 ≤ 4 * a := by have := P.hα4; omega
        have hpre96 := alpha_ge_five_preimage_eq1_abc_param K hABC P hm_lt hq_m ha_pos ha_dvd 96 (by decide)
        dsimp only at hpre96
        rw [show 3 * 96 + 1 = 289 by decide, show 3 * 96 * e = 288 * e by ring,
          show 96 + 2 * e + 2 = 2 * e + 98 by ring,
          show (289 * e - 96 - 2 : ℕ) = 289 * e - 98 by omega, Nat.cast_ofNat] at hpre96
        have hexp : (P.α + 1) * (2 * e + 98) + e * P.α ≤ (a - 1) * (289 * e - 98) := by
          set ep : ℕ := e - 2
          have he_eq : e = 2 + ep := by omega
          have hmul4 : (P.α - 1) * (289 * e - 98) ≤ 4 * ((a - 1) * (289 * e - 98)) := by
            have h1 : P.α - 1 ≤ 4 * (a - 1) := by omega
            calc (P.α - 1) * (289 * e - 98) ≤ (4 * (a - 1)) * (289 * e - 98) :=
                  Nat.mul_le_mul_right _ h1
              _ = 4 * ((a - 1) * (289 * e - 98)) := by ring
          have hkey : 4 * ((P.α + 1) * (2 * e + 98) + e * P.α) ≤ (P.α - 1) * (289 * e - 98) := by
            rw [he_eq]
            have hsub1 : 1 ≤ P.α := by omega
            have hsub2 : 98 ≤ 289 * (2 + ep) := by omega
            zify [hsub1, hsub2]
            nlinarith
          omega
        have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
        have hpea : (P.p : ℝ) ^ (e * P.α) < K (1 / 96) ^ (288 * e) := by
          have hsplit : (P.p : ℝ) ^ (e * P.α) * (P.p : ℝ) ^ ((P.α + 1) * (2 * e + 98)) ≤
              (P.p : ℝ) ^ ((a - 1) * (289 * e - 98)) := by
            rw [← pow_add]; exact pow_le_pow_right₀ hp1_r (by linarith [hexp])
          exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hsplit hpre96) (by positivity)
        have hpow : ((P.p : ℝ) ^ P.α) ^ e < (K (1 / 96) ^ 288) ^ e := by
          rw [← pow_mul, ← pow_mul]
          simpa only [mul_comm P.α e] using hpea
        have hpa : (P.p : ℝ) ^ P.α < K (1 / 96) ^ 288 :=
          lt_of_pow_lt_pow_left₀ e (by positivity) hpow
        have h3 := pow_lt_pow_left₀ hpa (by positivity) (by decide : 3 ≠ 0)
        conv_rhs at h3 => rw [← pow_mul]
        exact hn_lt (lt_trans hn_lt_p3a h3)
      have h4sum : 4 * P.α ≤ (eulerPreimages P).card * (P.α - 1) := by
        conv_lhs => rw [← hS.1, Finset.mul_sum]
        calc ∑ q ∈ eulerPreimages P, 4 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            ≤ ∑ _q ∈ eulerPreimages P, (P.α - 1) := Finset.sum_le_sum h4a_lt
          _ = (eulerPreimages P).card * (P.α - 1) := by simp only [Finset.sum_const, smul_eq_mul]
      by_contra hlt5
      have hle4 : (eulerPreimages P).card ≤ 4 := by omega
      have h1 : (eulerPreimages P).card * (P.α - 1) ≤ 4 * (P.α - 1) := Nat.mul_le_mul_right _ hle4
      omega

/-! ### Bloc 4 — Volet B JRB, finitude 4-variantes, pont `AssemblyStatusV7` & filtre anti-*spoof* -/

/-- **[Bloc 4 — Thm 12 : Upgrade Volet B JRB pour `9 ≤ P.α` et `17 ≤ P.α` (`0` nouveau `Poly = 0`)]** :
Depuis `lock_b_eulerPreimages_joint_radical_master`, dès que `(eulerPreimages P).card ≤ K_p` et
`B ≤ n` (hors `Poly = 0`), on a `9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4` et
`17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6`. -/
theorem lock_b_alpha_ge_nine_and_seventeen_joint_radical_upgrade
    (hJ : JointRadicalBoundStmt) (K_p : ℕ) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B : ℕ),
      (∀ r : ℕ, Poly r ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        (eulerPreimages P).card ≤ K_p →
        MvPolynomial.aeval (eulerPreimagesPoint P) (Poly (eulerPreimages P).card) ≠ 0 →
        B ≤ n →
        (9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4) ∧
        (17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6) := by
  classical
  have hM := fun r : ℕ ↦ lock_b_eulerPreimages_joint_radical_master hJ r
  let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦ (hM r).choose
  let C_fn : ℕ → ℝ := fun r ↦ (hM r).choose_spec.choose
  have hPoly_ne : ∀ r : ℕ, Poly r ≠ 0 := fun r ↦ (hM r).choose_spec.choose_spec.1
  have hC_pos : ∀ r : ℕ, 0 < C_fn r := fun r ↦ (hM r).choose_spec.choose_spec.2.1
  have hM_spec : ∀ r : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q : Fin r → ℕ), Function.Injective q → Finset.image q Finset.univ = eulerPreimages P →
      let e : Fin r → ℕ := fun i ↦ P.m.factorization (q i)
      MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
        (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))) (Poly r) ≠ 0 →
      (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < (C_fn r) ^ 48 * (P.m : ℝ) ^ 48 :=
    fun r ↦ (hM r).choose_spec.choose_spec.2.2
  let C_max : ℝ := Finset.sup' (Finset.range (K_p + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K_p)⟩
    (fun r ↦ max (C_fn r) 1)
  have hC_max_ge1 : 1 ≤ C_max := by
    have h0 := Finset.le_sup' (f := fun r ↦ max (C_fn r) 1)
      (Finset.mem_range.mpr (Nat.succ_pos K_p) : 0 ∈ Finset.range (K_p + 1))
    exact le_trans (le_max_right _ 1) h0
  have hC_le_max : ∀ r ≤ K_p, C_fn r ≤ C_max := fun r hr ↦
    le_trans (le_max_left _ 1) (Finset.le_sup' (f := fun j ↦ max (C_fn j) 1)
      (Finset.mem_range.mpr (by omega)))
  obtain ⟨B, hB⟩ := exists_nat_gt (C_max ^ 3808)
  refine ⟨Poly, B, hPoly_ne, fun n hodd hperf P hr_le hne hBn ↦ ?_⟩
  set r : ℕ := (eulerPreimages P).card
  let emb := (eulerPreimages P).orderEmbOfFin (rfl : (eulerPreimages P).card = r)
  have hq_inj : Function.Injective (fun i : Fin r ↦ emb i) := emb.injective
  have hq_img : Finset.image (fun i : Fin r ↦ emb i) Finset.univ = eulerPreimages P := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem (eulerPreimages P) rfl i
    · intro hx
      have hmem : x ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin (eulerPreimages P) rfl]; exact hx
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi⟩
  have hne' : MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
      (fun i ↦ (1 : ℚ) / ((emb i : ℚ) ^ (2 * P.m.factorization (emb i) + 1)))) (Poly r) ≠ 0 := by
    simpa only [eulerPreimagesPoint] using hne
  have hmaster := hM_spec r n hodd hperf P (fun i ↦ emb i) hq_inj hq_img hne'
  have hC_le : C_fn r ≤ C_max := hC_le_max r hr_le
  have hlt_Cmax : (P.p : ℝ) ^ (91 * P.α - 50) < C_max ^ 48 * (P.m : ℝ) ^ 48 := by
    have h1 : (1 : ℝ) * (P.p : ℝ) ^ (91 * P.α - 50) ≤ (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 30)) (by positivity)
    rw [one_mul] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hmaster
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hC_pos r).le hC_le 48) (by positivity)))
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hnr_ge : C_max ^ 3808 < (n : ℝ) := lt_of_lt_of_le hB (by exact_mod_cast hBn)
  constructor
  · intro hα9
    by_contra hle_m
    push Not at hle_m
    have hm48 : (P.m : ℝ) ^ 48 ≤ (P.p : ℝ) ^ (84 * P.α) := by
      have hnat : P.m ^ 48 ≤ P.p ^ (84 * P.α) := by
        calc P.m ^ 48 = (P.m ^ 4) ^ 12 := by rw [← pow_mul]
          _ ≤ ((P.p ^ P.α) ^ 7) ^ 12 := Nat.pow_le_pow_left hle_m 12
          _ = P.p ^ (84 * P.α) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      exact_mod_cast hnat
    have hp_sub : (P.p : ℝ) ^ (7 * P.α - 50) < C_max ^ 48 := by
      have hsplit : (P.p : ℝ) ^ (91 * P.α - 50) = (P.p : ℝ) ^ (7 * P.α - 50) * (P.p : ℝ) ^ (84 * P.α) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hlt_Cmax
      have h1 := lt_of_lt_of_le hlt_Cmax (mul_le_mul_of_nonneg_left hm48 (by positivity))
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hpα_lt : (P.p : ℝ) ^ P.α < C_max ^ 48 :=
      lt_of_le_of_lt (pow_le_pow_right₀ hp1_r (by omega)) hp_sub
    have hn2_le : (n : ℝ) ^ 2 ≤ ((P.p : ℝ) ^ P.α) ^ 9 := by
      have hnat : n ^ 2 ≤ (P.p ^ P.α) ^ 9 := by
        calc n ^ 2 = (P.p ^ P.α * P.m ^ 2) ^ 2 := congrArg (· ^ 2) P.hn_eq
          _ = (P.p ^ P.α) ^ 2 * P.m ^ 4 := by ring
          _ ≤ (P.p ^ P.α) ^ 2 * (P.p ^ P.α) ^ 7 := Nat.mul_le_mul_left _ hle_m
          _ = (P.p ^ P.α) ^ 9 := by rw [← pow_add]
      exact_mod_cast hnat
    have hn2_lt : (n : ℝ) ^ 2 < (C_max ^ 48) ^ 9 :=
      lt_of_le_of_lt hn2_le (pow_lt_pow_left₀ hpα_lt (by positivity) (by decide))
    have hC_ge : (C_max ^ 48) ^ 9 ≤ (C_max ^ 3808) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hC_max_ge1 (by decide)
    have hn2_ge : (C_max ^ 3808) ^ 2 < (n : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hnr_ge (by positivity) (by decide)
    linarith
  · intro hα17
    by_contra hle_m
    push Not at hle_m
    have hm48 : (P.m : ℝ) ^ 48 ≤ (P.p : ℝ) ^ (88 * P.α) := by
      have hnat : P.m ^ 48 ≤ P.p ^ (88 * P.α) := by
        calc P.m ^ 48 = (P.m ^ 6) ^ 8 := by rw [← pow_mul]
          _ ≤ ((P.p ^ P.α) ^ 11) ^ 8 := Nat.pow_le_pow_left hle_m 8
          _ = P.p ^ (88 * P.α) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      exact_mod_cast hnat
    have hp_sub : (P.p : ℝ) ^ (3 * P.α - 50) < C_max ^ 48 := by
      have hsplit : (P.p : ℝ) ^ (91 * P.α - 50) = (P.p : ℝ) ^ (3 * P.α - 50) * (P.p : ℝ) ^ (88 * P.α) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hlt_Cmax
      have h1 := lt_of_lt_of_le hlt_Cmax (mul_le_mul_of_nonneg_left hm48 (by positivity))
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hpα_lt : (P.p : ℝ) ^ P.α < C_max ^ 816 := by
      have h17 := pow_lt_pow_left₀ hp_sub (by positivity) (by decide : 17 ≠ 0)
      rw [← pow_mul, ← pow_mul] at h17
      exact lt_of_le_of_lt (pow_le_pow_right₀ hp1_r (by omega)) h17
    have hn3_le : (n : ℝ) ^ 3 ≤ ((P.p : ℝ) ^ P.α) ^ 14 := by
      have hnat : n ^ 3 ≤ (P.p ^ P.α) ^ 14 := by
        calc n ^ 3 = (P.p ^ P.α * P.m ^ 2) ^ 3 := congrArg (· ^ 3) P.hn_eq
          _ = (P.p ^ P.α) ^ 3 * P.m ^ 6 := by ring
          _ ≤ (P.p ^ P.α) ^ 3 * (P.p ^ P.α) ^ 11 := Nat.mul_le_mul_left _ hle_m
          _ = (P.p ^ P.α) ^ 14 := by rw [← pow_add]
      exact_mod_cast hnat
    have hn3_lt : (n : ℝ) ^ 3 < (C_max ^ 816) ^ 14 :=
      lt_of_le_of_lt hn3_le (pow_lt_pow_left₀ hpα_lt (by positivity) (by decide))
    have hC_ge : (C_max ^ 816) ^ 14 ≤ (C_max ^ 3808) ^ 3 := by
      rw [← pow_mul, ← pow_mul]
    have hn3_ge : (C_max ^ 3808) ^ 3 < (n : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hnr_ge (by positivity) (by decide)
    linarith

/-- **[Bloc 4 — Thm 13 : Finitude 4-variantes *abc* des strates capturées en `5 ≤ P.α` (`0 Poly = 0`)]** :
Sous `EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC`, l'ensemble `CapturedLockBGeneralAlpha`
des nombres parfaits impairs à `5 ≤ P.α ∧ P.m < P.p ^ P.α` capturés par les bornes du Bloc 3
est fini. -/
theorem lock_b_general_alpha_captured_finite_of_abc :
    let CapturedLockBGeneralAlpha : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
        ((eulerPreimages P).card ≤ 2 ∨
         (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧ (eulerPreimages P).card = 3) ∨
         (P.α = 5 ∧ ∃ q ∈ eulerPreimages P,
           (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧
           P.m.factorization q = 3) ∨
         (13 ≤ P.α ∧ P.p % 3 = 2 ∧ (eulerPreimages P).card ≤ 3) ∨
         (17 ≤ P.α ∧ P.p % 3 = 2 ∧ (eulerPreimages P).card ≤ 4) ∨
         (9 ≤ P.α ∧ ∃ q ∈ eulerPreimages P,
           29 * P.α + 77 ≤ 77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedLockBGeneralAlpha.Finite) ∧
    (ABCConjectureStmt → CapturedLockBGeneralAlpha.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedLockBGeneralAlpha.Finite) ∧
    (BakerExplicitABCStmt → CapturedLockBGeneralAlpha.Finite) := by
  intro CapturedLockBGeneralAlpha
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedLockBGeneralAlpha.Finite := by
    intro K hABC
    obtain ⟨B, hB⟩ := exists_nat_gt
      (max (max ((3 : ℝ) ^ 75 * K (1 / 24) ^ 144) (K (1 / 24) ^ 3240))
        (max (K (1 / 48) ^ 432) (K (1 / 96) ^ 864)))
    have hK24_gt1 : 1 < K (1 / 24) := by
      have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
      linarith
    have hB1 : (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 < (B : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hB
    have hB2 : K (1 / 24) ^ 3240 < (B : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hB
    have hB3 : K (1 / 48) ^ 432 < (B : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hB
    have hB4 : K (1 / 96) ^ 864 < (B : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hB
    have hK72_lt_B : K (1 / 24) ^ 72 < (B : ℝ) := by
      have h1 : K (1 / 24) ^ 72 ≤ K (1 / 24) ^ 3240 := pow_le_pow_right₀ hK24_gt1.le (by decide)
      exact lt_of_le_of_lt h1 hB2
    refine (Set.finite_lt_nat B).subset ?_
    rintro n ⟨hodd, _, P, hα5, hm_lt, hcase⟩
    rcases hcase with hcard2 | ⟨hα17, hk3, hcard3⟩ | ⟨hα5_eq, q, hq_S, ha2, he3⟩ |
        ⟨hα13, hp32, hcard3⟩ | ⟨hα17, hp32, hcard4⟩ | ⟨hα9, q, hq_S, h77⟩
    · rcases (by have := P.hα4; omega : P.α = 5 ∨ 9 ≤ P.α) with hα_eq5 | hα9
      · rcases alpha_five_lock_b_preimages_volet_a_tight K hABC P hα_eq5 (hα_eq5 ▸ hm_lt) with
          hlt | htight
        · exact Nat.cast_lt.mp (lt_trans hlt hK72_lt_B)
        · exfalso; have := htight.2.1.1; omega
      · rcases lock_b_not3_preimages_volet_a_tight K hABC hodd P hα9 hm_lt with hlt | htight
        · exact Nat.cast_lt.mp (lt_trans hlt hB1)
        · exfalso; have := htight.2.2.1.1; omega
    · rcases lock_b_alpha_ge17_preimages_volet_a_tight K hABC hodd P hα17 hk3 hm_lt with hlt | htight
      · exact Nat.cast_lt.mp (lt_trans hlt hB1)
      · exfalso; have := htight.2.1.1; omega
    · rcases (alpha_five_preimages_sharp_volet_a_upgrade K hABC hodd P hα5_eq
          (hα5_eq ▸ hm_lt)).2.2 with hlt | htight
      · exact Nat.cast_lt.mp (lt_trans hlt.1 hB2)
      · exfalso; have := htight q hq_S ha2; omega
    · rcases (lock_b_p_mod_three_eq_two_card_ge_four_five_abc K hABC P hm_lt hp32).1 hα13 with
        hlt | hcard4
      · exact Nat.cast_lt.mp (lt_trans hlt hB3)
      · omega
    · rcases (lock_b_p_mod_three_eq_two_card_ge_four_five_abc K hABC P hm_lt hp32).2 hα17 with
        hlt | hcard5
      · exact Nat.cast_lt.mp (lt_trans hlt hB4)
      · omega
    · rcases lock_b_not3_preimages_volet_a_tight K hABC hodd P hα9 hm_lt with hlt | htight
      · exact Nat.cast_lt.mp (lt_trans hlt hB1)
      · exfalso; have := htight.1 q hq_S; omega
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · classical
    exact heff (fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1)
      (fun ε hε ↦ by simp only [dite_eq_left, hε]; exact (hABC ε hε).choose_spec)
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Bloc 4 — Thm 14 : Pont direct `AssemblyStatusV7` à ZÉRO hausse de `B`]** :
Sous `hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)` et
`B ≤ n`, décharge intégralement toutes les nouvelles clauses de `Thm 8–10` sur `ResLockBNot3V7`,
`ResLockBAlphaGe17V7` et `ResLockBAlpha5V7`. -/
theorem assembly_v7_lock_b_general_alpha_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b R S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (n : ℕ) (hodd : Odd n) (_hperf : Nat.Perfect n) (P : OddPerfectParams n) (hBn : B ≤ n) :
    (ResLockBNot3V7 a b R S n P →
      (∀ q ∈ eulerPreimages P, 77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p < 29 * P.α + 77) ∧
      (∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ (P.α - 1) / 2) ∧
      (3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧
      (∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q →
        3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α) ∧
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u * P.v →
        25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52) ∧
      (P.p % 3 = 2 → (∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q) ∧
        (13 ≤ P.α → ¬ (3 ∣ P.α) → 4 ≤ (eulerPreimages P).card))) ∧
    (ResLockBAlphaGe17V7 a b R S n P →
      (∀ q ∈ eulerPreimages P,
        3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 2) ∧
      (4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α) ∧
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v →
        ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u →
        25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52) ∧
      (P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q)) ∧
    (ResLockBAlpha5V7 a b R S n P →
      (∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1)) ∧
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 →
        (σ 1 (q ^ 2)).factorization P.p = 2 → q ∣ P.u ∧ ¬ (q ∣ P.s * P.v)) ∧
      (((n : ℝ) < K (1 / 24) ^ 3240 ∧ (n : ℝ) < K (1 / 48) ^ 133) ∨
        (∀ q ∈ eulerPreimages P,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 →
            P.m.factorization q ≤ 2))) := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hS1 : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right S 1)
  have h375_le_B : (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (B : ℝ) := by
    have h1 : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 ≤
        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 := by
      calc (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 = (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * 1 := (mul_one _).symm
        _ ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hS1) (by positivity)
    have h3 := pow_le_pow_left₀ (by positivity) h1 3
    have hL : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) ^ 3 = (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := by ring
    exact le_trans (hL ▸ h3) hB_S
  have hn_not_lt : ¬ ((n : ℝ) < (3 : ℝ) ^ 75 * K (1 / 24) ^ 144) := by
    have hle_n : (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (n : ℝ) :=
      le_trans h375_le_B (by exact_mod_cast hBn)
    linarith
  refine ⟨fun hNot3 ↦ ?_, fun hGe17 ↦ ?_, fun hA5 ↦ ?_⟩
  · have hα9 : 9 ≤ P.α := hNot3.1.1.1
    have hm_lt : P.m < P.p ^ P.α := hNot3.1.1.2.2.1
    exact (lock_b_not3_preimages_volet_a_tight K hABC hodd P hα9 hm_lt).resolve_left hn_not_lt
  · have hα17 : 17 ≤ P.α := hGe17.1.1.1
    have hk3 : 3 ∣ (P.α + 1) / 2 := hGe17.1.1.2.1
    have hm_lt : P.m < P.p ^ P.α := hGe17.1.1.2.2.2.2.2.2.1
    exact (lock_b_alpha_ge17_preimages_volet_a_tight K hABC hodd P hα17 hk3 hm_lt).resolve_left hn_not_lt
  · have hα5 : P.α = 5 := hA5.1.1.1
    have hm_lt : P.m < P.p ^ 5 := hA5.1.1.2.2.2.2.2.1
    exact alpha_five_preimages_sharp_volet_a_upgrade K hABC hodd P hα5 hm_lt

/-- **[Bloc 4 — Thm 15 : Filtre anti-*spoof* & témoins de précision (`100 % ℕ`)]** :
Certifie symboliquement `descartesSpoof` (`198585576189`, `¬ Nat.Prime 22021`, `¬ Nat.Perfect N`)
et les témoins d'optimalité `(Q = 3, q = 7)`, `(Q = 13, q = 3)` et Pell `(181, 313)`. -/
theorem descartesSpoof_and_lock_b_general_alpha_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    (7 ∣ 3 ^ 2 - 3 + 1 ∧ 3 ∣ 7 ^ 2 + 7 + 1 ∧ ¬ (3 ^ 2 ∣ 7 ^ 2 + 7 + 1)) ∧
    (3 ∣ (13 - 1) / 4 ∧ 3 ^ 2 + 3 + 1 = 13) ∧
    (Nat.Prime 181 ∧ Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) := by
  have hf := descartesSpoof_assembly_status_v7_filter
  refine ⟨hf.1.1.1, hf.1.1.2.1, hf.1.1.2.2.1, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, hf.1.2.1⟩

end Strategy.Proofs
