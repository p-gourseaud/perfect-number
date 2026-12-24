module

public import Assumptions.OddPerfect
public import Strategy.CanonicalForm
public import Strategy.Proofs.ResidualLocksTight

import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.RadicalRegimeCore
import Strategy.Proofs.RadicalRegimeOchemCore
import Strategy.Proofs.RadicalRegimeWorldRecord49_82
import Strategy.Proofs.RadicalRegimeNotThreeDvdNineSixteenths
import Strategy.Proofs.RadicalRegimeH1Phi5Resultants
import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Voie 5 (Wave 2 Hybrid) — Certified Ochem–Rao Amplifications & Unconditional Tier-C Corridor

Pure-`ℕ` (zero `ℝ`, zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance`
[`IMP-06`], strictly anti-`IMP-12`) formalization combining the unconditional radical records
(`49/82`, `9/16` for `3 ∤ n`, `15/26` and `11/20` in `H1`) with Ochem–Rao explicit lower bounds
and proving new unconditional Tier-C (`(radical n) ^ 2 < n`) structural obstructions:

1. **`odd_perfect_radical_49_82_ochem_rao_amplifications`**:
   All 36 exact certified amplifications of `(radical n) ^ 82 < n ^ 49` under `10 ^ 1500 ≤ n`,
   `10 ^ 2000 ≤ n`, and `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`).
2. **`odd_perfect_not_three_dvd_9_16_ochem_rao_amplifications`**:
   All 24 exact certified amplifications of `(radical n) ^ 16 < 2 ^ 24 * n ^ 9` (`¬ (3 ∣ n)`)
   under `10 ^ 1500 ≤ n` and `OchemRaoUpdatedLowerBoundStmt`.
3. **`odd_perfect_H1_15_26_and_11_20_ochem_rao_amplifications`**:
   Exact certified amplifications of `H1` (`15/26`) and `H1, q ∣ (p + 1) / 2` (`11/20`) under
   `10 ^ 1500 ≤ n` and `OchemRaoUpdatedLowerBoundStmt`.
4. **`nonGeneratorExcess`**, **`odd_perfect_tier_C_of_nonGeneratorExcess_cofactor`**, and
   **`odd_perfect_parabolic_tier_C_lower_bound`**:
   100% unconditional pure-`ℕ` Tier-C theorem establishing `nonGeneratorExcess P q₀ < q₀`,
   `(q₀ - 1) * g * K' ^ 2 < q₀ ^ 3`, and the parabolic lower bound
   `P.m.minFac ^ (2 * e₀ * (L + 1 - e₀)) < P.p` whenever `¬ ((radical n) ^ 2 < n)`.
5. **`odd_perfect_tier_C_ochem_rao_super_corridor`** & **`descartesSpoof_voie5_ochem_rao_filter`**:
   Ochem–Rao Tier-C super-corridor (`3 ^ 156`, `3 ^ 240`, `5 ^ 108` parabolic windows,
   `28 ≤ Ω(K)`, `(2 * e₀ + 1).Prime`, `e₀ = 1 → 7 * 10 ^ 29 < q₀, P₂(n)`) and anti-spoof filter
   on Descartes' spoof `198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Fast Bit-Budget Certificates & Private Arithmetic Helpers (`_v5or`) -/

private def tenPowBitBudget_v5or (b : ℕ) : ℕ :=
  let r1 := b % 146
  let r2 := r1 % 28
  let r3 := r2 % 10
  485 * (b / 146) + 93 * (r1 / 28) + 33 * (r2 / 10) + 13 * (r3 / 4) + 3 * (r3 % 4)

set_option exponentiation.threshold 600 in
/-- Fast kernel-friendly `2 ^ a ≤ 10 ^ b` certificate via `2^485 ≤ 10^146`, `2^93 ≤ 10^28`,
`2^33 ≤ 10^10`, `2^13 ≤ 10^4`, and `2^3 ≤ 10^1`. -/
private theorem two_pow_le_ten_pow_fast_v5or {a b : ℕ} (h : a ≤ tenPowBitBudget_v5or b) :
    2 ^ a ≤ 10 ^ b := by
  have h146 : 2 ^ 485 ≤ 10 ^ 146 := by norm_num
  have h28 : 2 ^ 93 ≤ 10 ^ 28 := by norm_num
  have h10 : 2 ^ 33 ≤ 10 ^ 10 := by norm_num
  have h4 : 2 ^ 13 ≤ 10 ^ 4 := by decide
  have h1 : 2 ^ 3 ≤ 10 ^ 1 := by decide
  set q1 := b / 146
  set r1 := b % 146
  set q2 := r1 / 28
  set r2 := r1 % 28
  set q3 := r2 / 10
  set r3 := r2 % 10
  set q4 := r3 / 4
  set r4 := r3 % 4
  have hb : b = 146 * q1 + (28 * q2 + (10 * q3 + (4 * q4 + r4))) := by omega
  have ha : a ≤ 485 * q1 + (93 * q2 + (33 * q3 + (13 * q4 + 3 * r4))) := by
    dsimp only [tenPowBitBudget_v5or] at h
    omega
  calc 2 ^ a
      ≤ 2 ^ (485 * q1 + (93 * q2 + (33 * q3 + (13 * q4 + 3 * r4)))) :=
        pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) ha
    _ = (2 ^ 485) ^ q1 * ((2 ^ 93) ^ q2 * ((2 ^ 33) ^ q3 * ((2 ^ 13) ^ q4 * (2 ^ 3) ^ r4))) := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul, pow_mul]
    _ ≤ (10 ^ 146) ^ q1 *
          ((10 ^ 28) ^ q2 * ((10 ^ 10) ^ q3 * ((10 ^ 4) ^ q4 * (10 ^ 1) ^ r4))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h146 q1)
          (Nat.mul_le_mul (Nat.pow_le_pow_left h28 q2)
            (Nat.mul_le_mul (Nat.pow_le_pow_left h10 q3)
              (Nat.mul_le_mul (Nat.pow_le_pow_left h4 q4) (Nat.pow_le_pow_left h1 r4))))
    _ = 10 ^ (146 * q1 + (28 * q2 + (10 * q3 + (4 * q4 + r4)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, one_mul,
          ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    _ = 10 ^ b := by rw [← hb]

private theorem radical_amplify_ten_of_pow2_v5or {n a b d2 e10 c10 s t : ℕ}
    (hn : 10 ^ e10 ≤ n) (hn_pos : 0 < n)
    (hbase : (radical n) ^ b < 2 ^ d2 * n ^ a)
    (hgap : a * t ≤ b * s) (ht_pos : 0 < t)
    (hrem : b * c10 ≤ e10 * (b * s - a * t))
    (hfast : d2 * t ≤ tenPowBitBudget_v5or (e10 * (b * s - a * t) - b * c10)) :
    10 ^ c10 * (radical n) ^ t < n ^ s := by
  have hraw : 1 * (radical n) ^ b < 2 ^ d2 * n ^ a := by simpa only [one_mul] using hbase
  refine upgrade_rad_pow_of_lower_oc hn hn_pos hraw (pow_pos (by decide) d2) hgap ?_ ht_pos
  rw [one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  have hsplit : e10 * (b * s - a * t) = c10 * b + (e10 * (b * s - a * t) - b * c10) := by
    have hmul : c10 * b = b * c10 := mul_comm c10 b
    omega
  rw [hsplit, pow_add]
  exact Nat.mul_le_mul_left _ (two_pow_le_ten_pow_fast_v5or hfast)

private theorem radical_amplify_two_of_pow2_v5or {n a b d2 e10 c2 s t : ℕ}
    (hn : 10 ^ e10 ≤ n) (hn_pos : 0 < n)
    (hbase : (radical n) ^ b < 2 ^ d2 * n ^ a)
    (hgap : a * t ≤ b * s) (ht_pos : 0 < t)
    (hfast : b * c2 + d2 * t ≤ tenPowBitBudget_v5or (e10 * (b * s - a * t))) :
    2 ^ c2 * (radical n) ^ t < n ^ s := by
  have hraw : 1 * (radical n) ^ b < 2 ^ d2 * n ^ a := by simpa only [one_mul] using hbase
  refine upgrade_rad_pow_of_lower_oc hn hn_pos hraw (pow_pos (by decide) d2) hgap ?_ ht_pos
  rw [one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  exact two_pow_le_ten_pow_fast_v5or (by rw [mul_comm c2 b]; exact hfast)

private theorem radical_amplify_ten_v5or {n a b e10 c10 s t : ℕ}
    (hn : 10 ^ e10 ≤ n) (hn_pos : 0 < n)
    (hbase : (radical n) ^ b < n ^ a)
    (hgap : a * t ≤ b * s) (ht_pos : 0 < t)
    (hrem : b * c10 ≤ e10 * (b * s - a * t)) :
    10 ^ c10 * (radical n) ^ t < n ^ s :=
  radical_amplify_ten_of_pow2_v5or (d2 := 0) hn hn_pos
    (by simpa only [pow_zero, one_mul] using hbase) hgap ht_pos hrem
    (by rw [zero_mul]; exact Nat.zero_le _)

private theorem radical_amplify_two_v5or {n a b e10 c2 s t : ℕ}
    (hn : 10 ^ e10 ≤ n) (hn_pos : 0 < n)
    (hbase : (radical n) ^ b < n ^ a)
    (hgap : a * t ≤ b * s) (ht_pos : 0 < t)
    (hfast : b * c2 ≤ tenPowBitBudget_v5or (e10 * (b * s - a * t))) :
    2 ^ c2 * (radical n) ^ t < n ^ s :=
  radical_amplify_two_of_pow2_v5or (d2 := 0) hn hn_pos
    (by simpa only [pow_zero, one_mul] using hbase) hgap ht_pos
    (by simpa only [zero_mul, add_zero] using hfast)

private theorem m_pos_v5or {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_v5or {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem m_odd_v5or {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm_dvd : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  exact odd_of_dvd_odd_v5or hodd hm_dvd

private theorem radical_sq_lt_iff_alpha_one_p_lt_K_sq_v5or {n : ℕ} (P : OddPerfectParams n) :
    (radical n) ^ 2 < n ↔ (P.α = 1 → P.p < (P.m / radical P.m) ^ 2) := by
  have hm_pos : 0 < P.m := m_pos_v5or P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hrad_sq : (radical n) ^ 2 = P.p * (P.p * (radical P.m) ^ 2) := by rw [hrad_n]; ring
  have hn_eq : n = (P.p ^ (P.α - 1) * K ^ 2) * (P.p * (radical P.m) ^ 2) := by
    have hpow : P.p ^ (P.α - 1) * P.p = P.p ^ P.α := by
      rw [← pow_succ, Nat.sub_add_cancel hα1]
    calc
      n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ = (P.p ^ (P.α - 1) * P.p) * (K * radical P.m) ^ 2 := by rw [hpow, hKm]
      _ = (P.p ^ (P.α - 1) * K ^ 2) * (P.p * (radical P.m) ^ 2) := by ring
  have hcommon_pos : 0 < P.p * (radical P.m) ^ 2 := Nat.mul_pos P.hp_prime.pos (pow_pos hrad_pos 2)
  have hiff : (radical n) ^ 2 < n ↔ P.p < P.p ^ (P.α - 1) * K ^ 2 := by
    conv_lhs => rw [hrad_sq]; rhs; rw [hn_eq]
    exact ⟨fun h ↦ Nat.lt_of_mul_lt_mul_right h, fun h ↦ Nat.mul_lt_mul_of_pos_right h hcommon_pos⟩
  rw [hiff]
  constructor
  · intro h hα_eq
    simpa only [hα_eq, Nat.sub_self, pow_zero, one_mul] using h
  · intro h
    by_cases hα_eq : P.α = 1
    · simpa only [hα_eq, Nat.sub_self, pow_zero, one_mul] using h hα_eq
    · have hα5 : 5 ≤ P.α := by have := P.hα4; omega
      have hp_lt_pow : P.p < P.p ^ (P.α - 1) := by
        calc P.p = P.p ^ 1 := (pow_one P.p).symm
          _ < P.p ^ (P.α - 1) := Nat.pow_lt_pow_right P.hp_prime.one_lt (by omega)
      exact lt_of_lt_of_le hp_lt_pow (Nat.le_mul_of_pos_right _ (pow_pos hK_pos 2))

private theorem bigOmega_mul_v5or {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prime_pow_v5or {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_prod_primes_v5or (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    bigOmega (∏ q ∈ S, q) = S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    unfold bigOmega
    simp only [Nat.primeFactorsList_one, List.length_nil]
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hs q hq).pos).ne'
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has,
      bigOmega_mul_v5or ha.ne_zero hs_ne,
      show bigOmega a = 1 by simpa only [pow_one] using bigOmega_prime_pow_v5or ha 1,
      ih hs, add_comm]

private theorem pow_length_le_prod_v5or (p₁ : ℕ) :
    ∀ L : List ℕ, (∀ q ∈ L, p₁ ≤ q) → p₁ ^ L.length ≤ L.prod
  | [], _ => by simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
  | q :: qs, h => by
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h q List.mem_cons_self)
      (pow_length_le_prod_v5or p₁ qs fun r hr ↦ h r (List.mem_cons_of_mem q hr))

private theorem minFac_pow_bigOmega_le_of_dvd_v5or {m x : ℕ} (hx0 : x ≠ 0) (hxm : x ∣ m) :
    m.minFac ^ bigOmega x ≤ x := by
  unfold bigOmega
  have hle : ∀ r ∈ x.primeFactorsList, m.minFac ≤ r := fun r hr ↦
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr).two_le
      (dvd_trans (Nat.dvd_of_mem_primeFactorsList hr) hxm)
  calc
    m.minFac ^ x.primeFactorsList.length ≤ x.primeFactorsList.prod :=
      pow_length_le_prod_v5or m.minFac x.primeFactorsList hle
    _ = x := Nat.prod_primeFactorsList hx0

private theorem bigOmega_n_alpha_one_identity_v5or {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    bigOmega n + 1 = 2 * omega n + 2 * bigOmega (P.m / radical P.m) := by
  have hm_pos : 0 < P.m := m_pos_v5or P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hbig_rad : bigOmega (radical P.m) = omega P.m :=
    bigOmega_prod_primes_v5or P.m.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hm_big : bigOmega P.m = bigOmega K + omega P.m := by
    conv_lhs => rw [← hKm]
    rw [bigOmega_mul_v5or hK_pos.ne' hrad_pos.ne', hbig_rad]
  have hm2_big : bigOmega (P.m ^ 2) = 2 * bigOmega P.m := by
    rw [sq, bigOmega_mul_v5or hm_pos.ne' hm_pos.ne']; ring
  have hn_big : bigOmega n = 1 + 2 * bigOmega P.m := by
    conv_lhs => rw [P.hn_eq]
    rw [hα1, pow_one,
      bigOmega_mul_v5or P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
      show bigOmega P.p = 1 by simpa only [pow_one] using bigOmega_prime_pow_v5or P.hp_prime 1,
      hm2_big]
  omega

private theorem list_getD_eq_getElem_v5or :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem_v5or t i d (Nat.lt_of_succ_lt_succ hi)

private theorem primeFactors_le_top_two_v5or {n : ℕ} (hω2 : 2 ≤ omega n) :
    (∀ r ∈ n.primeFactors, r ≤ nthLargestPrimeFactor n 1) ∧
    (∀ r ∈ n.primeFactors, r ≠ nthLargestPrimeFactor n 1 → r ≤ nthLargestPrimeFactor n 2) := by
  set L := n.primeFactors.sort (· ≥ ·)
  have hlen : L.length = omega n := Finset.length_sort (· ≥ ·)
  have h0 : 0 < L.length := by omega
  have h1 : 1 < L.length := by omega
  have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := by
    unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact list_getD_eq_getElem_v5or L 0 0 h0
  have hP2 : nthLargestPrimeFactor n 2 = L[1]'h1 := by
    unfold nthLargestPrimeFactor
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact list_getD_eq_getElem_v5or L 1 0 h1
  have hge : L.Pairwise (· ≥ ·) := Finset.pairwise_sort n.primeFactors (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hge
  constructor
  · intro r hr
    have hrL : r ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrL
    rw [hP1]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · exact hge 0 i h0 hi hipos
  · intro r hr hne
    have hrL : r ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrL
    rw [hP2]
    rcases i with _ | i
    · rw [hP1] at hne
      exact absurd rfl hne
    · rcases i with _ | j
      · exact le_rfl
      · exact hge 1 (j + 2) h1 hi (by omega)

private theorem primeFactors_prime_pow_v5or {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    exact (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_pow_self q hk, pow_ne_zero k hp.ne_zero⟩

/-! ### Block 1 — Exact Ochem–Rao Amplifications of `(radical n) ^ 82 < n ^ 49` (36 Inequalities) -/

/-- **[Voie 5, Theorem 1 — Exact Ochem–Rao Amplifications of Global `49/82` Record]**:
Amplifies the unconditional global world record `(radical n) ^ 82 < n ^ 49`
(`odd_perfect_radical_pow_eightytwo_lt_pow_fortynine`) into all 36 exact certified inequalities
under `10 ^ 1500 ≤ n`, `10 ^ 2000 ≤ n`, and `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`). -/
theorem odd_perfect_radical_49_82_ochem_rao_amplifications
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (10 ^ 1500 ≤ n →
      (10 ^ 36 * (radical n) ^ 92 < n ^ 55 ∧ 2 ^ 121 * (radical n) ^ 92 < n ^ 55) ∧
      (10 ^ 146 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 486 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 18 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 60 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 365 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1215 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 347 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1154 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 329 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1093 * (radical n) ^ 8 < n ^ 5)) ∧
    (10 ^ 2000 ≤ n →
      (10 ^ 48 * (radical n) ^ 92 < n ^ 55 ∧ 2 ^ 162 * (radical n) ^ 92 < n ^ 55) ∧
      (10 ^ 195 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 648 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 24 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 81 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 487 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1620 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 463 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1539 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 439 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1458 * (radical n) ^ 8 < n ^ 5)) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      (10 ^ 53 * (radical n) ^ 92 < n ^ 55 ∧ 2 ^ 178 * (radical n) ^ 92 < n ^ 55) ∧
      (10 ^ 214 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 712 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 26 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 89 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 536 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1782 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 509 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1693 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 482 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1604 * (radical n) ^ 8 < n ^ 5)) := by
  have h82 := odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, fun hOR ↦ ?_⟩
  · exact
      ⟨⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩⟩
  · exact
      ⟨⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩⟩
  · have hn : 10 ^ 2200 ≤ n := le_of_lt (hOR n hodd hperf).1
    exact
      ⟨⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn hperf.2 h82 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn hperf.2 h82 (by decide) (by decide) (by decide)⟩⟩

/-! ### Block 2 — Exact Ochem–Rao Amplifications of `3 ∤ n` `9/16` Record (24 Inequalities) -/

/-- **[Voie 5, Theorem 2 — Exact Ochem–Rao Amplifications of `3 ∤ n` `9/16` Record]**:
Amplifies the unconditional `3 ∤ n` breakthrough `(radical n) ^ 16 < 2 ^ 24 * n ^ 9`
(`odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9`) into all 24 exact certified
inequalities under `10 ^ 1500 ≤ n` and `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`). -/
theorem odd_perfect_not_three_dvd_9_16_ochem_rao_amplifications
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n)) :
    (10 ^ 1500 ≤ n →
      (10 ^ 90 * (radical n) ^ 7 < n ^ 4 ∧ 2 ^ 300 * (radical n) ^ 7 < n ^ 4) ∧
      (10 ^ 1079 * (radical n) ^ 100 < n ^ 57 ∧ 2 ^ 3587 * (radical n) ^ 100 < n ^ 57) ∧
      (10 ^ 4275 * (radical n) ^ 82 < n ^ 49 ∧ 2 ^ 14202 * (radical n) ^ 82 < n ^ 49) ∧
      (10 ^ 6507 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 21617 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 278 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 926 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 746 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 2479 * (radical n) ^ 8 < n ^ 5)) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      (10 ^ 134 * (radical n) ^ 7 < n ^ 4 ∧ 2 ^ 446 * (radical n) ^ 7 < n ^ 4) ∧
      (10 ^ 1604 * (radical n) ^ 100 < n ^ 57 ∧ 2 ^ 5331 * (radical n) ^ 100 < n ^ 57) ∧
      (10 ^ 6287 * (radical n) ^ 82 < n ^ 49 ∧ 2 ^ 20888 * (radical n) ^ 82 < n ^ 49) ∧
      (10 ^ 9569 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 31790 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 410 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 1362 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 1096 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 3642 * (radical n) ^ 8 < n ^ 5)) := by
  have h16 := odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf hnot3
  refine ⟨fun hn ↦ ?_, fun hOR ↦ ?_⟩
  · exact
      ⟨⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩⟩
  · have hn : 10 ^ 2200 ≤ n := le_of_lt (hOR n hodd hperf).1
    exact
      ⟨⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide) (by decide),
        radical_amplify_two_of_pow2_v5or hn hperf.2 h16 (by decide) (by decide) (by decide)⟩⟩

/-! ### Block 3 — Exact Ochem–Rao Amplifications of `H1` (`15/26` and `11/20`) -/

/-- **[Voie 5, Theorem 3 — Exact Ochem–Rao Amplifications of Branch `H1` (`15/26` and `11/20`)]**:
Amplifies `odd_perfect_branch_H1_radical_pow_26_lt_pow_15` (`rad ^ 26 < n ^ 15`) and
`odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11` (`rad ^ 20 < n ^ 11`) under
`10 ^ 1500 ≤ n` and `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`). -/
theorem odd_perfect_H1_15_26_and_11_20_ochem_rao_amplifications
    (n p m q : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hq : q ∈ m.primeFactors) (hp_dvd : p ∣ σ 1 (q ^ (2 * m.factorization q)))
    (he2 : 2 ≤ m.factorization q) :
    (10 ^ 1500 ≤ n →
      (10 ^ 2538 * (radical n) ^ 82 < n ^ 49 ∧ 2 ^ 8432 * (radical n) ^ 82 < n ^ 49) ∧
      (10 ^ 3923 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 13032 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 173 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 574 * (radical n) ^ 5 < n ^ 3) ∧
      (q ∣ (p + 1) / 2 →
        (10 ^ 300 * (radical n) ^ 16 < n ^ 9 ∧ 2 ^ 996 * (radical n) ^ 16 < n ^ 9) ∧
        (10 ^ 1050 * (radical n) ^ 26 < n ^ 15 ∧ 10 ^ 5850 * (radical n) ^ 82 < n ^ 49))) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      (10 ^ 3723 * (radical n) ^ 82 < n ^ 49 ∧ 2 ^ 12367 * (radical n) ^ 82 < n ^ 49) ∧
      (10 ^ 5753 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 19113 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 253 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 843 * (radical n) ^ 5 < n ^ 3) ∧
      (q ∣ (p + 1) / 2 →
        (10 ^ 440 * (radical n) ^ 16 < n ^ 9 ∧ 2 ^ 1461 * (radical n) ^ 16 < n ^ 9) ∧
        (10 ^ 1540 * (radical n) ^ 26 < n ^ 15 ∧ 10 ^ 8580 * (radical n) ^ 82 < n ^ 49))) := by
  have h26 := odd_perfect_branch_H1_radical_pow_26_lt_pow_15 n p m q hodd hperf hp hcop hn hq hp_dvd he2
  refine ⟨fun hn1500 ↦ ?_, fun hOR ↦ ?_⟩
  · refine
      ⟨⟨radical_amplify_ten_v5or hn1500 hperf.2 h26 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn1500 hperf.2 h26 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn1500 hperf.2 h26 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn1500 hperf.2 h26 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn1500 hperf.2 h26 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn1500 hperf.2 h26 (by decide) (by decide) (by decide)⟩,
       fun hqh ↦ ?_⟩
    have h20 := odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11
      n p m q hodd hperf hp hcop hn hq he2 hp_dvd hqh
    exact
      ⟨⟨radical_amplify_ten_v5or hn1500 hperf.2 h20 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn1500 hperf.2 h20 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn1500 hperf.2 h20 (by decide) (by decide) (by decide),
        radical_amplify_ten_v5or hn1500 hperf.2 h20 (by decide) (by decide) (by decide)⟩⟩
  · have hn2200 : 10 ^ 2200 ≤ n := le_of_lt (hOR n hodd hperf).1
    refine
      ⟨⟨radical_amplify_ten_v5or hn2200 hperf.2 h26 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn2200 hperf.2 h26 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn2200 hperf.2 h26 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn2200 hperf.2 h26 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn2200 hperf.2 h26 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn2200 hperf.2 h26 (by decide) (by decide) (by decide)⟩,
       fun hqh ↦ ?_⟩
    have h20 := odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11
      n p m q hodd hperf hp hcop hn hq he2 hp_dvd hqh
    exact
      ⟨⟨radical_amplify_ten_v5or hn2200 hperf.2 h20 (by decide) (by decide) (by decide),
        radical_amplify_two_v5or hn2200 hperf.2 h20 (by decide) (by decide) (by decide)⟩,
       ⟨radical_amplify_ten_v5or hn2200 hperf.2 h20 (by decide) (by decide) (by decide),
        radical_amplify_ten_v5or hn2200 hperf.2 h20 (by decide) (by decide) (by decide)⟩⟩

/-! ### Block 4 — Unconditional Pure-`ℕ` Tier-C Theorem (`nonGeneratorExcess P q₀ < q₀`) & Parabolic Lower Bound -/

/-- Non-generator excess `K' := (P.m / radical P.m) / q₀ ^ (e₀ - 1)`: the `q₀`-free part of
`K = P.m / radical P.m`. -/
@[expose] def nonGeneratorExcess {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : ℕ :=
  (P.m / radical P.m) / q₀ ^ (P.m.factorization q₀ - 1)

/-- **[Voie 5, Theorem 4 — Unconditional Pure-`ℕ` Tier-C Non-Generator Excess Obstruction]**:
For any odd perfect number with `P.α = 1` and Euler generator `q₀ ∈ P.m.primeFactors`
(`P.p ∣ σ 1 (q₀ ^ (2 * e₀))`), let `K' = nonGeneratorExcess P q₀` and
`g = eulerGeneratorCofactor P q₀`. Then:
1. `Nat.Coprime q₀ K'` and `P.m / radical P.m = q₀ ^ (e₀ - 1) * K'`;
2. `q₀ ^ 3 ≤ (q₀ - 1) * g * K' ^ 2 → (radical n) ^ 2 < n`;
3. `¬ ((radical n) ^ 2 < n) → K' < q₀ ∧ (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3`;
4. If `q₀ = P.m.minFac` (in particular if `q₀ = 3`) and ANY other prime `r ≠ q₀` divides `P.m`
   with exponent `≥ 2`, then `(radical n) ^ 2 < n` unconditionally! -/
theorem odd_perfect_tier_C_of_nonGeneratorExcess_cofactor
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let K' := nonGeneratorExcess P q₀
    let g := eulerGeneratorCofactor P q₀
    Nat.Coprime q₀ K' ∧
    P.m / radical P.m = q₀ ^ (P.m.factorization q₀ - 1) * K' ∧
    (q₀ ^ 3 ≤ (q₀ - 1) * g * K' ^ 2 → (radical n) ^ 2 < n) ∧
    (¬ ((radical n) ^ 2 < n) → K' < q₀ ∧ (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3) ∧
    (q₀ = P.m.minFac → (∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r) →
      (radical n) ^ 2 < n) ∧
    (q₀ = 3 → (∃ r ∈ P.m.primeFactors, r ≠ 3 ∧ 2 ≤ P.m.factorization r) →
      (radical n) ^ 2 < n) := by
  intro K' g
  have _ := hperf.2
  have _ := hα1
  have hm_pos : 0 < P.m := m_pos_v5or P
  have hm_odd : Odd P.m := m_odd_v5or hodd P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5or hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hrad_fact_q : ∀ r ∈ P.m.primeFactors, (radical P.m).factorization r = 1 := by
    intro r hr
    unfold radical
    rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
    have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
        ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
    simp only [hr, ↓reduceIte]
  have hK_fact : ∀ r ∈ P.m.primeFactors, K.factorization r = P.m.factorization r - 1 := by
    intro r hr
    have hmul : (K * radical P.m).factorization r = K.factorization r + (radical P.m).factorization r := by
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    rw [hKm, hrad_fact_q r hr] at hmul
    omega
  have hK_fact_q₀ : K.factorization q₀ = e₀ - 1 := hK_fact q₀ hq₀
  have hq₀_pow_dvd : q₀ ^ (e₀ - 1) ∣ K :=
    (hq₀_pr.pow_dvd_iff_le_factorization hK_pos.ne').mpr (le_of_eq hK_fact_q₀.symm)
  have hK_eq : K = q₀ ^ (e₀ - 1) * K' := (Nat.mul_div_cancel' hq₀_pow_dvd).symm
  have hK'_pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h0 | hp
    · rw [h0, mul_zero] at hK_eq; omega
    · exact hp
  have hq₀_ndvd_K' : ¬ (q₀ ∣ K') := by
    intro hdvd
    have hpow_dvd : q₀ ^ ((e₀ - 1) + 1) ∣ K := by
      rw [hK_eq, pow_succ]
      exact mul_dvd_mul_left (q₀ ^ (e₀ - 1)) hdvd
    have hle : (e₀ - 1) + 1 ≤ K.factorization q₀ :=
      (hq₀_pr.pow_dvd_iff_le_factorization hK_pos.ne').mp hpow_dvd
    omega
  have hcop : Nat.Coprime q₀ K' := hq₀_pr.coprime_iff_not_dvd.mpr hq₀_ndvd_K'
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_pr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · rw [h0, mul_zero] at hpg; omega
    · exact hp
  have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) = q₀ ^ (2 * e₀ + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
  have hmain_lt : (q₀ - 1) * g * P.p < q₀ ^ (2 * e₀ + 1) := by
    have : (q₀ - 1) * g * P.p = (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) := by rw [← hpg]; ring
    omega
  have hexp_split : 2 * e₀ + 1 = 3 + 2 * (e₀ - 1) := by omega
  have hpart3 : q₀ ^ 3 ≤ (q₀ - 1) * g * K' ^ 2 → (radical n) ^ 2 < n := by
    intro hle
    rw [radical_sq_lt_iff_alpha_one_p_lt_K_sq_v5or P]
    intro _
    have hmul : q₀ ^ 3 * P.p < q₀ ^ 3 * K ^ 2 := by
      calc q₀ ^ 3 * P.p
          ≤ ((q₀ - 1) * g * K' ^ 2) * P.p := Nat.mul_le_mul_right P.p hle
        _ = ((q₀ - 1) * g * P.p) * K' ^ 2 := by ring
        _ < q₀ ^ (2 * e₀ + 1) * K' ^ 2 := Nat.mul_lt_mul_of_pos_right hmain_lt (pow_pos hK'_pos 2)
        _ = q₀ ^ 3 * (q₀ ^ (e₀ - 1) * K') ^ 2 := by
            rw [hexp_split, pow_add, mul_pow, ← pow_mul, mul_comm (e₀ - 1) 2]; ring
        _ = q₀ ^ 3 * K ^ 2 := by rw [← hK_eq]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpart4 : ¬ ((radical n) ^ 2 < n) → K' < q₀ ∧ (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 := by
    intro hnot
    have hlt_cube : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 := by
      by_contra hge
      exact hnot (hpart3 (Nat.le_of_not_lt hge))
    have hK'_lt : K' < q₀ := by
      by_contra hge
      have hne : K' ≠ q₀ := fun heq ↦ hq₀_ndvd_K' (heq ▸ dvd_rfl)
      have hsucc_le : q₀ + 1 ≤ K' := by omega
      have hge_cube : (q₀ - 1) * (q₀ + 1) ^ 2 ≤ (q₀ - 1) * g * K' ^ 2 := by
        calc (q₀ - 1) * (q₀ + 1) ^ 2
            = (q₀ - 1) * 1 * (q₀ + 1) ^ 2 := by ring
          _ ≤ (q₀ - 1) * g * K' ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hg_pos) (Nat.pow_le_pow_left hsucc_le 2)
      have hstrict : q₀ ^ 3 < (q₀ - 1) * (q₀ + 1) ^ 2 := by
        zify [hq₀_pr.one_le]
        nlinarith [show (3 : ℤ) ≤ q₀ by exact_mod_cast hq₀_ge3]
      omega
    exact ⟨hK'_lt, hlt_cube⟩
  have hpart5 : q₀ = P.m.minFac →
      (∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r) → (radical n) ^ 2 < n := by
    rintro hmin ⟨r, hr_mem, hr_ne, hr_e2⟩
    by_contra hnot
    have hK'_lt : K' < q₀ := (hpart4 hnot).1
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr_mem
    have hq₀_le_r : q₀ ≤ r := hmin ▸ Nat.minFac_le_of_dvd hr_pr.two_le hr_dvd_m
    have hr_dvd_K : r ∣ K := by
      have hKr : K.factorization r = P.m.factorization r - 1 := hK_fact r hr_mem
      exact (hr_pr.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)
    have hr_cop : Nat.Coprime r (q₀ ^ (e₀ - 1)) :=
      ((Nat.coprime_primes hr_pr hq₀_pr).mpr hr_ne).pow_right (e₀ - 1)
    have hr_dvd_K' : r ∣ K' := hr_cop.dvd_of_dvd_mul_left (hK_eq ▸ hr_dvd_K)
    have hr_le_K' : r ≤ K' := Nat.le_of_dvd hK'_pos hr_dvd_K'
    omega
  have hpart6 : q₀ = 3 →
      (∃ r ∈ P.m.primeFactors, r ≠ 3 ∧ 2 ≤ P.m.factorization r) → (radical n) ^ 2 < n := by
    rintro rfl hEx
    have hm_ne1 : P.m ≠ 1 := by
      have h3m : 3 ∣ P.m := Nat.dvd_of_mem_primeFactors hq₀
      have := Nat.le_of_dvd hm_pos h3m
      omega
    have hmf_pr : P.m.minFac.Prime := Nat.minFac_prime hm_ne1
    have hmf_odd : Odd P.m.minFac := odd_of_dvd_odd_v5or hm_odd (Nat.minFac_dvd P.m)
    have hmf_le3 : P.m.minFac ≤ 3 :=
      Nat.minFac_le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hq₀)
    have hmf_eq3 : 3 = P.m.minFac := by
      have := hmf_pr.two_le
      rcases hmf_odd with ⟨t, ht⟩
      omega
    exact hpart5 hmf_eq3 hEx
  exact ⟨hcop, hK_eq, hpart3, hpart4, hpart5, hpart6⟩

/-- **[Voie 5, Theorem 5 — Unconditional Pure-`ℕ` Parabolic Tier-C Lower Bound]**:
If `P.α = 1`, `q₀ ∈ P.m.primeFactors` with `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`, `L ≤ Ω(P.m / rad(P.m))`,
and `e₀ ≤ L`, then any failure of Tier C (`¬ ((radical n) ^ 2 < n)`) forces BOTH
`P.m.minFac ^ (L + 1 - e₀) < q₀` AND the parabolic Euler-prime lower bound
`P.m.minFac ^ (2 * e₀ * (L + 1 - e₀)) < P.p`! -/
theorem odd_perfect_parabolic_tier_C_lower_bound
    {n q₀ L : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hL : L ≤ bigOmega (P.m / radical P.m))
    (he_le : P.m.factorization q₀ ≤ L) :
    ¬ ((radical n) ^ 2 < n) →
      P.m.minFac ^ (L + 1 - P.m.factorization q₀) < q₀ ∧
      P.m.minFac ^ (2 * P.m.factorization q₀ * (L + 1 - P.m.factorization q₀)) < P.p := by
  intro hnot
  have hm_pos : 0 < P.m := m_pos_v5or P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hmain := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  set K' : ℕ := nonGeneratorExcess P q₀
  have hK_eq : K = q₀ ^ (e₀ - 1) * K' := hmain.2.1
  have hK'_lt_q₀ : K' < q₀ := (hmain.2.2.2.1 hnot).1
  have hK'_pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h0 | hp
    · rw [h0, mul_zero] at hK_eq; omega
    · exact hp
  have hbo_K : bigOmega K = (e₀ - 1) + bigOmega K' := by
    rw [hK_eq, bigOmega_mul_v5or (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne',
      bigOmega_prime_pow_v5or hq₀_pr]
  have hbo_K'_ge : L + 1 - e₀ ≤ bigOmega K' := by omega
  have hm_gt1 : 1 < P.m := by
    have hq_le := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq₀)
    have := hq₀_pr.two_le
    omega
  have hmf_pos : 0 < P.m.minFac := (Nat.minFac_prime (by omega)).pos
  have hK'_dvd_m : K' ∣ P.m :=
    dvd_trans ⟨q₀ ^ (e₀ - 1), by rw [mul_comm, ← hK_eq]⟩ ⟨radical P.m, hKm.symm⟩
  have hmf_le_K' : P.m.minFac ^ (L + 1 - e₀) ≤ K' :=
    le_trans (Nat.pow_le_pow_right hmf_pos hbo_K'_ge)
      (minFac_pow_bigOmega_le_of_dvd_v5or hK'_pos.ne' hK'_dvd_m)
  have hq₀_gt : P.m.minFac ^ (L + 1 - e₀) < q₀ := lt_of_le_of_lt hmf_le_K' hK'_lt_q₀
  have hK2_le_p : K ^ 2 ≤ P.p := by
    by_contra hlt
    exact hnot ((radical_sq_lt_iff_alpha_one_p_lt_K_sq_v5or P).mpr (fun _ ↦ Nat.lt_of_not_ge hlt))
  have hK2_lt_p : K ^ 2 < P.p := by
    refine lt_of_le_of_ne hK2_le_p fun heq ↦ ?_
    have hK_dvd_p : K ∣ P.p := ⟨K, by rw [← sq, heq]⟩
    rcases P.hp_prime.eq_one_or_self_of_dvd K hK_dvd_p with hK1 | hKp
    · rw [hK1, one_pow] at heq; exact P.hp_prime.ne_one heq.symm
    · rw [hKp] at heq
      have hp2 := P.hp_prime.two_le
      nlinarith
  have hK_ge : P.m.minFac ^ (e₀ * (L + 1 - e₀)) ≤ K := by
    have hexp : e₀ * (L + 1 - e₀) = (L + 1 - e₀) * (e₀ - 1) + (L + 1 - e₀) := by
      have h1 : (e₀ - 1) + 1 = e₀ := Nat.sub_add_cancel he₀_pos
      calc e₀ * (L + 1 - e₀)
          = ((e₀ - 1) + 1) * (L + 1 - e₀) := by rw [h1]
        _ = (L + 1 - e₀) * (e₀ - 1) + (L + 1 - e₀) := by ring
    calc P.m.minFac ^ (e₀ * (L + 1 - e₀))
        = (P.m.minFac ^ (L + 1 - e₀)) ^ (e₀ - 1) * P.m.minFac ^ (L + 1 - e₀) := by
            rw [hexp, pow_add, pow_mul]
      _ ≤ q₀ ^ (e₀ - 1) * K' :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hq₀_gt.le (e₀ - 1)) hmf_le_K'
      _ = K := hK_eq.symm
  have hp_gt : P.m.minFac ^ (2 * e₀ * (L + 1 - e₀)) < P.p := by
    have hexp2 : 2 * e₀ * (L + 1 - e₀) = e₀ * (L + 1 - e₀) * 2 := by ring
    calc P.m.minFac ^ (2 * e₀ * (L + 1 - e₀))
        = (P.m.minFac ^ (e₀ * (L + 1 - e₀))) ^ 2 := by rw [hexp2, pow_mul]
      _ ≤ K ^ 2 := Nat.pow_le_pow_left hK_ge 2
      _ < P.p := hK2_lt_p
  exact ⟨hq₀_gt, hp_gt⟩

/-! ### Block 5 — Ochem–Rao Tier-C Super-Corridor & Anti-Spoof Filter -/

private theorem n_ne_rad_sq_v5or {n : ℕ} (P : OddPerfectParams n) : n ≠ (radical n) ^ 2 := by
  intro heq
  have hm_pos : 0 < P.m := m_pos_v5or P
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hp_ndvd_m : ¬ (P.p ∣ P.m) := P.hp_prime.coprime_iff_not_dvd.mp P.hcop
  have hL : n.factorization P.p = P.α := by
    rw [show n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p from
      congrArg (fun x ↦ x.factorization P.p) P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m, mul_zero, add_zero]
  have hrad_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  have hp_ndvd_radm : ¬ (P.p ∣ radical P.m) := fun h ↦
    hp_ndvd_m (dvd_trans h (radical_dvd_self hm_pos.ne').1)
  have hR : ((radical n) ^ 2).factorization P.p = 2 := by
    rw [hrad_n, Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_mul P.hp_prime.ne_zero hrad_pos.ne', add_apply,
      P.hp_prime.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_radm, add_zero, mul_one]
  have hfac := congrArg (fun x ↦ x.factorization P.p) heq
  rw [hL, hR] at hfac
  have := P.hα4
  omega

/-- **[Voie 5, Theorem 6 — Ochem–Rao Tier-C Super-Corridor]**:
Combines `odd_perfect_parabolic_tier_C_lower_bound`, `OchemRaoUpdatedLowerBoundStmt`
(`Ω(K) ≥ 28`), `OchemRao2014RadicalEulerPrimeStmt` (`P.p > 10 ^ 60`), and
`RadicalHalfWallUnconditionalRegimes` (`(2 * e₀ + 1).Prime`) to establish:
1. Three parabolic Tier-C exclusion windows (`3 ≤ e₀ ≤ 26 ∧ P.p ≤ 3 ^ 156`,
   `5 ≤ e₀ ≤ 24 ∧ P.p ≤ 3 ^ 240`, and `3 ∤ n ∧ 2 ≤ e₀ ≤ 27 ∧ P.p ≤ 5 ^ 108`);
2. `P₁(n) ≤ 10 ^ 60 → (radical n) ^ 2 < n`;
3. Complete Tier-C failure super-corridor: `P.α = 1`, `10 ^ 60 < P.p ≤ P₁(n)`, `28 ≤ Ω(K)`,
   `¬ (3 ∣ n) → 8 * 10 ^ 14 < K`, and existence of an Euler generator `q₀` with
   `(2 * e₀ + 1).Prime`, `nonGeneratorExcess P q₀ < q₀`, and
   `e₀ = 1 → 7 * 10 ^ 29 < q₀ ∧ 7 * 10 ^ 29 < P₂(n)`. -/
theorem odd_perfect_tier_C_ochem_rao_super_corridor
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (OchemRaoUpdatedLowerBoundStmt →
      (∀ q₀ ∈ P.m.primeFactors, P.α = 1 →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        ((3 ≤ P.m.factorization q₀ ∧ P.m.factorization q₀ ≤ 26 ∧ P.p ≤ 3 ^ 156) →
          (radical n) ^ 2 < n) ∧
        ((5 ≤ P.m.factorization q₀ ∧ P.m.factorization q₀ ≤ 24 ∧ P.p ≤ 3 ^ 240) →
          (radical n) ^ 2 < n) ∧
        ((¬ (3 ∣ n) ∧ 2 ≤ P.m.factorization q₀ ∧ P.m.factorization q₀ ≤ 27 ∧ P.p ≤ 5 ^ 108) →
          (radical n) ^ 2 < n))) ∧
    (OchemRao2014RadicalEulerPrimeStmt → OchemRaoUpdatedLowerBoundStmt →
      (nthLargestPrimeFactor n 1 ≤ 10 ^ 60 → (radical n) ^ 2 < n) ∧
      (¬ ((radical n) ^ 2 < n) →
        P.α = 1 ∧ 10 ^ 60 < P.p ∧ 10 ^ 60 < nthLargestPrimeFactor n 1 ∧
        28 ≤ bigOmega (P.m / radical P.m) ∧
        (¬ (3 ∣ n) → 8 * 10 ^ 14 < P.m / radical P.m) ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (2 * P.m.factorization q₀ + 1).Prime ∧
          nonGeneratorExcess P q₀ < q₀ ∧
          (P.m.factorization q₀ = 1 →
            7 * 10 ^ 29 < q₀ ∧ 7 * 10 ^ 29 < nthLargestPrimeFactor n 2))) := by
  have hm_pos : 0 < P.m := m_pos_v5or P
  have hm_odd : Odd P.m := m_odd_v5or hodd P
  have hboK_of_OR : OchemRaoUpdatedLowerBoundStmt → P.α = 1 → 28 ≤ bigOmega (P.m / radical P.m) := by
    intro hORUpd hα1
    have hlin := (hORUpd n hodd hperf).2.2
    have hid := bigOmega_n_alpha_one_identity_v5or P hα1
    omega
  have hmf_ge3_of_mem : ∀ q₀ ∈ P.m.primeFactors, 3 ≤ P.m.minFac := by
    intro q₀ hq₀
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hm_gt1 : 1 < P.m := by
      have := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq₀)
      have := hq₀_pr.two_le
      omega
    have hmf_pr : P.m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_odd : Odd P.m.minFac := odd_of_dvd_odd_v5or hm_odd (Nat.minFac_dvd P.m)
    have := hmf_pr.two_le
    rcases hmf_odd with ⟨t, ht⟩
    omega
  have hmf_ge5_of_not3 : ¬ (3 ∣ n) → ∀ q₀ ∈ P.m.primeFactors, 5 ≤ P.m.minFac := by
    intro hnot3 q₀ hq₀
    have hge3 := hmf_ge3_of_mem q₀ hq₀
    have hmf_ne3 : P.m.minFac ≠ 3 := by
      intro h3
      apply hnot3
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (h3 ▸ Nat.minFac_dvd P.m) (by decide)) _
    have hm_gt1 : 1 < P.m := by
      have := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq₀)
      have := (Nat.prime_of_mem_primeFactors hq₀).two_le
      omega
    have hmf_odd : Odd P.m.minFac := odd_of_dvd_odd_v5or hm_odd (Nat.minFac_dvd P.m)
    rcases hmf_odd with ⟨t, ht⟩
    omega
  have hpart1 : OchemRaoUpdatedLowerBoundStmt →
      (∀ q₀ ∈ P.m.primeFactors, P.α = 1 →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        ((3 ≤ P.m.factorization q₀ ∧ P.m.factorization q₀ ≤ 26 ∧ P.p ≤ 3 ^ 156) →
          (radical n) ^ 2 < n) ∧
        ((5 ≤ P.m.factorization q₀ ∧ P.m.factorization q₀ ≤ 24 ∧ P.p ≤ 3 ^ 240) →
          (radical n) ^ 2 < n) ∧
        ((¬ (3 ∣ n) ∧ 2 ≤ P.m.factorization q₀ ∧ P.m.factorization q₀ ≤ 27 ∧ P.p ≤ 5 ^ 108) →
          (radical n) ^ 2 < n)) := by
    intro hORUpd q₀ hq₀ hα1 hp_dvd
    have hL28 : 28 ≤ bigOmega (P.m / radical P.m) := hboK_of_OR hORUpd hα1
    have hmf3 : 3 ≤ P.m.minFac := hmf_ge3_of_mem q₀ hq₀
    set e₀ := P.m.factorization q₀
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨he3, he26, hp_le⟩
      by_contra hnot
      have hpar := (odd_perfect_parabolic_tier_C_lower_bound hodd hperf P hα1 hq₀ hp_dvd
        hL28 (by omega) hnot).2
      have hexp : 156 ≤ 2 * e₀ * (28 + 1 - e₀) := by
        have h1 : 0 ≤ ((e₀ : ℤ) - 3) * (26 - (e₀ : ℤ)) := by nlinarith
        zify [show e₀ ≤ 29 by omega]
        nlinarith
      have h3le : 3 ^ 156 ≤ P.m.minFac ^ (2 * e₀ * (28 + 1 - e₀)) :=
        le_trans (Nat.pow_le_pow_left hmf3 156) (Nat.pow_le_pow_right (by omega) hexp)
      exact not_lt_of_ge hp_le (lt_of_le_of_lt h3le hpar)
    · rintro ⟨he5, he24, hp_le⟩
      by_contra hnot
      have hpar := (odd_perfect_parabolic_tier_C_lower_bound hodd hperf P hα1 hq₀ hp_dvd
        hL28 (by omega) hnot).2
      have hexp : 240 ≤ 2 * e₀ * (28 + 1 - e₀) := by
        have h1 : 0 ≤ ((e₀ : ℤ) - 5) * (24 - (e₀ : ℤ)) := by nlinarith
        zify [show e₀ ≤ 29 by omega]
        nlinarith
      have h3le : 3 ^ 240 ≤ P.m.minFac ^ (2 * e₀ * (28 + 1 - e₀)) :=
        le_trans (Nat.pow_le_pow_left hmf3 240) (Nat.pow_le_pow_right (by omega) hexp)
      exact not_lt_of_ge hp_le (lt_of_le_of_lt h3le hpar)
    · rintro ⟨hnot3, he2, he27, hp_le⟩
      by_contra hnot
      have hmf5 : 5 ≤ P.m.minFac := hmf_ge5_of_not3 hnot3 q₀ hq₀
      have hpar := (odd_perfect_parabolic_tier_C_lower_bound hodd hperf P hα1 hq₀ hp_dvd
        hL28 (by omega) hnot).2
      have hexp : 108 ≤ 2 * e₀ * (28 + 1 - e₀) := by
        have h1 : 0 ≤ ((e₀ : ℤ) - 2) * (27 - (e₀ : ℤ)) := by nlinarith
        zify [show e₀ ≤ 29 by omega]
        nlinarith
      have h5le : 5 ^ 108 ≤ P.m.minFac ^ (2 * e₀ * (28 + 1 - e₀)) :=
        le_trans (Nat.pow_le_pow_left hmf5 108) (Nat.pow_le_pow_right (by omega) hexp)
      exact not_lt_of_ge hp_le (lt_of_le_of_lt h5le hpar)
  have hpart2 : OchemRao2014RadicalEulerPrimeStmt → OchemRaoUpdatedLowerBoundStmt →
      (nthLargestPrimeFactor n 1 ≤ 10 ^ 60 → (radical n) ^ 2 < n) ∧
      (¬ ((radical n) ^ 2 < n) →
        P.α = 1 ∧ 10 ^ 60 < P.p ∧ 10 ^ 60 < nthLargestPrimeFactor n 1 ∧
        28 ≤ bigOmega (P.m / radical P.m) ∧
        (¬ (3 ∣ n) → 8 * 10 ^ 14 < P.m / radical P.m) ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (2 * P.m.factorization q₀ + 1).Prime ∧
          nonGeneratorExcess P q₀ < q₀ ∧
          (P.m.factorization q₀ = 1 →
            7 * 10 ^ 29 < q₀ ∧ 7 * 10 ^ 29 < nthLargestPrimeFactor n 2)) := by
    intro hOR14 hORUpd
    have hcor : ¬ ((radical n) ^ 2 < n) →
        P.α = 1 ∧ 10 ^ 60 < P.p ∧ 10 ^ 60 < nthLargestPrimeFactor n 1 ∧
        28 ≤ bigOmega (P.m / radical P.m) ∧
        (¬ (3 ∣ n) → 8 * 10 ^ 14 < P.m / radical P.m) ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (2 * P.m.factorization q₀ + 1).Prime ∧
          nonGeneratorExcess P q₀ < q₀ ∧
          (P.m.factorization q₀ = 1 →
            7 * 10 ^ 29 < q₀ ∧ 7 * 10 ^ 29 < nthLargestPrimeFactor n 2) := by
      intro hnot
      have hne : n ≠ (radical n) ^ 2 := n_ne_rad_sq_v5or P
      have hn_lt : n < (radical n) ^ 2 := by omega
      have hα1 : P.α = 1 := by
        by_contra hne1
        exact hnot ((radical_sq_lt_iff_alpha_one_p_lt_K_sq_v5or P).mpr fun h ↦ absurd h hne1)
      have hn1 : n = P.p * P.m ^ 2 := by
        have h := P.hn_eq
        change n = P.p ^ P.α * P.m ^ 2 at h
        rwa [hα1, pow_one] at h
      have hp_gt : 10 ^ 60 < P.p := by
        obtain ⟨p', α', m', hp'_pr, hcop', _, hα'4, hn_eq', hp'_gt⟩ := hOR14 n hodd hperf hn_lt
        have hm'_ne : m' ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide), mul_zero] at hn_eq'
          exact hperf.2.ne' hn_eq'
        have hp'_ndvd_m' : ¬ (p' ∣ m') := hp'_pr.coprime_iff_not_dvd.mp hcop'
        have hfac_p' : n.factorization p' = α' := by
          rw [hn_eq',
            Nat.factorization_mul (pow_ne_zero α' hp'_pr.ne_zero) (pow_ne_zero 2 hm'_ne),
            add_apply, hp'_pr.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_pow, smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hp'_ndvd_m', mul_zero, add_zero]
        have hp'_eq : p' = P.p := by
          by_contra hneq
          have hfac_even : n.factorization p' = 2 * P.m.factorization p' := by
            conv_lhs => rw [P.hn_eq]
            rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero)
              (pow_ne_zero 2 hm_pos.ne'),
              add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hneq, zero_add,
              Nat.factorization_pow, smul_apply, smul_eq_mul]
          omega
        rwa [← hp'_eq]
      obtain ⟨q₀, hq₀_mem, hp_dvd_q₀, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have hpf_eq : n.primeFactors = insert P.p P.m.primeFactors :=
        (omega_and_radical_eq_of_params n P).1
      have hp_not_m : P.p ∉ P.m.primeFactors := (omega_and_radical_eq_of_params n P).2.1
      have hp_in_n : P.p ∈ n.primeFactors := by rw [hpf_eq]; exact Finset.mem_insert_self _ _
      have hq₀_in_n : q₀ ∈ n.primeFactors := by
        rw [hpf_eq]; exact Finset.mem_insert_of_mem hq₀_mem
      have hq₀_ne_p : q₀ ≠ P.p := fun h ↦ hp_not_m (h ▸ hq₀_mem)
      have hω2 : 2 ≤ omega n := by
        have hsub : ({P.p, q₀} : Finset ℕ) ⊆ n.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hp_in_n
          · exact hq₀_in_n
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hq₀_ne_p.symm] at hcard
        exact hcard
      have htop2 := primeFactors_le_top_two_v5or hω2
      have hP1_gt : 10 ^ 60 < nthLargestPrimeFactor n 1 :=
        lt_of_lt_of_le hp_gt (htop2.1 P.p hp_in_n)
      have hL28 : 28 ≤ bigOmega (P.m / radical P.m) := hboK_of_OR hORUpd hα1
      have hK_not3 : ¬ (3 ∣ n) → 8 * 10 ^ 14 < P.m / radical P.m := by
        intro hnot3
        have hmf5 : 5 ≤ P.m.minFac := hmf_ge5_of_not3 hnot3 q₀ hq₀_mem
        obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
        set K := P.m / radical P.m
        have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
        have hK_pos : 0 < K := by
          rcases Nat.eq_zero_or_pos K with h0 | hp
          · rw [h0, zero_mul] at hKm; omega
          · exact hp
        have hK_dvd_m : K ∣ P.m := ⟨radical P.m, hKm.symm⟩
        have h5_28 : 5 ^ 28 ≤ K :=
          le_trans (Nat.pow_le_pow_left hmf5 28)
            (le_trans (Nat.pow_le_pow_right (by omega) hL28)
              (minFac_pow_bigOmega_le_of_dvd_v5or hK_pos.ne' hK_dvd_m))
        have hnum : 8 * 10 ^ 14 < 5 ^ 28 := by norm_num
        exact lt_of_lt_of_le hnum h5_28
      have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
      have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5or hm_odd (Nat.dvd_of_mem_primeFactors hq₀_mem)
      have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
      set e₀ := P.m.factorization q₀
      have he₀_pos : 1 ≤ e₀ :=
        (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀_mem)
      have h2e1_prime : (2 * e₀ + 1).Prime := by
        by_contra hcomp
        by_cases h15 : 15 ≤ 2 * e₀ + 1
        · exact hnot (odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp n hodd hperf
            P.p P.m q₀ P.hp_prime P.hcop hn1 hq₀_mem hp_dvd_q₀ hcomp h15)
        · have he_cases : e₀ = 1 ∨ e₀ = 2 ∨ e₀ = 3 ∨ e₀ = 4 ∨ e₀ = 5 ∨ e₀ = 6 := by omega
          rcases he_cases with h | h | h | h | h | h
          · exact hcomp (by rw [h]; decide)
          · exact hcomp (by rw [h]; decide)
          · exact hcomp (by rw [h]; decide)
          · have hp_dvd8 : P.p ∣ σ 1 (q₀ ^ 8) := by
              simpa only [show 2 * e₀ = 8 by omega] using hp_dvd_q₀
            exact hnot ((odd_perfect_radical_sq_of_euler_gen_exp_four n hodd hperf
              P.p P.m q₀ P.hp_prime P.hcop hn1 hq₀_mem h hp_dvd8).2.2.2 hORUpd)
          · exact hcomp (by rw [h]; decide)
          · exact hcomp (by rw [h]; decide)
      have hK'_lt : nonGeneratorExcess P q₀ < q₀ :=
        ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀_mem hp_dvd_q₀).2.2.2.1
          hnot).1
      have he1_bd : e₀ = 1 → 7 * 10 ^ 29 < q₀ ∧ 7 * 10 ^ 29 < nthLargestPrimeFactor n 2 := by
        intro he1
        have hσ2 : σ 1 (q₀ ^ 2) = q₀ ^ 2 + q₀ + 1 := by
          rw [sigma_one_prime_pow hq₀_pr]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          ring
        have hp_dvd_q2 : P.p ∣ q₀ ^ 2 + q₀ + 1 := by
          rw [← hσ2]
          simpa only [show 2 * e₀ = 2 by omega] using hp_dvd_q₀
        have hp_le_q2 : P.p ≤ q₀ ^ 2 + q₀ + 1 := Nat.le_of_dvd (by positivity) hp_dvd_q2
        have hq2_lt : q₀ ^ 2 + q₀ + 1 < 2 * q₀ ^ 2 := by nlinarith
        have hnum : 2 * (7 * 10 ^ 29) ^ 2 < 10 ^ 60 := by norm_num
        have hsq_lt : (7 * 10 ^ 29) ^ 2 < q₀ ^ 2 := by
          have : 2 * (7 * 10 ^ 29) ^ 2 < 2 * q₀ ^ 2 := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hq₀_gt : 7 * 10 ^ 29 < q₀ := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
        have hP2_gt : 7 * 10 ^ 29 < nthLargestPrimeFactor n 2 := by
          by_cases hp_top : P.p = nthLargestPrimeFactor n 1
          · have hq₀_ne_top : q₀ ≠ nthLargestPrimeFactor n 1 := hp_top ▸ hq₀_ne_p
            exact lt_of_lt_of_le hq₀_gt (htop2.2 q₀ hq₀_in_n hq₀_ne_top)
          · have hp_le_P2 : P.p ≤ nthLargestPrimeFactor n 2 := htop2.2 P.p hp_in_n hp_top
            have hlt_60 : 7 * 10 ^ 29 < 10 ^ 60 := by norm_num
            exact lt_of_lt_of_le (lt_trans hlt_60 hp_gt) hp_le_P2
        exact ⟨hq₀_gt, hP2_gt⟩
      exact ⟨hα1, hp_gt, hP1_gt, hL28, hK_not3,
        ⟨q₀, hq₀_mem, hp_dvd_q₀, h2e1_prime, hK'_lt, he1_bd⟩⟩
    refine ⟨fun hle ↦ ?_, hcor⟩
    by_contra hnot
    have hgt := (hcor hnot).2.2.1
    omega
  exact ⟨hpart1, hpart2⟩

/-- **[Voie 5, Theorem 7 — Descartes Anti-Spoof Filter (`100% ℕ`)]**:
Evaluates the Voie 5 Wave 2 hybrid theorems and Ochem–Rao super-corridor on Descartes' odd spoof
`N = 198585576189 = 3² · 7² · 11² · 13² · 19² · 61 = 22021 · 3003²`:
- `N = 198585576189`, `radical N = 3480477`, `N < (radical N) ^ 2` (Tier C fails on the spoof);
- `3 ∣ N` (excluded from the `¬ (3 ∣ n)` `9/16` regime);
- `N < 10 ^ 1500` (fails Ochem–Rao size), `omega N = 6`, `bigOmega N = 11 < 2 * omega N + 55`
  (fails Ochem–Rao linear multiplicity), `nthLargestPrimeFactor N 1 = 61 ≤ 10 ^ 60` (fails
  `OchemRao2014`);
- Formal spoof radical `F = 22021 * 3003` violates `49/82` and `55/92`, while true `radical N`
  satisfies `(radical N) ^ 82 < N ^ 49` (zero contradiction with Descartes' spoof). -/
theorem descartesSpoof_voie5_ochem_rao_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F : ℕ := 22021 * 3003
    IsSpoofPerfect descartesSpoof ∧
    N = 198585576189 ∧
    radical N = 3480477 ∧
    N < (radical N) ^ 2 ∧
    3 ∣ N ∧
    N < 10 ^ 1500 ∧
    omega N = 6 ∧
    bigOmega N = 11 ∧
    bigOmega N < 2 * omega N + 55 ∧
    nthLargestPrimeFactor N 1 = 61 ∧
    nthLargestPrimeFactor N 1 ≤ 10 ^ 60 ∧
    (radical N) ^ 82 < N ^ 49 ∧
    N ^ 49 < F ^ 82 ∧
    N ^ 55 < F ^ 92 := by
  have h49 := descartesSpoof_fortynine_eightyseconds_filter
  have hN : (spoofValue descartesSpoof).natAbs = 198585576189 := h49.1.1
  have hrad : radical (spoofValue descartesSpoof).natAbs = 3480477 := h49.1.2
  have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 ^ 1 := by
    norm_num
  have hpf : (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
    rw [hfact,
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      primeFactors_prime_pow_v5or (by decide : Nat.Prime 3) (by decide),
      primeFactors_prime_pow_v5or (by decide : Nat.Prime 7) (by decide),
      primeFactors_prime_pow_v5or (by decide : Nat.Prime 11) (by decide),
      primeFactors_prime_pow_v5or (by decide : Nat.Prime 13) (by decide),
      primeFactors_prime_pow_v5or (by decide : Nat.Prime 19) (by decide),
      primeFactors_prime_pow_v5or (by decide : Nat.Prime 61) (by decide)]
    decide
  have hω : omega 198585576189 = 6 := by
    unfold omega
    rw [hpf]
    decide
  have hΩ : bigOmega 198585576189 = 11 := by
    rw [hfact,
      bigOmega_mul_v5or (by positivity) (by positivity),
      bigOmega_mul_v5or (by positivity) (by positivity),
      bigOmega_mul_v5or (by positivity) (by positivity),
      bigOmega_mul_v5or (by positivity) (by positivity),
      bigOmega_mul_v5or (by positivity) (by positivity),
      bigOmega_prime_pow_v5or (by decide : Nat.Prime 3) 2,
      bigOmega_prime_pow_v5or (by decide : Nat.Prime 7) 2,
      bigOmega_prime_pow_v5or (by decide : Nat.Prime 11) 2,
      bigOmega_prime_pow_v5or (by decide : Nat.Prime 13) 2,
      bigOmega_prime_pow_v5or (by decide : Nat.Prime 19) 2,
      bigOmega_prime_pow_v5or (by decide : Nat.Prime 61) 1]
  have hP1 : nthLargestPrimeFactor 198585576189 1 = 61 := by
    have hge61 : 61 ≤ nthLargestPrimeFactor 198585576189 1 :=
      (primeFactors_le_top_two_v5or (by omega : 2 ≤ omega 198585576189)).1 61
        (by rw [hpf]; decide)
    have hmem : nthLargestPrimeFactor 198585576189 1 ∈ (198585576189 : ℕ).primeFactors := by
      set L := (198585576189 : ℕ).primeFactors.sort (· ≥ ·)
      have hlen : L.length = omega 198585576189 := Finset.length_sort (· ≥ ·)
      have h0 : 0 < L.length := by omega
      have heq : nthLargestPrimeFactor 198585576189 1 = L[0]'h0 := by
        unfold nthLargestPrimeFactor
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
        exact list_getD_eq_getElem_v5or L 0 0 h0
      rw [heq]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem h0)
    rw [hpf] at hmem
    have hle61 : nthLargestPrimeFactor 198585576189 1 ≤ 61 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> omega
    omega
  have hN_lt_1500 : (198585576189 : ℕ) < 10 ^ 1500 := by
    have h12 : (198585576189 : ℕ) < 10 ^ 12 := by norm_num
    have hpow : (10 : ℕ) ^ 12 ≤ 10 ^ 1500 := by
      rw [show (1500 : ℕ) = 12 + 1488 by decide, pow_add]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 10) 1488)
    exact lt_of_lt_of_le h12 hpow
  have hrad82 : (radical (spoofValue descartesSpoof).natAbs) ^ 82 <
      ((spoofValue descartesSpoof).natAbs) ^ 49 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h49.2.2.2.1
  have hF82 : ((spoofValue descartesSpoof).natAbs) ^ 49 < (22021 * 3003) ^ 82 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h49.2.1.1
  have hF92 : ((spoofValue descartesSpoof).natAbs) ^ 55 < (22021 * 3003) ^ 92 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h49.2.1.2.1
  refine ⟨descartesSpoof_isSpoofPerfect, hN, hrad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrad82, hF82, hF92⟩
  · rw [hrad, hN]; norm_num
  · rw [hN]; decide
  · rw [hN]; exact hN_lt_1500
  · rw [hN]; exact hω
  · rw [hN]; exact hΩ
  · rw [hN, hω, hΩ]; decide
  · rw [hN]; exact hP1
  · rw [hN, hP1]; norm_num

end Strategy.Proofs
