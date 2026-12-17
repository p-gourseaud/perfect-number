module

public import Strategy.Proofs.OmegaSixBase
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Kühnel (1949) sur `ω(n) = 5` et `15 ∣ n` — Régime 1 (`P.p ∈ {5, q₃, q₄} ∧ 5 ≤ P.α`)

Formalise la première tranche de l'élimination des `220` paires de `five_primes_classification_k6`
(**100 % sur `ℕ` / `ZMod`**, zéro `ℝ`, zéro `sorry`, zéro `axiom`) :
- **Slice 0** : ponts modulaires (`pow_mod_one_of_dvd_A_k6r`, `pow_mod_pred_of_dvd_B_k6r`),
  bornes sans facteur carré (`dvd_single_of_no_sq_dvd_k6r`, `dvd_pair_of_no_sq_dvd_k6r`),
  extracteur de diviseurs premiers impairs en `O(√m)` (`oddPrimeDivsFuelK6R`, `oddPrimeDivsK6R`,
  `mem_oddPrimeDivsK6R`), et vérificateurs booléens (`checkR35PairK6R`, `checkRGe7EdgeK6R`,
  `checkRGe7PairK6R`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Slice 0 — Ponts modulaires `powModK6`, diviseurs sans carré et extracteur `O(√m)` -/

private theorem pow_mod_one_of_dvd_sub_k6r {p r M : ℕ} (hr_lt : r < 2 ^ 32)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hdvd : M ∣ p ^ r - 1) :
    powModK6 p r M = 1 := by
  rw [powModK6_eq hr_lt]
  rcases hdvd with ⟨k, hk⟩
  have hpow_pos : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have hpow_eq : p ^ r = M * k + 1 := by omega
  rw [hpow_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]

private theorem pow_mod_pred_of_dvd_add_k6r {p r M : ℕ} (hr_lt : r < 2 ^ 32)
    (hM : 2 ≤ M) (hdvd : M ∣ p ^ r + 1) :
    powModK6 p r M = M - 1 := by
  rw [powModK6_eq hr_lt]
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, mul_zero] at hk
    omega
  have hpow_eq : p ^ r = M * (k - 1) + (M - 1) := by
    have hmul : M * k = M * (k - 1) + M := by
      calc
        M * k = M * ((k - 1) + 1) := by congr 1; omega
        _ = M * (k - 1) + M := by ring
    omega
  rw [hpow_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : M - 1 < M)]

theorem pow_mod_one_of_dvd_A_k6r {p r A M : ℕ} (hr_lt : r < 2 ^ 32)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hA : (p - 1) * A = p ^ r - 1) (hdvd : M ∣ A) :
    powModK6 p r M = 1 :=
  pow_mod_one_of_dvd_sub_k6r hr_lt hp hM (hA ▸ dvd_mul_of_dvd_right hdvd (p - 1))

theorem pow_mod_pred_of_dvd_B_k6r {p r B M : ℕ} (hr_lt : r < 2 ^ 32)
    (hM : 2 ≤ M) (hB : (p + 1) * B = p ^ r + 1) (hdvd : M ∣ B) :
    powModK6 p r M = M - 1 :=
  pow_mod_pred_of_dvd_add_k6r hr_lt hM (hB ▸ dvd_mul_of_dvd_right hdvd (p + 1))

theorem dvd_single_of_no_sq_dvd_k6r {X q₀ : ℕ} (hX : 0 < X) (hq₀ : q₀.Prime)
    (honly : ∀ r : ℕ, r.Prime → r ∣ X → r = q₀) (hnsq : ¬ (q₀ * q₀ ∣ X)) :
    X ∣ q₀ := by
  refine (Nat.factorization_le_iff_dvd hX.ne' hq₀.ne_zero).mp fun r ↦ ?_
  by_cases hr0 : X.factorization r = 0
  · rw [hr0]; exact Nat.zero_le _
  · have hr_mem : r ∈ X.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
        (Finsupp.mem_support_iff.mpr hr0), Nat.dvd_of_factorization_pos hr0, hX.ne'⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd : r ∣ X := Nat.dvd_of_mem_primeFactors hr_mem
    rcases honly r hr_prime hr_dvd with rfl
    have hle1 : X.factorization r ≤ 1 := by
      by_contra hgt1
      have h2 : 2 ≤ X.factorization r := by omega
      have hsq : r ^ 2 ∣ X :=
        dvd_trans (Nat.pow_dvd_pow r h2) (Nat.ordProj_dvd X r)
      rw [sq] at hsq
      exact hnsq hsq
    simpa only [hq₀.factorization_self] using hle1

theorem dvd_pair_of_no_sq_dvd_k6r {X q₃ q₄ : ℕ} (hX : 0 < X) (hq₃ : q₃.Prime) (hq₄ : q₄.Prime)
    (honly : ∀ r : ℕ, r.Prime → r ∣ X → r = q₃ ∨ r = q₄)
    (hnsq₃ : ¬ (q₃ * q₃ ∣ X)) (hnsq₄ : ¬ (q₄ * q₄ ∣ X)) :
    X ∣ q₃ * q₄ := by
  refine (Nat.factorization_le_iff_dvd hX.ne' (mul_ne_zero hq₃.ne_zero hq₄.ne_zero)).mp fun r ↦ ?_
  by_cases hr0 : X.factorization r = 0
  · rw [hr0]; exact Nat.zero_le _
  · have hr_dvd : r ∣ X := Nat.dvd_of_factorization_pos hr0
    have hr_mem : r ∈ X.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hr0), hr_dvd, hX.ne'⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    rw [Nat.factorization_mul hq₃.ne_zero hq₄.ne_zero, FunLike.coe_add, Pi.add_apply]
    rcases honly r hr_prime hr_dvd with rfl | rfl
    · have hle1 : X.factorization r ≤ 1 := by
        by_contra hgt1
        have hsq : r ^ 2 ∣ X :=
          dvd_trans (Nat.pow_dvd_pow r (by omega : 2 ≤ X.factorization r)) (Nat.ordProj_dvd X r)
        rw [sq] at hsq
        exact hnsq₃ hsq
      rw [hq₃.factorization_self]
      omega
    · have hle1 : X.factorization r ≤ 1 := by
        by_contra hgt1
        have hsq : r ^ 2 ∣ X :=
          dvd_trans (Nat.pow_dvd_pow r (by omega : 2 ≤ X.factorization r)) (Nat.ordProj_dvd X r)
        rw [sq] at hsq
        exact hnsq₄ hsq
      rw [hq₄.factorization_self]
      omega

private theorem dvd_stripPowK6_of_prime_dvd_k6r {p r : ℕ} (hr : r.Prime) :
    ∀ f y : ℕ, r ∣ y → r ∣ p ∨ r ∣ stripPowK6 p f y
  | 0, y, hry => Or.inr hry
  | f + 1, y, hry => by
    simp only [stripPowK6]
    split_ifs with hmod
    · have hy_eq : p * (y / p) = y := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [← hy_eq] at hry
      rcases hr.dvd_mul.mp hry with hrp | hryp
      · exact Or.inl hrp
      · exact dvd_stripPowK6_of_prime_dvd_k6r hr f (y / p) hryp
    · exact Or.inr hry

@[expose] def oddPrimeDivsFuelK6R : ℕ → ℕ → ℕ → List ℕ
  | 0, _, m => if 1 < m then [m] else []
  | f + 1, d, m =>
    if m ≤ 1 then []
    else if m < d * d then [m]
    else if m % d == 0 then d :: oddPrimeDivsFuelK6R f (d + 2) (stripPowK6 d 12 m)
    else oddPrimeDivsFuelK6R f (d + 2) m

@[expose] def oddPrimeDivsK6R (m : ℕ) : List ℕ :=
  oddPrimeDivsFuelK6R 32 3 m

private theorem eq_of_lt_sq_of_all_ge_k6r {m d r : ℕ} (hm_pos : 0 < m) (hr : r.Prime) (hrm : r ∣ m)
    (hm_lt : m < d * d) (hall : ∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) : r = m := by
  have hm1 : 1 < m := lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd hm_pos hrm)
  have hm_prime : m.Prime := by
    by_contra hnp
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hpsq : p * p ≤ m := by
      have := Nat.minFac_sq_le_self hm_pos hnp
      rwa [sq] at this
    have hdp : d ≤ p := hall p hp hpm
    have hdd : d * d ≤ p * p := Nat.mul_le_mul hdp hdp
    omega
  exact (Nat.prime_dvd_prime_iff_eq hr hm_prime).mp hrm

private theorem mem_oddPrimeDivsFuelK6R :
    ∀ f d m r : ℕ, r.Prime → Odd r → r ∣ m → Odd m → m < 2 ^ 12 →
      m < (d + 2 * f) * (d + 2 * f) → 3 ≤ d → Odd d →
      (∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) →
      r ∈ oddPrimeDivsFuelK6R f d m
  | 0, d, m, r, hr, _, hrm, hm_odd, _, hm_bound, _, _, hall => by
    simp only [mul_zero, add_zero] at hm_bound
    have hm_pos : 0 < m := by rcases hm_odd with ⟨t, ht⟩; omega
    have hr_eq : r = m := eq_of_lt_sq_of_all_ge_k6r hm_pos hr hrm hm_bound hall
    have hm1 : 1 < m := by rw [← hr_eq]; exact hr.one_lt
    simp only [oddPrimeDivsFuelK6R, hm1, ↓reduceIte, List.mem_singleton]
    exact hr_eq
  | f + 1, d, m, r, hr, hr_odd, hrm, hm_odd, hm_lt, hm_bound, hd3, hd_odd, hall => by
    have hm_pos : 0 < m := by
      rcases hm_odd with ⟨t, ht⟩
      omega
    have hm_nle1 : ¬ m ≤ 1 := by
      have := Nat.le_of_dvd hm_pos hrm
      have := hr.two_le
      omega
    simp only [oddPrimeDivsFuelK6R, hm_nle1, ↓reduceIte]
    split_ifs with hlt hmod
    · have hr_eq : r = m := eq_of_lt_sq_of_all_ge_k6r hm_pos hr hrm hlt hall
      simp only [List.mem_singleton]
      exact hr_eq
    · simp only [beq_iff_eq] at hmod
      by_cases hrd : r = d
      · rw [hrd]; exact List.mem_cons_self
      · have hr_not_dvd_d : ¬ (r ∣ d) := by
          intro h
          have hd_prime : d.Prime ∨ ¬ d.Prime := Classical.em _
          have hr_le : r ≤ d := Nat.le_of_dvd (by omega) h
          have hd_le : d ≤ r := hall r hr hrm
          omega
        have hr_strip : r ∣ stripPowK6 d 12 m := by
          rcases dvd_stripPowK6_of_prime_dvd_k6r hr 12 m hrm with h | h
          · exact absurd h hr_not_dvd_d
          · exact h
        have hspec := stripPowK6_spec (by omega : 2 ≤ d) 12 m hm_pos
        have hm'_odd : Odd (stripPowK6 d 12 m) := odd_of_dvd_odd_k6 hm_odd hspec.2.2.1
        have hm'_lt : stripPowK6 d 12 m < 2 ^ 12 := lt_of_le_of_lt hspec.2.1 hm_lt
        have hm'_bound : stripPowK6 d 12 m < (d + 2 + 2 * f) * (d + 2 + 2 * f) := by
          have hsq_eq : d + 2 + 2 * f = d + 2 * (f + 1) := by ring
          rw [hsq_eq]
          exact lt_of_le_of_lt hspec.2.1 hm_bound
        have hd2_odd : Odd (d + 2) := by rcases hd_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
        have hall' : ∀ p : ℕ, p.Prime → p ∣ stripPowK6 d 12 m → d + 2 ≤ p := by
          intro p hp hp_strip
          have hp_m : p ∣ m := dvd_trans hp_strip hspec.2.2.1
          have hdp : d ≤ p := hall p hp hp_m
          have hp_ne_d : p ≠ d := by
            intro heq
            rw [heq] at hp_strip
            exact hspec.2.2.2 hm_lt hp_strip
          have hp_odd : Odd p := odd_of_dvd_odd_k6 hm_odd hp_m
          have := Nat.odd_iff.mp hp_odd
          have := Nat.odd_iff.mp hd_odd
          omega
        exact List.mem_cons_of_mem d (mem_oddPrimeDivsFuelK6R f (d + 2) (stripPowK6 d 12 m) r
          hr hr_odd hr_strip hm'_odd hm'_lt hm'_bound (by omega) hd2_odd hall')
    · simp only [beq_iff_eq] at hmod
      have hm'_bound : m < (d + 2 + 2 * f) * (d + 2 + 2 * f) := by
        have hsq_eq : d + 2 + 2 * f = d + 2 * (f + 1) := by ring
        rwa [hsq_eq]
      have hd2_odd : Odd (d + 2) := by rcases hd_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      have hall' : ∀ p : ℕ, p.Prime → p ∣ m → d + 2 ≤ p := by
        intro p hp hpm
        have hdp : d ≤ p := hall p hp hpm
        have hp_ne_d : p ≠ d := by
          intro heq
          rw [heq] at hpm
          exact hmod (Nat.mod_eq_zero_of_dvd hpm)
        have hp_odd : Odd p := odd_of_dvd_odd_k6 hm_odd hpm
        have := Nat.odd_iff.mp hp_odd
        have := Nat.odd_iff.mp hd_odd
        omega
      exact mem_oddPrimeDivsFuelK6R f (d + 2) m r hr hr_odd hrm hm_odd hm_lt hm'_bound
        (by omega) hd2_odd hall'

theorem mem_oddPrimeDivsK6R {m r : ℕ} (hr : r.Prime) (hr_odd : Odd r) (hrm : r ∣ m)
    (hm_odd : Odd m) (hm_lt : m < 2 ^ 12) : r ∈ oddPrimeDivsK6R m := by
  exact mem_oddPrimeDivsFuelK6R 32 3 m r hr hr_odd hrm hm_odd hm_lt
    (lt_trans hm_lt (by decide : 2 ^ 12 < (3 + 2 * 32) * (3 + 2 * 32)))
    (by decide) (by decide)
    (fun p hp hpm ↦ by
      have hp_odd : Odd p := odd_of_dvd_odd_k6 hm_odd hpm
      have := hp.two_le
      have := Nat.odd_iff.mp hp_odd
      omega)

@[expose] def stripListK6R (ps : List ℕ) (x : ℕ) : ℕ :=
  ps.foldl (fun acc p ↦ if 1 < p then stripPowK6 p 45 acc else acc) x

theorem stripListK6R_dvd_k6r :
    ∀ (ps : List ℕ) (x : ℕ), 0 < x → stripListK6R ps x ∣ x
  | [], x, _ => dvd_rfl
  | p :: t, x, hx => by
    simp only [stripListK6R, List.foldl_cons]
    split_ifs with hp
    · have hspec := stripPowK6_spec (by omega : 2 ≤ p) 45 x hx
      exact dvd_trans (stripListK6R_dvd_k6r t (stripPowK6 p 45 x) hspec.1) hspec.2.2.1
    · exact stripListK6R_dvd_k6r t x hx

theorem exists_prime_not_mem_of_one_lt_stripListK6R {ps : List ℕ}
    (hps : ∀ p ∈ ps, 2 ≤ p) {x : ℕ} (hx_pos : 0 < x) (hx_lt : x < 2 ^ 45)
    (hgt1 : 1 < stripListK6R ps x) :
    ∃ r : ℕ, r.Prime ∧ r ∣ x ∧ r ∉ ps := by
  by_contra hnot
  have hall : ∀ r : ℕ, r.Prime → r ∣ x → r ∈ ps := by
    intro r hr hrx
    by_contra hrn
    exact hnot ⟨r, hr, hrx, hrn⟩
  have hsm := smoothListK6_eq_true_of_primes_mem hps x hx_pos hx_lt hall
  unfold smoothListK6 at hsm
  change (stripListK6R ps x == 1) = true at hsm
  simp only [beq_iff_eq] at hsm
  omega

@[expose] def checkR35ValK6R (q₃ q₄ p : ℕ) : Bool :=
  let ps := [3, 5, q₃, q₄]
  let a3 := 1 + p + p ^ 2
  let b3 := 1 + p * (p - 1)
  let a5 := 1 + p + p ^ 2 + p ^ 3 + p ^ 4
  let b5 := 1 + p * (p - 1) + p ^ 3 * (p - 1)
  let rA3 := stripListK6R ps a3
  let rB3 := stripListK6R ps b3
  let rA5 := stripListK6R ps a5
  let rB5 := stripListK6R ps b5
  ((1 < rA3 && 1 < rB3) || rA3 % 7 == 0 || rB3 % 7 == 0) &&
  ((1 < rA5 && 1 < rB5) || rA5 % 7 == 0 || rB5 % 7 == 0)

@[expose] def checkR35PairK6R (q₃ q₄ : ℕ) : Bool :=
  [5, q₃, q₄].all fun p ↦
    if p % 4 == 1 && smoothListK6 [3, 5, q₃, q₄] ((p + 1) / 2) then
      checkR35ValK6R q₃ q₄ p
    else true

@[expose] def checkRGe7EdgeK6R (p q : ℕ) : Bool :=
  let q2 := q * q
  let q3 := q * q * q
  let pq := powModK6 p q q3
  (pq != 1 && pq != q3 - 1) &&
  (oddPrimeDivsK6R (stripPowK6 2 12 ((q - 1) / 2))).all fun r ↦
    if 7 ≤ r then
      let pr := powModK6 p r q2
      pr != 1 && pr != q2 - 1
    else true

@[expose] def checkRGe7PairK6R (q₃ q₄ : ℕ) : Bool :=
  (q₃ * q₄ < 13021 && q₄ ≤ 509) &&
  ([5, q₃, q₄].all fun p ↦
    if p % 4 == 1 && smoothListK6 [3, 5, q₃, q₄] ((p + 1) / 2) then
      [q₃, q₄].all fun q ↦
        if q != p then checkRGe7EdgeK6R p q else true
    else true)

/-! ### Slice 1 — Régime 1 : `P.p ∈ {5, q₃, q₄} ∧ 5 ≤ P.α` -/

private theorem checkR35_11_13_k6r : checkR35PairK6R 11 13 = true := by decide
private theorem checkR35_q13_u_k6r :
    unboundedPairsQ13K6.all (fun p ↦ checkR35PairK6R p.1 p.2) = true := by decide
private theorem checkR35_q13_b_k6r :
    boundedPairsQ13K6.all (fun p ↦ checkR35PairK6R p.1 p.2.1) = true := by decide
private theorem checkR35_ge17_u1_k6r :
    (unboundedPairsGe17K6.take 25).all (fun p ↦ checkR35PairK6R p.1 p.2) = true := by decide
private theorem checkR35_ge17_u2_k6r :
    ((unboundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkR35PairK6R p.1 p.2) = true := by decide
private theorem checkR35_ge17_u3_k6r :
    (unboundedPairsGe17K6.drop 50).all (fun p ↦ checkR35PairK6R p.1 p.2) = true := by decide
private theorem checkR35_ge17_b1_k6r :
    (boundedPairsGe17K6.take 25).all (fun p ↦ checkR35PairK6R p.1 p.2.1) = true := by decide
private theorem checkR35_ge17_b2_k6r :
    ((boundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkR35PairK6R p.1 p.2.1) = true := by decide
private theorem checkR35_ge17_b3_k6r :
    ((boundedPairsGe17K6.drop 50).take 25).all (fun p ↦ checkR35PairK6R p.1 p.2.1) = true := by decide
private theorem checkR35_ge17_b4_k6r :
    (boundedPairsGe17K6.drop 75).all (fun p ↦ checkR35PairK6R p.1 p.2.1) = true := by decide

private theorem checkRGe7_11_13_k6r : checkRGe7PairK6R 11 13 = true := by decide
private theorem checkRGe7_q13_u_k6r :
    unboundedPairsQ13K6.all (fun p ↦ checkRGe7PairK6R p.1 p.2) = true := by decide
private theorem checkRGe7_q13_b_k6r :
    boundedPairsQ13K6.all (fun p ↦ checkRGe7PairK6R p.1 p.2.1) = true := by decide
private theorem checkRGe7_ge17_u1_k6r :
    (unboundedPairsGe17K6.take 25).all (fun p ↦ checkRGe7PairK6R p.1 p.2) = true := by decide
private theorem checkRGe7_ge17_u2_k6r :
    ((unboundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRGe7PairK6R p.1 p.2) = true := by decide
private theorem checkRGe7_ge17_u3_k6r :
    (unboundedPairsGe17K6.drop 50).all (fun p ↦ checkRGe7PairK6R p.1 p.2) = true := by decide
private theorem checkRGe7_ge17_b1_k6r :
    (boundedPairsGe17K6.take 25).all (fun p ↦ checkRGe7PairK6R p.1 p.2.1) = true := by decide
private theorem checkRGe7_ge17_b2_k6r :
    ((boundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRGe7PairK6R p.1 p.2.1) = true := by decide
private theorem checkRGe7_ge17_b3_k6r :
    ((boundedPairsGe17K6.drop 50).take 25).all (fun p ↦ checkRGe7PairK6R p.1 p.2.1) = true := by decide
private theorem checkRGe7_ge17_b4_k6r :
    (boundedPairsGe17K6.drop 75).all (fun p ↦ checkRGe7PairK6R p.1 p.2.1) = true := by decide

private theorem all_of_three_batches_k6r {α : Type*} (L : List α) (f : α → Bool)
    (h1 : (L.take 25).all f = true) (h2 : ((L.drop 25).take 25).all f = true)
    (h3 : (L.drop 50).all f = true) : ∀ x ∈ L, f x = true := by
  intro x hx
  have hL : L = L.take 25 ++ ((L.drop 25).take 25 ++ L.drop 50) := by
    have h25 : (L.drop 25).take 25 ++ L.drop 50 = L.drop 25 := by
      rw [show L.drop 50 = (L.drop 25).drop 25 by rw [List.drop_drop], List.take_append_drop]
    rw [h25, List.take_append_drop]
  rw [hL] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.all_eq_true.mp h1 x h
  · rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp h2 x h
    · exact List.all_eq_true.mp h3 x h

private theorem all_of_four_batches_k6r {α : Type*} (L : List α) (f : α → Bool)
    (h1 : (L.take 25).all f = true) (h2 : ((L.drop 25).take 25).all f = true)
    (h3 : ((L.drop 50).take 25).all f = true) (h4 : (L.drop 75).all f = true) :
    ∀ x ∈ L, f x = true := by
  intro x hx
  have hL : L = L.take 25 ++ ((L.drop 25).take 25 ++ ((L.drop 50).take 25 ++ L.drop 75)) := by
    have h50 : (L.drop 50).take 25 ++ L.drop 75 = L.drop 50 := by
      rw [show L.drop 75 = (L.drop 50).drop 25 by rw [List.drop_drop], List.take_append_drop]
    have h25 : (L.drop 25).take 25 ++ L.drop 50 = L.drop 25 := by
      rw [show L.drop 50 = (L.drop 25).drop 25 by rw [List.drop_drop], List.take_append_drop]
    rw [h50, h25, List.take_append_drop]
  rw [hL] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.all_eq_true.mp h1 x h
  · rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp h2 x h
    · rcases List.mem_append.mp h with h | h
      · exact List.all_eq_true.mp h3 x h
      · exact List.all_eq_true.mp h4 x h

private theorem pairs_checks_of_classification_k6r {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hα5 : 5 ≤ P.α) :
    checkR35PairK6R q₃ q₄ = true ∧ checkRGe7PairK6R q₃ q₄ = true := by
  obtain ⟨hq3_mem, hge17, hq13, hq11⟩ :=
    five_primes_classification_k6 hodd hperf P hpf h53 h34 h45
  have hq3_cases : q₃ = 11 ∨ q₃ = 13 ∨ 17 ≤ q₃ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_mem
    rcases hq3_mem with rfl | rfl | h <;> omega
  rcases hq3_cases with rfl | rfl | h17
  · rcases hq11 rfl with rfl | ⟨_, hα1, _⟩
    · exact ⟨checkR35_11_13_k6r, checkRGe7_11_13_k6r⟩
    · omega
  · rcases (hq13 rfl).1 with hmem | ⟨m₅, hmem, _⟩
    · exact ⟨List.all_eq_true.mp checkR35_q13_u_k6r (13, q₄) hmem,
        List.all_eq_true.mp checkRGe7_q13_u_k6r (13, q₄) hmem⟩
    · exact ⟨List.all_eq_true.mp checkR35_q13_b_k6r (13, q₄, m₅) hmem,
        List.all_eq_true.mp checkRGe7_q13_b_k6r (13, q₄, m₅) hmem⟩
  · rcases hge17 h17 with hmem | ⟨m₅, hmem, _⟩
    · exact ⟨all_of_three_batches_k6r _ _ checkR35_ge17_u1_k6r checkR35_ge17_u2_k6r
          checkR35_ge17_u3_k6r (q₃, q₄) hmem,
        all_of_three_batches_k6r _ _ checkRGe7_ge17_u1_k6r checkRGe7_ge17_u2_k6r
          checkRGe7_ge17_u3_k6r (q₃, q₄) hmem⟩
    · exact ⟨all_of_four_batches_k6r _ _ checkR35_ge17_b1_k6r checkR35_ge17_b2_k6r
          checkR35_ge17_b3_k6r checkR35_ge17_b4_k6r (q₃, q₄, m₅) hmem,
        all_of_four_batches_k6r _ _ checkRGe7_ge17_b1_k6r checkRGe7_ge17_b2_k6r
          checkRGe7_ge17_b3_k6r checkRGe7_ge17_b4_k6r (q₃, q₄, m₅) hmem⟩

private theorem euler_elig_smooth_k6r {n q₃ q₄ q₅ : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hq4_ub : q₄ ≤ 509)
    (hp_mem : P.p = 5 ∨ P.p = q₃ ∨ P.p = q₄) :
    P.p % 4 = 1 ∧ smoothListK6 [3, 5, q₃, q₄] ((P.p + 1) / 2) = true := by
  refine ⟨P.hp4, ?_⟩
  have hp_le : P.p ≤ q₄ := by rcases hp_mem with h | h | h <;> omega
  have hp1_pos : 0 < (P.p + 1) / 2 := by have := P.hp_prime.two_le; omega
  have hp1_lt : (P.p + 1) / 2 < 2 ^ 45 := by omega
  have hp1_odd : Odd ((P.p + 1) / 2) := Nat.odd_iff.mpr (by have := P.hp4; omega)
  refine smoothListK6_eq_true_of_primes_mem (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega) _ hp1_pos hp1_lt fun t ht htd ↦ ?_
  have ht_odd : Odd t := odd_of_dvd_odd_k6 hp1_odd htd
  have ht_dvd_p1 : t ∣ P.p + 1 :=
    dvd_trans htd ⟨2, by have := P.hp4; omega⟩
  have ht_mem : t ∈ n.primeFactors := (euler_succ_mem_k6 hperf P ht ht_odd ht_dvd_p1).1
  have ht_lt_q5 : t < q₅ := by
    have := Nat.le_of_dvd hp1_pos htd
    omega
  rw [hpf] at ht_mem
  simp only [mem_insert, mem_singleton] at ht_mem
  rcases ht_mem with rfl | rfl | rfl | rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · omega

private theorem exists_cyclotomic_factor_pair_k6r {n : ℕ}
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    ∃ r A B : ℕ, r.Prime ∧ Odd r ∧ 3 ≤ r ∧
      (P.p - 1) * A = P.p ^ r - 1 ∧ (P.p + 1) * B = P.p ^ r + 1 ∧
      Odd A ∧ Odd B ∧ 1 < A ∧ 1 < B ∧ Nat.Coprime A B ∧
      A ∣ n ∧ B ∣ n ∧ ¬ (P.p ∣ A) ∧ ¬ (P.p ∣ B) := by
  have h2_dvd : 2 ∣ P.α + 1 := ⟨(P.α + 1) / 2, by have := P.hα4; omega⟩
  have hhalf_odd : Odd ((P.α + 1) / 2) := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hhalf_ge3 : 3 ≤ (P.α + 1) / 2 := by omega
  set r : ℕ := ((P.α + 1) / 2).minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ (P.α + 1) / 2 := Nat.minFac_dvd _
  have hr_odd : Odd r := odd_of_dvd_odd_k6 hhalf_odd hr_dvd
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  obtain ⟨A, B, hσ_eq, hA_eq, hB_eq, hA_odd, hB_odd, hA_gt1, hB_gt1, hcop⟩ :=
    div_sigma_prime_pow_cyclotomic_k6 P.hp_prime hp_odd hr_prime hr_odd
  have hσ_dvd_p : σ 1 (P.p ^ (2 * r - 1)) ∣ σ 1 (P.p ^ P.α) :=
    sigma_two_mul_sub_one_dvd_of_dvd_half_k6 P.hp_prime (by omega) h2_dvd hr_dvd
  have hσ_dvd_2n : σ 1 (P.p ^ P.α) ∣ 2 * n := by
    refine ⟨σ 1 (P.m ^ 2), ?_⟩
    have hn_eq : 2 * n = 2 * (P.p ^ P.α * (P.s * P.u * P.v) ^ 2) := congrArg (2 * ·) P.hn_eq
    rw [P.hsigma_p, P.hsigma_m, hn_eq]
    ring
  have hAB_dvd_2n : (P.p + 1) * A * B ∣ 2 * n :=
    hσ_eq ▸ dvd_trans hσ_dvd_p hσ_dvd_2n
  have hA_dvd_n : A ∣ n := hA_odd.coprime_two_right.dvd_of_dvd_mul_left
    (dvd_trans ⟨(P.p + 1) * B, by rw [← mul_assoc]; ring⟩ hAB_dvd_2n)
  have hB_dvd_n : B ∣ n := hB_odd.coprime_two_right.dvd_of_dvd_mul_left
    (dvd_trans ⟨(P.p + 1) * A, by ring⟩ hAB_dvd_2n)
  have hp_ndvd_A : ¬ (P.p ∣ A) := by
    intro h
    have hp_sub : P.p ∣ P.p ^ r - 1 := hA_eq ▸ dvd_mul_of_dvd_right h (P.p - 1)
    have hp_pow : P.p ∣ P.p ^ r := dvd_pow_self P.p (by omega)
    have hp_one : P.p ∣ 1 := by
      have h1 : 1 ≤ P.p ^ r := Nat.one_le_pow r P.p P.hp_prime.pos
      have : P.p ^ r - (P.p ^ r - 1) = 1 := by omega
      rw [← this]
      exact Nat.dvd_sub hp_pow hp_sub
    exact P.hp_prime.not_dvd_one hp_one
  have hp_ndvd_B : ¬ (P.p ∣ B) := by
    intro h
    have hp_add : P.p ∣ P.p ^ r + 1 := hB_eq ▸ dvd_mul_of_dvd_right h (P.p + 1)
    have hp_pow : P.p ∣ P.p ^ r := dvd_pow_self P.p (by omega)
    have hp_one : P.p ∣ 1 := (Nat.dvd_add_right hp_pow).mp hp_add
    exact P.hp_prime.not_dvd_one hp_one
  exact ⟨r, A, B, hr_prime, hr_odd, hr3, hA_eq, hB_eq, hA_odd, hB_odd, hA_gt1, hB_gt1, hcop,
    hA_dvd_n, hB_dvd_n, hp_ndvd_A, hp_ndvd_B⟩

private theorem mul_AB_eq_geom_k6r {p r A B : ℕ} (hp : 2 ≤ p)
    (hA : (p - 1) * A = p ^ r - 1) (hB : (p + 1) * B = p ^ r + 1) :
    A * B = ∑ i ∈ Finset.range r, (p ^ 2) ^ i := by
  have hgeom : ∀ a m : ℕ, 1 ≤ a → (a - 1) * ∑ i ∈ Finset.range m, a ^ i = a ^ m - 1 := by
    intro a m ha
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.sub_self]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      have h1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
      have h2 : a ^ m ≤ a * a ^ m := Nat.le_mul_of_pos_left (a ^ m) ha
      have h3 : 1 ≤ a * a ^ m := le_trans h1 h2
      zify [ha, h1, h2, h3]
      ring
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hp2_ge1 : 1 ≤ p ^ 2 := by omega
  have hgs := hgeom (p ^ 2) r hp2_ge1
  have hprod : (p ^ 2 - 1) * (A * B) = (p ^ 2) ^ r - 1 := by
    have hp1 : 1 ≤ p := by omega
    have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
    have h1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp1, hp2_ge1]; ring
    have hpow : (p ^ 2) ^ r = p ^ r * p ^ r := by rw [← pow_mul, two_mul, pow_add]
    have h2 : (p ^ r - 1) * (p ^ r + 1) = (p ^ 2) ^ r - 1 := by
      rw [hpow]
      have hrr : 1 ≤ p ^ r * p ^ r := by nlinarith
      zify [hpr1, hrr]
      ring
    calc
      (p ^ 2 - 1) * (A * B) = ((p - 1) * A) * ((p + 1) * B) := by rw [h1]; ring
      _ = (p ^ r - 1) * (p ^ r + 1) := by rw [hA, hB]
      _ = (p ^ 2) ^ r - 1 := h2
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ 2 - 1) (hprod.trans hgs.symm)

private theorem not_three_dvd_mul_AB_k6r {p r A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : r.Prime) (hr7 : 7 ≤ r) (hAB : A * B = ∑ i ∈ Finset.range r, (p ^ 2) ^ i) :
    ¬ (3 ∣ A * B) := by
  intro h3
  have hp_ndvd3 : ¬ (3 ∣ p) := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
    have := Nat.dvd_iff_mod_eq_zero.not.mp hp_ndvd3
    omega
  have hp2_zmod : ((p ^ 2 : ℕ) : ZMod 3) = 1 := by
    have hmod : p ^ 2 % 3 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases hp_mod with h | h <;> rw [h]
    have h1 : 1 ≤ p ^ 2 := by nlinarith
    have hd : 3 ∣ p ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hz := (ZMod.natCast_eq_zero_iff (p ^ 2 - 1) 3).mpr hd
    rw [Nat.cast_sub h1, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hcast := congrArg (Nat.cast (R := ZMod 3)) hAB
  simp only [Nat.cast_sum, Nat.cast_pow] at hcast
  have hsum : (∑ i ∈ Finset.range r, ((p : ZMod 3) ^ 2) ^ i) = (r : ZMod 3) := by
    have hp2' : (p : ZMod 3) ^ 2 = 1 := by simpa only [Nat.cast_pow] using hp2_zmod
    simp only [hp2', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum] at hcast
  have hABz : ((A * B : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff (A * B) 3).mpr h3
  rw [hABz] at hcast
  have h3r : 3 ∣ r := (ZMod.natCast_eq_zero_iff r 3).mp hcast.symm
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp h3r
  omega

private theorem not_five_dvd_mul_AB_k6r {p r A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : r.Prime) (hr7 : 7 ≤ r) (hr_odd : Odd r)
    (hA : (p - 1) * A = p ^ r - 1) (hB : (p + 1) * B = p ^ r + 1)
    (hAB : A * B = ∑ i ∈ Finset.range r, (p ^ 2) ^ i) :
    ¬ (5 ∣ A * B) := by
  intro h5
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    have hprod : 24 * (A * B) = 5 ^ (2 * r) - 1 := by
      have hpow : 5 ^ (2 * r) = 5 ^ r * 5 ^ r := by rw [two_mul, pow_add]
      have h2 : (5 ^ r - 1) * (5 ^ r + 1) = 5 ^ (2 * r) - 1 := by
        rw [hpow]
        have h1 : 1 ≤ 5 ^ r := Nat.one_le_pow r 5 (by decide)
        have hrr : 1 ≤ 5 ^ r * 5 ^ r := by nlinarith
        zify [h1, hrr]
        ring
      calc
        24 * (A * B) = ((5 - 1) * A) * ((5 + 1) * B) := by ring
        _ = (5 ^ r - 1) * (5 ^ r + 1) := by rw [hA, hB]
        _ = 5 ^ (2 * r) - 1 := h2
    have h5_sub : 5 ∣ 5 ^ (2 * r) - 1 := hprod ▸ dvd_mul_of_dvd_right h5 24
    have h5_pow : 5 ∣ 5 ^ (2 * r) := dvd_pow_self 5 (by omega)
    have h5_one : 5 ∣ 1 := by
      have : 5 ^ (2 * r) - (5 ^ (2 * r) - 1) = 1 := by
        have := Nat.one_le_pow (2 * r) 5 (by decide)
        omega
      rw [← this]
      exact Nat.dvd_sub h5_pow h5_sub
    exact absurd h5_one (by decide)
  · have hp_ndvd5 : ¬ (5 ∣ p) := fun h ↦
      hp_eq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h).symm
    have hp_mod : (p % 5 = 1 ∨ p % 5 = 4) ∨ (p % 5 = 2 ∨ p % 5 = 3) := by
      have := Nat.dvd_iff_mod_eq_zero.not.mp hp_ndvd5
      omega
    rcases hp_mod with hm | hm
    · have hp2_mod : p ^ 2 % 5 = 1 := by
        rw [sq, Nat.mul_mod]
        rcases hm with h | h <;> rw [h]
      have hd : 5 ∣ p ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hz := (ZMod.natCast_eq_zero_iff (p ^ 2 - 1) 5).mpr hd
      rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_one] at hz
      have hp2_z : (p : ZMod 5) ^ 2 = 1 := by simpa only [Nat.cast_pow] using sub_eq_zero.mp hz
      have hcast := congrArg (Nat.cast (R := ZMod 5)) hAB
      simp only [Nat.cast_sum, Nat.cast_pow, hp2_z, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one] at hcast
      have hABz : ((A * B : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff (A * B) 5).mpr h5
      rw [hABz] at hcast
      have h5r : 5 ∣ r := (ZMod.natCast_eq_zero_iff r 5).mp hcast.symm
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hr).mp h5r
      omega
    · have hd5 : 5 ∣ p ^ 2 + 1 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        rw [sq, Nat.add_mod, Nat.mul_mod]
        rcases hm with h | h <;> rw [h]
      have hz := (ZMod.natCast_eq_zero_iff (p ^ 2 + 1) 5).mpr hd5
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
      have hp2_neg : (p : ZMod 5) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
      have hprod : (p ^ 2 - 1) * (A * B) = p ^ (2 * r) - 1 := by
        have hp1 : 1 ≤ p := by omega
        have hp2_ge1 : 1 ≤ p ^ 2 := by nlinarith
        have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
        have h1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp1, hp2_ge1]; ring
        have hpow : p ^ (2 * r) = p ^ r * p ^ r := by rw [two_mul, pow_add]
        have h2 : (p ^ r - 1) * (p ^ r + 1) = p ^ (2 * r) - 1 := by
          rw [hpow]
          have hrr : 1 ≤ p ^ r * p ^ r := by nlinarith
          zify [hpr1, hrr]
          ring
        calc
          (p ^ 2 - 1) * (A * B) = ((p - 1) * A) * ((p + 1) * B) := by rw [h1]; ring
          _ = (p ^ r - 1) * (p ^ r + 1) := by rw [hA, hB]
          _ = p ^ (2 * r) - 1 := h2
      have h5_sub : 5 ∣ p ^ (2 * r) - 1 := hprod ▸ dvd_mul_of_dvd_right h5 (p ^ 2 - 1)
      have hz_sub := (ZMod.natCast_eq_zero_iff (p ^ (2 * r) - 1) 5).mpr h5_sub
      rw [Nat.cast_sub (Nat.one_le_pow (2 * r) p hp.pos), Nat.cast_pow, Nat.cast_one,
        pow_mul, hp2_neg, hr_odd.neg_one_pow] at hz_sub
      exact absurd hz_sub (by decide)

private theorem exists_mul_eq_add_one_of_coprime_k6r {r M : ℕ} (hM : 1 < M)
    (hcop : Nat.Coprime r M) : ∃ k m : ℕ, k * r = m * M + 1 := by
  obtain ⟨k, _, hk_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM
  refine ⟨k, (k * r) / M, ?_⟩
  have hdiv := Nat.div_add_mod (r * k) M
  rw [hk_mod, mul_comm r k, mul_comm M] at hdiv
  exact hdiv.symm

private theorem dvd_or_order_A_k6r {p q r A B : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hq_lt : q < 2 ^ 32) (hr : r.Prime) (hr_odd : Odd r) (hp : p.Prime) (hp2 : 2 ≤ p)
    (hA : (p - 1) * A = p ^ r - 1) (hAB : A * B = ∑ i ∈ Finset.range r, (p ^ 2) ^ i)
    (hqA : q ∣ A) :
    (r = q ∧ (q * q ∣ A → powModK6 p q (q * q * q) = 1)) ∨
    (r ∣ (q - 1) / 2 ∧ (q * q ∣ A → powModK6 p r (q * q) = 1)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hr1 : 1 ≤ r := hr.one_lt.le
  by_cases hq_sub : q ∣ p - 1
  · left
    have hq_sub2 : q ∣ p ^ 2 - 1 := by
      have hp2_ge1 : 1 ≤ p ^ 2 := by nlinarith
      have h1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [show 1 ≤ p by omega, hp2_ge1]; ring
      rw [h1]
      exact dvd_mul_of_dvd_left hq_sub (p + 1)
    have hz := (ZMod.natCast_eq_zero_iff (p ^ 2 - 1) q).mpr hq_sub2
    rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_one] at hz
    have hp2_z : (p : ZMod q) ^ 2 = 1 := by simpa only [Nat.cast_pow] using sub_eq_zero.mp hz
    have hcast := congrArg (Nat.cast (R := ZMod q)) hAB
    simp only [Nat.cast_sum, Nat.cast_pow, hp2_z, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hcast
    have hABz : ((A * B : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (A * B) q).mpr (dvd_mul_of_dvd_left hqA B)
    rw [hABz] at hcast
    have hqr : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hcast.symm
    have hr_eq : r = q := ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr).symm
    refine ⟨hr_eq, fun hqqA ↦ ?_⟩
    have hq3_dvd : q * q * q ∣ p ^ q - 1 := by
      rw [hr_eq] at hA
      rw [← hA, mul_assoc]
      exact mul_dvd_mul hq_sub hqqA
    exact pow_mod_one_of_dvd_sub_k6r hq_lt hp2 (by nlinarith) hq3_dvd
  · right
    have hq_ndvd_p : ¬ (q ∣ p) := by
      intro hqp
      have hpr : q ∣ p ^ r := dvd_pow hqp (by omega)
      have hsub : q ∣ p ^ r - 1 := hA ▸ dvd_mul_of_dvd_right hqA (p - 1)
      have hone : q ∣ 1 := by
        have := Nat.one_le_pow r p hp.pos
        rw [show 1 = p ^ r - (p ^ r - 1) by omega]
        exact Nat.dvd_sub hpr hsub
      exact hq.not_dvd_one hone
    have hpz_ne : (p : ZMod q) ≠ 0 := by
      intro h
      exact hq_ndvd_p ((ZMod.natCast_eq_zero_iff p q).mp h)
    have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hpz_ne
    have hpr_z : (p : ZMod q) ^ r = 1 := by
      have hd : q ∣ p ^ r - 1 := hA ▸ dvd_mul_of_dvd_right hqA (p - 1)
      have hz := (ZMod.natCast_eq_zero_iff (p ^ r - 1) q).mpr hd
      rw [Nat.cast_sub (Nat.one_le_pow r p hp.pos), Nat.cast_one, Nat.cast_pow] at hz
      exact sub_eq_zero.mp hz
    have hr_dvd_q1 : r ∣ q - 1 := by
      by_contra hndvd
      have hcop : Nat.Coprime r (q - 1) := hr.coprime_iff_not_dvd.mpr hndvd
      obtain ⟨k, m, hkm⟩ := exists_mul_eq_add_one_of_coprime_k6r (by omega : 1 < q - 1) hcop
      have hpz1 : (p : ZMod q) = 1 := by
        calc
          (p : ZMod q) = (p : ZMod q) ^ (m * (q - 1) + 1) := by
            rw [pow_add, mul_comm m (q - 1), pow_mul, hflt, one_pow, one_mul, pow_one]
          _ = (p : ZMod q) ^ (k * r) := by rw [hkm]
          _ = ((p : ZMod q) ^ r) ^ k := by rw [mul_comm, pow_mul]
          _ = 1 := by rw [hpr_z, one_pow]
      have hq_sub1 : q ∣ p - 1 := by
        refine (ZMod.natCast_eq_zero_iff (p - 1) q).mp ?_
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, hpz1, sub_self]
      exact hq_sub hq_sub1
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hq1_ev : Even (q - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hq_odd; omega)
    have hr_half : r ∣ (q - 1) / 2 := by
      rcases hr_dvd_q1 with ⟨t, ht⟩
      have h2t : 2 ∣ r * t := by rw [← ht]; exact even_iff_two_dvd.mp hq1_ev
      have h2_dvd_t : 2 ∣ t := hr_odd.coprime_two_left.dvd_of_dvd_mul_left h2t
      rcases h2_dvd_t with ⟨s, hs⟩
      rw [hs] at ht
      have hdiv : q - 1 = 2 * (r * s) := by
        calc
          q - 1 = r * (2 * s) := ht
          _ = 2 * (r * s) := by ring
      exact ⟨s, by omega⟩
    have hr_lt : r < 2 ^ 32 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hr_half) (by omega)
    exact ⟨hr_half, fun hqqA ↦ pow_mod_one_of_dvd_A_k6r hr_lt hp2 (by nlinarith) hA hqqA⟩

private theorem dvd_or_order_B_k6r {p q r A B : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hq_lt : q < 2 ^ 32) (hr : r.Prime) (hr_odd : Odd r) (hp2 : 2 ≤ p)
    (hB : (p + 1) * B = p ^ r + 1) (hAB : A * B = ∑ i ∈ Finset.range r, (p ^ 2) ^ i)
    (hqB : q ∣ B) :
    (r = q ∧ (q * q ∣ B → powModK6 p q (q * q * q) = q * q * q - 1)) ∨
    (r ∣ (q - 1) / 2 ∧ (q * q ∣ B → powModK6 p r (q * q) = q * q - 1)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hr1 : 1 ≤ r := hr.one_lt.le
  by_cases hq_add : q ∣ p + 1
  · left
    have hq_sub2 : q ∣ p ^ 2 - 1 := by
      have hp2_ge1 : 1 ≤ p ^ 2 := by nlinarith
      have h1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [show 1 ≤ p by omega, hp2_ge1]; ring
      rw [h1]
      exact dvd_mul_of_dvd_right hq_add (p - 1)
    have hz := (ZMod.natCast_eq_zero_iff (p ^ 2 - 1) q).mpr hq_sub2
    rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_one] at hz
    have hp2_z : (p : ZMod q) ^ 2 = 1 := by simpa only [Nat.cast_pow] using sub_eq_zero.mp hz
    have hcast := congrArg (Nat.cast (R := ZMod q)) hAB
    simp only [Nat.cast_sum, Nat.cast_pow, hp2_z, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hcast
    have hABz : ((A * B : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (A * B) q).mpr (dvd_mul_of_dvd_right hqB A)
    rw [hABz] at hcast
    have hqr : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hcast.symm
    have hr_eq : r = q := ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr).symm
    refine ⟨hr_eq, fun hqqB ↦ ?_⟩
    have hq3_dvd : q * q * q ∣ p ^ q + 1 := by
      rw [hr_eq] at hB
      rw [← hB, mul_assoc]
      exact mul_dvd_mul hq_add hqqB
    exact pow_mod_pred_of_dvd_add_k6r hq_lt (by nlinarith) hq3_dvd
  · right
    have hq_ndvd_p : ¬ (q ∣ p) := by
      intro hqp
      have hpr : q ∣ p ^ r := dvd_pow hqp (by omega)
      have hadd : q ∣ p ^ r + 1 := hB ▸ dvd_mul_of_dvd_right hqB (p + 1)
      exact hq.not_dvd_one ((Nat.dvd_add_right hpr).mp hadd)
    have hpz_ne : (p : ZMod q) ≠ 0 := by
      intro h
      exact hq_ndvd_p ((ZMod.natCast_eq_zero_iff p q).mp h)
    have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hpz_ne
    have hpr_z : (p : ZMod q) ^ r = -1 := by
      have hd : q ∣ p ^ r + 1 := hB ▸ dvd_mul_of_dvd_right hqB (p + 1)
      have hz := (ZMod.natCast_eq_zero_iff (p ^ r + 1) q).mpr hd
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hq1_ev : Even (q - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hq_odd; omega)
    have hr_dvd_q1 : r ∣ q - 1 := by
      by_contra hndvd
      have hcop : Nat.Coprime r (q - 1) := hr.coprime_iff_not_dvd.mpr hndvd
      obtain ⟨k, m, hkm⟩ := exists_mul_eq_add_one_of_coprime_k6r (by omega : 1 < q - 1) hcop
      have hk_odd : Odd k := by
        have hm_odd : Odd (k * r) := by
          rw [hkm]
          exact (hq1_ev.mul_left m).add_odd odd_one
        rcases Nat.even_or_odd k with hk_ev | hk_od
        · exact absurd (hk_ev.mul_right r) (Nat.not_even_iff_odd.mpr hm_odd)
        · exact hk_od
      have hpz_neg : (p : ZMod q) = -1 := by
        calc
          (p : ZMod q) = (p : ZMod q) ^ (m * (q - 1) + 1) := by
            rw [pow_add, mul_comm m (q - 1), pow_mul, hflt, one_pow, one_mul, pow_one]
          _ = (p : ZMod q) ^ (k * r) := by rw [hkm]
          _ = ((p : ZMod q) ^ r) ^ k := by rw [mul_comm, pow_mul]
          _ = (-1 : ZMod q) ^ k := by rw [hpr_z]
          _ = -1 := hk_odd.neg_one_pow
      have hq_add1 : q ∣ p + 1 := by
        refine (ZMod.natCast_eq_zero_iff (p + 1) q).mp ?_
        rw [Nat.cast_add, Nat.cast_one, hpz_neg, neg_add_cancel]
      exact hq_add hq_add1
    have hr_half : r ∣ (q - 1) / 2 := by
      rcases hr_dvd_q1 with ⟨t, ht⟩
      have h2t : 2 ∣ r * t := by rw [← ht]; exact even_iff_two_dvd.mp hq1_ev
      have h2_dvd_t : 2 ∣ t := hr_odd.coprime_two_left.dvd_of_dvd_mul_left h2t
      rcases h2_dvd_t with ⟨s, hs⟩
      rw [hs] at ht
      have hdiv : q - 1 = 2 * (r * s) := by
        calc
          q - 1 = r * (2 * s) := ht
          _ = 2 * (r * s) := by ring
      exact ⟨s, by omega⟩
    have hr_lt : r < 2 ^ 32 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hr_half) (by omega)
    exact ⟨hr_half, fun hqqB ↦ pow_mod_pred_of_dvd_B_k6r hr_lt (by nlinarith) hB hqqB⟩

private theorem regime1_r35_contra_k6r {n q₃ q₄ q₅ r A B : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hq4_ub : q₄ ≤ 509)
    (hp_mem : P.p = 5 ∨ P.p = q₃ ∨ P.p = q₄)
    (hr_cases : r = 3 ∨ r = 5)
    (hA : (P.p - 1) * A = P.p ^ r - 1) (hB : (P.p + 1) * B = P.p ^ r + 1)
    (hcop : Nat.Coprime A B) (hAn : A ∣ n) (hBn : B ∣ n)
    (hchk : checkR35PairK6R q₃ q₄ = true) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h7_nmem : (7 : ℕ) ∉ n.primeFactors := by
    intro h7
    have h3m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
    have h5m : (5 : ℕ) ∈ n.primeFactors := by
      rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
    have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors h3m) (Nat.dvd_of_mem_primeFactors h5m)
    exact sylvester_not_dvd_105 n hodd hperf
      ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (Nat.dvd_of_mem_primeFactors h7))
  obtain ⟨hp_mod4, hp_sm⟩ := euler_elig_smooth_k6r hperf P hpf h53 h34 h45 hq4_ub hp_mem
  have hval : checkR35ValK6R q₃ q₄ P.p = true := by
    unfold checkR35PairK6R at hchk
    rw [List.all_eq_true] at hchk
    have hp_in : P.p ∈ ([5, q₃, q₄] : List ℕ) := by
      rcases hp_mem with h | h | h <;> simp [h]
    have hitem := hchk P.p hp_in
    have hcond : (P.p % 4 == 1 && smoothListK6 [3, 5, q₃, q₄] ((P.p + 1) / 2)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hp_mod4, hp_sm⟩
    simpa only [hcond, ↓reduceIte] using hitem
  have hp_le : P.p ≤ q₄ := by rcases hp_mem with h | h | h <;> omega
  have hp2 : 2 ≤ P.p := P.hp_prime.two_le
  have hps2 : ∀ x ∈ ([3, 5, q₃, q₄] : List ℕ), 2 ≤ x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hclose : ∀ Av Bv : ℕ, 0 < Av → 0 < Bv → Av < 2 ^ 45 → Bv < 2 ^ 45 →
      Av ∣ n → Bv ∣ n → Nat.Coprime Av Bv →
      ((1 < stripListK6R [3, 5, q₃, q₄] Av && 1 < stripListK6R [3, 5, q₃, q₄] Bv) ||
        stripListK6R [3, 5, q₃, q₄] Av % 7 == 0 ||
        stripListK6R [3, 5, q₃, q₄] Bv % 7 == 0) = true → False := by
    intro Av Bv hAp hBp hAlt hBlt hAd hBd hcp hbool
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbool
    rcases hbool with (⟨h1, h2⟩ | h7A) | h7B
    · obtain ⟨pA, hpA, hpAd, hpAn⟩ :=
        exists_prime_not_mem_of_one_lt_stripListK6R hps2 hAp hAlt h1
      obtain ⟨pB, hpB, hpBd, hpBn⟩ :=
        exists_prime_not_mem_of_one_lt_stripListK6R hps2 hBp hBlt h2
      have hpAm : pA ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpA, dvd_trans hpAd hAd, hn0⟩
      have hpBm : pB ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpB, dvd_trans hpBd hBd, hn0⟩
      rw [hpf] at hpAm hpBm
      simp only [mem_insert, mem_singleton] at hpAm hpBm
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpAn hpBn
      have hq5A : pA = q₅ := by
        rcases hpAm with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hpAn.1
        · exact absurd rfl hpAn.2.1
        · exact absurd rfl hpAn.2.2.1
        · exact absurd rfl hpAn.2.2.2
        · rfl
      have hq5B : pB = q₅ := by
        rcases hpBm with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hpBn.1
        · exact absurd rfl hpBn.2.1
        · exact absurd rfl hpBn.2.2.1
        · exact absurd rfl hpBn.2.2.2
        · rfl
      have hq5_dvdA : q₅ ∣ Av := hq5A ▸ hpAd
      have hq5_dvdB : q₅ ∣ Bv := hq5B ▸ hpBd
      have hq5_mem : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
      exact (Nat.prime_of_mem_primeFactors hq5_mem).not_dvd_one
        (hcp ▸ Nat.dvd_gcd hq5_dvdA hq5_dvdB)
    · have h7d : 7 ∣ Av :=
        dvd_trans (Nat.dvd_of_mod_eq_zero h7A) (stripListK6R_dvd_k6r _ Av hAp)
      exact h7_nmem (Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans h7d hAd, hn0⟩)
    · have h7d : 7 ∣ Bv :=
        dvd_trans (Nat.dvd_of_mod_eq_zero h7B) (stripListK6R_dvd_k6r _ Bv hBp)
      exact h7_nmem (Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans h7d hBd, hn0⟩)
  unfold checkR35ValK6R at hval
  simp only [Bool.and_eq_true] at hval
  rcases hr_cases with rfl | rfl
  · have hAeq : A = 1 + P.p + P.p ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1)
      rw [hA]
      zify [show 1 ≤ P.p by omega, Nat.one_le_pow 3 P.p P.hp_prime.pos]
      ring
    have hBeq : B = 1 + P.p * (P.p - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p + 1)
      rw [hB]
      zify [show 1 ≤ P.p by omega]
      ring
    rw [hAeq] at hAn hcop
    rw [hBeq] at hBn hcop
    have hp2_le : P.p ^ 2 ≤ 509 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmul_le : P.p * (P.p - 1) ≤ 509 * 509 := Nat.mul_le_mul (by omega) (by omega)
    have hltA3 : 1 + P.p + P.p ^ 2 < 2 ^ 45 := by
      have : 1 + 509 + 509 ^ 2 < 2 ^ 45 := by decide
      omega
    have hltB3 : 1 + P.p * (P.p - 1) < 2 ^ 45 := by
      have : 1 + 509 * 509 < 2 ^ 45 := by decide
      omega
    exact hclose _ _ (by omega) (by omega) hltA3 hltB3 hAn hBn hcop hval.1
  · have hAeq : A = 1 + P.p + P.p ^ 2 + P.p ^ 3 + P.p ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1)
      rw [hA]
      zify [show 1 ≤ P.p by omega, Nat.one_le_pow 5 P.p P.hp_prime.pos]
      ring
    have hBeq : B = 1 + P.p * (P.p - 1) + P.p ^ 3 * (P.p - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p + 1)
      rw [hB]
      zify [show 1 ≤ P.p by omega]
      ring
    rw [hAeq] at hAn hcop
    rw [hBeq] at hBn hcop
    have hp2_le : P.p ^ 2 ≤ 509 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hp3_le : P.p ^ 3 ≤ 509 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hp4_le : P.p ^ 4 ≤ 509 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hmul1 : P.p * (P.p - 1) ≤ 509 * 509 := Nat.mul_le_mul (by omega) (by omega)
    have hmul3 : P.p ^ 3 * (P.p - 1) ≤ 509 ^ 3 * 509 := Nat.mul_le_mul hp3_le (by omega)
    have hltA5 : 1 + P.p + P.p ^ 2 + P.p ^ 3 + P.p ^ 4 < 2 ^ 45 := by
      have : 1 + 509 + 509 ^ 2 + 509 ^ 3 + 509 ^ 4 < 2 ^ 45 := by decide
      omega
    have hltB5 : 1 + P.p * (P.p - 1) + P.p ^ 3 * (P.p - 1) < 2 ^ 45 := by
      have : 1 + 509 * 509 + 509 ^ 3 * 509 < 2 ^ 45 := by decide
      omega
    exact hclose _ _ (by omega) (by omega) hltA5 hltB5 hAn hBn hcop hval.2

private theorem regime1_rge7_contra_k6r {n q₃ q₄ q₅ r A B : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_mem : P.p = 5 ∨ P.p = q₃ ∨ P.p = q₄)
    (hr : r.Prime) (hr_odd : Odd r) (hr7 : 7 ≤ r)
    (hA : (P.p - 1) * A = P.p ^ r - 1) (hB : (P.p + 1) * B = P.p ^ r + 1)
    (hA1 : 1 < A) (hB1 : 1 < B) (hcop : Nat.Coprime A B)
    (hAn : A ∣ n) (hBn : B ∣ n) (hpA : ¬ (P.p ∣ A)) (hpB : ¬ (P.p ∣ B))
    (hchk : checkRGe7PairK6R q₃ q₄ = true) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hq3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq5_m : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  obtain ⟨hq3_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq3_m
  obtain ⟨hq4_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq4_m
  obtain ⟨hq5_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq5_m
  have hbounds : q₃ * q₄ < 13021 ∧ q₄ ≤ 509 := by
    unfold checkRGe7PairK6R at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1
  have hq4_ub : q₄ ≤ 509 := hbounds.2
  have hq34_ub : q₃ * q₄ < 13021 := hbounds.1
  obtain ⟨hp_mod4, hp_sm⟩ := euler_elig_smooth_k6r hperf P hpf h53 h34 h45 hq4_ub hp_mem
  have hedge : ∀ q : ℕ, q ∈ ([q₃, q₄] : List ℕ) → q ≠ P.p → checkRGe7EdgeK6R P.p q = true := by
    intro q hq hqp
    unfold checkRGe7PairK6R at hchk
    simp only [Bool.and_eq_true] at hchk
    have hall := List.all_eq_true.mp hchk.2 P.p (by rcases hp_mem with h | h | h <;> simp [h])
    split_ifs at hall with hcond'
    · have hq_all := List.all_eq_true.mp hall q hq
      split_ifs at hq_all with hne
      · exact hq_all
      · exact absurd (bne_iff_ne.mpr hqp) hne
    · exact absurd ⟨beq_iff_eq.mpr hp_mod4, hp_sm⟩ hcond'
  have hAB_eq := mul_AB_eq_geom_k6r P.hp_prime.two_le hA hB
  have hp5_ge : 5 ≤ P.p := by rcases hp_mem with h | h | h <;> omega
  have h3_ndvd : ¬ (3 ∣ A * B) := not_three_dvd_mul_AB_k6r P.hp_prime hp5_ge hr hr7 hAB_eq
  have h5_ndvd : ¬ (5 ∣ A * B) :=
    not_five_dvd_mul_AB_k6r P.hp_prime hp5_ge hr hr7 hr_odd hA hB hAB_eq
  have hnsq_A : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 509 → q ∈ ([q₃, q₄] : List ℕ) → q ≠ P.p →
      ¬ (q * q ∣ A) := by
    intro q hq hq5 hq_ub hqm hqp hqq
    have hce := hedge q hqm hqp
    unfold checkRGe7EdgeK6R at hce
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hce
    rcases dvd_or_order_A_k6r hq hq5 (by omega) hr hr_odd P.hp_prime P.hp_prime.two_le hA hAB_eq
        (dvd_trans (dvd_mul_left q q) hqq) with ⟨rfl, hmod⟩ | ⟨hr_half, hmod⟩
    · have h1 := hmod hqq
      rcases hce.1 with ⟨hneq, _⟩
      exact hneq h1
    · have hm_lt : (q - 1) / 2 < 2 ^ 12 := by omega
      have hspec := stripPowK6_spec (p := 2) (by decide) 12 ((q - 1) / 2) (by omega)
      have hm_odd : Odd (stripPowK6 2 12 ((q - 1) / 2)) :=
        Nat.odd_iff.mpr (by have := Nat.dvd_iff_mod_eq_zero.not.mp (hspec.2.2.2 hm_lt); omega)
      have hr_strip : r ∣ stripPowK6 2 12 ((q - 1) / 2) := by
        rcases dvd_stripPowK6_of_prime_dvd_k6r (p := 2) hr 12 ((q - 1) / 2) hr_half with h2 | hs
        · have := Nat.le_of_dvd (by decide) h2; omega
        · exact hs
      have hmem_div : r ∈ oddPrimeDivsK6R (stripPowK6 2 12 ((q - 1) / 2)) :=
        mem_oddPrimeDivsK6R hr hr_odd hr_strip hm_odd (lt_of_le_of_lt hspec.2.1 hm_lt)
      have hdiv_all := List.all_eq_true.mp hce.2 r hmem_div
      simp only [hr7, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hdiv_all
      exact hdiv_all.1 (hmod hqq)
  have hnsq_B : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 509 → q ∈ ([q₃, q₄] : List ℕ) → q ≠ P.p →
      ¬ (q * q ∣ B) := by
    intro q hq hq5 hq_ub hqm hqp hqq
    have hce := hedge q hqm hqp
    unfold checkRGe7EdgeK6R at hce
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hce
    rcases dvd_or_order_B_k6r hq hq5 (by omega) hr hr_odd P.hp_prime.two_le hB hAB_eq
        (dvd_trans (dvd_mul_left q q) hqq) with ⟨rfl, hmod⟩ | ⟨hr_half, hmod⟩
    · have h1 := hmod hqq
      rcases hce.1 with ⟨_, hneq⟩
      exact hneq h1
    · have hm_lt : (q - 1) / 2 < 2 ^ 12 := by omega
      have hspec := stripPowK6_spec (p := 2) (by decide) 12 ((q - 1) / 2) (by omega)
      have hm_odd : Odd (stripPowK6 2 12 ((q - 1) / 2)) :=
        Nat.odd_iff.mpr (by have := Nat.dvd_iff_mod_eq_zero.not.mp (hspec.2.2.2 hm_lt); omega)
      have hr_strip : r ∣ stripPowK6 2 12 ((q - 1) / 2) := by
        rcases dvd_stripPowK6_of_prime_dvd_k6r (p := 2) hr 12 ((q - 1) / 2) hr_half with h2 | hs
        · have := Nat.le_of_dvd (by decide) h2; omega
        · exact hs
      have hmem_div : r ∈ oddPrimeDivsK6R (stripPowK6 2 12 ((q - 1) / 2)) :=
        mem_oddPrimeDivsK6R hr hr_odd hr_strip hm_odd (lt_of_le_of_lt hspec.2.1 hm_lt)
      have hdiv_all := List.all_eq_true.mp hce.2 r hmem_div
      simp only [hr7, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hdiv_all
      exact hdiv_all.2 (hmod hqq)
  have hq5_or : ¬ (q₅ ∣ A) ∨ ¬ (q₅ ∣ B) := by
    by_contra hboth
    push Not at hboth
    exact hq5_p.not_dvd_one (hcop ▸ Nat.dvd_gcd hboth.1 hboth.2)
  have hX_contra : ∀ (X : ℕ), 1 < X → X ∣ n → ¬ (P.p ∣ X) → ¬ (3 ∣ X) → ¬ (5 ∣ X) → ¬ (q₅ ∣ X) →
      (∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 509 → q ∈ ([q₃, q₄] : List ℕ) → q ≠ P.p → ¬ (q * q ∣ X)) →
      13021 ≤ X → (13 ≤ P.p → 510 * (P.p + 1) ≤ (P.p + 1) * X) → False := by
    intro X hX1 hXn hpX h3X h5X hq5X hnsq hX_ge5 hX_ge13
    have hprime_in : ∀ t : ℕ, t.Prime → t ∣ X → (t = q₃ ∨ t = q₄) ∧ t ≠ P.p := by
      intro t ht htX
      have htm : t ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ht, dvd_trans htX hXn, hn0⟩
      rw [hpf] at htm
      simp only [mem_insert, mem_singleton] at htm
      have htp : t ≠ P.p := fun heq ↦ hpX (heq ▸ htX)
      rcases htm with rfl | rfl | rfl | rfl | rfl
      · exact absurd htX h3X
      · exact absurd htX h5X
      · exact ⟨Or.inl rfl, htp⟩
      · exact ⟨Or.inr rfl, htp⟩
      · exact absurd htX hq5X
    rcases hp_mem with hp5 | hpq3 | hpq4
    · have hdiv : X ∣ q₃ * q₄ := dvd_pair_of_no_sq_dvd_k6r (by omega) hq3_p hq4_p
        (fun t ht htX ↦ (hprime_in t ht htX).1)
        (hnsq q₃ hq3_p (by omega) (by omega) (by simp) (by omega))
        (hnsq q₄ hq4_p (by omega) hq4_ub (by simp) (by omega))
      have hle : X ≤ q₃ * q₄ := Nat.le_of_dvd (by positivity) hdiv
      omega
    · have hdiv : X ∣ q₄ := dvd_single_of_no_sq_dvd_k6r (by omega) hq4_p
        (fun t ht htX ↦ by
          obtain ⟨h34', htp⟩ := hprime_in t ht htX
          rcases h34' with rfl | rfl
          · exact absurd hpq3.symm htp
          · rfl)
        (hnsq q₄ hq4_p (by omega) hq4_ub (by simp) (by omega))
      have hle : X ≤ 509 := le_trans (Nat.le_of_dvd hq4_p.pos hdiv) hq4_ub
      have hp13 : 13 ≤ P.p := by have := P.hp4; omega
      have hge := hX_ge13 hp13
      have hmul : (P.p + 1) * X ≤ (P.p + 1) * 509 := Nat.mul_le_mul_left _ hle
      omega
    · have hdiv : X ∣ q₃ := dvd_single_of_no_sq_dvd_k6r (by omega) hq3_p
        (fun t ht htX ↦ by
          obtain ⟨h34', htp⟩ := hprime_in t ht htX
          rcases h34' with rfl | rfl
          · rfl
          · exact absurd hpq4.symm htp)
        (hnsq q₃ hq3_p (by omega) (by omega) (by simp) (by omega))
      have hle : X ≤ 509 := le_trans (Nat.le_of_dvd hq3_p.pos hdiv) (by omega)
      have hp13 : 13 ≤ P.p := by have := P.hp4; omega
      have hge := hX_ge13 hp13
      have hmul : (P.p + 1) * X ≤ (P.p + 1) * 509 := Nat.mul_le_mul_left _ hle
      omega
  have hp7_ge : ∀ p : ℕ, 13 ≤ p → 13020 * (p + 1) + 2 ≤ p ^ 7 := by
    intro p hp13
    have hp2 : 169 ≤ p ^ 2 := by nlinarith
    have hp4 : 169 * 169 ≤ p ^ 4 := by nlinarith
    have hp6 : 169 * 169 * 169 ≤ p ^ 6 := by nlinarith
    have hp7 : p * (169 * 169 * 169) ≤ p ^ 7 := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left p hp6
    nlinarith
  have hp_ne9 : P.p ≠ 9 := fun h ↦ by have hp9 := P.hp_prime; rw [h] at hp9; exact absurd hp9 (by decide)
  rcases hq5_or with hq5A | hq5B
  · refine hX_contra A hA1 hAn hpA (fun h ↦ h3_ndvd (dvd_mul_of_dvd_left h B))
      (fun h ↦ h5_ndvd (dvd_mul_of_dvd_left h B)) hq5A hnsq_A ?_ ?_
    · by_cases hp_eq5 : P.p = 5
      · rw [hp_eq5, show 5 - 1 = 4 by decide] at hA
        have h5_pow : 78125 ≤ 5 ^ r :=
          le_trans (by decide : 78125 ≤ 5 ^ 7) (Nat.pow_le_pow_right (by decide) hr7)
        omega
      · have hp_ge13 : 13 ≤ P.p := by have := P.hp4; omega
        have hpr_ge : P.p ^ 7 ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr7
        have hgt := hp7_ge P.p hp_ge13
        have hmul : (P.p - 1) * A ≤ (P.p + 1) * A := Nat.mul_le_mul_right A (by omega)
        by_contra hlt
        have hA_le : A ≤ 13020 := by omega
        have hmul2 : (P.p + 1) * A ≤ 13020 * (P.p + 1) := by
          rw [mul_comm (P.p + 1) A]
          exact Nat.mul_le_mul_right (P.p + 1) hA_le
        omega
    · intro hp13
      have hpr_ge : P.p ^ 7 ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr7
      have hgt := hp7_ge P.p hp13
      have hmul : (P.p - 1) * A ≤ (P.p + 1) * A := Nat.mul_le_mul_right A (by omega)
      omega
  · refine hX_contra B hB1 hBn hpB (fun h ↦ h3_ndvd (dvd_mul_of_dvd_right h A))
      (fun h ↦ h5_ndvd (dvd_mul_of_dvd_right h A)) hq5B hnsq_B ?_ ?_
    · by_cases hp_eq5 : P.p = 5
      · rw [hp_eq5, show 5 + 1 = 6 by decide] at hB
        have h5_pow : 78125 ≤ 5 ^ r :=
          le_trans (by decide : 78125 ≤ 5 ^ 7) (Nat.pow_le_pow_right (by decide) hr7)
        omega
      · have hp_ge13 : 13 ≤ P.p := by have := P.hp4; omega
        have hpr_ge : P.p ^ 7 ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr7
        have hgt := hp7_ge P.p hp_ge13
        by_contra hlt
        have hB_le : B ≤ 13020 := by omega
        have hmul2 : (P.p + 1) * B ≤ 13020 * (P.p + 1) := by
          rw [mul_comm (P.p + 1) B]
          exact Nat.mul_le_mul_right (P.p + 1) hB_le
        omega
    · intro hp13
      have hpr_ge : P.p ^ 7 ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr7
      have hgt := hp7_ge P.p hp13
      omega

theorem regime1_euler_alpha_ge_five_contra_k6r {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_mem : P.p = 5 ∨ P.p = q₃ ∨ P.p = q₄)
    (hα5 : 5 ≤ P.α) : False := by
  obtain ⟨hchk35, hchk7⟩ :=
    pairs_checks_of_classification_k6r hodd hperf P hpf h53 h34 h45 hα5
  have hq4_ub : q₄ ≤ 509 := by
    unfold checkRGe7PairK6R at hchk7
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk7
    exact hchk7.1.2
  obtain ⟨r, A, B, hr_p, hr_odd, hr3, hA, hB, _, _, hA1, hB1, hcop, hAn, hBn, hpA, hpB⟩ :=
    exists_cyclotomic_factor_pair_k6r P hα5
  have := Nat.odd_iff.mp hr_odd
  rcases (by omega : r = 3 ∨ r = 5 ∨ 7 ≤ r) with rfl | rfl | hr7
  · exact regime1_r35_contra_k6r hodd hperf P hpf h53 h34 h45 hq4_ub hp_mem (Or.inl rfl)
      hA hB hcop hAn hBn hchk35
  · exact regime1_r35_contra_k6r hodd hperf P hpf h53 h34 h45 hq4_ub hp_mem (Or.inr rfl)
      hA hB hcop hAn hBn hchk35
  · exact regime1_rge7_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hr_p hr_odd hr7
      hA hB hA1 hB1 hcop hAn hBn hpA hpB hchk7

/-! ### Slice 2 — Régime 2 : `P.p = 5 ∧ P.α = 1` -/

@[expose] def hasKillerEdgeK6R (ps : List ℕ) (x : ℕ) : Bool :=
  ps.any fun r ↦
    if r != x then
      let m := stripPowK6 2 16 ((r - 1) / 2)
      (oddPrimeDivsK6R m).any fun d ↦
        3 ≤ d && powModK6 x d r == 1 &&
          (if d == 3 then smoothListK6 ps (1 + x + x * x)
           else if d == 5 then smoothListK6 ps (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
           else true)
    else false

@[expose] def hasKillerWitnessK6R (ps : List ℕ) (euler_p : ℕ) : Bool :=
  (ps.all fun r ↦ r < 2 ^ 17 && stripPowK6 2 16 ((r - 1) / 2) < 2 ^ 12) &&
  ps.any fun x ↦ x != euler_p && x ≤ 2400 && !hasKillerEdgeK6R ps x

private theorem stripPowK6_not_dvd_of_lt_k6r {p f x : ℕ} (hp : 2 ≤ p) (hx_pos : 0 < x)
    (hx_lt : x < 2 ^ f) : ¬ (p ∣ stripPowK6 p f x) :=
  (stripPowK6_spec hp f x hx_pos).2.2.2 hx_lt

private theorem not_dvd_stripPowK6_of_not_dvd_k6r {p f x t : ℕ} (hp : 2 ≤ p) (hx_pos : 0 < x)
    (ht : ¬ (t ∣ x)) : ¬ (t ∣ stripPowK6 p f x) :=
  fun h ↦ ht (dvd_trans h (stripPowK6_spec hp f x hx_pos).2.2.1)

private theorem stripListK6R_pos_lt_k6r :
    ∀ (ps : List ℕ) (x : ℕ), (∀ p ∈ ps, 2 ≤ p) → 0 < x → x < 2 ^ 45 →
      0 < stripListK6R ps x ∧ stripListK6R ps x < 2 ^ 45
  | [], x, _, hx_pos, hx_lt => ⟨hx_pos, hx_lt⟩
  | p :: t, x, hps, hx_pos, hx_lt => by
    simp only [stripListK6R, List.foldl_cons]
    have hp2 : 2 ≤ p := hps p List.mem_cons_self
    have hps_t : ∀ a ∈ t, 2 ≤ a := fun a ha ↦ hps a (List.mem_cons_of_mem p ha)
    have hspec := stripPowK6_spec hp2 45 x hx_pos
    split_ifs with hp1
    · exact stripListK6R_pos_lt_k6r t (stripPowK6 p 45 x) hps_t hspec.1
        (lt_of_le_of_lt hspec.2.1 hx_lt)
    · omega

private theorem stripListK6R_not_dvd_k6r :
    ∀ (ps : List ℕ) (x p : ℕ), (∀ a ∈ ps, 2 ≤ a) → p ∈ ps → 0 < x → x < 2 ^ 45 →
      ¬ (p ∣ stripListK6R ps x)
  | [], _, _, _, hp_mem, _, _ => by simp only [List.not_mem_nil] at hp_mem
  | a :: t, x, p, hps, hp_mem, hx_pos, hx_lt => by
    have ha2 : 2 ≤ a := hps a List.mem_cons_self
    have hps_t : ∀ b ∈ t, 2 ≤ b := fun b hb ↦ hps b (List.mem_cons_of_mem a hb)
    have hspec := stripPowK6_spec ha2 45 x hx_pos
    simp only [stripListK6R, List.foldl_cons, show 1 < a by omega, ↓reduceIte]
    simp only [List.mem_cons] at hp_mem
    rcases hp_mem with rfl | hp_t
    · have hnd := stripPowK6_not_dvd_of_lt_k6r ha2 hx_pos hx_lt
      exact fun hdvd ↦ hnd (dvd_trans hdvd (stripListK6R_dvd_k6r t (stripPowK6 p 45 x) hspec.1))
    · exact stripListK6R_not_dvd_k6r t (stripPowK6 a 45 x) p hps_t hp_t hspec.1
        (lt_of_le_of_lt hspec.2.1 hx_lt)

private theorem not_hasKillerEdgeK6R_contra {n q₃ q₄ q₅ x : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hx_mem : x ∈ ([3, 5, q₃, q₄, q₅] : List ℕ)) (hx_le : x ≤ 2400) (hx_ne_p : x ≠ P.p)
    (h_bounds : ∀ r ∈ ([3, 5, q₃, q₄, q₅] : List ℕ),
      r < 2 ^ 17 ∧ stripPowK6 2 16 ((r - 1) / 2) < 2 ^ 12)
    (h_no_edge : hasKillerEdgeK6R [3, 5, q₃, q₄, q₅] x = false) : False := by
  have hx_pf : x ∈ n.primeFactors := by
    rw [hpf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton, true_or, or_true]
  obtain ⟨hx_prime, hx_odd, _⟩ := odd_prime_mem_primeFactors_k6 hodd hx_pf
  obtain ⟨d, r, hd_prime, hd_odd, _, hr_pf, hr_ne_x, h2d, hpow, hσ_dvd⟩ :=
    non_euler_has_killer_successor_k6 hodd hperf P hx_pf hx_ne_p
  have hd3 : 3 ≤ d := by
    have := hd_prime.two_le
    have := Nat.odd_iff.mp hd_odd
    omega
  have hr_mem : r ∈ ([3, 5, q₃, q₄, q₅] : List ℕ) := by
    rw [hpf] at hr_pf
    simp only [mem_insert, mem_singleton] at hr_pf
    rcases hr_pf with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  have hr_lt : r < 2 ^ 17 := (h_bounds r hr_mem).1
  have hm_lt : stripPowK6 2 16 ((r - 1) / 2) < 2 ^ 12 := (h_bounds r hr_mem).2
  have h2d_le : 2 * d ≤ r - 1 := Nat.le_of_dvd (by
    obtain ⟨_, hr_odd, _⟩ := odd_prime_mem_primeFactors_k6 hodd hr_pf
    have := Nat.odd_iff.mp hr_odd
    omega) h2d
  have hhalf_pos : 0 < (r - 1) / 2 := by omega
  have hhalf_lt : (r - 1) / 2 < 2 ^ 16 := by omega
  have hspec := stripPowK6_spec (p := 2) (by decide) 16 ((r - 1) / 2) hhalf_pos
  have hm_odd : Odd (stripPowK6 2 16 ((r - 1) / 2)) :=
    Nat.odd_iff.mpr (by have := Nat.dvd_iff_mod_eq_zero.not.mp (hspec.2.2.2 hhalf_lt); omega)
  have hd_half : d ∣ (r - 1) / 2 := by
    rcases h2d with ⟨k, hk⟩
    exact ⟨k, by rw [hk, mul_assoc, Nat.mul_div_right _ (by decide)]⟩
  have hd_m : d ∣ stripPowK6 2 16 ((r - 1) / 2) := by
    rcases dvd_stripPowK6_of_prime_dvd_k6r (p := 2) hd_prime 16 ((r - 1) / 2) hd_half with h2 | hs
    · have := Nat.le_of_dvd (by decide) h2; omega
    · exact hs
  have hd_in_divs : d ∈ oddPrimeDivsK6R (stripPowK6 2 16 ((r - 1) / 2)) :=
    mem_oddPrimeDivsK6R hd_prime hd_odd hd_m hm_odd hm_lt
  have hd_lt32 : d < 2 ^ 32 := by
    have := Nat.le_of_dvd hspec.1 hd_m
    omega
  have hpow_k6 : powModK6 x d r = 1 := by
    rw [powModK6_eq hd_lt32, hpow]
  have hfalse_r :
      (if r != x then
        (oddPrimeDivsK6R (stripPowK6 2 16 ((r - 1) / 2))).any fun d ↦
          3 ≤ d && powModK6 x d r == 1 &&
            (if d == 3 then smoothListK6 [3, 5, q₃, q₄, q₅] (1 + x + x * x)
             else if d == 5 then smoothListK6 [3, 5, q₃, q₄, q₅] (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
             else true)
      else false) = false := by
    unfold hasKillerEdgeK6R at h_no_edge
    rw [List.any_eq_false] at h_no_edge
    exact Bool.eq_false_iff.mpr fun ht ↦ h_no_edge r hr_mem (by simpa using ht)
  have hr_ne_bool : (r != x) = true := bne_iff_ne.mpr hr_ne_x
  simp only [hr_ne_bool, ↓reduceIte] at hfalse_r
  rw [List.any_eq_false] at hfalse_r
  have hfalse_d := hfalse_r d hd_in_divs
  have hcond_d : (3 ≤ d && powModK6 x d r == 1) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hd3, hpow_k6⟩
  have hps2 : ∀ a ∈ ([3, 5, q₃, q₄, q₅] : List ℕ), 2 ≤ a := fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega
  have hbranch_false :
      (if d == 3 then smoothListK6 [3, 5, q₃, q₄, q₅] (1 + x + x * x)
       else if d == 5 then smoothListK6 [3, 5, q₃, q₄, q₅] (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
       else true) = false := by
    by_contra htrue
    have hbt : _ = true := Bool.eq_true_of_not_eq_false htrue
    apply hfalse_d
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hbt' : (if d = 3 then smoothListK6 [3, 5, q₃, q₄, q₅] (1 + x + x * x)
        else if d = 5 then smoothListK6 [3, 5, q₃, q₄, q₅] (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
        else true) = true := by
      simpa only [beq_iff_eq] using hbt
    exact ⟨⟨hd3, hpow_k6⟩, hbt'⟩
  split_ifs at hbranch_false with hd3eq hd5eq
  · simp only [beq_iff_eq] at hd3eq
    subst hd3eq
    have hσ2 : σ 1 (x ^ (3 - 1)) = 1 + x + x * x := by
      rw [show (3 : ℕ) - 1 = 2 by decide, sigma_one_pow_two_k6 hx_prime]
      ring
    have hodd_sum : Odd (1 + x + x * x) := by
      rcases hx_odd with ⟨k, hk⟩
      exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
    have hlt45 : 1 + x + x * x < 2 ^ 45 := by
      have hx2 : x * x ≤ 2400 * 2400 := Nat.mul_le_mul hx_le hx_le
      have : 1 + 2400 + 2400 * 2400 < 2 ^ 45 := by decide
      omega
    have hsm := smoothListK6_eq_true_of_primes_mem hps2 (1 + x + x * x) (by omega) hlt45
      fun t ht htd ↦ by
        have ht_odd : Odd t := odd_of_dvd_odd_k6 hodd_sum htd
        have ht_σ : t ∣ σ 1 (x ^ (3 - 1)) := hσ2 ▸ htd
        have ht_pf := (sigma_even_exp_factors_in_n_k6 hperf hx_pf hσ_dvd ht ht_odd ht_σ).1
        rw [hpf] at ht_pf
        simp only [mem_insert, mem_singleton] at ht_pf
        rcases ht_pf with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
    rw [hsm] at hbranch_false
    contradiction
  · simp only [beq_iff_eq] at hd5eq
    subst hd5eq
    have hσ4 : σ 1 (x ^ (5 - 1)) = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
      rw [show (5 : ℕ) - 1 = 4 by decide, sigma_one_pow_four_k6 hx_prime]
    have hodd_sum : Odd (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := by
      rcases hx_odd with ⟨k, hk⟩
      exact ⟨8 * k ^ 4 + 20 * k ^ 3 + 20 * k ^ 2 + 10 * k + 2, by rw [hk]; ring⟩
    have hlt45 : 1 + x + x ^ 2 + x ^ 3 + x ^ 4 < 2 ^ 45 := by
      have hx2 : x ^ 2 ≤ 2400 ^ 2 := Nat.pow_le_pow_left hx_le 2
      have hx3 : x ^ 3 ≤ 2400 ^ 3 := Nat.pow_le_pow_left hx_le 3
      have hx4 : x ^ 4 ≤ 2400 ^ 4 := Nat.pow_le_pow_left hx_le 4
      have : 1 + 2400 + 2400 ^ 2 + 2400 ^ 3 + 2400 ^ 4 < 2 ^ 45 := by decide
      omega
    have hsm := smoothListK6_eq_true_of_primes_mem hps2 (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
      (by omega) hlt45 fun t ht htd ↦ by
        have ht_odd : Odd t := odd_of_dvd_odd_k6 hodd_sum htd
        have ht_σ : t ∣ σ 1 (x ^ (5 - 1)) := hσ4 ▸ htd
        have ht_pf := (sigma_even_exp_factors_in_n_k6 hperf hx_pf hσ_dvd ht ht_odd ht_σ).1
        rw [hpf] at ht_pf
        simp only [mem_insert, mem_singleton] at ht_pf
        rcases ht_pf with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
    rw [hsm] at hbranch_false
    contradiction

private theorem hasKillerWitnessK6R_contra {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hw : hasKillerWitnessK6R [3, 5, q₃, q₄, q₅] P.p = true) : False := by
  unfold hasKillerWitnessK6R at hw
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, Bool.not_eq_true'] at hw
  obtain ⟨h_bounds, x, hx_mem, ⟨⟨hx_ne, hx_le⟩, hno⟩⟩ := hw
  exact not_hasKillerEdgeK6R_contra hodd hperf P hpf h53 h34 h45 hx_mem hx_le hx_ne
    (fun r hr ↦ by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h_bounds r hr) hno

private theorem sigma_prime_pow_pos_k6r {q e : ℕ} (hq : q.Prime) : 0 < σ 1 (q ^ e) :=
  lt_of_lt_of_le (pow_pos hq.pos e) (self_le_sigma_one_k6 (pow_pos hq.pos e))

private theorem factorization_two_mul_odd_k6r {n r : ℕ} (hn0 : n ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2) :
    (2 * n).factorization r = n.factorization r := by
  rw [Nat.factorization_mul (by decide) hn0, FunLike.coe_add, Pi.add_apply]
  have h2r : (2 : ℕ).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h ↦
      hr2 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp h)
  rw [h2r, zero_add]

private theorem factorization_five_primes_sigma_k6r {n q₃ q₄ q₅ r : ℕ}
    (hperf : Nat.Perfect n) (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hr : r.Prime) (hr2 : r ≠ 2) :
    n.factorization r =
      (σ 1 (3 ^ n.factorization 3)).factorization r +
      (σ 1 (5 ^ n.factorization 5)).factorization r +
      (σ 1 (q₃ ^ n.factorization q₃)).factorization r +
      (σ 1 (q₄ ^ n.factorization q₄)).factorization r +
      (σ 1 (q₅ ^ n.factorization q₅)).factorization r := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h3_m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq5_m : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hq3_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq3_m
  have hq4_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq4_m
  have hq5_p : q₅.Prime := Nat.prime_of_mem_primeFactors hq5_m
  have hpos3 := (sigma_prime_pow_pos_k6r (e := n.factorization 3) hp3).ne'
  have hpos5 := (sigma_prime_pow_pos_k6r (e := n.factorization 5) hp5).ne'
  have hposq3 := (sigma_prime_pow_pos_k6r (e := n.factorization q₃) hq3_p).ne'
  have hposq4 := (sigma_prime_pow_pos_k6r (e := n.factorization q₄) hq4_p).ne'
  have hposq5 := (sigma_prime_pow_pos_k6r (e := n.factorization q₅) hq5_p).ne'
  have h2n_eq : 2 * n =
      σ 1 (3 ^ n.factorization 3) * σ 1 (5 ^ n.factorization 5) *
        σ 1 (q₃ ^ n.factorization q₃) * σ 1 (q₄ ^ n.factorization q₄) *
        σ 1 (q₅ ^ n.factorization q₅) := by
    rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0, hpf,
      prod_five_of_lt_k6 (by decide : 3 < 5) h53 h34 h45]
  rw [← factorization_two_mul_odd_k6r hn0 hr hr2, h2n_eq]
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hpos3 hpos5) hposq3) hposq4) hposq5,
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero hpos3 hpos5) hposq3) hposq4,
    Nat.factorization_mul (mul_ne_zero hpos3 hpos5) hposq3,
    Nat.factorization_mul hpos3 hpos5]
  simp only [FunLike.coe_add, Pi.add_apply]

private theorem not_three_dvd_sigma_self_pow_k6r (e : ℕ) : ¬ (3 ∣ σ 1 (3 ^ e)) := by
  intro h3
  have hgeom := sigma_one_prime_pow_geom_eq (by decide : Nat.Prime 3) e
  have h1 : 1 + 2 * σ 1 (3 ^ e) = 3 ^ (e + 1) := by simpa only [show (3 : ℕ) - 1 = 2 by decide] using hgeom
  have h3_pow : 3 ∣ 3 ^ (e + 1) := dvd_pow_self 3 (by omega)
  have h3_1 : 3 ∣ 1 := by
    rcases h3 with ⟨k, hk⟩
    rcases h3_pow with ⟨m, hm⟩
    exact ⟨m - 2 * k, by omega⟩
  exact absurd h3_1 (by decide)

private theorem geom_sum_mod_eq_of_mod_one_k6r {x d : ℕ} (hx : x % d = 1) :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, x ^ i) % d = m % d
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, geom_sum_mod_eq_of_mod_one_k6r hx m,
      Nat.pow_mod, hx, one_pow, ← Nat.add_mod]

private theorem three_dvd_exp_of_three_dvd_sigma_k6r {q e : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (h3 : 3 ∣ σ 1 (q ^ e)) : 3 ∣ e + 1 := by
  rw [sigma_one_prime_pow hq] at h3
  have hmod := geom_sum_mod_eq_of_mod_one_k6r hq3 (e + 1)
  exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h3)

private theorem mod_three_eq_one_of_three_dvd_sigma_even_k6r {q e : ℕ} (hq : q.Prime)
    (hq3 : q ≠ 3) (he : Even e) (h3 : 3 ∣ σ 1 (q ^ e)) : q % 3 = 1 := by
  have hmod0 : q % 3 ≠ 0 := fun h0 ↦
    hq3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hlt : q % 3 < 3 := Nat.mod_lt q (by decide)
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h1 | h2
  · exact h1
  · exfalso
    have hgeom := sigma_one_prime_pow_geom_eq hq e
    have hsub : q ^ (e + 1) % 3 = 1 := by
      have hd : 3 ∣ q ^ (e + 1) - 1 := by
        have hsub_eq : q ^ (e + 1) - 1 = (q - 1) * σ 1 (q ^ e) := by omega
        rw [hsub_eq]
        exact dvd_mul_of_dvd_right h3 (q - 1)
      have h1 : 1 ≤ q ^ (e + 1) := Nat.one_le_pow _ q hq.pos
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    rcases he with ⟨k, hk⟩
    have hpow2 : (q ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, h2]
    have hpow2k : (q ^ (2 * k)) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod, hpow2, one_pow]
      decide
    have hpow_eq : q ^ (e + 1) % 3 = 2 := by
      rw [hk, ← two_mul, pow_succ, Nat.mul_mod, hpow2k, h2]
    omega

private theorem mem_primeFactors_of_dvd_two_mul_k6r {n a t : ℕ} (hperf : Nat.Perfect n)
    (ha_odd : Odd a) (ha_dvd : a ∣ 2 * n) (ht : t.Prime) (hta : t ∣ a) :
    t ∈ n.primeFactors := by
  have ht_odd : Odd t := odd_of_dvd_odd_k6 ha_odd hta
  have ht_2n : t ∣ 2 * n := dvd_trans hta ha_dvd
  have ht_n : t ∣ n := ht_odd.coprime_two_right.dvd_of_dvd_mul_left ht_2n
  exact Nat.mem_primeFactors.mpr ⟨ht, ht_n, hperf.2.ne'⟩

@[expose] def checkRegime2aQCheckK6R (q₃ q₄ q m5Opt : ℕ) : Bool :=
  let ps := [3, 5, q₃, q₄]
  let phi3 := 1 + q + q * q
  let rem := stripListK6R ps phi3
  if rem == 1 then
    (0 < m5Opt) &&
    ((List.range (m5Opt + 1)).drop (q₄ + 1)).all fun q₅ ↦
      if isPrimeK6 q₅ then hasKillerWitnessK6R [3, 5, q₃, q₄, q₅] 5 else true
  else if isPrimeK6 rem then
    rem ≤ q₄ || hasKillerWitnessK6R [3, 5, q₃, q₄, rem] 5
  else
    ((List.range (q₄ + 1)).drop 2).any fun d ↦ rem % d == 0

@[expose] def checkRegime2aPairK6R (q₃ q₄ m5Opt : ℕ) : Bool :=
  if !(10 * (q₃ - 1) * (q₄ - 1) * (q₄ + 1) < 9 * q₃ * q₄ * (q₄ + 2)) then true
  else
    [q₃, q₄].all fun q ↦
      if q % 3 == 1 then checkRegime2aQCheckK6R q₃ q₄ q m5Opt else true

private theorem checkRegime2a_q11_u_k6r :
    unboundedPairsQ11K6.all (fun p ↦ checkRegime2aPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime2a_q11_b_k6r :
    boundedPairsQ11K6.all (fun p ↦ checkRegime2aPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime2a_q13_u_k6r :
    unboundedPairsQ13K6.all (fun p ↦ checkRegime2aPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime2a_q13_b_k6r :
    boundedPairsQ13K6.all (fun p ↦ checkRegime2aPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime2a_ge17_u1_k6r :
    (unboundedPairsGe17K6.take 25).all (fun p ↦ checkRegime2aPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime2a_ge17_u2_k6r :
    ((unboundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRegime2aPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime2a_ge17_u3_k6r :
    (unboundedPairsGe17K6.drop 50).all (fun p ↦ checkRegime2aPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime2a_ge17_b1_k6r :
    (boundedPairsGe17K6.take 25).all (fun p ↦ checkRegime2aPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime2a_ge17_b2_k6r :
    ((boundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRegime2aPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime2a_ge17_b3_k6r :
    ((boundedPairsGe17K6.drop 50).take 25).all (fun p ↦ checkRegime2aPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime2a_ge17_b4_k6r :
    (boundedPairsGe17K6.drop 75).all (fun p ↦ checkRegime2aPairK6R p.1 p.2.1 p.2.2) = true := by decide

private theorem abundancy_ten_nine_lt_of_v5_one_k6r {n q₃ q₄ q₅ : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_eq : P.p = 5) (hα1 : P.α = 1) :
    10 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1) < 9 * q₃ * q₄ * q₅ := by
  have hspec := odd_perfect_factorization_spec_k6 hperf P
  have h5_mem : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hn5 : n.factorization 5 = 1 := by rw [← hp_eq, hspec.1.2.1, hα1]
  have hne : (n.primeFactors.erase 5).Nonempty := ⟨q₅, mem_erase.mpr ⟨by omega, by rw [hpf]; simp⟩⟩
  have hab := abundancy_upper_bound_exact_one_k6 hperf h5_mem hne
  have herase : n.primeFactors.erase 5 = {3, q₃, q₄, q₅} := by
    rw [hpf]
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    omega
  rw [herase, prod_four_of_lt_k6 (by omega : 3 < q₃) h34 h45,
    prod_four_of_lt_k6 (by omega : 3 < q₃) h34 h45, hn5, sigma_one_pow_one_k6 (by decide : Nat.Prime 5),
    pow_one] at hab
  have hmul : 2 * (10 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) < 2 * (9 * q₃ * q₄ * q₅) := by
    calc
      2 * (10 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1))
        = 2 * 5 * ((3 - 1) * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) := by ring
      _ < (1 + 5) * (3 * q₃ * q₄ * q₅) := hab
      _ = 2 * (9 * q₃ * q₄ * q₅) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem abundancy_pair_step_lt_k6r {A B q₃ q₄ q₅ : ℕ}
    (hq4_lt : q₄ + 2 ≤ q₅) (hab : A * (q₃ - 1) * (q₄ - 1) * (q₅ - 1) < B * q₃ * q₄ * q₅) :
    A * (q₃ - 1) * (q₄ - 1) * (q₄ + 1) < B * q₃ * q₄ * (q₄ + 2) := by
  have hmono : q₅ * (q₄ + 1) ≤ (q₅ - 1) * (q₄ + 2) := by
    have hq4_ge1 : 1 ≤ q₄ + 1 := by omega
    zify [show 1 ≤ q₅ by omega]
    nlinarith
  have hmul : (A * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * q₅ < (B * q₃ * q₄ * (q₄ + 2)) * q₅ := by
    calc
      (A * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * q₅
        = (A * (q₃ - 1) * (q₄ - 1)) * (q₅ * (q₄ + 1)) := by ring
      _ ≤ (A * (q₃ - 1) * (q₄ - 1)) * ((q₅ - 1) * (q₄ + 2)) := Nat.mul_le_mul_left _ hmono
      _ = (A * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) * (q₄ + 2) := by ring
      _ < (B * q₃ * q₄ * q₅) * (q₄ + 2) := Nat.mul_lt_mul_of_pos_right hab (by omega)
      _ = (B * q₃ * q₄ * (q₄ + 2)) * q₅ := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem regime2a_subcase_contra_k6r {n q₃ q₄ q₅ q m5Opt : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_eq : P.p = 5) (hα1 : P.α = 1)
    (hq_mem : q = q₃ ∨ q = q₄) (h3_dvd : 3 ∣ σ 1 (q ^ n.factorization q))
    (hm5_ok : m5Opt = 0 ∨ (0 < m5Opt ∧ q₅ ≤ m5Opt))
    (hchk : checkRegime2aPairK6R q₃ q₄ m5Opt = true) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hq3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq5_m : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  obtain ⟨hq3_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq3_m
  obtain ⟨hq4_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq4_m
  obtain ⟨hq5_p, hq5_odd, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq5_m
  have hq45_step : q₄ + 2 ≤ q₅ := by
    have h4o := (odd_prime_mem_primeFactors_k6 hodd hq4_m).2.1
    have := Nat.odd_iff.mp h4o
    have := Nat.odd_iff.mp hq5_odd
    omega
  have hab10 := abundancy_ten_nine_lt_of_v5_one_k6r hperf P hpf h53 h34 h45 hp_eq hα1
  have hstep := abundancy_pair_step_lt_k6r hq45_step hab10
  have hq4_ub : q₄ ≤ 509 := by
    by_contra hgt
    have h4_ge : 510 ≤ q₄ := by omega
    have h3_ge : 11 ≤ q₃ := by
      have h3o := (odd_prime_mem_primeFactors_k6 hodd hq3_m).2.1
      have := Nat.odd_iff.mp h3o
      have hne7 : q₃ ≠ 7 := fun h7 ↦ by
        have h3m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp
        have h5m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp
        have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors h3m) (Nat.dvd_of_mem_primeFactors h5m)
        exact sylvester_not_dvd_105 n hodd hperf
          ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (h7 ▸ Nat.dvd_of_mem_primeFactors hq3_m))
      have hne9 : q₃ ≠ 9 := fun h9 ↦ by rw [h9] at hq3_p; exact absurd hq3_p (by decide)
      omega
    have h11_le : 10 * q₃ ≤ 11 * (q₃ - 1) := by omega
    have hmono : (10 * (11 - 1) * (q₄ - 1) * (q₄ + 1)) * (q₃ * q₄) ≤
        (10 * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * (11 * q₄) := by
      calc
        (10 * (11 - 1) * (q₄ - 1) * (q₄ + 1)) * (q₃ * q₄)
          = (10 * q₃) * (10 * (q₄ - 1) * (q₄ + 1) * q₄) := by ring
        _ ≤ (11 * (q₃ - 1)) * (10 * (q₄ - 1) * (q₄ + 1) * q₄) :=
            Nat.mul_le_mul_right _ h11_le
        _ = (10 * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * (11 * q₄) := by ring
    have hcontra : (10 * 10 * (q₄ - 1) * (q₄ + 1)) * (q₃ * q₄) <
        (9 * 11 * q₄ * (q₄ + 2)) * (q₃ * q₄) := by
      calc
        (10 * 10 * (q₄ - 1) * (q₄ + 1)) * (q₃ * q₄)
          ≤ (10 * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * (11 * q₄) := hmono
        _ < (9 * q₃ * q₄ * (q₄ + 2)) * (11 * q₄) := Nat.mul_lt_mul_of_pos_right hstep (by omega)
        _ = (9 * 11 * q₄ * (q₄ + 2)) * (q₃ * q₄) := by ring
    have hlt_q4 := Nat.lt_of_mul_lt_mul_right hcontra
    zify [show 1 ≤ q₄ by omega] at hlt_q4
    nlinarith
  have hq_pf : q ∈ n.primeFactors := by rcases hq_mem with rfl | rfl <;> assumption
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_ne5 : q ≠ P.p := by rcases hq_mem with rfl | rfl <;> omega
  have hq_even : Even (n.factorization q) :=
    ((odd_perfect_factorization_spec_k6 hperf P).2.1 q hq_pf hq_ne5).1
  have hq3_mod : q % 3 = 1 :=
    mod_three_eq_one_of_three_dvd_sigma_even_k6r hq_prime (by rcases hq_mem with rfl | rfl <;> omega)
      hq_even h3_dvd
  have hq_chk : checkRegime2aQCheckK6R q₃ q₄ q m5Opt = true := by
    have hchk' : ([q₃, q₄].all fun q ↦
        if q % 3 == 1 then checkRegime2aQCheckK6R q₃ q₄ q m5Opt else true) = true := by
      unfold checkRegime2aPairK6R at hchk
      simpa only [hstep, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hchk
    rw [List.all_eq_true] at hchk'
    have hq_in : q ∈ ([q₃, q₄] : List ℕ) := by rcases hq_mem with rfl | rfl <;> simp
    have hitem := hchk' q hq_in
    simpa only [hq3_mod, beq_self_eq_true, ↓reduceIte] using hitem
  have h3_exp : 3 ∣ n.factorization q + 1 := three_dvd_exp_of_three_dvd_sigma_k6r hq_prime hq3_mod h3_dvd
  have hσ2_dvd : σ 1 (q ^ 2) ∣ σ 1 (q ^ n.factorization q) := by
    simpa only [show (3 : ℕ) - 1 = 2 by decide] using
      sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 3) hq_prime (by decide) h3_exp
  have hσ_dvd_2n : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
    exact Finset.dvd_prod_of_mem _ hq_pf
  have hphi3_eq : 1 + q + q * q = σ 1 (q ^ 2) := by
    rw [sigma_one_pow_two_k6 hq_prime]; ring
  have hphi3_2n : 1 + q + q * q ∣ 2 * n := hphi3_eq ▸ dvd_trans hσ2_dvd hσ_dvd_2n
  have hphi3_odd : Odd (1 + q + q * q) := by
    have hqo := (odd_prime_mem_primeFactors_k6 hodd hq_pf).2.1
    rcases hqo with ⟨k, hk⟩
    exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
  have hphi3_pos : 0 < 1 + q + q * q := by omega
  have hphi3_lt : 1 + q + q * q < 2 ^ 45 := by
    have hq_le : q ≤ 509 := by rcases hq_mem with rfl | rfl <;> omega
    have hqq : q * q ≤ 509 * 509 := Nat.mul_le_mul hq_le hq_le
    have : 1 + 509 + 509 * 509 < 2 ^ 45 := by decide
    omega
  have hps2 : ∀ a ∈ ([3, 5, q₃, q₄] : List ℕ), 2 ≤ a := fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> omega
  set rem := stripListK6R [3, 5, q₃, q₄] (1 + q + q * q)
  have hrem_pos_lt := stripListK6R_pos_lt_k6r [3, 5, q₃, q₄] (1 + q + q * q) hps2 hphi3_pos hphi3_lt
  have hrem_dvd_phi : rem ∣ 1 + q + q * q := stripListK6R_dvd_k6r _ _ hphi3_pos
  have hrem_odd : Odd rem := odd_of_dvd_odd_k6 hphi3_odd hrem_dvd_phi
  have hrem_dvd_2n : rem ∣ 2 * n := dvd_trans hrem_dvd_phi hphi3_2n
  have hrem_prime_eq_q5 : ∀ t : ℕ, t.Prime → t ∣ rem → t = q₅ := by
    intro t ht htr
    have ht_pf := mem_primeFactors_of_dvd_two_mul_k6r hperf hrem_odd hrem_dvd_2n ht htr
    have hnd : ∀ p ∈ ([3, 5, q₃, q₄] : List ℕ), ¬ (p ∣ rem) := fun p hp ↦
      stripListK6R_not_dvd_k6r [3, 5, q₃, q₄] (1 + q + q * q) p hps2 hp hphi3_pos hphi3_lt
    rw [hpf] at ht_pf
    simp only [mem_insert, mem_singleton] at ht_pf
    rcases ht_pf with h | h | h | h | h
    · exact absurd (h ▸ htr) (hnd 3 (by simp))
    · exact absurd (h ▸ htr) (hnd 5 (by simp))
    · exact absurd (h ▸ htr) (hnd q₃ (by simp))
    · exact absurd (h ▸ htr) (hnd q₄ (by simp))
    · exact h
  unfold checkRegime2aQCheckK6R at hq_chk
  dsimp only at hq_chk
  change (if rem == 1 then
      (0 < m5Opt) &&
      ((List.range (m5Opt + 1)).drop (q₄ + 1)).all (fun q₅ ↦
        if isPrimeK6 q₅ then hasKillerWitnessK6R [3, 5, q₃, q₄, q₅] 5 else true)
    else if isPrimeK6 rem then
      rem ≤ q₄ || hasKillerWitnessK6R [3, 5, q₃, q₄, rem] 5
    else
      ((List.range (q₄ + 1)).drop 2).any (fun d ↦ rem % d == 0)) = true at hq_chk
  split_ifs at hq_chk with hrem1 hrem_p
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq_chk
    rcases hm5_ok with hm0 | ⟨_, hq5_le⟩
    · omega
    · have hitem := hq_chk.2 q₅ (by
        rw [List.mem_iff_getElem]
        refine ⟨q₅ - (q₄ + 1), by simp [List.length_drop]; omega, by simp [List.getElem_drop]; omega⟩)
      have hq5_bool : isPrimeK6 q₅ = true := (isPrimeK6_sound q₅).mpr hq5_p
      simp only [hq5_bool, ↓reduceIte] at hitem
      exact hasKillerWitnessK6R_contra hodd hperf P hpf h53 h34 h45 (hp_eq ▸ hitem)
  · have hrem_prime : rem.Prime := (isPrimeK6_sound rem).mp hrem_p
    have hrem_eq : rem = q₅ := hrem_prime_eq_q5 rem hrem_prime dvd_rfl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq_chk
    rcases hq_chk with hle | hw
    · omega
    · have hw' : hasKillerWitnessK6R [3, 5, q₃, q₄, q₅] P.p = true := by
        rw [hp_eq, ← hrem_eq]
        exact hw
      exact hasKillerWitnessK6R_contra hodd hperf P hpf h53 h34 h45 hw'
  · rw [List.any_eq_true] at hq_chk
    obtain ⟨d, hd_mem, hd_div⟩ := hq_chk
    simp only [beq_iff_eq] at hd_div
    have hd_bounds : 2 ≤ d ∧ d ≤ q₄ := by
      rw [List.mem_iff_getElem] at hd_mem
      obtain ⟨i, hi_len, hi_eq⟩ := hd_mem
      simp only [List.length_drop, List.length_range] at hi_len
      simp only [List.getElem_drop, List.getElem_range] at hi_eq
      omega
    set t : ℕ := d.minFac
    have ht_p : t.Prime := Nat.minFac_prime (by omega)
    have htd : t ∣ d := Nat.minFac_dvd d
    have ht_rem : t ∣ rem := dvd_trans htd (Nat.dvd_of_mod_eq_zero hd_div)
    have ht_eq : t = q₅ := hrem_prime_eq_q5 t ht_p ht_rem
    have ht_le : t ≤ d := Nat.minFac_le (by omega)
    omega

@[expose] def checkRegime2bRangeK6R (q₄ lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    !(isPrimeK6 lo && lo % 3 == 1 && smoothListK6 [3, 5, 13, q₄] (1 + lo + lo * lo)) &&
      checkRegime2bRangeK6R q₄ (lo + 1) k

private theorem checkRegime2bRangeK6R_spec (q₄ : ℕ) :
    ∀ lo k q₅ : ℕ, checkRegime2bRangeK6R q₄ lo k = true → lo ≤ q₅ → q₅ < lo + k →
      !(isPrimeK6 q₅ && q₅ % 3 == 1 && smoothListK6 [3, 5, 13, q₄] (1 + q₅ + q₅ * q₅)) = true
  | _, 0, _, _, hlo, hlt => by omega
  | lo, k + 1, q₅, hchk, hlo, hlt => by
    simp only [checkRegime2bRangeK6R, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact hchk.1
    · exact checkRegime2bRangeK6R_spec q₄ (lo + 1) k q₅ hchk.2 (by omega) (by omega)

private theorem checkRegime2b_17_1_k6r : checkRegime2bRangeK6R 17 19 135 = true := by decide
private theorem checkRegime2b_17_2_k6r : checkRegime2bRangeK6R 17 154 135 = true := by decide
private theorem checkRegime2b_17_3_k6r : checkRegime2bRangeK6R 17 289 125 = true := by decide
private theorem checkRegime2b_19_1_k6r : checkRegime2bRangeK6R 19 21 120 = true := by decide
private theorem checkRegime2b_19_2_k6r : checkRegime2bRangeK6R 19 141 110 = true := by decide
private theorem checkRegime2b_23_k6r : checkRegime2bRangeK6R 23 25 90 = true := by decide
private theorem checkRegime2b_29_k6r : checkRegime2bRangeK6R 29 31 20 = true := by decide
private theorem checkRegime2b_31_k6r : checkRegime2bRangeK6R 31 33 5 = true := by decide

private theorem regime2b_subcase_contra_k6r {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_eq : P.p = 5) (hα1 : P.α = 1)
    (hnd3_q3 : ¬ (3 ∣ σ 1 (q₃ ^ n.factorization q₃)))
    (hnd3_q4 : ¬ (3 ∣ σ 1 (q₄ ^ n.factorization q₄))) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h3_m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq5_m : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  obtain ⟨hq3_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq3_m
  obtain ⟨hq4_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq4_m
  obtain ⟨hq5_p, hq5_odd, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq5_m
  have hspec := odd_perfect_factorization_spec_k6 hperf P
  have h3_even : Even (n.factorization 3) ∧ 2 ≤ n.factorization 3 := hspec.2.1 3 h3_m (by omega)
  have h5_exp : n.factorization 5 = 1 := by rw [← hp_eq, hspec.1.2.1, hα1]
  have hq5_even : Even (n.factorization q₅) := (hspec.2.1 q₅ hq5_m (by omega)).1
  have hf_sum := factorization_five_primes_sigma_k6r hperf hpf h53 h34 h45 hp3 (by decide)
  have hf3 : (σ 1 (3 ^ n.factorization 3)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_three_dvd_sigma_self_pow_k6r _)
  have hf5 : (σ 1 (5 ^ n.factorization 5)).factorization 3 = 1 := by
    rw [h5_exp, sigma_one_pow_one_k6 hp5]
    have h6 : (1 + 5 : ℕ) = 3 * 2 := by decide
    rw [h6, Nat.factorization_mul (by decide) (by decide), FunLike.coe_add, Pi.add_apply,
      hp3.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 2))]
  have hfq3 : (σ 1 (q₃ ^ n.factorization q₃)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnd3_q3
  have hfq4 : (σ 1 (q₄ ^ n.factorization q₄)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnd3_q4
  have hfq5_eq : n.factorization 3 = (σ 1 (q₅ ^ n.factorization q₅)).factorization 3 + 1 := by
    omega
  have h3_dvd_q5 : 3 ∣ σ 1 (q₅ ^ n.factorization q₅) :=
    Nat.dvd_of_factorization_pos (by omega)
  have hq5_mod3 : q₅ % 3 = 1 :=
    mod_three_eq_one_of_three_dvd_sigma_even_k6r hq5_p (by omega) hq5_even h3_dvd_q5
  by_cases hv3_ge4 : 4 ≤ n.factorization 3
  · have h27_dvd : 27 ∣ σ 1 (q₅ ^ n.factorization q₅) := by
      have h3_le : 3 ≤ (σ 1 (q₅ ^ n.factorization q₅)).factorization 3 := by omega
      have hpow : (3 : ℕ) ^ 3 ∣ σ 1 (q₅ ^ n.factorization q₅) :=
        dvd_trans (Nat.pow_dvd_pow 3 h3_le) (Nat.ordProj_dvd _ 3)
      simpa only [show (3 : ℕ) ^ 3 = 27 by decide] using hpow
    exact cyclotomic_three_chain_contra_k6 hodd hperf hpf h53 h34 h45 hq5_m (by omega) (by omega)
      hq5_mod3 h27_dvd
  · have hv3_eq2 : n.factorization 3 = 2 := by
      rcases h3_even.1 with ⟨k, hk⟩
      omega
    have h13_dvd_n : 13 ∣ n := by
      have hσ_dvd : σ 1 (3 ^ n.factorization 3) ∣ 2 * n := by
        rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
        exact Finset.dvd_prod_of_mem _ h3_m
      rw [hv3_eq2, sigma_one_pow_two_k6 hp3] at hσ_dvd
      have h13_eq : 1 + 3 + 3 ^ 2 = 13 := by decide
      rw [h13_eq] at hσ_dvd
      exact (by decide : Odd 13).coprime_two_right.dvd_of_dvd_mul_left hσ_dvd
    have hq3_ge11 : 11 ≤ q₃ := by
      have h3o := (odd_prime_mem_primeFactors_k6 hodd hq3_m).2.1
      have := Nat.odd_iff.mp h3o
      have hne7 : q₃ ≠ 7 := fun h7 ↦ by
        have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors h3_m) (Nat.dvd_of_mem_primeFactors h5_m)
        exact sylvester_not_dvd_105 n hodd hperf
          ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (h7 ▸ Nat.dvd_of_mem_primeFactors hq3_m))
      have hne9 : q₃ ≠ 9 := fun h9 ↦ by rw [h9] at hq3_p; exact absurd hq3_p (by decide)
      omega
    have h13_mem : (13 : ℕ) ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13_dvd_n, hn0⟩
    rw [hpf] at h13_mem
    simp only [mem_insert, mem_singleton] at h13_mem
    rcases h13_mem with h13 | h13 | rfl | rfl | rfl
    · omega
    · omega
    · have hne : ((n.primeFactors.erase 3).erase 5).Nonempty :=
        ⟨q₅, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, hq5_m⟩⟩⟩
      have hab := abundancy_upper_bound_exact_two_k6 hperf h3_m h5_m (by decide) hne
      have herase : (n.primeFactors.erase 3).erase 5 = {13, q₄, q₅} := by
        rw [hpf]
        ext x
        simp only [mem_erase, mem_insert, mem_singleton]
        omega
      rw [herase, prod_three_of_lt_k6 h34 h45, prod_three_of_lt_k6 h34 h45, hv3_eq2, h5_exp,
        sigma_one_pow_two_k6 hp3, sigma_one_pow_one_k6 hp5, pow_one] at hab
      have hab180 : 180 * (q₄ - 1) * (q₅ - 1) < 169 * q₄ * q₅ := by
        have h13_eq : 1 + 3 + 3 ^ 2 = 13 := by decide
        have h6_eq : 1 + 5 = 6 := by decide
        rw [h13_eq, h6_eq] at hab
        have hmul : 6 * (180 * (q₄ - 1) * (q₅ - 1)) < 6 * (169 * q₄ * q₅) := by
          calc
            6 * (180 * (q₄ - 1) * (q₅ - 1))
              = 2 * 3 ^ 2 * 5 * ((13 - 1) * (q₄ - 1) * (q₅ - 1)) := by ring
            _ < 13 * 6 * (13 * q₄ * q₅) := hab
            _ = 6 * (169 * q₄ * q₅) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hq45_step : q₄ + 2 ≤ q₅ := by
        have h4o := (odd_prime_mem_primeFactors_k6 hodd hq4_m).2.1
        have := Nat.odd_iff.mp h4o
        have := Nat.odd_iff.mp hq5_odd
        omega
      have h12 : (13 : ℕ) - 1 = 12 := by decide
      have hstep' : 180 * (q₄ - 1) * (q₄ + 1) < 169 * q₄ * (q₄ + 2) := by
        have hab_15 : 15 * (13 - 1) * (q₄ - 1) * (q₅ - 1) < 13 * 13 * q₄ * q₅ := by
          rw [h12]
          linarith
        have hstep1 := abundancy_pair_step_lt_k6r (A := 15) (B := 13) (q₃ := 13) hq45_step hab_15
        rw [h12] at hstep1
        linarith
      have hq4_le : q₄ ≤ 31 := by
        by_contra hgt
        zify [show 1 ≤ q₄ by omega] at hstep'
        nlinarith
      have hq4_in : q₄ = 17 ∨ q₄ = 19 ∨ q₄ = 23 ∨ q₄ = 29 ∨ q₄ = 31 := by
        have h4o := (odd_prime_mem_primeFactors_k6 hodd hq4_m).2.1
        have := Nat.odd_iff.mp h4o
        have : q₄ = 15 ∨ q₄ = 17 ∨ q₄ = 19 ∨ q₄ = 21 ∨ q₄ = 23 ∨ q₄ = 25 ∨ q₄ = 27 ∨ q₄ = 29 ∨ q₄ = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hq4_p (by decide)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hq4_p (by decide)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hq4_p (by decide)
        · exact absurd hq4_p (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      have hq5_411 : q₅ ≤ 411 := by
        rcases hq4_in with rfl | rfl | rfl | rfl | rfl <;> omega
      have hq5_item : !(isPrimeK6 q₅ && q₅ % 3 == 1 && smoothListK6 [3, 5, 13, q₄] (1 + q₅ + q₅ * q₅)) = true := by
        rcases hq4_in with rfl | rfl | rfl | rfl | rfl
        · by_cases h1 : q₅ < 154
          · exact checkRegime2bRangeK6R_spec 17 19 135 q₅ checkRegime2b_17_1_k6r (by omega) h1
          · by_cases h2 : q₅ < 289
            · exact checkRegime2bRangeK6R_spec 17 154 135 q₅ checkRegime2b_17_2_k6r (by omega) h2
            · exact checkRegime2bRangeK6R_spec 17 289 125 q₅ checkRegime2b_17_3_k6r (by omega) (by omega)
        · have hq5_ub : q₅ ≤ 247 := by omega
          by_cases h1 : q₅ < 141
          · exact checkRegime2bRangeK6R_spec 19 21 120 q₅ checkRegime2b_19_1_k6r (by omega) h1
          · exact checkRegime2bRangeK6R_spec 19 141 110 q₅ checkRegime2b_19_2_k6r (by omega) (by omega)
        · have hq5_ub : q₅ ≤ 109 := by omega
          exact checkRegime2bRangeK6R_spec 23 25 90 q₅ checkRegime2b_23_k6r (by omega) (by omega)
        · have hq5_ub : q₅ ≤ 47 := by omega
          exact checkRegime2bRangeK6R_spec 29 31 20 q₅ checkRegime2b_29_k6r (by omega) (by omega)
        · have hq5_ub : q₅ ≤ 33 := by omega
          exact checkRegime2bRangeK6R_spec 31 33 5 q₅ checkRegime2b_31_k6r (by omega) (by omega)
      have h3_exp : 3 ∣ n.factorization q₅ + 1 :=
        three_dvd_exp_of_three_dvd_sigma_k6r hq5_p hq5_mod3 h3_dvd_q5
      have hσ2_dvd : σ 1 (q₅ ^ 2) ∣ σ 1 (q₅ ^ n.factorization q₅) := by
        simpa only [show (3 : ℕ) - 1 = 2 by decide] using
          sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 3) hq5_p (by decide) h3_exp
      have hσ_dvd_2n : σ 1 (q₅ ^ n.factorization q₅) ∣ 2 * n := by
        rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
        exact Finset.dvd_prod_of_mem _ hq5_m
      have hphi3_2n : 1 + q₅ + q₅ * q₅ ∣ 2 * n := by
        have heq : 1 + q₅ + q₅ * q₅ = σ 1 (q₅ ^ 2) := by rw [sigma_one_pow_two_k6 hq5_p]; ring
        exact heq ▸ dvd_trans hσ2_dvd hσ_dvd_2n
      have hphi3_odd : Odd (1 + q₅ + q₅ * q₅) := by
        rcases hq5_odd with ⟨k, hk⟩
        exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
      have hphi3_lt : 1 + q₅ + q₅ * q₅ < 2 ^ 45 := by
        have : q₅ * q₅ ≤ 411 * 411 := Nat.mul_le_mul hq5_411 hq5_411
        have : 1 + 411 + 411 * 411 < 2 ^ 45 := by decide
        omega
      have hsm : smoothListK6 [3, 5, 13, q₄] (1 + q₅ + q₅ * q₅) = true := by
        refine smoothListK6_eq_true_of_primes_mem (fun a ha ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> omega) _ (by omega) hphi3_lt fun t ht htd ↦ ?_
        have ht_pf := mem_primeFactors_of_dvd_two_mul_k6r hperf hphi3_odd hphi3_2n ht htd
        have ht_ne : t ≠ q₅ := by
          intro heq
          subst heq
          have hcop := coprime_prime_sigma_one_prime_pow hq5_p 2
          have hσt : t ∣ σ 1 (t ^ 2) := by rw [sigma_one_pow_two_k6 hq5_p]; simpa only [sq] using htd
          exact hq5_p.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hσt)
        rw [hpf] at ht_pf
        simp only [mem_insert, mem_singleton] at ht_pf
        rcases ht_pf with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl ht_ne |
            simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
      have htrue : (isPrimeK6 q₅ && q₅ % 3 == 1 && smoothListK6 [3, 5, 13, q₄] (1 + q₅ + q₅ * q₅)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨(isPrimeK6_sound q₅).mpr hq5_p, hq5_mod3⟩, hsm⟩
      rw [htrue] at hq5_item
      exact Bool.noConfusion hq5_item
    · have hq3_eq11 : q₃ = 11 := by
        have h3o := (odd_prime_mem_primeFactors_k6 hodd hq3_m).2.1
        have := Nat.odd_iff.mp h3o
        omega
      subst hq3_eq11
      have hv11_even : Even (n.factorization 11) ∧ 2 ≤ n.factorization 11 := hspec.2.1 11 hq3_m (by omega)
      have hv11_ge6 : 6 ≤ n.factorization 11 := by
        have hv11_ne2 : n.factorization 11 ≠ 2 := by
          intro h2
          have hσ_dvd : σ 1 (11 ^ n.factorization 11) ∣ 2 * n := by
            rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
            exact Finset.dvd_prod_of_mem _ hq3_m
          rw [h2, sigma_one_pow_two_k6 hq3_p] at hσ_dvd
          have h7_dvd : 7 ∣ 1 + 11 + 11 ^ 2 := by decide
          have h7_mem : (7 : ℕ) ∈ n.primeFactors :=
            mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide) (dvd_trans h7_dvd hσ_dvd) (by decide) dvd_rfl
          rw [hpf] at h7_mem
          simp only [mem_insert, mem_singleton] at h7_mem
          omega
        have hv11_ne4 : n.factorization 11 ≠ 4 := by
          intro h4
          have hσ_dvd : σ 1 (11 ^ n.factorization 11) ∣ 2 * n := by
            rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
            exact Finset.dvd_prod_of_mem _ hq3_m
          rw [h4, sigma_one_pow_four_k6 hq3_p] at hσ_dvd
          have h3221_dvd : 3221 ∣ 1 + 11 + 11 ^ 2 + 11 ^ 3 + 11 ^ 4 := by decide
          have h3221_p : Nat.Prime 3221 := by norm_num
          have h3221_mem : (3221 : ℕ) ∈ n.primeFactors :=
            mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide) (dvd_trans h3221_dvd hσ_dvd)
              h3221_p dvd_rfl
          rw [hpf] at h3221_mem
          simp only [mem_insert, mem_singleton] at h3221_mem
          omega
        rcases hv11_even.1 with ⟨k, hk⟩
        omega
      have hv13_even : Even (n.factorization 13) ∧ 2 ≤ n.factorization 13 := hspec.2.1 13 hq4_m (by omega)
      have hv13_ge4 : 4 ≤ n.factorization 13 := by
        have hv13_ne2 : n.factorization 13 ≠ 2 := by
          intro h2
          apply hnd3_q4
          rw [h2, sigma_one_pow_two_k6 hq4_p]
          decide
        rcases hv13_even.1 with ⟨k, hk⟩
        omega
      refine abundancy_bound_four_k6 hperf h3_m h5_m hq3_m hq4_m (by decide) (by decide) (by decide)
        (by omega : 2 ≤ n.factorization 3) (by omega : 1 ≤ n.factorization 5) hv11_ge6 hv13_ge4 ?_
      rw [sigma_one_pow_two_k6 hp3, sigma_one_pow_one_k6 hp5, sigma_one_pow_six_k6 hq3_p,
        sigma_one_pow_four_k6 hq4_p]
      decide
    · have h4o := (odd_prime_mem_primeFactors_k6 hodd hq4_m).2.1
      have := Nat.odd_iff.mp h4o
      omega

theorem regime2_euler_five_alpha_one_contra_k6r {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_eq : P.p = 5) (hα1 : P.α = 1) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hq3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq5_m : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have h3_m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hspec := odd_perfect_factorization_spec_k6 hperf P
  have h3_even : Even (n.factorization 3) ∧ 2 ≤ n.factorization 3 := hspec.2.1 3 h3_m (by omega)
  have h5_exp : n.factorization 5 = 1 := by rw [← hp_eq, hspec.1.2.1, hα1]
  have hf_sum := factorization_five_primes_sigma_k6r hperf hpf h53 h34 h45 hp3 (by decide)
  have hf3 : (σ 1 (3 ^ n.factorization 3)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_three_dvd_sigma_self_pow_k6r _)
  have hf5 : (σ 1 (5 ^ n.factorization 5)).factorization 3 = 1 := by
    rw [h5_exp, sigma_one_pow_one_k6 hp5]
    have h6 : (1 + 5 : ℕ) = 3 * 2 := by decide
    rw [h6, Nat.factorization_mul (by decide) (by decide), FunLike.coe_add, Pi.add_apply,
      hp3.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 2))]
  by_cases hq3_3 : 3 ∣ σ 1 (q₃ ^ n.factorization q₃)
  · obtain ⟨hq3_mem, hge17, hq13, hq11⟩ := five_primes_classification_k6 hodd hperf P hpf h53 h34 h45
    have hq3_cases : q₃ = 11 ∨ q₃ = 13 ∨ 17 ≤ q₃ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_mem
      rcases hq3_mem with rfl | rfl | h <;> omega
    rcases hq3_cases with rfl | rfl | h17
    · rcases hq11 rfl with rfl | ⟨_, _, h11⟩
      · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inl rfl) hq3_3
          (Or.inl rfl) (List.all_eq_true.mp checkRegime2a_q11_u_k6r (11, 13) (by decide))
      · rcases h11 with hmem | ⟨m₅, hmem, hq5_le⟩
        · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inl rfl) hq3_3
            (Or.inl rfl) (List.all_eq_true.mp checkRegime2a_q11_u_k6r (11, q₄) hmem)
        · have hm₅_pos : 0 < m₅ := by omega
          exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inl rfl) hq3_3
            (Or.inr ⟨hm₅_pos, hq5_le⟩)
            (List.all_eq_true.mp checkRegime2a_q11_b_k6r (11, q₄, m₅) hmem)
    · rcases (hq13 rfl).1 with hmem | ⟨m₅, hmem, hq5_le⟩
      · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inl rfl) hq3_3
          (Or.inl rfl) (List.all_eq_true.mp checkRegime2a_q13_u_k6r (13, q₄) hmem)
      · have hm₅_pos : 0 < m₅ := by omega
        exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inl rfl) hq3_3
          (Or.inr ⟨hm₅_pos, hq5_le⟩)
          (List.all_eq_true.mp checkRegime2a_q13_b_k6r (13, q₄, m₅) hmem)
    · rcases hge17 h17 with hmem | ⟨m₅, hmem, hq5_le⟩
      · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inl rfl) hq3_3
          (Or.inl rfl)
          (all_of_three_batches_k6r _ _ checkRegime2a_ge17_u1_k6r checkRegime2a_ge17_u2_k6r
            checkRegime2a_ge17_u3_k6r (q₃, q₄) hmem)
      · have hm₅_pos : 0 < m₅ := by omega
        exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inl rfl) hq3_3
          (Or.inr ⟨hm₅_pos, hq5_le⟩)
          (all_of_four_batches_k6r _ _ checkRegime2a_ge17_b1_k6r checkRegime2a_ge17_b2_k6r
            checkRegime2a_ge17_b3_k6r checkRegime2a_ge17_b4_k6r (q₃, q₄, m₅) hmem)
  · by_cases hq4_3 : 3 ∣ σ 1 (q₄ ^ n.factorization q₄)
    · obtain ⟨hq3_mem, hge17, hq13, hq11⟩ := five_primes_classification_k6 hodd hperf P hpf h53 h34 h45
      have hq3_cases : q₃ = 11 ∨ q₃ = 13 ∨ 17 ≤ q₃ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_mem
        rcases hq3_mem with rfl | rfl | h <;> omega
      rcases hq3_cases with rfl | rfl | h17
      · rcases hq11 rfl with rfl | ⟨_, _, h11⟩
        · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inr rfl) hq4_3
            (Or.inl rfl) (List.all_eq_true.mp checkRegime2a_q11_u_k6r (11, 13) (by decide))
        · rcases h11 with hmem | ⟨m₅, hmem, hq5_le⟩
          · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inr rfl) hq4_3
              (Or.inl rfl) (List.all_eq_true.mp checkRegime2a_q11_u_k6r (11, q₄) hmem)
          · have hm₅_pos : 0 < m₅ := by omega
            exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inr rfl) hq4_3
              (Or.inr ⟨hm₅_pos, hq5_le⟩)
              (List.all_eq_true.mp checkRegime2a_q11_b_k6r (11, q₄, m₅) hmem)
      · rcases (hq13 rfl).1 with hmem | ⟨m₅, hmem, hq5_le⟩
        · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inr rfl) hq4_3
            (Or.inl rfl) (List.all_eq_true.mp checkRegime2a_q13_u_k6r (13, q₄) hmem)
        · have hm₅_pos : 0 < m₅ := by omega
          exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inr rfl) hq4_3
            (Or.inr ⟨hm₅_pos, hq5_le⟩)
            (List.all_eq_true.mp checkRegime2a_q13_b_k6r (13, q₄, m₅) hmem)
      · rcases hge17 h17 with hmem | ⟨m₅, hmem, hq5_le⟩
        · exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inr rfl) hq4_3
            (Or.inl rfl)
            (all_of_three_batches_k6r _ _ checkRegime2a_ge17_u1_k6r checkRegime2a_ge17_u2_k6r
              checkRegime2a_ge17_u3_k6r (q₃, q₄) hmem)
        · have hm₅_pos : 0 < m₅ := by omega
          exact regime2a_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 (Or.inr rfl) hq4_3
            (Or.inr ⟨hm₅_pos, hq5_le⟩)
            (all_of_four_batches_k6r _ _ checkRegime2a_ge17_b1_k6r checkRegime2a_ge17_b2_k6r
              checkRegime2a_ge17_b3_k6r checkRegime2a_ge17_b4_k6r (q₃, q₄, m₅) hmem)
    · exact regime2b_subcase_contra_k6r hodd hperf P hpf h53 h34 h45 hp_eq hα1 hq3_3 hq4_3

/-! ### Slice 3 — Régime 3 : `P.p ∈ {q₃, q₄} ∧ P.α = 1` + Export Régimes 1–3 (`five_primes_forces_euler_eq_q5_k6r`) -/

private theorem not_euler_11_or_13_of_five_primes_k6r {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (_h53 : 5 < q₃) (_h34 : q₃ < q₄) (_h45 : q₄ < q₅)
    (hp_11_13 : P.p = 11 ∨ P.p = 13) : False := by
  rcases hp_11_13 with h11 | h13
  · have := P.hp4
    omega
  · have h7_mem : (7 : ℕ) ∈ n.primeFactors := by
      refine (euler_succ_mem_k6 hperf P (by decide : Nat.Prime 7) (by decide : Odd 7) ?_).1
      rw [h13]
      decide
    have h3_m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
    have h5_m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
    have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors h3_m) (Nat.dvd_of_mem_primeFactors h5_m)
    exact sylvester_not_dvd_105 n hodd hperf
      ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (Nat.dvd_of_mem_primeFactors h7_mem))

private theorem not_five_dvd_sigma_self_pow_k6r (e : ℕ) : ¬ (5 ∣ σ 1 (5 ^ e)) := by
  intro h5
  have hgeom := sigma_one_prime_pow_geom_eq (by decide : Nat.Prime 5) e
  have h1 : 1 + 4 * σ 1 (5 ^ e) = 5 ^ (e + 1) := by
    simpa only [show (5 : ℕ) - 1 = 4 by decide] using hgeom
  have h5_pow : 5 ∣ 5 ^ (e + 1) := dvd_pow_self 5 (by omega)
  have h5_1 : 5 ∣ 1 := by
    rcases h5 with ⟨k, hk⟩
    rcases h5_pow with ⟨m, hm⟩
    exact ⟨m - 4 * k, by omega⟩
  exact absurd h5_1 (by decide)

private theorem not_five_dvd_sigma_three_pow_even_k6r (e : ℕ) (he : Even e) :
    ¬ (5 ∣ σ 1 (3 ^ e)) := by
  intro h5
  have hgeom := sigma_one_prime_pow_geom_eq (by decide : Nat.Prime 3) e
  have h1 : 1 + 2 * σ 1 (3 ^ e) = 3 ^ (e + 1) := by
    simpa only [show (3 : ℕ) - 1 = 2 by decide] using hgeom
  have hd : 5 ∣ 3 ^ (e + 1) - 1 := by
    have hsub : 3 ^ (e + 1) - 1 = 2 * σ 1 (3 ^ e) := by omega
    rw [hsub]
    exact dvd_mul_of_dvd_right h5 2
  have hz := (ZMod.natCast_eq_zero_iff (3 ^ (e + 1) - 1) 5).mpr hd
  rw [Nat.cast_sub (Nat.one_le_pow (e + 1) 3 (by decide)), Nat.cast_pow, Nat.cast_one] at hz
  have hpow : (3 : ZMod 5) ^ (e + 1) = 1 := sub_eq_zero.mp hz
  rcases he with ⟨k, hk⟩
  have hpow2 : (3 : ZMod 5) ^ 2 = -1 := by decide
  rw [hk, ← two_mul, pow_add, pow_one, pow_mul, hpow2] at hpow
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · rw [hk_ev.neg_one_pow, one_mul] at hpow
    exact absurd hpow (by decide)
  · rw [hk_od.neg_one_pow] at hpow
    exact absurd hpow (by decide)

private theorem five_dvd_exp_of_five_dvd_sigma_k6r {q e : ℕ} (hq : q.Prime) (hq5 : q % 5 = 1)
    (h5 : 5 ∣ σ 1 (q ^ e)) : 5 ∣ e + 1 := by
  rw [sigma_one_prime_pow hq] at h5
  have hmod := geom_sum_mod_eq_of_mod_one_k6r hq5 (e + 1)
  exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h5)

private theorem mod_five_eq_one_of_five_dvd_sigma_even_k6r {q e : ℕ} (hq : q.Prime)
    (hq5 : q ≠ 5) (he : Even e) (h5 : 5 ∣ σ 1 (q ^ e)) : q % 5 = 1 := by
  have hmod0 : q % 5 ≠ 0 := fun h0 ↦
    hq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hlt : q % 5 < 5 := Nat.mod_lt q (by decide)
  rcases (by omega : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4) with h1 | h2 | h3 | h4
  · exact h1
  · exfalso
    have hgeom := sigma_one_prime_pow_geom_eq hq e
    have hd : 5 ∣ q ^ (e + 1) - 1 := by
      have hsub : q ^ (e + 1) - 1 = (q - 1) * σ 1 (q ^ e) := by omega
      rw [hsub]
      exact dvd_mul_of_dvd_right h5 (q - 1)
    have hz := (ZMod.natCast_eq_zero_iff (q ^ (e + 1) - 1) 5).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow (e + 1) q hq.pos), Nat.cast_pow, Nat.cast_one] at hz
    have hpow : (q : ZMod 5) ^ (e + 1) = 1 := sub_eq_zero.mp hz
    have hq_z : (q : ZMod 5) = 2 := by
      have hdiv := Nat.div_add_mod q 5
      rw [h2] at hdiv
      have hz2 := congrArg (Nat.cast (R := ZMod 5)) hdiv.symm
      simpa only [Nat.cast_add, Nat.cast_mul, show (5 : ZMod 5) = 0 by decide, zero_mul,
        zero_add, Nat.cast_ofNat] using hz2
    rcases he with ⟨k, hk⟩
    rw [hk, ← two_mul, pow_add, pow_one, pow_mul, hq_z] at hpow
    have h22 : (2 : ZMod 5) ^ 2 = -1 := by decide
    rw [h22] at hpow
    rcases Nat.even_or_odd k with hk_ev | hk_od
    · rw [hk_ev.neg_one_pow, one_mul] at hpow
      exact absurd hpow (by decide)
    · rw [hk_od.neg_one_pow] at hpow
      exact absurd hpow (by decide)
  · exfalso
    have hgeom := sigma_one_prime_pow_geom_eq hq e
    have hd : 5 ∣ q ^ (e + 1) - 1 := by
      have hsub : q ^ (e + 1) - 1 = (q - 1) * σ 1 (q ^ e) := by omega
      rw [hsub]
      exact dvd_mul_of_dvd_right h5 (q - 1)
    have hz := (ZMod.natCast_eq_zero_iff (q ^ (e + 1) - 1) 5).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow (e + 1) q hq.pos), Nat.cast_pow, Nat.cast_one] at hz
    have hpow : (q : ZMod 5) ^ (e + 1) = 1 := sub_eq_zero.mp hz
    have hq_z : (q : ZMod 5) = 3 := by
      have hdiv := Nat.div_add_mod q 5
      rw [h3] at hdiv
      have hz3 := congrArg (Nat.cast (R := ZMod 5)) hdiv.symm
      simpa only [Nat.cast_add, Nat.cast_mul, show (5 : ZMod 5) = 0 by decide, zero_mul,
        zero_add, Nat.cast_ofNat] using hz3
    rcases he with ⟨k, hk⟩
    rw [hk, ← two_mul, pow_add, pow_one, pow_mul, hq_z] at hpow
    have h32 : (3 : ZMod 5) ^ 2 = -1 := by decide
    rw [h32] at hpow
    rcases Nat.even_or_odd k with hk_ev | hk_od
    · rw [hk_ev.neg_one_pow, one_mul] at hpow
      exact absurd hpow (by decide)
    · rw [hk_od.neg_one_pow] at hpow
      exact absurd hpow (by decide)
  · exfalso
    have hgeom := sigma_one_prime_pow_geom_eq hq e
    have hd : 5 ∣ q ^ (e + 1) - 1 := by
      have hsub : q ^ (e + 1) - 1 = (q - 1) * σ 1 (q ^ e) := by omega
      rw [hsub]
      exact dvd_mul_of_dvd_right h5 (q - 1)
    have hz := (ZMod.natCast_eq_zero_iff (q ^ (e + 1) - 1) 5).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow (e + 1) q hq.pos), Nat.cast_pow, Nat.cast_one] at hz
    have hpow : (q : ZMod 5) ^ (e + 1) = 1 := sub_eq_zero.mp hz
    have hq_z : (q : ZMod 5) = -1 := by
      have hdiv := Nat.div_add_mod q 5
      rw [h4] at hdiv
      have hz4 := congrArg (Nat.cast (R := ZMod 5)) hdiv.symm
      simpa only [Nat.cast_add, Nat.cast_mul, show (5 : ZMod 5) = 0 by decide, zero_mul,
        zero_add, Nat.cast_ofNat, show (4 : ZMod 5) = -1 by decide] using hz4
    have he_odd : Odd (e + 1) := by rcases he with ⟨k, hk⟩; exact ⟨k, by omega⟩
    rw [hq_z, he_odd.neg_one_pow] at hpow
    exact absurd hpow (by decide)

private theorem geom_sum_step_five_k6r {x m : ℕ} :
    (1 + x + x ^ 2 + x ^ 3 + x ^ 4) * (∑ j ∈ Finset.range m, (x ^ 5) ^ j) =
      ∑ i ∈ Finset.range (5 * m), x ^ i := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_add, mul_one]
    have hsplit :
        ∑ i ∈ Finset.range (5 * k + 5), x ^ i =
          (∑ i ∈ Finset.range (5 * k), x ^ i) +
            (x ^ (5 * k) + x ^ (5 * k + 1) + x ^ (5 * k + 2) + x ^ (5 * k + 3) +
              x ^ (5 * k + 4)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [hsplit]
    congr 1
    rw [← pow_mul]
    ring

private theorem twentyfive_dvd_exp_of_twentyfive_dvd_sigma_k6r {q e : ℕ} (hq : q.Prime)
    (hq5 : q % 5 = 1) (h25 : 25 ∣ σ 1 (q ^ e)) : 25 ∣ e + 1 := by
  have h5_dvd : 5 ∣ σ 1 (q ^ e) := dvd_trans (by decide : 5 ∣ 25) h25
  have h5e : 5 ∣ e + 1 := five_dvd_exp_of_five_dvd_sigma_k6r hq hq5 h5_dvd
  rcases h5e with ⟨m, hm⟩
  have hσ_eq : σ 1 (q ^ e) = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range m, (q ^ 5) ^ j := by
    rw [sigma_one_prime_pow hq, hm, geom_sum_step_five_k6r]
  have hphi5_mod25 : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 25 = 5 := v_mod_five_lt_k6.1 hq5
  have h5m_dvd : 5 ∣ ∑ j ∈ Finset.range m, (q ^ 5) ^ j := by
    rw [hσ_eq] at h25
    rcases Nat.dvd_of_mod_eq_zero (by omega : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 5 = 0) with ⟨a, ha⟩
    have ha5 : a % 5 ≠ 0 := by
      intro ha0; rcases Nat.dvd_of_mod_eq_zero ha0 with ⟨b, hb⟩
      have : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 25 = 0 :=
        Nat.mod_eq_zero_of_dvd ⟨b, by rw [ha, hb]; ring⟩
      omega
    obtain ⟨t, ht⟩ := h25
    have heq_mul : 5 * (5 * t) = 5 * (a * ∑ j ∈ Finset.range m, (q ^ 5) ^ j) := by
      calc
        5 * (5 * t) = 25 * t := by ring
        _ = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range m, (q ^ 5) ^ j := ht.symm
        _ = 5 * (a * ∑ j ∈ Finset.range m, (q ^ 5) ^ j) := by rw [ha]; ring
    have h5_prod : 5 ∣ a * ∑ j ∈ Finset.range m, (q ^ 5) ^ j :=
      ⟨t, (Nat.mul_left_cancel (by decide) heq_mul).symm⟩
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_prod with h5a | h5s
    · exact absurd (Nat.mod_eq_zero_of_dvd h5a) ha5
    · exact h5s
  have hq5_mod5 : q ^ 5 % 5 = 1 := by
    have h2 : q ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [pow_succ, Nat.mul_mod, h4, hq5]
  have h5_m : 5 ∣ m := by
    have hmod_sum := geom_sum_mod_eq_of_mod_one_k6r hq5_mod5 m
    exact Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum]; exact Nat.mod_eq_zero_of_dvd h5m_dvd)
  rcases h5_m with ⟨k, hk⟩
  exact ⟨k, by rw [hm, hk]; ring⟩

private theorem m5_props_k6r {x : ℕ} (hx5 : 5 ≤ x) (hx_mod5 : x % 5 = 1) (hx_mod3 : x % 3 ≠ 0) :
    let M := (1 + x + x ^ 2 + x ^ 3 + x ^ 4) / 5
    5 * M = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 ∧
      1 < M ∧ Odd M ∧ ¬ (3 ∣ M) ∧ ¬ (5 ∣ M) ∧ M ∣ x ^ 5 - 1 := by
  intro M
  have hmod25 := v_mod_five_lt_k6.1 hx_mod5
  have h5_dvd : 5 ∣ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := Nat.dvd_of_mod_eq_zero (by omega)
  have h5M : 5 * M = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := Nat.mul_div_cancel' h5_dvd
  have hgt1 : 1 < M := by
    have : 11 ≤ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
      have : 25 ≤ x ^ 2 := by nlinarith
      omega
    omega
  have hodd : Odd M := by
    have hodd_sum : Odd (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := by
      rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨8 * k ^ 4 + 4 * k ^ 3 + 2 * k ^ 2 + k, by rw [hk]; ring⟩
      · exact ⟨8 * k ^ 4 + 20 * k ^ 3 + 20 * k ^ 2 + 10 * k + 2, by rw [hk]; ring⟩
    rcases Nat.even_or_odd M with ⟨k, hk⟩ | hM
    · exfalso
      have hev : Even (5 * M) := ⟨5 * k, by rw [hk]; ring⟩
      rw [h5M] at hev
      exact (Nat.not_even_iff_odd.mpr hodd_sum) hev
    · exact hM
  have hndvd3 : ¬ (3 ∣ M) := by
    intro h3
    have h3_sum : 3 ∣ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := dvd_trans h3 ⟨5, by rw [mul_comm, h5M]⟩
    have hmod3 := Nat.mod_eq_zero_of_dvd h3_sum
    have hlt3 : x % 3 < 3 := Nat.mod_lt x (by decide)
    have hcases : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have h2 : x ^ 2 % 3 = (x % 3) * (x % 3) % 3 := by rw [sq, Nat.mul_mod]
    have h3p : x ^ 3 % 3 = (x ^ 2 % 3) * (x % 3) % 3 := by rw [pow_succ, Nat.mul_mod]
    have h4p : x ^ 4 % 3 = (x ^ 3 % 3) * (x % 3) % 3 := by rw [pow_succ, Nat.mul_mod]
    rw [Nat.add_mod (1 + x + x ^ 2 + x ^ 3), h4p, Nat.add_mod (1 + x + x ^ 2), h3p,
      Nat.add_mod (1 + x), h2, Nat.add_mod 1 x] at hmod3
    rcases hcases with h | h <;> rw [h] at hmod3 <;> contradiction
  have hndvd5 : ¬ (5 ∣ M) := by
    intro h5
    rcases h5 with ⟨k, hk⟩
    have : (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 25 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨k, by rw [← h5M, hk]; ring⟩
    omega
  have hdvd_five : M ∣ x ^ 5 - 1 := by
    have hx5_ge1 : 1 ≤ x ^ 5 := Nat.one_le_pow 5 x (by omega)
    have hid : (x - 1) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) = x ^ 5 - 1 := by
      zify [show 1 ≤ x by omega, hx5_ge1]
      ring
    exact ⟨5 * (x - 1), by rw [← hid, ← h5M]; ring⟩
  exact ⟨h5M, hgt1, hodd, hndvd3, hndvd5, hdvd_five⟩

private theorem m5_coprime_of_dvd_pred_k6r {x y : ℕ} (hy1 : 1 ≤ y)
    (hndvd5 : ¬ (5 ∣ (1 + y + y ^ 2 + y ^ 3 + y ^ 4) / 5))
    (h5_dvd : 5 ∣ 1 + y + y ^ 2 + y ^ 3 + y ^ 4)
    (hdiv : x ∣ y - 1) (hx_dvd : x ∣ (1 + y + y ^ 2 + y ^ 3 + y ^ 4) / 5) : x = 1 := by
  have hx_sum : x ∣ 1 + y + y ^ 2 + y ^ 3 + y ^ 4 :=
    dvd_trans hx_dvd ⟨5, by rw [mul_comm, Nat.mul_div_cancel' h5_dvd]⟩
  have hid : (y - 1) * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) + 5 = 1 + y + y ^ 2 + y ^ 3 + y ^ 4 := by
    zify [hy1]
    ring
  have hx_mul : x ∣ (y - 1) * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) :=
    dvd_mul_of_dvd_left hdiv (y ^ 3 + 2 * y ^ 2 + 3 * y + 4)
  have hx_5 : x ∣ 5 := by
    have : (1 + y + y ^ 2 + y ^ 3 + y ^ 4) - (y - 1) * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) = 5 := by
      omega
    rw [← this]
    exact Nat.dvd_sub hx_sum hx_mul
  have hle5 : x ≤ 5 := Nat.le_of_dvd (by decide) hx_5
  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_5 (by decide)
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; exact absurd (Nat.mod_eq_zero_of_dvd hx_5) (by decide)
  · exfalso; exact absurd (Nat.mod_eq_zero_of_dvd hx_5) (by decide)
  · exfalso; exact absurd (Nat.mod_eq_zero_of_dvd hx_5) (by decide)
  · exact absurd hx_dvd hndvd5

private theorem prime_dvd_phi5_mod_five_k6r {x r : ℕ} (hr : r.Prime) (hr5 : r ≠ 5)
    (hdvd : r ∣ 1 + x + x ^ 2 + x ^ 3 + x ^ 4) : r % 5 = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hsum0 : (1 + (x : ZMod r) + (x : ZMod r) ^ 2 + (x : ZMod r) ^ 3 + (x : ZMod r) ^ 4) = 0 := by
    have h0 : ((1 + x + x ^ 2 + x ^ 3 + x ^ 4 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h0
  have hx5 : (x : ZMod r) ^ 5 = 1 := by
    have hfac : (x : ZMod r) ^ 5 - 1 =
        ((x : ZMod r) - 1) *
          (1 + (x : ZMod r) + (x : ZMod r) ^ 2 + (x : ZMod r) ^ 3 + (x : ZMod r) ^ 4) := by
      ring
    rw [hsum0, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  have hx_ne1 : (x : ZMod r) ≠ 1 := by
    intro hx1
    rw [hx1, one_pow, one_pow, one_pow] at hsum0
    have h5_zero : ((5 : ℕ) : ZMod r) = 0 := by
      simpa only [show (1 : ZMod r) + 1 + 1 + 1 + 1 = ((5 : ℕ) : ZMod r) by norm_num] using hsum0
    have hr_dvd5 : r ∣ 5 := (ZMod.natCast_eq_zero_iff 5 r).mp h5_zero
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd r hr_dvd5 with h1 | h5
    · exact absurd h1 hr.ne_one
    · exact hr5 h5
  have hx_ne0 : (x : ZMod r) ≠ 0 := by
    intro hx0
    simp only [hx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsum0
    exact one_ne_zero hsum0
  have hcop : Nat.Coprime x r := by
    rw [Nat.coprime_comm]
    refine hr.coprime_iff_not_dvd.mpr fun hrx ↦ hx_ne0 ?_
    exact (ZMod.natCast_eq_zero_iff x r).mpr hrx
  set u : (ZMod r)ˣ := ZMod.unitOfCoprime x hcop
  have hu_coe : (u : ZMod r) = (x : ZMod r) := ZMod.coe_unitOfCoprime x hcop
  have hu5 : u ^ 5 = 1 := by
    ext
    simpa only [Units.val_pow_eq_pow_val, hu_coe, Units.val_one] using hx5
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    apply hx_ne1
    simp only [← hu_coe, hu1, Units.val_one]
  have hord_dvd : orderOf u ∣ 5 := orderOf_dvd_iff_pow_eq_one.mpr hu5
  have hord_ne1 : orderOf u ≠ 1 := fun h1 ↦ hu_ne1 (orderOf_eq_one_iff.mp h1)
  have hord5 : orderOf u = 5 := by
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd (orderOf u) hord_dvd with h1 | h5
    · exact absurd h1 hord_ne1
    · exact h5
  have h5_dvd_r1 : 5 ∣ r - 1 := by
    rw [← hord5, ← ZMod.card_units r]
    exact orderOf_dvd_card
  rcases h5_dvd_r1 with ⟨t, ht⟩
  have hr2 : 2 ≤ r := hr.two_le
  have hr_eq : r = 5 * t + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod]

private theorem two_pairwise_coprime_gt_one_dvd_one_prime_contra_k6r {a M₁ M₂ : ℕ}
    (h1 : 1 < M₁) (h2 : 1 < M₂) (hc12 : Nat.Coprime M₁ M₂)
    (hdvd1 : ∀ p : ℕ, p.Prime → p ∣ M₁ → p = a)
    (hdvd2 : ∀ p : ℕ, p.Prime → p ∣ M₂ → p = a) : False := by
  obtain ⟨p₁, hp₁, hp₁_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M₁ ≠ 1)
  obtain ⟨p₂, hp₂, hp₂_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M₂ ≠ 1)
  have heq1 := hdvd1 p₁ hp₁ hp₁_dvd
  have heq2 := hdvd2 p₂ hp₂ hp₂_dvd
  subst heq1
  exact hp₁.not_dvd_one (hc12.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (heq2 ▸ hp₂_dvd))

private theorem cyclotomic_five_two_contra_k6r {n q a : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hq_mem : q ∈ n.primeFactors)
    (hq5 : q % 5 = 1) (h25 : 25 ∣ σ 1 (q ^ n.factorization q))
    (honly : ∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ q → r % 5 = 1 → r = a) : False := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_ge11 : 11 ≤ q := by
    have := hq_prime.two_le
    have hq_odd := (odd_prime_mem_primeFactors_k6 hodd hq_mem).2.1
    have := Nat.odd_iff.mp hq_odd
    omega
  have hq_mod3 : q % 3 ≠ 0 := fun h0 ↦ by
    have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq_prime.eq_one_or_self_of_dvd 3 this with h1 | h3 <;> omega
  have h25_exp := twentyfive_dvd_exp_of_twentyfive_dvd_sigma_k6r hq_prime hq5 h25
  have hσ24_dvd : σ 1 (q ^ 24) ∣ σ 1 (q ^ n.factorization q) := by
    simpa only [show (25 : ℕ) - 1 = 24 by decide] using
      sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 25) hq_prime (by decide) h25_exp
  have hq5_mod5 : q ^ 5 % 5 = 1 := by
    have h2 : q ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [pow_succ, Nat.mul_mod, h4, hq5]
  have hq5_mod3 : q ^ 5 % 3 ≠ 0 := fun h0 ↦ hq_mod3 <| by
    have h3 : 3 ∣ q ^ 5 := Nat.dvd_of_mod_eq_zero h0
    exact Nat.mod_eq_zero_of_dvd ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
  have hq_pow5_ge5 : 5 ≤ q ^ 5 := le_trans (by omega : 5 ≤ q) (Nat.le_self_pow (by decide) q)
  obtain ⟨h5M1, hM1_gt1, hM1_odd, hM1_nd3, hM1_nd5, hM1_five⟩ :=
    m5_props_k6r (by omega) hq5 hq_mod3
  obtain ⟨h5M2, hM2_gt1, hM2_odd, hM2_nd3, hM2_nd5, _⟩ :=
    m5_props_k6r hq_pow5_ge5 hq5_mod5 hq5_mod3
  set M₁ : ℕ := (1 + q + q ^ 2 + q ^ 3 + q ^ 4) / 5
  set M₂ : ℕ := (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) / 5
  have hσ24_eq : σ 1 (q ^ 24) = 25 * M₁ * M₂ := by
    have hsum1 : σ 1 (q ^ 24) =
        (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range 5, (q ^ 5) ^ j := by
      rw [sigma_one_prime_pow hq_prime, show (24 : ℕ) + 1 = 5 * 5 by decide,
        ← geom_sum_step_five_k6r]
    have hsum2 : ∑ j ∈ Finset.range 5, (q ^ 5) ^ j =
        1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hsum1, hsum2, ← h5M1, ← h5M2]
    ring
  have hM1_dvd_σ : M₁ ∣ σ 1 (q ^ 24) := ⟨25 * M₂, by rw [hσ24_eq]; ring⟩
  have hM2_dvd_σ : M₂ ∣ σ 1 (q ^ 24) := ⟨25 * M₁, by rw [hσ24_eq]; ring⟩
  have h5_dvd2 : 5 ∣ 1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4 := ⟨M₂, h5M2.symm⟩
  have hc12 : Nat.Coprime M₁ M₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact m5_coprime_of_dvd_pred_k6r (Nat.one_le_pow 5 q hq_prime.pos) hM2_nd5 h5_dvd2
      (dvd_trans (Nat.gcd_dvd_left M₁ M₂) hM1_five) (Nat.gcd_dvd_right M₁ M₂)
  have hprime_in1 : ∀ p : ℕ, p.Prime → p ∣ M₁ → p = a := by
    intro p hp hpM
    have hp_odd : Odd p := odd_of_dvd_odd_k6 hM1_odd hpM
    obtain ⟨hp_mem, hp_ne_q⟩ :=
      sigma_even_exp_factors_in_n_k6 hperf hq_mem hσ24_dvd hp hp_odd (dvd_trans hpM hM1_dvd_σ)
    have hp_ne3 : p ≠ 3 := fun h ↦ hM1_nd3 (h ▸ hpM)
    have hp_ne5 : p ≠ 5 := fun h ↦ hM1_nd5 (h ▸ hpM)
    have hp_phi : p ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 :=
      dvd_trans hpM ⟨5, by rw [mul_comm, h5M1]⟩
    exact honly p hp_mem hp_ne3 hp_ne5 hp_ne_q (prime_dvd_phi5_mod_five_k6r hp hp_ne5 hp_phi)
  have hprime_in2 : ∀ p : ℕ, p.Prime → p ∣ M₂ → p = a := by
    intro p hp hpM
    have hp_odd : Odd p := odd_of_dvd_odd_k6 hM2_odd hpM
    obtain ⟨hp_mem, hp_ne_q⟩ :=
      sigma_even_exp_factors_in_n_k6 hperf hq_mem hσ24_dvd hp hp_odd (dvd_trans hpM hM2_dvd_σ)
    have hp_ne3 : p ≠ 3 := fun h ↦ hM2_nd3 (h ▸ hpM)
    have hp_ne5 : p ≠ 5 := fun h ↦ hM2_nd5 (h ▸ hpM)
    have hp_phi : p ∣ 1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4 :=
      dvd_trans hpM ⟨5, by rw [mul_comm, h5M2]⟩
    exact honly p hp_mem hp_ne3 hp_ne5 hp_ne_q (prime_dvd_phi5_mod_five_k6r hp hp_ne5 hp_phi)
  exact two_pairwise_coprime_gt_one_dvd_one_prime_contra_k6r hM1_gt1 hM2_gt1 hc12 hprime_in1 hprime_in2

@[expose] def anyPrimeRangeK6R (lo : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => isPrimeK6 lo || anyPrimeRangeK6R (lo + 1) k

private theorem anyPrimeRangeK6R_false_of_prime_mem :
    ∀ k lo q : ℕ, anyPrimeRangeK6R lo k = false → lo ≤ q → q < lo + k → q.Prime → False
  | 0, _, _, _, hlo, hlt, _ => by omega
  | k + 1, lo, q, hf, hlo, hlt, hqp => by
    simp only [anyPrimeRangeK6R, Bool.or_eq_false_iff] at hf
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · rw [(isPrimeK6_sound lo).mpr hqp] at hf
      exact Bool.noConfusion hf.1
    · exact anyPrimeRangeK6R_false_of_prime_mem k (lo + 1) q hf.2 (by omega) (by omega) hqp

@[expose] def allPrimeRangeK6R (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (!isPrimeK6 lo || f lo) && allPrimeRangeK6R f (lo + 1) k

private theorem allPrimeRangeK6R_spec (f : ℕ → Bool) :
    ∀ k lo q : ℕ, allPrimeRangeK6R f lo k = true → lo ≤ q → q < lo + k → q.Prime → f q = true
  | 0, _, _, _, hlo, hlt, _ => by omega
  | k + 1, lo, q, ht, hlo, hlt, hqp => by
    simp only [allPrimeRangeK6R, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · rw [(isPrimeK6_sound lo).mpr hqp] at ht
      rcases ht.1 with h | h
      · exact Bool.noConfusion h
      · exact h
    · exact allPrimeRangeK6R_spec f k (lo + 1) q ht.2 (by omega) (by omega) hqp

@[expose] def checkRegime3V5TwoPairK6R (q₃ q₄ m5Opt : ℕ) : Bool :=
  (q₄ ≤ 509) &&
  ([(q₃, q₄), (q₄, q₃)].all fun (p, qo) ↦
    if p % 4 == 1 && smoothListK6 [3, 5, q₃, q₄] ((p + 1) / 2) then
      if q₃ == 17 && q₄ == 31 && p == 17 then true
      else if !(q₃ == 31 || q₄ == 31) then
        if q₄ < 31 && (m5Opt == 0 || 31 ≤ m5Opt) &&
            100 * p * (qo - 1) * 30 < 93 * (p + 1) * qo * 31 then
          (q₃ == 23 && q₄ == 29 && p == 29) || hasKillerWitnessK6R [3, 5, q₃, q₄, 31] p
        else true
      else
        let lhs := 100 * p * (qo - 1)
        let rhs := 93 * (p + 1) * qo
        rhs < lhs &&
          (let ub := (lhs - 1) / (lhs - rhs)
           let ub' := if m5Opt == 0 then ub else min ub m5Opt
           if ub' ≤ q₄ then true
           else allPrimeRangeK6R (fun q₅ ↦
             (q₃ == 29 && q₄ == 31 && q₅ == 83 && p == 29) ||
               hasKillerWitnessK6R [3, 5, q₃, q₄, q₅] p) (q₄ + 1) (ub' - q₄))
    else true)

@[expose] def checkRegime3V5Ge6PairK6R (q₃ q₄ m5Opt : ℕ) : Bool :=
  (q₄ ≤ 509) &&
  if 0 < m5Opt && m5Opt - q₄ ≤ 10 && !anyPrimeRangeK6R (q₄ + 1) (m5Opt - q₄) then true
  else
    [(q₃, q₄), (q₄, q₃)].all fun (p, qo) ↦
      if p % 4 == 1 && smoothListK6 [3, 5, q₃, q₄] ((p + 1) / 2) then
        (p + 1) % 125 != 0 && !(p % 5 == 1 && qo % 5 == 1)
      else true

private theorem checkRegime3V5Two_q13_u_k6r :
    unboundedPairsQ13K6.all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Two_q13_b_k6r :
    boundedPairsQ13K6.all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Two_ge17_u1_k6r :
    (unboundedPairsGe17K6.take 25).all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Two_ge17_u2_k6r :
    ((unboundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Two_ge17_u3_k6r :
    (unboundedPairsGe17K6.drop 50).all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Two_ge17_b1_k6r :
    (boundedPairsGe17K6.take 25).all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Two_ge17_b2_k6r :
    ((boundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Two_ge17_b3_k6r :
    ((boundedPairsGe17K6.drop 50).take 25).all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Two_ge17_b4_k6r :
    (boundedPairsGe17K6.drop 75).all (fun p ↦ checkRegime3V5TwoPairK6R p.1 p.2.1 p.2.2) = true := by decide

private theorem checkRegime3V5Ge6_q13_u_k6r :
    unboundedPairsQ13K6.all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Ge6_q13_b_k6r :
    boundedPairsQ13K6.all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Ge6_ge17_u1_k6r :
    (unboundedPairsGe17K6.take 25).all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Ge6_ge17_u2_k6r :
    ((unboundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Ge6_ge17_u3_k6r :
    (unboundedPairsGe17K6.drop 50).all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2 0) = true := by decide
private theorem checkRegime3V5Ge6_ge17_b1_k6r :
    (boundedPairsGe17K6.take 25).all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Ge6_ge17_b2_k6r :
    ((boundedPairsGe17K6.drop 25).take 25).all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Ge6_ge17_b3_k6r :
    ((boundedPairsGe17K6.drop 50).take 25).all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2.1 p.2.2) = true := by decide
private theorem checkRegime3V5Ge6_ge17_b4_k6r :
    (boundedPairsGe17K6.drop 75).all (fun p ↦ checkRegime3V5Ge6PairK6R p.1 p.2.1 p.2.2) = true := by decide

private theorem regime3_v5_two_contra_k6r {n q₃ q₄ q₅ m5Opt : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_mem : P.p = q₃ ∨ P.p = q₄) (hα1 : P.α = 1)
    (hv5 : n.factorization 5 = 2)
    (hm5_ok : m5Opt = 0 ∨ (0 < m5Opt ∧ q₅ ≤ m5Opt))
    (hchk : checkRegime3V5TwoPairK6R q₃ q₄ m5Opt = true) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h3_m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq5_m : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  obtain ⟨hq3_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq3_m
  obtain ⟨hq4_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq4_m
  obtain ⟨hq5_p, hq5_odd, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq5_m
  have hspec := odd_perfect_factorization_spec_k6 hperf P
  have h31_mem : (31 : ℕ) ∈ n.primeFactors := by
    have hσ_dvd : σ 1 (5 ^ n.factorization 5) ∣ 2 * n := by
      rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
      exact Finset.dvd_prod_of_mem _ h5_m
    rw [hv5, sigma_one_pow_two_k6 hp5] at hσ_dvd
    have h31_eq : 1 + 5 + 5 ^ 2 = 31 := by decide
    rw [h31_eq] at hσ_dvd
    exact mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide) hσ_dvd (by decide) dvd_rfl
  have hq4_ub : q₄ ≤ 509 := by
    unfold checkRegime3V5TwoPairK6R at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1
  obtain ⟨hp_mod4, hp_sm⟩ := euler_elig_smooth_k6r hperf P hpf h53 h34 h45 hq4_ub (Or.inr hp_mem)
  set qo : ℕ := if P.p = q₃ then q₄ else q₃
  have hqo_eq : (P.p = q₃ ∧ qo = q₄) ∨ (P.p = q₄ ∧ qo = q₃) := by
    rcases hp_mem with h | h
    · left; exact ⟨h, by simp [qo, h]⟩
    · right; exact ⟨h, by simp [qo, h, show q₄ ≠ q₃ by omega]⟩
  have hqo_m : qo ∈ n.primeFactors := by
    rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> rw [hqo_e] <;> assumption
  have hqo_p : qo.Prime := Nat.prime_of_mem_primeFactors hqo_m
  have hp_mem_list : (P.p, qo) ∈ ([(q₃, q₄), (q₄, q₃)] : List (ℕ × ℕ)) := by
    rcases hqo_eq with ⟨hp_e, hqo_e⟩ | ⟨hp_e, hqo_e⟩ <;> simp [hp_e, hqo_e]
  have hne5 : (5 : ℕ) ≠ P.p := by rcases hp_mem with h | h <;> omega
  have hne_p_qo : P.p ≠ qo := by rcases hqo_eq with ⟨hp_e, hqo_e⟩ | ⟨hp_e, hqo_e⟩ <;> omega
  have hne_5_q5 : (5 : ℕ) ≠ q₅ := by omega
  have hne_p_q5 : P.p ≠ q₅ := by rcases hp_mem with h | h <;> omega
  have hne_qo_q5 : qo ≠ q₅ := by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega
  have hne_3_p : (3 : ℕ) ≠ P.p := by rcases hp_mem with h | h <;> omega
  have hne_3_qo : (3 : ℕ) ≠ qo := by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega
  have hne_3_q5 : (3 : ℕ) ≠ q₅ := by omega
  have hne_5_qo : (5 : ℕ) ≠ qo := by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega
  have herase : (n.primeFactors.erase 5).erase P.p = {3, qo, q₅} := by
    rw [hpf]
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    rcases hqo_eq with ⟨hp_e, hqo_e⟩ | ⟨hp_e, hqo_e⟩ <;> omega
  have hne_er : ((n.primeFactors.erase 5).erase P.p).Nonempty :=
    ⟨q₅, mem_erase.mpr ⟨hne_p_q5.symm, mem_erase.mpr ⟨hne_5_q5.symm, hq5_m⟩⟩⟩
  have hab := abundancy_upper_bound_exact_two_k6 hperf h5_m hspec.1.1 hne5 hne_er
  have hab100 : 100 * P.p * (qo - 1) * (q₅ - 1) < 93 * (P.p + 1) * qo * q₅ := by
    have hlt1 : 3 < qo := by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega
    have hlt2 : qo < q₅ := by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega
    rw [herase, prod_three_of_lt_k6 hlt1 hlt2, prod_three_of_lt_k6 hlt1 hlt2,
      hv5, hspec.1.2.1, hα1, sigma_one_pow_two_k6 hp5, sigma_one_pow_one_k6 P.hp_prime, pow_one] at hab
    have h31 : 1 + 5 + 5 ^ 2 = 31 := by decide
    have h3_1 : (3 : ℕ) - 1 = 2 := by decide
    rw [h31, h3_1] at hab
    have h1 : 100 * P.p * (qo - 1) * (q₅ - 1) = 2 * 5 ^ 2 * P.p * (2 * (qo - 1) * (q₅ - 1)) := by ring
    have h2 : 93 * (P.p + 1) * qo * q₅ = 31 * (1 + P.p) * (3 * qo * q₅) := by ring
    omega
  have hpair_item :
      (if q₃ == 17 && q₄ == 31 && P.p == 17 then true
      else if !(q₃ == 31 || q₄ == 31) then
        if q₄ < 31 && (m5Opt == 0 || 31 ≤ m5Opt) &&
            100 * P.p * (qo - 1) * 30 < 93 * (P.p + 1) * qo * 31 then
          (q₃ == 23 && q₄ == 29 && P.p == 29) || hasKillerWitnessK6R [3, 5, q₃, q₄, 31] P.p
        else true
      else
        let lhs := 100 * P.p * (qo - 1)
        let rhs := 93 * (P.p + 1) * qo
        rhs < lhs &&
          (let ub := (lhs - 1) / (lhs - rhs)
           let ub' := if m5Opt == 0 then ub else min ub m5Opt
           if ub' ≤ q₄ then true
           else allPrimeRangeK6R (fun q₅ ↦
             (q₃ == 29 && q₄ == 31 && q₅ == 83 && P.p == 29) ||
               hasKillerWitnessK6R [3, 5, q₃, q₄, q₅] P.p) (q₄ + 1) (ub' - q₄))) = true := by
    unfold checkRegime3V5TwoPairK6R at hchk
    have hchk2 := (Bool.and_eq_true _ _).mp hchk
    have hitem := List.all_eq_true.mp hchk2.2 (P.p, qo) hp_mem_list
    dsimp only at hitem
    have hcond : (P.p % 4 == 1 && smoothListK6 [3, 5, q₃, q₄] ((P.p + 1) / 2)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hp_mod4, hp_sm⟩
    simpa only [hcond, ↓reduceIte] using hitem
  by_cases h1731 : q₃ = 17 ∧ q₄ = 31 ∧ P.p = 17
  · rcases h1731 with ⟨rfl, rfl, hp17⟩
    have h3_even : Even (n.factorization 3) := (hspec.2.1 3 h3_m (by omega)).1
    have h31_even : Even (n.factorization 31) := (hspec.2.1 31 hq4_m (by omega)).1
    have hq5_even : Even (n.factorization q₅) := (hspec.2.1 q₅ hq5_m (by omega)).1
    have hf_sum := factorization_five_primes_sigma_k6r hperf hpf h53 h34 h45 hp5 (by decide)
    have hf5 : (σ 1 (5 ^ n.factorization 5)).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (not_five_dvd_sigma_self_pow_k6r _)
    have hf3 : (σ 1 (3 ^ n.factorization 3)).factorization 5 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (not_five_dvd_sigma_three_pow_even_k6r _ h3_even)
    have hf17 : (σ 1 (17 ^ n.factorization 17)).factorization 5 = 0 := by
      rw [← hp17, hspec.1.2.1, hα1, sigma_one_pow_one_k6 P.hp_prime, hp17]
      exact Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 ∣ 1 + 17))
    have hf31 : (σ 1 (31 ^ n.factorization 31)).factorization 5 = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun h5_31 ↦ ?_
      have h5_exp := five_dvd_exp_of_five_dvd_sigma_k6r hq4_p (by decide : 31 % 5 = 1) h5_31
      have hσ4_dvd : σ 1 (31 ^ 4) ∣ σ 1 (31 ^ n.factorization 31) := by
        simpa only [show (5 : ℕ) - 1 = 4 by decide] using
          sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 5) hq4_p (by decide) h5_exp
      have hσ_dvd_2n : σ 1 (31 ^ n.factorization 31) ∣ 2 * n := by
        rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
        exact Finset.dvd_prod_of_mem _ hq4_m
      have h11_dvd : 11 ∣ σ 1 (31 ^ 4) := by
        rw [sigma_one_pow_four_k6 hq4_p]
        decide
      have h11_mem : (11 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide)
          (dvd_trans h11_dvd (dvd_trans hσ4_dvd hσ_dvd_2n)) (by decide) dvd_rfl
      rw [hpf] at h11_mem
      simp only [mem_insert, mem_singleton] at h11_mem
      omega
    have hfq5_eq : (σ 1 (q₅ ^ n.factorization q₅)).factorization 5 = 2 := by
      omega
    have h25_dvd : 25 ∣ σ 1 (q₅ ^ n.factorization q₅) := by
      have hpow : (5 : ℕ) ^ 2 ∣ σ 1 (q₅ ^ n.factorization q₅) :=
        dvd_trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ (σ 1 (q₅ ^ n.factorization q₅)).factorization 5))
          (Nat.ordProj_dvd _ 5)
      simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using hpow
    have h5_dvd_q5 : 5 ∣ σ 1 (q₅ ^ n.factorization q₅) := dvd_trans (by decide : 5 ∣ 25) h25_dvd
    have hq5_mod5 : q₅ % 5 = 1 :=
      mod_five_eq_one_of_five_dvd_sigma_even_k6r hq5_p (by omega) hq5_even h5_dvd_q5
    refine cyclotomic_five_two_contra_k6r (a := 31) hodd hperf hq5_m hq5_mod5 h25_dvd fun r hr hr3 hr5 hrq hr1 ↦ ?_
    rw [hpf] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hr3
    · exact absurd rfl hr5
    · exact absurd hr1 (by decide)
    · rfl
    · exact absurd rfl hrq
  · have h1731_bool : (q₃ == 17 && q₄ == 31 && P.p == 17) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      tauto
    simp only [h1731_bool, Bool.false_eq_true, ↓reduceIte] at hpair_item
    by_cases h31_in : q₃ = 31 ∨ q₄ = 31
    · have h31_bool : (!(q₃ == 31 || q₄ == 31)) = false := by
        simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq]
        exact h31_in
      simp only [h31_bool, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hpair_item
      set lhs : ℕ := 100 * P.p * (qo - 1)
      set rhs : ℕ := 93 * (P.p + 1) * qo
      have hrhs_lt : rhs < lhs := hpair_item.1
      set ub : ℕ := (lhs - 1) / (lhs - rhs)
      set ub' : ℕ := if m5Opt == 0 then ub else min ub m5Opt
      have hq5_le_ub : q₅ ≤ ub := by
        have hDq5 : (lhs - rhs) * q₅ ≤ lhs - 1 := by
          have h1 : lhs = (lhs - rhs) + rhs := by omega
          have h2 : ((lhs - rhs) + rhs) * (q₅ - 1) < rhs * q₅ := by
            rw [← h1]
            simpa only [lhs, rhs, mul_assoc] using hab100
          have h3 : ((lhs - rhs) + rhs) * (q₅ - 1) + ((lhs - rhs) + rhs) =
              ((lhs - rhs) + rhs) * q₅ := by
            zify [show 1 ≤ q₅ by omega]; ring
          have h4 : ((lhs - rhs) + rhs) * q₅ = (lhs - rhs) * q₅ + rhs * q₅ := by ring
          omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < lhs - rhs)).mpr (by simpa only [mul_comm] using hDq5)
      have hq5_le_ub' : q₅ ≤ ub' := by
        rcases hm5_ok with rfl | ⟨hm5_pos, hq5_le⟩
        · simp only [ub', beq_self_eq_true, ↓reduceIte]; exact hq5_le_ub
        · have hne0 : (m5Opt == 0) = false := beq_false_of_ne (by omega)
          simp only [ub', hne0, Bool.false_eq_true, ↓reduceIte]
          exact le_min hq5_le_ub hq5_le
      have hitem := hpair_item.2
      change (if ub' ≤ q₄ then true else _) = true at hitem
      have hitem' : allPrimeRangeK6R (fun q₅ ↦
          (q₃ == 29 && q₄ == 31 && q₅ == 83 && P.p == 29) ||
            hasKillerWitnessK6R [3, 5, q₃, q₄, q₅] P.p) (q₄ + 1) (ub' - q₄) = true := by
        split_ifs at hitem with hle_ub
        · omega
        · exact hitem
      have hq5_chk := allPrimeRangeK6R_spec _ (ub' - q₄) (q₄ + 1) q₅ hitem'
        (by omega) (by omega) hq5_p
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq5_chk
      rcases hq5_chk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp29⟩ | hw
      · have h3_even : Even (n.factorization 3) := (hspec.2.1 3 h3_m (by omega)).1
        have h31_even : Even (n.factorization 31) := (hspec.2.1 31 hq4_m (by omega)).1
        have h83_even : Even (n.factorization 83) := (hspec.2.1 83 hq5_m (by omega)).1
        have hf_sum := factorization_five_primes_sigma_k6r hperf hpf h53 h34 h45 hp3 (by decide)
        have hf3 : (σ 1 (3 ^ n.factorization 3)).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (not_three_dvd_sigma_self_pow_k6r _)
        have hf5 : (σ 1 (5 ^ n.factorization 5)).factorization 3 = 0 := by
          rw [hv5, sigma_one_pow_two_k6 hp5]
          exact Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 1 + 5 + 5 ^ 2))
        have hf29 : (σ 1 (29 ^ n.factorization 29)).factorization 3 = 1 := by
          rw [← hp29, hspec.1.2.1, hα1, sigma_one_pow_one_k6 P.hp_prime, hp29]
          have h30 : (1 + 29 : ℕ) = 3 * 10 := by decide
          rw [h30, Nat.factorization_mul (by decide) (by decide), FunLike.coe_add, Pi.add_apply,
            hp3.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 10))]
        have hf83 : (σ 1 (83 ^ n.factorization 83)).factorization 3 = 0 := by
          refine Nat.factorization_eq_zero_of_not_dvd fun h3_83 ↦ ?_
          have := mod_three_eq_one_of_three_dvd_sigma_even_k6r hq5_p (by decide) h83_even h3_83
          omega
        have hfq4_pos : (σ 1 (31 ^ n.factorization 31)).factorization 3 ≠ 0 := by
          rcases h3_even with ⟨k, hk⟩
          omega
        have h3_31 : 3 ∣ σ 1 (31 ^ n.factorization 31) := Nat.dvd_of_factorization_pos hfq4_pos
        have h3_exp := three_dvd_exp_of_three_dvd_sigma_k6r hq4_p (by decide) h3_31
        have hσ2_dvd : σ 1 (31 ^ 2) ∣ σ 1 (31 ^ n.factorization 31) := by
          simpa only [show (3 : ℕ) - 1 = 2 by decide] using
            sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 3) hq4_p (by decide) h3_exp
        have hσ_dvd_2n : σ 1 (31 ^ n.factorization 31) ∣ 2 * n := by
          rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
          exact Finset.dvd_prod_of_mem _ hq4_m
        have h331_dvd : 331 ∣ σ 1 (31 ^ 2) := by
          rw [sigma_one_pow_two_k6 hq4_p]
          decide
        have h331_mem : (331 : ℕ) ∈ n.primeFactors :=
          mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide)
            (dvd_trans h331_dvd (dvd_trans hσ2_dvd hσ_dvd_2n)) (by norm_num) dvd_rfl
        rw [hpf] at h331_mem
        simp only [mem_insert, mem_singleton] at h331_mem
        omega
      · exact hasKillerWitnessK6R_contra hodd hperf P hpf h53 h34 h45 hw
    · have h31_not : q₃ ≠ 31 ∧ q₄ ≠ 31 := by tauto
      have h31_bool : (!(q₃ == 31 || q₄ == 31)) = true := by
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact h31_not
      simp only [h31_bool, ↓reduceIte] at hpair_item
      have hq5_eq31 : q₅ = 31 := by
        rw [hpf] at h31_mem
        simp only [mem_insert, mem_singleton] at h31_mem
        rcases h31_mem with h | h | h | h | h
        · omega
        · omega
        · exact absurd h.symm h31_not.1
        · exact absurd h.symm h31_not.2
        · exact h.symm
      subst hq5_eq31
      have hcond_31 : (q₄ < 31 && (m5Opt == 0 || 31 ≤ m5Opt) &&
          100 * P.p * (qo - 1) * 30 < 93 * (P.p + 1) * qo * 31) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
        refine ⟨⟨h45, ?_⟩, ?_⟩
        · rcases hm5_ok with rfl | ⟨_, hle⟩
          · exact Or.inl rfl
          · exact Or.inr hle
        · simpa only [show (31 : ℕ) - 1 = 30 by decide] using hab100
      simp only [hcond_31, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair_item
      rcases hpair_item with ⟨⟨rfl, rfl⟩, hp29⟩ | hw
      · have h3_even : Even (n.factorization 3) := (hspec.2.1 3 h3_m (by omega)).1
        have h23_even : Even (n.factorization 23) := (hspec.2.1 23 hq3_m (by omega)).1
        have h31_even : Even (n.factorization 31) := (hspec.2.1 31 hq5_m (by omega)).1
        have hf_sum := factorization_five_primes_sigma_k6r hperf hpf h53 h34 h45 hp3 (by decide)
        have hf3 : (σ 1 (3 ^ n.factorization 3)).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (not_three_dvd_sigma_self_pow_k6r _)
        have hf5 : (σ 1 (5 ^ n.factorization 5)).factorization 3 = 0 := by
          rw [hv5, sigma_one_pow_two_k6 hp5]
          exact Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 1 + 5 + 5 ^ 2))
        have hf23 : (σ 1 (23 ^ n.factorization 23)).factorization 3 = 0 := by
          refine Nat.factorization_eq_zero_of_not_dvd fun h3_23 ↦ ?_
          have := mod_three_eq_one_of_three_dvd_sigma_even_k6r hq3_p (by decide) h23_even h3_23
          omega
        have hf29 : (σ 1 (29 ^ n.factorization 29)).factorization 3 = 1 := by
          rw [← hp29, hspec.1.2.1, hα1, sigma_one_pow_one_k6 P.hp_prime, hp29]
          have h30 : (1 + 29 : ℕ) = 3 * 10 := by decide
          rw [h30, Nat.factorization_mul (by decide) (by decide), FunLike.coe_add, Pi.add_apply,
            hp3.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 10))]
        have hfq5_pos : (σ 1 (31 ^ n.factorization 31)).factorization 3 ≠ 0 := by
          rcases h3_even with ⟨k, hk⟩
          omega
        have h3_31 : 3 ∣ σ 1 (31 ^ n.factorization 31) := Nat.dvd_of_factorization_pos hfq5_pos
        have h3_exp := three_dvd_exp_of_three_dvd_sigma_k6r hq5_p (by decide) h3_31
        have hσ2_dvd : σ 1 (31 ^ 2) ∣ σ 1 (31 ^ n.factorization 31) := by
          simpa only [show (3 : ℕ) - 1 = 2 by decide] using
            sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 3) hq5_p (by decide) h3_exp
        have hσ_dvd_2n : σ 1 (31 ^ n.factorization 31) ∣ 2 * n := by
          rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
          exact Finset.dvd_prod_of_mem _ hq5_m
        have h331_dvd : 331 ∣ σ 1 (31 ^ 2) := by
          rw [sigma_one_pow_two_k6 hq5_p]
          decide
        have h331_mem : (331 : ℕ) ∈ n.primeFactors :=
          mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide)
            (dvd_trans h331_dvd (dvd_trans hσ2_dvd hσ_dvd_2n)) (by norm_num) dvd_rfl
        rw [hpf] at h331_mem
        simp only [mem_insert, mem_singleton] at h331_mem
        omega
      · exact hasKillerWitnessK6R_contra hodd hperf P hpf h53 h34 h45 hw

private theorem regime3_v5_ge6_contra_k6r {n q₃ q₄ q₅ m5Opt : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_mem : P.p = q₃ ∨ P.p = q₄) (hα1 : P.α = 1)
    (hv5_ge6 : 6 ≤ n.factorization 5)
    (hm5_ok : m5Opt = 0 ∨ (0 < m5Opt ∧ q₅ ≤ m5Opt))
    (hchk : checkRegime3V5Ge6PairK6R q₃ q₄ m5Opt = true) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hp5 : Nat.Prime 5 := by decide
  have h3_m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hq5_m : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  obtain ⟨hq5_p, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq5_m
  have hspec := odd_perfect_factorization_spec_k6 hperf P
  unfold checkRegime3V5Ge6PairK6R at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hq4_ub : q₄ ≤ 509 := hchk.1
  have hchk2 := hchk.2
  split_ifs at hchk2 with hvac
  · simp only [Bool.not_eq_true'] at hvac
    rcases hm5_ok with hm0 | ⟨_, hq5_le⟩
    · omega
    · exact anyPrimeRangeK6R_false_of_prime_mem (m5Opt - q₄) (q₄ + 1) q₅ hvac.2
        (by omega) (by omega) hq5_p
  · obtain ⟨hp_mod4, hp_sm⟩ := euler_elig_smooth_k6r hperf P hpf h53 h34 h45 hq4_ub (Or.inr hp_mem)
    set qo : ℕ := if P.p = q₃ then q₄ else q₃
    have hqo_eq : (P.p = q₃ ∧ qo = q₄) ∨ (P.p = q₄ ∧ qo = q₃) := by
      rcases hp_mem with h | h
      · left; exact ⟨h, by simp [qo, h]⟩
      · right; exact ⟨h, by simp [qo, h, show q₄ ≠ q₃ by omega]⟩
    have hqo_m : qo ∈ n.primeFactors := by
      rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> rw [hqo_e] <;> assumption
    have hqo_p : qo.Prime := Nat.prime_of_mem_primeFactors hqo_m
    have hp_mem_list : (P.p, qo) ∈ ([(q₃, q₄), (q₄, q₃)] : List (ℕ × ℕ)) := by
      rcases hqo_eq with ⟨hp_e, hqo_e⟩ | ⟨hp_e, hqo_e⟩ <;> simp [hp_e, hqo_e]
    rw [List.all_eq_true] at hchk2
    have hitem := hchk2 (P.p, qo) hp_mem_list
    dsimp only at hitem
    split_ifs at hitem with hcond'
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hitem
      have hp125 : ¬ (125 ∣ P.p + 1) := fun h125 ↦ hitem.1 (Nat.mod_eq_zero_of_dvd h125)
      have hnot_both_mod5 : ¬ (P.p % 5 = 1 ∧ qo % 5 = 1) := by
        intro hboth
        rcases hitem.2 with h | h
        · exact h hboth.1
        · exact h hboth.2
      have hfp_le2 : (σ 1 (P.p ^ n.factorization P.p)).factorization 5 ≤ 2 := by
        rw [hspec.1.2.1, hα1, sigma_one_pow_one_k6 P.hp_prime]
        by_contra hgt2
        have h3 : 3 ≤ (1 + P.p).factorization 5 := by omega
        have h125 : (5 : ℕ) ^ 3 ∣ 1 + P.p := dvd_trans (Nat.pow_dvd_pow 5 h3) (Nat.ordProj_dvd _ 5)
        rw [show (5 : ℕ) ^ 3 = 125 by decide, add_comm] at h125
        exact hp125 h125
      have h3_even : Even (n.factorization 3) := (hspec.2.1 3 h3_m (by omega)).1
      have hqo_even : Even (n.factorization qo) :=
        (hspec.2.1 qo hqo_m (by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega)).1
      have hq5_even : Even (n.factorization q₅) := (hspec.2.1 q₅ hq5_m (by omega)).1
      have hf_sum := factorization_five_primes_sigma_k6r hperf hpf h53 h34 h45 hp5 (by decide)
      have hf5 : (σ 1 (5 ^ n.factorization 5)).factorization 5 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_five_dvd_sigma_self_pow_k6r _)
      have hf3 : (σ 1 (3 ^ n.factorization 3)).factorization 5 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_five_dvd_sigma_three_pow_even_k6r _ h3_even)
      have hfp_qo_q5 :
          (σ 1 (P.p ^ n.factorization P.p)).factorization 5 +
            (σ 1 (qo ^ n.factorization qo)).factorization 5 +
            (σ 1 (q₅ ^ n.factorization q₅)).factorization 5 = n.factorization 5 := by
        rcases hqo_eq with ⟨hpeq, hqoeq⟩ | ⟨hpeq, hqoeq⟩
        · rw [← hpeq, ← hqoeq] at hf_sum
          omega
        · rw [← hpeq, ← hqoeq] at hf_sum
          omega
      by_cases hqo_ge3 : 3 ≤ (σ 1 (qo ^ n.factorization qo)).factorization 5
      · have h125_qo : 125 ∣ σ 1 (qo ^ n.factorization qo) := by
          have hpow : (5 : ℕ) ^ 3 ∣ σ 1 (qo ^ n.factorization qo) :=
            dvd_trans (Nat.pow_dvd_pow 5 hqo_ge3) (Nat.ordProj_dvd _ 5)
          simpa only [show (5 : ℕ) ^ 3 = 125 by decide] using hpow
        have h5_qo : 5 ∣ σ 1 (qo ^ n.factorization qo) := dvd_trans (by decide : 5 ∣ 125) h125_qo
        have hqo_ne5 : qo ≠ 5 := by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega
        have hqo_mod5 : qo % 5 = 1 :=
          mod_five_eq_one_of_five_dvd_sigma_even_k6r hqo_p hqo_ne5 hqo_even h5_qo
        exact cyclotomic_five_chain_contra_k6 hodd hperf hpf h53 h34 h45 hqo_m
          (by rcases hqo_eq with ⟨_, hqo_e⟩ | ⟨_, hqo_e⟩ <;> omega) hqo_ne5 hqo_mod5 h125_qo
      · have hq5_ge2 : 2 ≤ (σ 1 (q₅ ^ n.factorization q₅)).factorization 5 := by omega
        have h25_q5 : 25 ∣ σ 1 (q₅ ^ n.factorization q₅) := by
          have hpow : (5 : ℕ) ^ 2 ∣ σ 1 (q₅ ^ n.factorization q₅) :=
            dvd_trans (Nat.pow_dvd_pow 5 hq5_ge2) (Nat.ordProj_dvd _ 5)
          simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using hpow
        have h5_q5 : 5 ∣ σ 1 (q₅ ^ n.factorization q₅) := dvd_trans (by decide : 5 ∣ 25) h25_q5
        have hq5_mod5 : q₅ % 5 = 1 :=
          mod_five_eq_one_of_five_dvd_sigma_even_k6r hq5_p (by omega) hq5_even h5_q5
        by_cases hp_mod5 : P.p % 5 = 1
        · refine cyclotomic_five_two_contra_k6r (a := P.p) hodd hperf hq5_m hq5_mod5 h25_q5
            fun r hr hr3 hr5 hrq hr1 ↦ ?_
          rw [hpf] at hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hr3
          · exact absurd rfl hr5
          · rcases hqo_eq with ⟨hpeq, hqoeq⟩ | ⟨hpeq, hqoeq⟩
            · exact hpeq.symm
            · exfalso; exact hnot_both_mod5 ⟨hp_mod5, hqoeq ▸ hr1⟩
          · rcases hqo_eq with ⟨hpeq, hqoeq⟩ | ⟨hpeq, hqoeq⟩
            · exfalso; exact hnot_both_mod5 ⟨hp_mod5, hqoeq ▸ hr1⟩
            · exact hpeq.symm
          · exact absurd rfl hrq
        · refine cyclotomic_five_two_contra_k6r (a := qo) hodd hperf hq5_m hq5_mod5 h25_q5
            fun r hr hr3 hr5 hrq hr1 ↦ ?_
          rw [hpf] at hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hr3
          · exact absurd rfl hr5
          · rcases hqo_eq with ⟨hpeq, hqoeq⟩ | ⟨hpeq, hqoeq⟩
            · exact absurd (hpeq ▸ hr1) hp_mod5
            · exact hqoeq.symm
          · rcases hqo_eq with ⟨hpeq, hqoeq⟩ | ⟨hpeq, hqoeq⟩
            · exact hqoeq.symm
            · exact absurd (hpeq ▸ hr1) hp_mod5
          · exact absurd rfl hrq
    · exact absurd ⟨beq_iff_eq.mpr hp_mod4, hp_sm⟩ hcond'

theorem regime3_euler_q3_q4_alpha_one_contra_k6r {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_mem : P.p = q₃ ∨ P.p = q₄) (hα1 : P.α = 1) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hp5 : Nat.Prime 5 := by decide
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hspec := odd_perfect_factorization_spec_k6 hperf P
  have hp_ne5 : 5 ≠ P.p := by rcases hp_mem with h | h <;> omega
  have hv5_even : Even (n.factorization 5) ∧ 2 ≤ n.factorization 5 := hspec.2.1 5 h5_m hp_ne5
  by_cases hv5_eq4 : n.factorization 5 = 4
  · have hσ_dvd : σ 1 (5 ^ n.factorization 5) ∣ 2 * n := by
      rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
      exact Finset.dvd_prod_of_mem _ h5_m
    rw [hv5_eq4, sigma_one_pow_four_k6 hp5] at hσ_dvd
    have h11_dvd : 11 ∣ 1 + 5 + 5 ^ 2 + 5 ^ 3 + 5 ^ 4 := by decide
    have h71_dvd : 71 ∣ 1 + 5 + 5 ^ 2 + 5 ^ 3 + 5 ^ 4 := by decide
    have h11_m : (11 : ℕ) ∈ n.primeFactors :=
      mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide) (dvd_trans h11_dvd hσ_dvd) (by decide) dvd_rfl
    have h71_m : (71 : ℕ) ∈ n.primeFactors :=
      mem_primeFactors_of_dvd_two_mul_k6r hperf (by decide) (dvd_trans h71_dvd hσ_dvd) (by norm_num) dvd_rfl
    have hq3_eq11 : q₃ = 11 := by
      have h3_m : q₃ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have h3o := (odd_prime_mem_primeFactors_k6 hodd h3_m).2.1
      have := Nat.odd_iff.mp h3o
      have hne7 : q₃ ≠ 7 := fun h7 ↦ by
        have h3m : (3 : ℕ) ∈ n.primeFactors := by rw [hpf]; simp
        have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors h3m) (Nat.dvd_of_mem_primeFactors h5_m)
        exact sylvester_not_dvd_105 n hodd hperf
          ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (h7 ▸ Nat.dvd_of_mem_primeFactors h3_m))
      have hne9 : q₃ ≠ 9 := fun h9 ↦ by
        have h3p := (odd_prime_mem_primeFactors_k6 hodd h3_m).1
        rw [h9] at h3p
        exact absurd h3p (by decide)
      rw [hpf] at h11_m
      simp only [mem_insert, mem_singleton] at h11_m
      rcases h11_m with h | h | h | h | h <;> omega
    have hq4_eq13 : q₄ = 13 := by
      obtain ⟨_, _, _, hq11⟩ := five_primes_classification_k6 hodd hperf P hpf h53 h34 h45
      rcases hq11 hq3_eq11 with h | ⟨hp5', _⟩
      · exact h
      · exact absurd hp5' hp_ne5.symm
    refine not_euler_11_or_13_of_five_primes_k6r hodd hperf P hpf h53 h34 h45 ?_
    rcases hp_mem with h | h
    · exact Or.inl (h.trans hq3_eq11)
    · exact Or.inr (h.trans hq4_eq13)
  · obtain ⟨hq3_mem, hge17, hq13, hq11⟩ := five_primes_classification_k6 hodd hperf P hpf h53 h34 h45
    have hq3_cases : q₃ = 11 ∨ q₃ = 13 ∨ 17 ≤ q₃ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_mem
      rcases hq3_mem with rfl | rfl | h <;> omega
    rcases hq3_cases with rfl | rfl | h17
    · rcases hq11 rfl with rfl | ⟨hp5', _⟩
      · exact not_euler_11_or_13_of_five_primes_k6r hodd hperf P hpf h53 h34 h45 hp_mem
      · exact absurd hp5' hp_ne5.symm
    · by_cases hv5_eq2 : n.factorization 5 = 2
      · rcases (hq13 rfl).1 with hmem | ⟨m₅, hmem, hq5_le⟩
        · exact regime3_v5_two_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_eq2
            (Or.inl rfl) (List.all_eq_true.mp checkRegime3V5Two_q13_u_k6r (13, q₄) hmem)
        · exact regime3_v5_two_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_eq2
            (Or.inr ⟨by omega, hq5_le⟩)
            (List.all_eq_true.mp checkRegime3V5Two_q13_b_k6r (13, q₄, m₅) hmem)
      · have hv5_ge6 : 6 ≤ n.factorization 5 := by rcases hv5_even.1 with ⟨k, hk⟩; omega
        rcases (hq13 rfl).1 with hmem | ⟨m₅, hmem, hq5_le⟩
        · exact regime3_v5_ge6_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_ge6
            (Or.inl rfl) (List.all_eq_true.mp checkRegime3V5Ge6_q13_u_k6r (13, q₄) hmem)
        · exact regime3_v5_ge6_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_ge6
            (Or.inr ⟨by omega, hq5_le⟩)
            (List.all_eq_true.mp checkRegime3V5Ge6_q13_b_k6r (13, q₄, m₅) hmem)
    · by_cases hv5_eq2 : n.factorization 5 = 2
      · rcases hge17 h17 with hmem | ⟨m₅, hmem, hq5_le⟩
        · exact regime3_v5_two_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_eq2
            (Or.inl rfl) (all_of_three_batches_k6r _ _ checkRegime3V5Two_ge17_u1_k6r
              checkRegime3V5Two_ge17_u2_k6r checkRegime3V5Two_ge17_u3_k6r (q₃, q₄) hmem)
        · exact regime3_v5_two_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_eq2
            (Or.inr ⟨by omega, hq5_le⟩) (all_of_four_batches_k6r _ _ checkRegime3V5Two_ge17_b1_k6r
              checkRegime3V5Two_ge17_b2_k6r checkRegime3V5Two_ge17_b3_k6r
              checkRegime3V5Two_ge17_b4_k6r (q₃, q₄, m₅) hmem)
      · have hv5_ge6 : 6 ≤ n.factorization 5 := by rcases hv5_even.1 with ⟨k, hk⟩; omega
        rcases hge17 h17 with hmem | ⟨m₅, hmem, hq5_le⟩
        · exact regime3_v5_ge6_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_ge6
            (Or.inl rfl) (all_of_three_batches_k6r _ _ checkRegime3V5Ge6_ge17_u1_k6r
              checkRegime3V5Ge6_ge17_u2_k6r checkRegime3V5Ge6_ge17_u3_k6r (q₃, q₄) hmem)
        · exact regime3_v5_ge6_contra_k6r hodd hperf P hpf h53 h34 h45 hp_mem hα1 hv5_ge6
            (Or.inr ⟨by omega, hq5_le⟩) (all_of_four_batches_k6r _ _ checkRegime3V5Ge6_ge17_b1_k6r
              checkRegime3V5Ge6_ge17_b2_k6r checkRegime3V5Ge6_ge17_b3_k6r
              checkRegime3V5Ge6_ge17_b4_k6r (q₃, q₄, m₅) hmem)

theorem five_primes_forces_euler_eq_q5_k6r {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) :
    P.p = q₅ := by
  have hp_mem : P.p ∈ n.primeFactors := (odd_perfect_factorization_spec_k6 hperf P).1.1
  rw [hpf] at hp_mem
  simp only [mem_insert, mem_singleton] at hp_mem
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hp_mem with hp3 | hp5 | hpq3 | hpq4 | hpq5
  · have := P.hp4
    omega
  · rcases hα_cases with hα1 | hα5
    · exact absurd (regime2_euler_five_alpha_one_contra_k6r hodd hperf P hpf h53 h34 h45 hp5 hα1) id
    · exact absurd (regime1_euler_alpha_ge_five_contra_k6r hodd hperf P hpf h53 h34 h45
        (Or.inl hp5) hα5) id
  · rcases hα_cases with hα1 | hα5
    · exact absurd (regime3_euler_q3_q4_alpha_one_contra_k6r hodd hperf P hpf h53 h34 h45
        (Or.inl hpq3) hα1) id
    · exact absurd (regime1_euler_alpha_ge_five_contra_k6r hodd hperf P hpf h53 h34 h45
        (Or.inr (Or.inl hpq3)) hα5) id
  · rcases hα_cases with hα1 | hα5
    · exact absurd (regime3_euler_q3_q4_alpha_one_contra_k6r hodd hperf P hpf h53 h34 h45
        (Or.inr hpq4) hα1) id
    · exact absurd (regime1_euler_alpha_ge_five_contra_k6r hodd hperf P hpf h53 h34 h45
        (Or.inr (Or.inr hpq4)) hα5) id
  · exact hpq5

end Strategy.Proofs
