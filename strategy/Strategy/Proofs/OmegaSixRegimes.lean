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

end Strategy.Proofs
