module

public import Mathlib.Data.Nat.Prime.Basic
public import Strategy.Proofs.EisensteinPhi3
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Linking Map and Co-Linking Obstructions for `Φ₃(q) = q² + q + 1`

Elementary `ℕ`/`ℤ` lemmas governing prime factorizations of `q² + q + 1` and the
linking map `ℓ : S_{2,2} ∪ S_{3,1} → Q₀`, combining modular arithmetic with the
Eisenstein obstructions from `Strategy.Proofs.EisensteinPhi3`.

Zero `ℝ`, zero `sorry`, zero `axiom`, zero `native_decide`, zero global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs

private theorem int_prime_dvd_mul {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p : ℤ) ∣ x * y) : (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  have hnat : p ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp h
  rcases hp.dvd_mul.mp hnat with hx | hy
  · exact Or.inl (Int.natCast_dvd.mpr hx)
  · exact Or.inr (Int.natCast_dvd.mpr hy)

private theorem exists_nat_phi3_of_int (t : ℤ) :
    ∃ s : ℕ, ((s ^ 2 + s + 1 : ℕ) : ℤ) = t ^ 2 + t + 1 := by
  by_cases h : 0 ≤ t
  · refine ⟨t.toNat, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg h]
  · refine ⟨(-t - 1).toNat, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem exists_nat_phi3_div3_of_int (t : ℤ) :
    ∃ s : ℕ, ((3 * s ^ 2 + 3 * s + 1 : ℕ) : ℤ) = 3 * t ^ 2 + 3 * t + 1 := by
  by_cases h : 0 ≤ t
  · refine ⟨t.toNat, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg h]
  · refine ⟨(-t - 1).toNat, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-! ### Part 1 — Basic Properties of `Φ₃(q) = q² + q + 1` -/

/-- `q² + q + 1` is always odd. -/
theorem phi3_odd (q : ℕ) : Odd (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
  · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩

/-- `3 ∣ q² + q + 1 ↔ q % 3 = 1`. -/
theorem three_dvd_phi3_iff (q : ℕ) : 3 ∣ q ^ 2 + q + 1 ↔ q % 3 = 1 := by
  have hq : q = 3 * (q / 3) + q % 3 := (Nat.div_add_mod q 3).symm
  have hlt : q % 3 < 3 := Nat.mod_lt q (by decide)
  set a := q / 3
  set r := q % 3
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with hr | hr | hr
  · rw [hq, hr]
    constructor
    · rintro ⟨m, hm⟩
      have : 3 * (3 * a ^ 2 + a) + 1 = 3 * m := by linarith
      omega
    · omega
  · rw [hq, hr]
    constructor
    · intro _; rfl
    · intro _
      exact ⟨3 * a ^ 2 + 3 * a + 1, by ring⟩
  · rw [hq, hr]
    constructor
    · rintro ⟨m, hm⟩
      have : 3 * (3 * a ^ 2 + 5 * a + 2) + 1 = 3 * m := by linarith
      omega
    · omega

/-- `9` never divides `q² + q + 1`. -/
theorem not_nine_dvd_phi3 (q : ℕ) : ¬ (9 ∣ q ^ 2 + q + 1) := by
  rintro ⟨m, hm⟩
  have hq : q = 9 * (q / 9) + q % 9 := (Nat.div_add_mod q 9).symm
  have hlt : q % 9 < 9 := Nat.mod_lt q (by decide)
  set a := q / 9
  set r := q % 9
  have hmod : (r ^ 2 + r + 1) % 9 = 0 := by
    have hcalc : q ^ 2 + q + 1 = 9 * (9 * a ^ 2 + 2 * a * r + a) + (r ^ 2 + r + 1) := by
      rw [hq]; ring
    omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;> (rw [h] at hmod; omega)

/-- Every prime divisor `r` of `q² + q + 1` satisfies `r = 3` or `r % 3 = 1`. -/
theorem phi3_prime_factor_mod_three {q r : ℕ} (hr : r.Prime) (hdvd : r ∣ q ^ 2 + q + 1) :
    r = 3 ∨ r % 3 = 1 := by
  have hne2 : r ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have hodd := phi3_odd q
    rcases hodd with ⟨k, hk⟩
    rcases hdvd with ⟨m, hm⟩
    omega
  by_cases h3 : r = 3
  · exact Or.inl h3
  · right
    have hr5 : 5 ≤ r := by
      have h2 := hr.two_le
      have hne4 : r ≠ 4 := fun h ↦ by rw [h] at hr; exact absurd hr (by decide)
      omega
    have hrem : r % 3 = 1 ∨ r % 3 = 2 := by
      have hne0 : r % 3 ≠ 0 := by
        intro h0
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        rcases hr.eq_one_or_self_of_dvd 3 h3r with h1 | h3'
        · omega
        · exact h3 h3'.symm
      omega
    rcases hrem with h1 | h2
    · exact h1
    · exfalso
      have : Fact r.Prime := ⟨hr⟩
      have hzero : ((q : ZMod r) ^ 2 + (q : ZMod r) + 1) = 0 := by
        have hz : ((q ^ 2 + q + 1 : ℕ) : ZMod r) = 0 :=
          (ZMod.natCast_eq_zero_iff (q ^ 2 + q + 1) r).mpr hdvd
        push_cast at hz
        exact hz
      have hcube : (q : ZMod r) ^ 3 = 1 := by
        have hdiff : (q : ZMod r) ^ 3 - 1 = ((q : ZMod r) - 1) * ((q : ZMod r) ^ 2 + (q : ZMod r) + 1) := by
          ring
        rw [hzero, mul_zero] at hdiff
        exact sub_eq_zero.mp hdiff
      have hq_ne0 : (q : ZMod r) ≠ 0 := by
        intro hq0
        rw [hq0] at hzero
        simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hzero
        exact one_ne_zero hzero
      have hfermat : (q : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne0
      have hr_sub : r - 1 = 3 * ((r - 2) / 3) + 1 := by omega
      rw [hr_sub, pow_succ, pow_mul, hcube, one_pow, one_mul] at hfermat
      rw [hfermat] at hzero
      have h3z : ((3 : ℕ) : ZMod r) = 0 := by
        push_cast
        have : (1 : ZMod r) ^ 2 + 1 + 1 = 3 := by ring
        rwa [← this]
      have hr3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3z
      have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hr3
      omega

/-- `q² + q + 1` is never a perfect square for `1 ≤ q`. -/
theorem phi3_not_sq {q r : ℕ} (hq : 1 ≤ q) : q ^ 2 + q + 1 ≠ r ^ 2 := by
  intro heq
  have h1 : q ^ 2 < r ^ 2 := by nlinarith
  have h2 : r ^ 2 < (q + 1) ^ 2 := by nlinarith
  have hlt1 : q < r := by nlinarith
  have hlt2 : r < q + 1 := by nlinarith
  omega

/-- `q ↦ q² + q + 1` is injective on `ℕ`. -/
theorem phi3_inj {q₁ q₂ : ℕ} (h : q₁ ^ 2 + q₁ + 1 = q₂ ^ 2 + q₂ + 1) : q₁ = q₂ := by
  nlinarith

/-! ### Part 2 — Lemmas 3.4 & 3.5 (`S_{2,2}` Structure) -/

/-- **Lemma 3.4**: If `a` is an odd prime with `a ≡ 2 (mod 3)` and `a² + a + 1 = c * d`
with primes `d < c`, then `c ∉ Q₁`. -/
theorem lemma_3_4 {a c d : ℕ} (ha : a.Prime) (_ha_odd : Odd a) (_ha3 : a % 3 = 2)
    (hc : c.Prime) (hd : d.Prime) (hdc : d < c) (heq : a ^ 2 + a + 1 = c * d) :
    ¬ IsQ1Prime c := by
  rintro ⟨_, b, hb, hb5, _, hbc⟩
  have ha_lt : a < c := by nlinarith
  have hb_lt : b < c := by nlinarith
  have hab_ne : a ≠ b := by
    intro h
    rw [h] at heq
    have hc_pos : 0 < c := hc.pos
    have : c * d = c * 1 := by linarith
    have hd1 : d = 1 := Nat.eq_of_mul_eq_mul_left hc_pos this
    exact hd.ne_one hd1
  have hcdvd : (c : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b + 1) := by
    refine ⟨(d : ℤ) - 1, ?_⟩
    have heqz : (a : ℤ) ^ 2 + a + 1 = (c : ℤ) * d := by exact_mod_cast heq
    have hbcz : (b : ℤ) ^ 2 + b + 1 = (c : ℤ) := by exact_mod_cast hbc
    linarith
  rcases int_prime_dvd_mul hc hcdvd with hsub | hadd
  · rcases hsub with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have : a = b := by omega
    exact hab_ne this
  · rcases hadd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    have habc : a + b + 1 = c := by omega
    have ha_sq : a = b ^ 2 := by nlinarith
    have hb_dvd : b ∣ a := ⟨b, by rw [ha_sq, sq]⟩
    rcases ha.eq_one_or_self_of_dvd b hb_dvd with hb1 | hba
    · omega
    · rw [hba] at ha_sq
      nlinarith

/-- **Lemma 3.5**: Injectivity of the largest prime factor on `S_{2,2}` (`a ≡ b ≡ 2 mod 3`). -/
theorem lemma_3_5 {a b c d₁ d₂ : ℕ} (_ha : a.Prime) (_hb : b.Prime)
    (_ha_odd : Odd a) (_hb_odd : Odd b) (ha3 : a % 3 = 2) (hb3 : b % 3 = 2)
    (hc : c.Prime) (_hd₁ : d₁.Prime) (_hd₂ : d₂.Prime) (hd₁c : d₁ < c) (hd₂c : d₂ < c)
    (heq₁ : a ^ 2 + a + 1 = c * d₁) (heq₂ : b ^ 2 + b + 1 = c * d₂) : a = b := by
  have ha_lt : a < c := by nlinarith
  have hb_lt : b < c := by nlinarith
  have hc_mod : c % 3 = 1 := by
    have hcdvd : c ∣ a ^ 2 + a + 1 := ⟨d₁, heq₁⟩
    rcases phi3_prime_factor_mod_three hc hcdvd with h3 | h1
    · exfalso
      rw [h3] at hcdvd
      have := (three_dvd_phi3_iff a).mp hcdvd
      omega
    · exact h1
  by_contra hab_ne
  have hcdvd : (c : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b + 1) := by
    refine ⟨(d₁ : ℤ) - d₂, ?_⟩
    have h1z : (a : ℤ) ^ 2 + a + 1 = (c : ℤ) * d₁ := by exact_mod_cast heq₁
    have h2z : (b : ℤ) ^ 2 + b + 1 = (c : ℤ) * d₂ := by exact_mod_cast heq₂
    linarith
  rcases int_prime_dvd_mul hc hcdvd with hsub | hadd
  · rcases hsub with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    exact hab_ne (by omega)
  · rcases hadd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    have : a + b + 1 = c := by omega
    omega

/-! ### Part 3 — Swap Exact Formulas and Complete Isolation -/

/-- Exact parameterization of a swap element `v ∈ S_{2,2}^{swap}` (`c ∈ Q₂`):
`c = 3 k² + 3 k + 1`, `v = 3 k² - 1`, `d = 3 k² - 3 k + 1`, and `d ∉ Q₁ ∪ Q₂`. -/
theorem swap_exact_formulas {v c d : ℕ} (_hv : v.Prime) (_hv_odd : Odd v) (hv3 : v % 3 = 2)
    (hc : c.Prime) (_hd : d.Prime) (hdc : d < c) (heq : v ^ 2 + v + 1 = c * d)
    (hcQ2 : IsQ2Prime c) :
    ∃ k : ℕ, 2 ≤ k ∧ Even k ∧
      c = 3 * k ^ 2 + 3 * k + 1 ∧ v = 3 * k ^ 2 - 1 ∧ d = 3 * k ^ 2 - 3 * k + 1 ∧
      ¬ IsQ1Prime d ∧ ¬ IsQ2Prime d := by
  obtain ⟨k, hk2, hk_ev, hb_prime, hc_eq⟩ := isQ2Prime_param hcQ2
  set b := 3 * k + 1
  have hv_lt : v < c := by nlinarith
  have hb_lt : b < c := by dsimp only [b]; nlinarith
  have hvb_ne : v ≠ b := by omega
  have hb_phi : b ^ 2 + b + 1 = 3 * c := by dsimp only [b]; nlinarith
  have hcdvd : (c : ℤ) ∣ ((v : ℤ) - b) * ((v : ℤ) + b + 1) := by
    refine ⟨(d : ℤ) - 3, ?_⟩
    have h1z : (v : ℤ) ^ 2 + v + 1 = (c : ℤ) * d := by exact_mod_cast heq
    have h2z : (b : ℤ) ^ 2 + b + 1 = 3 * (c : ℤ) := by exact_mod_cast hb_phi
    linarith
  have hvbc : v + b + 1 = c := by
    rcases int_prime_dvd_mul hc hcdvd with hsub | hadd
    · rcases hsub with ⟨m, hm⟩
      have hm0 : m = 0 := by nlinarith
      rw [hm0, mul_zero] at hm
      exact absurd (by omega : v = b) hvb_ne
    · rcases hadd with ⟨m, hm⟩
      have hm1 : m = 1 := by nlinarith
      rw [hm1, mul_one] at hm
      omega
  have hv_eq : v = 3 * k ^ 2 - 1 := by
    have : 1 ≤ 3 * k ^ 2 := by nlinarith
    omega
  have hd_eq : d = 3 * k ^ 2 - 3 * k + 1 := by
    have hsub1 : 1 ≤ 3 * k ^ 2 := by nlinarith
    have hsub2 : 3 * k ≤ 3 * k ^ 2 := by nlinarith
    have heqz : (v : ℤ) ^ 2 + v + 1 = (c : ℤ) * d := by exact_mod_cast heq
    have hvz : (v : ℤ) = 3 * (k : ℤ) ^ 2 - 1 := by
      have h1 : v + 1 = 3 * k ^ 2 := by omega
      have h1z : (v : ℤ) + 1 = 3 * (k : ℤ) ^ 2 := by exact_mod_cast h1
      linarith
    have hcz : (c : ℤ) = 3 * (k : ℤ) ^ 2 + 3 * k + 1 := by exact_mod_cast hc_eq.symm
    have hfactor : (c : ℤ) * (d : ℤ) = (c : ℤ) * (3 * (k : ℤ) ^ 2 - 3 * k + 1) := by
      nlinarith
    have hc_pos : (0 : ℤ) < c := by exact_mod_cast hc.pos
    have hdz : (d : ℤ) = 3 * (k : ℤ) ^ 2 - 3 * k + 1 := by nlinarith
    zify [hsub2]
    exact hdz
  have hd_not_Q1 : ¬ IsQ1Prime d := fun hdQ1 ↦
    no_phi3_eq_prod_two_Q12 (Or.inr hcQ2) (Or.inl hdQ1) heq
  have hd_not_Q2 : ¬ IsQ2Prime d := fun hdQ2 ↦
    no_phi3_eq_prod_two_Q12 (Or.inr hcQ2) (Or.inr hdQ2) heq
  exact ⟨k, hk2, hk_ev, hc_eq.symm, hv_eq, hd_eq, hd_not_Q1, hd_not_Q2⟩

private theorem swap_iso_s22 {k d g h : ℕ} (hk2 : 2 ≤ k) (hk_ev : Even k)
    (hd : d.Prime) (hdz : (d : ℤ) = 3 * (k : ℤ) ^ 2 - 3 * k + 1)
    (hg_odd : Odd g) (hhd : h < d) (hgh : g ^ 2 + g + 1 = d * h) : False := by
  have hg_lt : (g : ℤ) < d := by
    have : g < d := by nlinarith
    exact_mod_cast this
  have hkz : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  have hx_lt : 3 * (k : ℤ) - 2 < d := by nlinarith
  have hddvd : (d : ℤ) ∣ ((g : ℤ) - (3 * (k : ℤ) - 2)) * ((g : ℤ) + (3 * (k : ℤ) - 2) + 1) := by
    refine ⟨(h : ℤ) - 3, ?_⟩
    have hghz : (g : ℤ) ^ 2 + g + 1 = (d : ℤ) * h := by exact_mod_cast hgh
    nlinarith
  rcases hk_ev with ⟨m, hm⟩
  rcases hg_odd with ⟨j, hj⟩
  have hkm : (k : ℤ) = 2 * m := by omega
  have hgj : (g : ℤ) = 2 * j + 1 := by omega
  rcases int_prime_dvd_mul hd hddvd with hsub | hadd
  · rcases hsub with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · rcases hadd with ⟨q, hq⟩
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    have : 2 * (j : ℤ) + 1 = 2 * (6 * (m : ℤ) ^ 2 - 6 * m + 1) := by nlinarith
    omega

private theorem swap_iso_s31 {k d a e : ℕ} (hk2 : 2 ≤ k) (hk_ev : Even k)
    (hd : d.Prime) (hdz : (d : ℤ) = 3 * (k : ℤ) ^ 2 - 3 * k + 1)
    (ha_odd : Odd a) (ha3 : a % 3 = 1) (hed : e ≤ d) (hae : a ^ 2 + a + 1 = 3 * d * e) : False := by
  have ha_lt : (a : ℤ) < 2 * d := by
    have : a < 2 * d := by nlinarith
    exact_mod_cast this
  have hkz : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  have hx_lt : 3 * (k : ℤ) - 2 < d := by nlinarith
  have hddvd : (d : ℤ) ∣ ((a : ℤ) - (3 * (k : ℤ) - 2)) * ((a : ℤ) + (3 * (k : ℤ) - 2) + 1) := by
    refine ⟨3 * (e : ℤ) - 3, ?_⟩
    have haez : (a : ℤ) ^ 2 + a + 1 = 3 * (d : ℤ) * e := by exact_mod_cast hae
    nlinarith
  rcases hk_ev with ⟨m, hm⟩
  rcases ha_odd with ⟨j, hj⟩
  have hkm : (k : ℤ) = 2 * m := by omega
  have haj : (a : ℤ) = 2 * j + 1 := by omega
  have hamod : (a : ℤ) % 3 = 1 := by omega
  rcases int_prime_dvd_mul hd hddvd with hsub | hadd
  · rcases hsub with ⟨q, hq⟩
    have hlo : -1 < q := by nlinarith
    have hhi : q < 2 := by nlinarith
    have hq_bd : q = 0 ∨ q = 1 := by omega
    rcases hq_bd with rfl | rfl
    · omega
    · have : (a : ℤ) = 3 * ((k : ℤ) ^ 2 - 1) + 2 := by linarith
      omega
  · rcases hadd with ⟨q, hq⟩
    have hlo : 0 < q := by nlinarith
    have hhi : q < 3 := by nlinarith
    have hq_bd : q = 1 ∨ q = 2 := by omega
    rcases hq_bd with rfl | rfl
    · have : 2 * (j : ℤ) + 1 = 2 * (6 * (m : ℤ) ^ 2 - 6 * m + 1) := by nlinarith
      omega
    · have : (a : ℤ) = 3 * (2 * (k : ℤ) ^ 2 - 3 * k + 1) := by linarith
      omega

/-- Uniqueness of a swap element mapping to `d`, and complete isolation of `d` from
both `S_{2,2}^{non}` and `S_{3,1}`. -/
theorem swap_exact_and_isolation {v c d : ℕ} (hv : v.Prime) (hv_odd : Odd v) (hv3 : v % 3 = 2)
    (hc : c.Prime) (hd : d.Prime) (hdc : d < c) (heq : v ^ 2 + v + 1 = c * d)
    (hcQ2 : IsQ2Prime c) :
    (¬ IsQ1Prime d ∧ ¬ IsQ2Prime d) ∧
    (∀ {v' c' : ℕ}, v'.Prime → Odd v' → v' % 3 = 2 → c'.Prime → d < c' →
      v' ^ 2 + v' + 1 = c' * d → IsQ2Prime c' → v' = v) ∧
    (∀ {g h : ℕ}, g.Prime → Odd g → g % 3 = 2 → h.Prime → h < d →
      g ^ 2 + g + 1 = d * h → False) ∧
    (∀ {a e : ℕ}, a.Prime → Odd a → a % 3 = 1 → e.Prime → e ≤ d →
      a ^ 2 + a + 1 = 3 * d * e → False) := by
  obtain ⟨k, hk2, hk_ev, _, hv_eq, hd_eq, hd_not_Q1, hd_not_Q2⟩ :=
    swap_exact_formulas hv hv_odd hv3 hc hd hdc heq hcQ2
  have hsub2 : 3 * k ≤ 3 * k ^ 2 := by nlinarith
  have hdz : (d : ℤ) = 3 * (k : ℤ) ^ 2 - 3 * k + 1 := by
    zify [hsub2] at hd_eq
    exact hd_eq
  refine ⟨⟨hd_not_Q1, hd_not_Q2⟩, ?_, ?_, ?_⟩
  · intro v' c' hv' hv'_odd hv'3 hc' hdc' heq' hc'Q2
    obtain ⟨k', hk'2, _, _, hv'_eq, hd'_eq, _, _⟩ :=
      swap_exact_formulas hv' hv'_odd hv'3 hc' hd hdc' heq' hc'Q2
    have hsub2' : 3 * k' ≤ 3 * k' ^ 2 := by nlinarith
    have hd'z : (d : ℤ) = 3 * (k' : ℤ) ^ 2 - 3 * k' + 1 := by
      zify [hsub2'] at hd'_eq
      exact hd'_eq
    have hkz : (k : ℤ) = k' := by nlinarith
    have hk_eq : k = k' := by exact_mod_cast hkz
    rw [hv'_eq, hv_eq, hk_eq]
  · intro g h _hg hg_odd _hg3 _hh hhd hgh
    exact swap_iso_s22 hk2 hk_ev hd hdz hg_odd hhd hgh
  · intro a e _ha ha_odd ha3 _he hed hae
    exact swap_iso_s31 hk2 hk_ev hd hdz ha_odd ha3 hed hae

/-! ### Part 4 — `S_{3,1}` Target Exclusion and Co-Linking Lemmas 4.1 & 4.2 -/

private theorem s31_prime_mod_three {a u r : ℕ} (hu : u.Prime) (hr : r.Prime)
    (heq : a ^ 2 + a + 1 = 3 * u * r) : u % 3 = 1 ∧ r % 3 = 1 ∧ Odd u ∧ Odd r := by
  have hnot9 := not_nine_dvd_phi3 a
  have hu3 : u ≠ 3 := by
    intro h
    apply hnot9
    exact ⟨r, by rw [heq, h]⟩
  have hr3 : r ≠ 3 := by
    intro h
    apply hnot9
    exact ⟨u, by rw [heq, h]; ring⟩
  have hu_mod : u % 3 = 1 :=
    (phi3_prime_factor_mod_three (q := a) hu ⟨3 * r, by linarith⟩).resolve_left hu3
  have hr_mod : r % 3 = 1 :=
    (phi3_prime_factor_mod_three (q := a) hr ⟨3 * u, by linarith⟩).resolve_left hr3
  have hu_odd : Odd u := hu.odd_of_ne_two (by omega)
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  exact ⟨hu_mod, hr_mod, hu_odd, hr_odd⟩

/-- For `a ∈ S_{3,1}` with `a² + a + 1 = 3 * u * r` (`r ≤ u`), the larger prime `u`
belongs to neither `Q₁` nor `Q₂`. -/
theorem s31_max_prime_not_Q12 {a u r : ℕ} (ha : a.Prime) (ha_odd : Odd a) (ha3 : a % 3 = 1)
    (hu : u.Prime) (hr : r.Prime) (hru : r ≤ u) (heq : a ^ 2 + a + 1 = 3 * u * r) :
    ¬ IsQ1Prime u ∧ ¬ IsQ2Prime u := by
  obtain ⟨hu_mod, _, hu_odd, _⟩ := s31_prime_mod_three hu hr heq
  have ha_lt : a < 2 * u := by nlinarith
  rcases ha_odd with ⟨ja, hja⟩
  rcases hu_odd with ⟨ju, hju⟩
  constructor
  · rintro ⟨_, b, hb, hb5, hb3, hbu⟩
    have hb_odd : Odd b := hb.odd_of_ne_two (by omega)
    rcases hb_odd with ⟨jb, hjb⟩
    have hb_lt : b < u := by nlinarith
    have hudvd : (u : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b + 1) := by
      refine ⟨3 * (r : ℤ) - 1, ?_⟩
      have h1z : (a : ℤ) ^ 2 + a + 1 = 3 * (u : ℤ) * r := by exact_mod_cast heq
      have h2z : (b : ℤ) ^ 2 + b + 1 = (u : ℤ) := by exact_mod_cast hbu
      linarith
    rcases int_prime_dvd_mul hu hudvd with hsub | hadd
    · rcases hsub with ⟨q, hq⟩
      have hq_bd : q = 0 ∨ q = 1 := by
        have hlo : -1 < q := by nlinarith
        have hhi : q < 2 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl <;> omega
    · rcases hadd with ⟨q, hq⟩
      have hq_bd : q = 1 ∨ q = 2 := by
        have hlo : 0 < q := by nlinarith
        have hhi : q < 3 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl
      · have habu : a + b + 1 = u := by omega
        have ha_sq : a = b ^ 2 := by nlinarith
        have hb_dvd : b ∣ a := ⟨b, by rw [ha_sq, sq]⟩
        rcases ha.eq_one_or_self_of_dvd b hb_dvd with hb1 | hba
        · omega
        · rw [hba] at ha_sq; nlinarith
      · omega
  · intro huQ2
    obtain ⟨k, hk2, hk_ev, hb_prime, hu_eq⟩ := isQ2Prime_param huQ2
    set b := 3 * k + 1
    have hb_odd : Odd b := hb_prime.odd_of_ne_two (by omega)
    rcases hb_odd with ⟨jb, hjb⟩
    have hb_lt : b < u := by dsimp only [b]; nlinarith
    have hb_phi : b ^ 2 + b + 1 = 3 * u := by dsimp only [b]; nlinarith
    have hab_ne : a ≠ b := by
      intro h
      rw [h] at heq
      have hu_pos : 0 < u := hu.pos
      have : 3 * u * r = 3 * u * 1 := by linarith
      have hr1 : r = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 * u) this
      exact hr.ne_one hr1
    have hudvd : (u : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b + 1) := by
      refine ⟨3 * (r : ℤ) - 3, ?_⟩
      have h1z : (a : ℤ) ^ 2 + a + 1 = 3 * (u : ℤ) * r := by exact_mod_cast heq
      have h2z : (b : ℤ) ^ 2 + b + 1 = 3 * (u : ℤ) := by exact_mod_cast hb_phi
      linarith
    rcases int_prime_dvd_mul hu hudvd with hsub | hadd
    · rcases hsub with ⟨q, hq⟩
      have hq_bd : q = 0 ∨ q = 1 := by
        have hlo : -1 < q := by nlinarith
        have hhi : q < 2 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl
      · exact hab_ne (by omega)
      · omega
    · rcases hadd with ⟨q, hq⟩
      have hq_bd : q = 1 ∨ q = 2 := by
        have hlo : 0 < q := by nlinarith
        have hhi : q < 3 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl <;> omega

/-- **Lemma 4.1 & Co-Linking**: If `a ∈ S_{3,1}` and `v ∈ S_{2,2}^{non}` link to the same
prime `u`, then `a + v + 1 = u`, and at least one of the cofactors `r, r'` lies outside `Q₁ ∪ Q₂`. -/
theorem lemma_4_1_and_colink {a v u r r' : ℕ}
    (_ha : a.Prime) (ha_odd : Odd a) (ha3 : a % 3 = 1)
    (_hv : v.Prime) (hv_odd : Odd v) (hv3 : v % 3 = 2)
    (hu : u.Prime) (hr : r.Prime) (_hr' : r'.Prime) (hru : r ≤ u) (hr'u : r' < u)
    (heq_a : a ^ 2 + a + 1 = 3 * u * r) (heq_v : v ^ 2 + v + 1 = u * r') :
    a + v + 1 = u ∧
    ((¬ IsQ1Prime r ∧ ¬ IsQ2Prime r) ∨ (¬ IsQ1Prime r' ∧ ¬ IsQ2Prime r')) := by
  obtain ⟨_, _, hu_odd, _⟩ := s31_prime_mod_three hu hr heq_a
  have ha_lt : a < 2 * u := by nlinarith
  have hv_lt : v < u := by nlinarith
  rcases ha_odd with ⟨ja, hja⟩
  rcases hv_odd with ⟨jv, hjv⟩
  rcases hu_odd with ⟨ju, hju⟩
  have hudvd : (u : ℤ) ∣ ((a : ℤ) - v) * ((a : ℤ) + v + 1) := by
    refine ⟨3 * (r : ℤ) - r', ?_⟩
    have h1z : (a : ℤ) ^ 2 + a + 1 = 3 * (u : ℤ) * r := by exact_mod_cast heq_a
    have h2z : (v : ℤ) ^ 2 + v + 1 = (u : ℤ) * r' := by exact_mod_cast heq_v
    linarith
  have havu : a + v + 1 = u := by
    rcases int_prime_dvd_mul hu hudvd with hsub | hadd
    · rcases hsub with ⟨q, hq⟩
      have hq_bd : q = 0 ∨ q = 1 := by
        have hlo : -1 < q := by nlinarith
        have hhi : q < 2 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl <;> omega
    · rcases hadd with ⟨q, hq⟩
      have hq_bd : q = 1 ∨ q = 2 := by
        have hlo : 0 < q := by nlinarith
        have hhi : q < 3 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl <;> omega
  refine ⟨havu, ?_⟩
  by_contra hboth
  have hrr : (IsQ1Prime r ∨ IsQ2Prime r) ∧ (IsQ1Prime r' ∨ IsQ2Prime r') := by
    tauto
  have h1z : (a : ℤ) ^ 2 + a + 1 = 3 * (u : ℤ) * r := by exact_mod_cast heq_a
  have h2z : (v : ℤ) ^ 2 + v + 1 = (u : ℤ) * r' := by exact_mod_cast heq_v
  have havz : (a : ℤ) = (u : ℤ) - v - 1 := by omega
  have hu_eq_z : (u : ℤ) = 3 * (r : ℤ) - r' + 2 * v + 1 := by
    have hmul : (u : ℤ) * (3 * (r : ℤ)) = (u : ℤ) * ((u : ℤ) - 2 * v - 1 + r') := by
      rw [havz] at h1z
      nlinarith
    have hu_pos : (0 : ℤ) < u := by exact_mod_cast hu.pos
    nlinarith
  set t : ℤ := (v : ℤ) - r'
  have h3rr' : 3 * ((r : ℤ) * r') = t ^ 2 + t + 1 := by
    dsimp only [t]
    nlinarith
  have ht_mod : t % 3 = 1 := by
    have ht_div : t = 3 * (t / 3) + t % 3 := by linarith [Int.emod_add_mul_ediv t 3]
    have hlt : 0 ≤ t % 3 ∧ t % 3 < 3 := ⟨Int.emod_nonneg t (by decide), Int.emod_lt_of_pos t (by decide)⟩
    set q := t / 3
    set rem := t % 3
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [ht_div, h0] at h3rr'
      have : 3 * ((r : ℤ) * r' - 3 * q ^ 2 - q) = 1 := by linarith
      omega
    · exact h1
    · rw [ht_div, h2] at h3rr'
      have : 3 * ((r : ℤ) * r' - 3 * q ^ 2 - 5 * q - 2) = 1 := by linarith
      omega
  set s : ℤ := t / 3
  have ht_eq : t = 3 * s + 1 := by omega
  have hrr'_eq : (r : ℤ) * r' = 3 * s ^ 2 + 3 * s + 1 := by
    rw [ht_eq] at h3rr'
    linarith
  obtain ⟨s₀, hs₀⟩ := exists_nat_phi3_div3_of_int s
  have hnat : 3 * s₀ ^ 2 + 3 * s₀ + 1 = r * r' := by
    have : ((3 * s₀ ^ 2 + 3 * s₀ + 1 : ℕ) : ℤ) = ((r * r' : ℕ) : ℤ) := by
      rw [hs₀]; push_cast; linarith
    exact_mod_cast this
  exact no_phi3_div3_eq_prod_two_Q12 hrr.1 hrr.2 hnat

/-- **Lemma 4.2 & Co-Linking**: If two distinct primes `a, b ∈ S_{3,1}` link to the same
prime `u`, then `a + b + 1 = 3 * u`, and at least one of `r₁, r₂` lies outside `Q₁ ∪ Q₂`. -/
theorem lemma_4_2_and_colink {a b u r₁ r₂ : ℕ}
    (_ha : a.Prime) (_hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b)
    (ha3 : a % 3 = 1) (hb3 : b % 3 = 1) (hab : a ≠ b)
    (hu : u.Prime) (hr₁ : r₁.Prime) (_hr₂ : r₂.Prime) (hr₁u : r₁ ≤ u) (hr₂u : r₂ ≤ u)
    (heq₁ : a ^ 2 + a + 1 = 3 * u * r₁) (heq₂ : b ^ 2 + b + 1 = 3 * u * r₂) :
    a + b + 1 = 3 * u ∧
    ((¬ IsQ1Prime r₁ ∧ ¬ IsQ2Prime r₁) ∨ (¬ IsQ1Prime r₂ ∧ ¬ IsQ2Prime r₂)) := by
  obtain ⟨hu_mod, _, hu_odd, _⟩ := s31_prime_mod_three hu hr₁ heq₁
  have ha_lt : a < 2 * u := by nlinarith
  have hb_lt : b < 2 * u := by nlinarith
  rcases ha_odd with ⟨ja, hja⟩
  rcases hb_odd with ⟨jb, hjb⟩
  rcases hu_odd with ⟨ju, hju⟩
  have hudvd : (u : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b + 1) := by
    refine ⟨3 * ((r₁ : ℤ) - r₂), ?_⟩
    have h1z : (a : ℤ) ^ 2 + a + 1 = 3 * (u : ℤ) * r₁ := by exact_mod_cast heq₁
    have h2z : (b : ℤ) ^ 2 + b + 1 = 3 * (u : ℤ) * r₂ := by exact_mod_cast heq₂
    linarith
  have habu : a + b + 1 = 3 * u := by
    rcases int_prime_dvd_mul hu hudvd with hsub | hadd
    · rcases hsub with ⟨q, hq⟩
      have hq_bd : q = -1 ∨ q = 0 ∨ q = 1 := by
        have hlo : -2 < q := by nlinarith
        have hhi : q < 2 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl | rfl
      · omega
      · exact absurd (by omega : a = b) hab
      · omega
    · rcases hadd with ⟨q, hq⟩
      have hq_bd : q = 1 ∨ q = 2 ∨ q = 3 := by
        have hlo : 0 < q := by nlinarith
        have hhi : q < 4 := by nlinarith
        omega
      rcases hq_bd with rfl | rfl | rfl <;> omega
  refine ⟨habu, ?_⟩
  by_contra hboth
  have hrr : (IsQ1Prime r₁ ∨ IsQ2Prime r₁) ∧ (IsQ1Prime r₂ ∨ IsQ2Prime r₂) := by
    tauto
  have h1z : (a : ℤ) ^ 2 + a + 1 = 3 * (u : ℤ) * r₁ := by exact_mod_cast heq₁
  have h2z : (b : ℤ) ^ 2 + b + 1 = 3 * (u : ℤ) * r₂ := by exact_mod_cast heq₂
  have habz : (a : ℤ) = 3 * (u : ℤ) - b - 1 := by omega
  have h3u_eq : 3 * (u : ℤ) = (r₁ : ℤ) - r₂ + 2 * b + 1 := by
    have hmul : 3 * (u : ℤ) * (r₁ : ℤ) = 3 * (u : ℤ) * (3 * (u : ℤ) - 2 * b - 1 + r₂) := by
      rw [habz] at h1z
      nlinarith
    have hu_pos : (0 : ℤ) < 3 * u := by
      have : (0 : ℤ) < u := by exact_mod_cast hu.pos
      linarith
    nlinarith
  set t : ℤ := (b : ℤ) - r₂
  have hrr_eq : (r₁ : ℤ) * r₂ = t ^ 2 + t + 1 := by
    dsimp only [t]
    nlinarith
  obtain ⟨s₀, hs₀⟩ := exists_nat_phi3_of_int t
  have hnat : s₀ ^ 2 + s₀ + 1 = r₁ * r₂ := by
    have : ((s₀ ^ 2 + s₀ + 1 : ℕ) : ℤ) = ((r₁ * r₂ : ℕ) : ℤ) := by
      rw [hs₀]; push_cast; linarith
    exact_mod_cast this
  exact no_phi3_eq_prod_two_Q12 hrr.1 hrr.2 hnat

/-! ### Part 5 — Fiber Cardinality Bound (`≤ 2`) -/

/-- Non-swap linking relation: `p ∈ S_{2,2}^{non} ∪ S_{3,1}` links to `u`. -/
@[expose] def LinksNonSwap (p u : ℕ) : Prop :=
  (p.Prime ∧ Odd p ∧ p % 3 = 2 ∧ ∃ r : ℕ, r.Prime ∧ r < u ∧ p ^ 2 + p + 1 = u * r) ∨
  (p.Prime ∧ Odd p ∧ p % 3 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ≤ u ∧ p ^ 2 + p + 1 = 3 * u * r)

/-- Any three primes linked to the same prime `u` via `LinksNonSwap` cannot all be distinct. -/
theorem fiber_card_le_two {u x₁ x₂ x₃ : ℕ} (hu : u.Prime)
    (h1 : LinksNonSwap x₁ u) (h2 : LinksNonSwap x₂ u) (h3 : LinksNonSwap x₃ u) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  by_contra hne
  have h12 : x₁ ≠ x₂ := fun h ↦ hne (Or.inl h)
  have h13 : x₁ ≠ x₃ := fun h ↦ hne (Or.inr (Or.inl h))
  have h23 : x₂ ≠ x₃ := fun h ↦ hne (Or.inr (Or.inr h))
  rcases h1 with ⟨hp1, ho1, hm1, r₁, hr₁, hlt1, he1⟩ | ⟨hp1, ho1, hm1, r₁, hr₁, hle1, he1⟩ <;>
  rcases h2 with ⟨hp2, ho2, hm2, r₂, hr₂, hlt2, he2⟩ | ⟨hp2, ho2, hm2, r₂, hr₂, hle2, he2⟩ <;>
  rcases h3 with ⟨hp3, ho3, hm3, r₃, hr₃, hlt3, he3⟩ | ⟨hp3, ho3, hm3, r₃, hr₃, hle3, he3⟩
  · exact h12 (lemma_3_5 hp1 hp2 ho1 ho2 hm1 hm2 hu hr₁ hr₂ hlt1 hlt2 he1 he2)
  · exact h12 (lemma_3_5 hp1 hp2 ho1 ho2 hm1 hm2 hu hr₁ hr₂ hlt1 hlt2 he1 he2)
  · exact h13 (lemma_3_5 hp1 hp3 ho1 ho3 hm1 hm3 hu hr₁ hr₃ hlt1 hlt3 he1 he3)
  · have e1 := (lemma_4_1_and_colink hp2 ho2 hm2 hp1 ho1 hm1 hu hr₂ hr₁ hle2 hlt1 he2 he1).1
    have e2 := (lemma_4_1_and_colink hp3 ho3 hm3 hp1 ho1 hm1 hu hr₃ hr₁ hle3 hlt1 he3 he1).1
    exact h23 (by omega)
  · exact h23 (lemma_3_5 hp2 hp3 ho2 ho3 hm2 hm3 hu hr₂ hr₃ hlt2 hlt3 he2 he3)
  · have e1 := (lemma_4_1_and_colink hp1 ho1 hm1 hp2 ho2 hm2 hu hr₁ hr₂ hle1 hlt2 he1 he2).1
    have e2 := (lemma_4_1_and_colink hp3 ho3 hm3 hp2 ho2 hm2 hu hr₃ hr₂ hle3 hlt2 he3 he2).1
    exact h13 (by omega)
  · have e1 := (lemma_4_1_and_colink hp1 ho1 hm1 hp3 ho3 hm3 hu hr₁ hr₃ hle1 hlt3 he1 he3).1
    have e2 := (lemma_4_1_and_colink hp2 ho2 hm2 hp3 ho3 hm3 hu hr₂ hr₃ hle2 hlt3 he2 he3).1
    exact h12 (by omega)
  · have e1 := (lemma_4_2_and_colink hp1 hp2 ho1 ho2 hm1 hm2 h12 hu hr₁ hr₂ hle1 hle2 he1 he2).1
    have e2 := (lemma_4_2_and_colink hp1 hp3 ho1 ho3 hm1 hm3 h13 hu hr₁ hr₃ hle1 hle3 he1 he3).1
    exact h23 (by omega)

end Strategy.Proofs
