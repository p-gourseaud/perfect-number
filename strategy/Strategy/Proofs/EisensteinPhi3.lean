module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Eisenstein Factorization Obstructions for `Φ₃(s) = s² + s + 1`

Pure `ℕ`/`ℤ` arithmetic in the ring of Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`),
with **zero** global typeclass instances (`IMP-06`), **zero** `ℝ`, **zero** `sorry`,
and **zero** `native_decide`.

## Exported Definitions & Theorems

- `Eis` (`re`, `im : ℤ`) with explicit operations `eisAdd`, `eisSub`, `eisNeg`, `eisMul`,
  `eisConj`, `eisNorm`, `eisDvd`, Euclidean division `eis_euclid_step`, Bézout identity
  `eisBezout`, prime divisibility `eis_prime_dvd_mul`, unit classification
  `eis_unit_classification`, and unique norm factorization for products of 1, 2, or 3 primes.
- `IsQ1Prime r`: `r` prime with `r = q² + q + 1` for some prime `q ≥ 5`, `q ≡ 2 (mod 3)`.
- `IsQ2Prime r`: `r` prime with `3 r = q² + q + 1` for some prime `q ≡ 1 (mod 3)`.
- `disjoint_Q1_Q2`: `Q₁ ∩ Q₂ = ∅`.
- `no_phi3_eq_prod_two_Q12`: `s² + s + 1 ≠ r₁ r₂` for `r₁, r₂ ∈ Q₁ ∪ Q₂`.
- `no_phi3_div3_eq_prod_two_Q12`: `3 s² + 3 s + 1 ≠ r₁ r₂` for `r₁, r₂ ∈ Q₁ ∪ Q₂`.
- `no_phi3_eq_prod_three_Q111_Q112_Q222`: `s² + s + 1 ≠ r₁ r₂ r₃` for triples of type
  `(Q₁, Q₁, Q₁)`, `(Q₁, Q₁, Q₂)`, or `(Q₂, Q₂, Q₂)`.
-/

public section

namespace Strategy.Proofs

/-! ### Part 1 — Explicit Arithmetic of `ℤ[ω]` -/

/-- Eisenstein integer `re + im * ω` where `ω² + ω + 1 = 0`. -/
@[ext]
structure Eis where
  re : ℤ
  im : ℤ

/-- Zero in `ℤ[ω]`. -/
@[expose] def eisZero : Eis := ⟨0, 0⟩

/-- One in `ℤ[ω]`. -/
@[expose] def eisOne : Eis := ⟨1, 0⟩

/-- Addition in `ℤ[ω]`. -/
@[expose] def eisAdd (x y : Eis) : Eis := ⟨x.re + y.re, x.im + y.im⟩

/-- Subtraction in `ℤ[ω]`. -/
@[expose] def eisSub (x y : Eis) : Eis := ⟨x.re - y.re, x.im - y.im⟩

/-- Negation in `ℤ[ω]`. -/
@[expose] def eisNeg (x : Eis) : Eis := ⟨-x.re, -x.im⟩

/-- Multiplication in `ℤ[ω]` (`ω² = -ω - 1`). -/
@[expose] def eisMul (x y : Eis) : Eis :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

/-- Conjugation `a + b ω̄ = (a - b) - b ω`. -/
@[expose] def eisConj (x : Eis) : Eis := ⟨x.re - x.im, -x.im⟩

/-- Norm `N(a + b ω) = a² - a b + b²`. -/
@[expose] def eisNorm (x : Eis) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

/-- Embedding of `ℤ` into `ℤ[ω]`. -/
@[expose] def eisOfInt (m : ℤ) : Eis := ⟨m, 0⟩

/-- Divisibility in `ℤ[ω]`. -/
@[expose] def eisDvd (x y : Eis) : Prop := ∃ z : Eis, y = eisMul x z

theorem eisNorm_nonneg (x : Eis) : 0 ≤ eisNorm x := by
  dsimp only [eisNorm]
  have h4 : 4 * (x.re ^ 2 - x.re * x.im + x.im ^ 2) =
      (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 := by ring
  nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

theorem eisNorm_eq_zero_iff (x : Eis) : eisNorm x = 0 ↔ x = eisZero := by
  constructor
  · intro h
    dsimp only [eisNorm] at h
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by linarith
    have hb2 : x.im ^ 2 = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have hb : x.im = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : (2 * x.re - x.im) ^ 2 = 0 := by linarith
    have ha : x.re = 0 := by
      have := sq_eq_zero_iff.mp ha2
      omega
    exact Eis.ext ha hb
  · rintro rfl
    rfl

theorem eisNorm_pos_of_ne_zero {x : Eis} (hx : x ≠ eisZero) : 0 < eisNorm x := by
  have h0 := eisNorm_nonneg x
  have hne : eisNorm x ≠ 0 := fun h ↦ hx ((eisNorm_eq_zero_iff x).mp h)
  omega

theorem eisNorm_mul (x y : Eis) : eisNorm (eisMul x y) = eisNorm x * eisNorm y := by
  dsimp only [eisMul, eisNorm]
  ring

theorem eisNorm_conj (x : Eis) : eisNorm (eisConj x) = eisNorm x := by
  dsimp only [eisConj, eisNorm]
  ring

theorem eisConj_conj (x : Eis) : eisConj (eisConj x) = x := by
  ext <;> dsimp only [eisConj] <;> ring

theorem eisConj_mul (x y : Eis) : eisConj (eisMul x y) = eisMul (eisConj x) (eisConj y) := by
  ext <;> dsimp only [eisConj, eisMul] <;> ring

theorem eisMul_comm (x y : Eis) : eisMul x y = eisMul y x := by
  ext <;> dsimp only [eisMul] <;> ring

theorem eisMul_assoc (x y z : Eis) : eisMul (eisMul x y) z = eisMul x (eisMul y z) := by
  ext <;> dsimp only [eisMul] <;> ring

theorem eisMul_one (x : Eis) : eisMul x eisOne = x := by
  ext <;> dsimp only [eisMul, eisOne] <;> ring

theorem eisOne_mul (x : Eis) : eisMul eisOne x = x := by
  ext <;> dsimp only [eisMul, eisOne] <;> ring

theorem eisMul_zero (x : Eis) : eisMul x eisZero = eisZero := by
  ext <;> dsimp only [eisMul, eisZero] <;> ring

theorem eisAdd_zero (x : Eis) : eisAdd x eisZero = x := by
  ext <;> dsimp only [eisAdd, eisZero] <;> ring

theorem eisMul_add (x y z : Eis) :
    eisMul x (eisAdd y z) = eisAdd (eisMul x y) (eisMul x z) := by
  ext <;> dsimp only [eisMul, eisAdd] <;> ring

theorem eisAdd_mul (x y z : Eis) :
    eisMul (eisAdd x y) z = eisAdd (eisMul x z) (eisMul y z) := by
  ext <;> dsimp only [eisMul, eisAdd] <;> ring

theorem eisSub_mul (x y z : Eis) :
    eisMul (eisSub x y) z = eisSub (eisMul x z) (eisMul y z) := by
  ext <;> dsimp only [eisMul, eisSub] <;> ring

theorem eisMul_conj (x : Eis) : eisMul x (eisConj x) = eisOfInt (eisNorm x) := by
  ext <;> dsimp only [eisMul, eisConj, eisOfInt, eisNorm] <;> ring

theorem eisMul_ofInt (x : Eis) (m : ℤ) : eisMul x (eisOfInt m) = ⟨x.re * m, x.im * m⟩ := by
  ext <;> dsimp only [eisMul, eisOfInt] <;> ring

theorem eisOfInt_mul (m n : ℤ) : eisOfInt (m * n) = eisMul (eisOfInt m) (eisOfInt n) := by
  ext <;> dsimp only [eisMul, eisOfInt] <;> ring

theorem eisDvd_refl (x : Eis) : eisDvd x x := ⟨eisOne, (eisMul_one x).symm⟩

theorem eisDvd_trans {x y z : Eis} (hxy : eisDvd x y) (hyz : eisDvd y z) : eisDvd x z := by
  rcases hxy with ⟨a, rfl⟩
  rcases hyz with ⟨b, rfl⟩
  exact ⟨eisMul a b, eisMul_assoc x a b⟩

theorem eisDvd_mul_right {x y : Eis} (h : eisDvd x y) (z : Eis) : eisDvd x (eisMul y z) := by
  rcases h with ⟨a, rfl⟩
  exact ⟨eisMul a z, eisMul_assoc x a z⟩

theorem eisDvd_mul_left {x y : Eis} (h : eisDvd x y) (z : Eis) : eisDvd x (eisMul z y) := by
  rw [eisMul_comm]
  exact eisDvd_mul_right h z

theorem eisDvd_add {x y z : Eis} (hy : eisDvd x y) (hz : eisDvd x z) :
    eisDvd x (eisAdd y z) := by
  rcases hy with ⟨a, rfl⟩
  rcases hz with ⟨b, rfl⟩
  exact ⟨eisAdd a b, (eisMul_add x a b).symm⟩

theorem eisDvd_conj_iff {x y : Eis} : eisDvd (eisConj x) (eisConj y) ↔ eisDvd x y := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨eisConj a, ?_⟩
    have h := congrArg eisConj ha
    rw [eisConj_conj, eisConj_mul, eisConj_conj] at h
    exact h
  · rintro ⟨a, rfl⟩
    exact ⟨eisConj a, eisConj_mul x a⟩

/-! ### Part 2 — Euclidean Division, Bézout, and Prime Divisibility -/

/-- Euclidean division in `ℤ[ω]`: for `y ≠ 0`, `∃ q r, x = q * y + r ∧ N(r) < N(y)`. -/
theorem eis_euclid_step (x y : Eis) (hy : y ≠ ⟨0, 0⟩) :
    ∃ q r : Eis, x = eisAdd (eisMul q y) r ∧ eisNorm r < eisNorm y := by
  set d : ℤ := eisNorm y
  have hd : 0 < d := eisNorm_pos_of_ne_zero hy
  set p := eisMul x (eisConj y)
  let q₁ : ℤ := (2 * p.re + d) / (2 * d)
  let q₂ : ℤ := (2 * p.im + d) / (2 * d)
  have h2d : 0 < 2 * d := by omega
  have hr1_lo : 0 ≤ (2 * p.re + d) % (2 * d) := Int.emod_nonneg _ h2d.ne'
  have hr1_hi : (2 * p.re + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
  have hr2_lo : 0 ≤ (2 * p.im + d) % (2 * d) := Int.emod_nonneg _ h2d.ne'
  have hr2_hi : (2 * p.im + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
  have hdiv1 : 2 * d * q₁ + (2 * p.re + d) % (2 * d) = 2 * p.re + d := by
    linarith [Int.emod_add_mul_ediv (2 * p.re + d) (2 * d)]
  have hdiv2 : 2 * d * q₂ + (2 * p.im + d) % (2 * d) = 2 * p.im + d := by
    linarith [Int.emod_add_mul_ediv (2 * p.im + d) (2 * d)]
  set r₁ : ℤ := p.re - q₁ * d
  set r₂ : ℤ := p.im - q₂ * d
  have hr1_bd : -d ≤ 2 * r₁ ∧ 2 * r₁ ≤ d := by
    constructor <;> (dsimp only [r₁]; linarith)
  have hr2_bd : -d ≤ 2 * r₂ ∧ 2 * r₂ ≤ d := by
    constructor <;> (dsimp only [r₂]; linarith)
  have hsq1 : 4 * r₁ ^ 2 ≤ d ^ 2 := by nlinarith
  have hsq2 : 4 * r₂ ^ 2 ≤ d ^ 2 := by nlinarith
  have hprod : -d ^ 2 ≤ 4 * r₁ * r₂ ∧ 4 * r₁ * r₂ ≤ d ^ 2 := by
    constructor <;> nlinarith
  let q : Eis := ⟨q₁, q₂⟩
  let r : Eis := eisSub x (eisMul q y)
  have hrec : x = eisAdd (eisMul q y) r := by
    ext <;> dsimp only [eisAdd, eisSub, r] <;> ring
  have hr_conj : eisMul r (eisConj y) = ⟨r₁, r₂⟩ := by
    have h1 : eisMul r (eisConj y) = eisSub p (eisMul q (eisOfInt d)) := by
      dsimp only [r, p]
      rw [eisSub_mul, eisMul_assoc, eisMul_conj]
    rw [h1, eisMul_ofInt]
    ext <;> dsimp only [eisSub, q, r₁, r₂]
  have hnorm_prod : eisNorm r * d = r₁ ^ 2 - r₁ * r₂ + r₂ ^ 2 := by
    have h2 := congrArg eisNorm hr_conj
    rw [eisNorm_mul, eisNorm_conj] at h2
    exact h2
  have hlt_mul : eisNorm r * d < d * d := by nlinarith
  exact ⟨q, r, hrec, by nlinarith⟩

private theorem eisBezout_aux :
    ∀ (n : ℕ) (a b : Eis), (eisNorm b).toNat ≤ n →
      ∃ g s t : Eis, eisDvd g a ∧ eisDvd g b ∧ g = eisAdd (eisMul s a) (eisMul t b) := by
  intro n
  induction n with
  | zero =>
    intro a b hle
    have hb0 : eisNorm b = 0 := by
      have h0 := eisNorm_nonneg b
      omega
    have hb : b = eisZero := (eisNorm_eq_zero_iff b).mp hb0
    refine ⟨a, eisOne, eisZero, eisDvd_refl a, ⟨eisZero, by rw [hb, eisMul_zero]⟩, ?_⟩
    rw [eisOne_mul, hb, eisMul_zero, eisAdd_zero]
  | succ n ih =>
    intro a b hle
    by_cases hb : b = eisZero
    · refine ⟨a, eisOne, eisZero, eisDvd_refl a, ⟨eisZero, by rw [hb, eisMul_zero]⟩, ?_⟩
      rw [eisOne_mul, hb, eisMul_zero, eisAdd_zero]
    · obtain ⟨q, r, ha_eq, hr_lt⟩ := eis_euclid_step a b hb
      have hr_le : (eisNorm r).toNat ≤ n := by
        have hr0 := eisNorm_nonneg r
        have hb0 := eisNorm_nonneg b
        omega
      obtain ⟨g, s', t', hgb, hgr, hg_eq⟩ := ih b r hr_le
      refine ⟨g, t', eisSub s' (eisMul t' q), ?_, hgb, ?_⟩
      · rw [ha_eq]
        exact eisDvd_add (eisDvd_mul_left hgb q) hgr
      · rw [hg_eq, ha_eq]
        ext <;> dsimp only [eisAdd, eisSub, eisMul] <;> ring

/-- Bézout's identity in `ℤ[ω]`. -/
theorem eisBezout (a b : Eis) :
    ∃ g s t : Eis, eisDvd g a ∧ eisDvd g b ∧ g = eisAdd (eisMul s a) (eisMul t b) :=
  eisBezout_aux (eisNorm b).toNat a b (le_refl _)

/-- Every element of prime norm `p` is prime in `ℤ[ω]`. -/
theorem eis_prime_dvd_mul {p : ℕ} (hp : p.Prime) {π x y : Eis}
    (hπ : eisNorm π = (p : ℤ)) (hdvd : eisDvd π (eisMul x y)) :
    eisDvd π x ∨ eisDvd π y := by
  obtain ⟨g, s, t, hgπ, hgx, hg_eq⟩ := eisBezout π x
  rcases hgπ with ⟨w, hw_eq⟩
  have hprod : (p : ℤ) = eisNorm g * eisNorm w := by
    rw [← hπ, hw_eq, eisNorm_mul]
  have hg0 : 0 ≤ eisNorm g := eisNorm_nonneg g
  have hw0 : 0 ≤ eisNorm w := eisNorm_nonneg w
  have hprod_nat : p = (eisNorm g).toNat * (eisNorm w).toNat := by
    zify
    rw [Int.toNat_of_nonneg hg0, Int.toNat_of_nonneg hw0]
    exact hprod
  rcases hp.eq_one_or_self_of_dvd (eisNorm g).toNat ⟨(eisNorm w).toNat, hprod_nat⟩ with hg1 | hgp
  · right
    have hgn : eisNorm g = 1 := by omega
    have hinv : eisMul (eisConj g) g = eisOne := by
      rw [eisMul_comm, eisMul_conj, hgn]
      rfl
    have hy_eq : y = eisAdd (eisMul (eisMul (eisConj g) s) (eisMul π y))
        (eisMul (eisMul (eisConj g) t) (eisMul x y)) := by
      have h2 : eisMul (eisMul (eisConj g) (eisAdd (eisMul s π) (eisMul t x))) y =
          eisAdd (eisMul (eisMul (eisConj g) s) (eisMul π y))
            (eisMul (eisMul (eisConj g) t) (eisMul x y)) := by
        ext <;> dsimp only [eisAdd, eisMul] <;> ring
      rwa [← hg_eq, hinv, eisOne_mul] at h2
    rw [hy_eq]
    exact eisDvd_add (eisDvd_mul_left ⟨y, rfl⟩ _) (eisDvd_mul_left hdvd _)
  · left
    have hw1 : (eisNorm w).toNat = 1 := by
      have hp_pos : 0 < p := hp.pos
      rw [hgp] at hprod_nat
      nlinarith
    have hwn : eisNorm w = 1 := by omega
    have hwinv : eisMul w (eisConj w) = eisOne := by
      rw [eisMul_conj, hwn]
      rfl
    have hπg : eisDvd π g := by
      refine ⟨eisConj w, ?_⟩
      rw [hw_eq, eisMul_assoc, hwinv, eisMul_one]
    exact eisDvd_trans hπg hgx

/-! ### Part 3 — Units and Unique Factorization by Norm -/

/-- Exact classification of the 6 units of `ℤ[ω]`. -/
theorem eis_unit_classification (u : Eis) :
    eisNorm u = 1 ↔
      u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  constructor
  · intro h
    dsimp only [eisNorm] at h
    have h4 : (2 * u.re - u.im) ^ 2 + 3 * u.im ^ 2 = 4 := by linarith
    have hb_le : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u.re - u.im)]
    have hb_lo : -1 ≤ u.im := by nlinarith
    have hb_hi : u.im ≤ 1 := by nlinarith
    have hb_cases : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
    rcases hb_cases with hb | hb | hb
    · have ha : (2 * u.re + 1) ^ 2 = 1 := by rw [hb] at h4; linarith
      have ha_lo : -1 ≤ 2 * u.re + 1 := by nlinarith
      have ha_hi : 2 * u.re + 1 ≤ 1 := by nlinarith
      have ha' : u.re = 0 ∨ u.re = -1 := by omega
      rcases ha' with ha0 | ha1
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Eis.ext ha0 hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Eis.ext ha1 hb)))))
    · have ha : u.re ^ 2 = 1 := by rw [hb] at h4; linarith
      have ha_lo : -1 ≤ u.re := by nlinarith
      have ha_hi : u.re ≤ 1 := by nlinarith
      have ha' : u.re = 1 ∨ u.re = -1 := by
        have hne : u.re ≠ 0 := by intro h0; rw [h0] at ha; omega
        omega
      rcases ha' with ha1 | ha2
      · exact Or.inl (Eis.ext ha1 hb)
      · exact Or.inr (Or.inl (Eis.ext ha2 hb))
    · have ha : (2 * u.re - 1) ^ 2 = 1 := by rw [hb] at h4; linarith
      have ha_lo : -1 ≤ 2 * u.re - 1 := by nlinarith
      have ha_hi : 2 * u.re - 1 ≤ 1 := by nlinarith
      have ha' : u.re = 0 ∨ u.re = 1 := by omega
      rcases ha' with ha0 | ha1
      · exact Or.inr (Or.inr (Or.inl (Eis.ext ha0 hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Eis.ext ha1 hb)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- Helper predicate: `π'` is either `π` or `eisConj π`. -/
@[expose] def IsConjOrSelf (π π' : Eis) : Prop := π' = π ∨ π' = eisConj π

theorem isConjOrSelf_norm {π π' : Eis} (h : IsConjOrSelf π π') :
    eisNorm π' = eisNorm π := by
  rcases h with rfl | rfl
  · rfl
  · exact eisNorm_conj π

theorem isConjOrSelf_conj {π π' : Eis} (h : IsConjOrSelf π π') :
    IsConjOrSelf π (eisConj π') := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (eisConj_conj π)

/-- Any element of prime norm `p` is associate to `π` or `conj π`. -/
theorem eis_norm_eq_prime {p : ℕ} (hp : p.Prime) {α π : Eis}
    (hα : eisNorm α = (p : ℤ)) (hπ : eisNorm π = (p : ℤ)) :
    ∃ u π' : Eis, eisNorm u = 1 ∧ IsConjOrSelf π π' ∧ α = eisMul u π' := by
  have hdvd : eisDvd π (eisMul α (eisConj α)) := by
    refine ⟨eisConj π, ?_⟩
    rw [eisMul_conj, eisMul_conj, hα, hπ]
  rcases eis_prime_dvd_mul hp hπ hdvd with ⟨u, hu⟩ | ⟨v, hv⟩
  · have hun : eisNorm u = 1 := by
      have hn := congrArg eisNorm hu
      rw [eisNorm_mul, hα, hπ] at hn
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
      nlinarith
    exact ⟨u, π, hun, Or.inl rfl, by rw [hu, eisMul_comm]⟩
  · have hα_eq : α = eisMul (eisConj v) (eisConj π) := by
      have hc := congrArg eisConj hv
      rw [eisConj_conj, eisConj_mul, eisMul_comm] at hc
      exact hc
    have hvn : eisNorm (eisConj v) = 1 := by
      have hn := congrArg eisNorm hα_eq
      rw [eisNorm_mul, eisNorm_conj π, hα, hπ] at hn
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
      nlinarith
    exact ⟨eisConj v, eisConj π, hvn, Or.inr rfl, hα_eq⟩

private theorem eis_extract_prime_factor {p : ℕ} (hp : p.Prime) {γ π : Eis} {m : ℤ}
    (hγ : eisNorm γ = (p : ℤ) * m) (hπ : eisNorm π = (p : ℤ)) :
    ∃ π' α : Eis, IsConjOrSelf π π' ∧ γ = eisMul π' α ∧ eisNorm α = m := by
  have hdvd : eisDvd π (eisMul γ (eisConj γ)) := by
    refine ⟨eisMul (eisConj π) (eisOfInt m), ?_⟩
    rw [eisMul_conj, hγ, eisOfInt_mul, ← eisMul_assoc, eisMul_conj, hπ]
  have hstep : ∃ π' : Eis, IsConjOrSelf π π' ∧ eisDvd π' γ := by
    rcases eis_prime_dvd_mul hp hπ hdvd with h1 | h2
    · exact ⟨π, Or.inl rfl, h1⟩
    · refine ⟨eisConj π, Or.inr rfl, ?_⟩
      have h3 := eisDvd_conj_iff.mpr h2
      rwa [eisConj_conj] at h3
  rcases hstep with ⟨π', hπ', α, hα⟩
  have hαn : eisNorm α = m := by
    have hn := congrArg eisNorm hα
    rw [eisNorm_mul, isConjOrSelf_norm hπ', hγ, hπ] at hn
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    nlinarith
  exact ⟨π', α, hπ', hα, hαn⟩

/-- Factorization of an element of norm `r₁ * r₂` with `r₁, r₂` prime. -/
theorem eis_factor_norm_prod_two {r₁ r₂ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    {γ π₁ π₂ : Eis} (hγ : eisNorm γ = (r₁ : ℤ) * (r₂ : ℤ))
    (hπ₁ : eisNorm π₁ = (r₁ : ℤ)) (hπ₂ : eisNorm π₂ = (r₂ : ℤ)) :
    ∃ u π₁' π₂' : Eis, eisNorm u = 1 ∧ IsConjOrSelf π₁ π₁' ∧ IsConjOrSelf π₂ π₂' ∧
      γ = eisMul u (eisMul π₁' π₂') := by
  obtain ⟨π₁', α, hπ₁', hγα, hαn⟩ := eis_extract_prime_factor hr₁ hγ hπ₁
  obtain ⟨u, π₂', hu, hπ₂', hα_eq⟩ := eis_norm_eq_prime hr₂ hαn hπ₂
  refine ⟨u, π₁', π₂', hu, hπ₁', hπ₂', ?_⟩
  rw [hγα, hα_eq, eisMul_comm π₁' (eisMul u π₂'), eisMul_assoc, eisMul_comm π₂' π₁']

/-- Factorization of an element of norm `r₁ * r₂ * r₃` with `r₁, r₂, r₃` prime. -/
theorem eis_factor_norm_prod_three {r₁ r₂ r₃ : ℕ}
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hr₃ : r₃.Prime)
    {γ π₁ π₂ π₃ : Eis} (hγ : eisNorm γ = (r₁ : ℤ) * (r₂ : ℤ) * (r₃ : ℤ))
    (hπ₁ : eisNorm π₁ = (r₁ : ℤ)) (hπ₂ : eisNorm π₂ = (r₂ : ℤ))
    (hπ₃ : eisNorm π₃ = (r₃ : ℤ)) :
    ∃ u π₁' π₂' π₃' : Eis, eisNorm u = 1 ∧
      IsConjOrSelf π₁ π₁' ∧ IsConjOrSelf π₂ π₂' ∧ IsConjOrSelf π₃ π₃' ∧
      γ = eisMul u (eisMul (eisMul π₁' π₂') π₃') := by
  have hγ' : eisNorm γ = (r₁ : ℤ) * ((r₂ : ℤ) * (r₃ : ℤ)) := by linarith
  obtain ⟨π₁', α, hπ₁', hγα, hαn⟩ := eis_extract_prime_factor hr₁ hγ' hπ₁
  obtain ⟨u, π₂', π₃', hu, hπ₂', hπ₃', hα_eq⟩ :=
    eis_factor_norm_prod_two hr₂ hr₃ hαn hπ₂ hπ₃
  refine ⟨u, π₁', π₂', π₃', hu, hπ₁', hπ₂', hπ₃', ?_⟩
  rw [hγα, hα_eq]
  ext <;> dsimp only [eisMul] <;> ring

/-! ### Part 4 — Unit- and Conjugation-Invariant Norm-Form Predicates -/

/-- `z` has one of `z.re, z.im, z.re - z.im` equal to `±1` (satisfied by `⟨s, -1⟩`). -/
@[expose] def IsPhi3Form (z : Eis) : Prop :=
  z.re = 1 ∨ z.re = -1 ∨ z.im = 1 ∨ z.im = -1 ∨ z.re - z.im = 1 ∨ z.re - z.im = -1

/-- `z` has one of `z.re + z.im, 2 z.re - z.im, z.re - 2 z.im` equal to `±1`
(satisfied by `⟨2 s + 1, s⟩`). -/
@[expose] def IsPhi3Div3Form (z : Eis) : Prop :=
  z.re + z.im = 1 ∨ z.re + z.im = -1 ∨
  2 * z.re - z.im = 1 ∨ 2 * z.re - z.im = -1 ∨
  z.re - 2 * z.im = 1 ∨ z.re - 2 * z.im = -1

theorem isPhi3Form_conj {z : Eis} (h : IsPhi3Form z) : IsPhi3Form (eisConj z) := by
  dsimp only [IsPhi3Form, eisConj] at *
  omega

theorem isPhi3Form_of_unit_mul {u z : Eis} (hu : eisNorm u = 1)
    (h : IsPhi3Form (eisMul u z)) : IsPhi3Form z := by
  rcases (eis_unit_classification u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [IsPhi3Form, eisMul] at h ⊢; omega)

theorem isPhi3Div3Form_conj {z : Eis} (h : IsPhi3Div3Form z) : IsPhi3Div3Form (eisConj z) := by
  dsimp only [IsPhi3Div3Form, eisConj] at *
  omega

theorem isPhi3Div3Form_of_unit_mul {u z : Eis} (hu : eisNorm u = 1)
    (h : IsPhi3Div3Form (eisMul u z)) : IsPhi3Div3Form z := by
  rcases (eis_unit_classification u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [IsPhi3Div3Form, eisMul] at h ⊢; omega)

/-! ### Part 5 — `Q₁` and `Q₂` Primes and Disjointness -/

/-- Prime `r = q² + q + 1` with `q ≥ 5` prime and `q ≡ 2 (mod 3)`. -/
@[expose] def IsQ1Prime (r : ℕ) : Prop :=
  r.Prime ∧ ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧ q ^ 2 + q + 1 = r

/-- Prime `r` with `3 r = q² + q + 1` for some prime `q ≡ 1 (mod 3)`. -/
@[expose] def IsQ2Prime (r : ℕ) : Prop :=
  r.Prime ∧ ∃ q : ℕ, q.Prime ∧ q % 3 = 1 ∧ q ^ 2 + q + 1 = 3 * r

/-- Standard Eisenstein generator `σ(q) = (q + 1) + ω` of norm `q² + q + 1`. -/
@[expose] def eisQ1 (q : ℕ) : Eis := ⟨(q : ℤ) + 1, 1⟩

/-- Standard Eisenstein generator `τ(k) = (2 k + 1) + k ω` of norm `3 k² + 3 k + 1`. -/
@[expose] def eisQ2 (k : ℕ) : Eis := ⟨2 * (k : ℤ) + 1, (k : ℤ)⟩

theorem eisNorm_eisQ1 (q : ℕ) : eisNorm (eisQ1 q) = ((q ^ 2 + q + 1 : ℕ) : ℤ) := by
  dsimp only [eisNorm, eisQ1]
  push_cast
  ring

theorem eisNorm_eisQ2 (k : ℕ) : eisNorm (eisQ2 k) = ((3 * k ^ 2 + 3 * k + 1 : ℕ) : ℤ) := by
  dsimp only [eisNorm, eisQ2]
  push_cast
  ring

theorem isQ2Prime_param {r : ℕ} (hr : IsQ2Prime r) :
    ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ (3 * k + 1).Prime ∧ 3 * k ^ 2 + 3 * k + 1 = r := by
  rcases hr with ⟨_, q, hq, hq3, heq⟩
  have hq7 : 7 ≤ q := by
    have h2 := hq.two_le
    have hne2 : q ≠ 2 := by omega
    have hne4 : q ≠ 4 := fun h ↦ by rw [h] at hq; exact absurd hq (by decide)
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  refine ⟨q / 3, by omega, ?_, ?_, ?_⟩
  · rcases hq_odd with ⟨m, hm⟩
    exact ⟨(q / 3) / 2, by omega⟩
  · have hq_eq : 3 * (q / 3) + 1 = q := by omega
    rwa [hq_eq]
  · have hq_eq : q = 3 * (q / 3) + 1 := by omega
    rw [hq_eq] at heq
    nlinarith

/-- `Q₁` and `Q₂` are disjoint sets of primes. -/
theorem disjoint_Q1_Q2 {r : ℕ} (h1 : IsQ1Prime r) (h2 : IsQ2Prime r) : False := by
  rcases h1 with ⟨hr, q₁, hq₁, hq₁_5, _, hr1⟩
  rcases h2 with ⟨_, q₂, hq₂, hq₂_3, hr2⟩
  have hq₂_7 : 7 ≤ q₂ := by
    have h2le := hq₂.two_le
    have hne4 : q₂ ≠ 4 := fun h ↦ by rw [h] at hq₂; exact absurd hq₂ (by decide)
    omega
  have hq₁_odd : Odd q₁ := hq₁.odd_of_ne_two (by omega)
  have hq₂_odd : Odd q₂ := hq₂.odd_of_ne_two (by omega)
  have hlt : q₁ < q₂ := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q₂ - q₁ = 2 * m := by
    rcases hq₁_odd with ⟨a, ha⟩
    rcases hq₂_odd with ⟨b, hb⟩
    exact ⟨b - a, by omega⟩
  have h2r : 2 * r = (q₂ - q₁) * (q₂ + q₁ + 1) := by
    zify [Nat.le_of_lt hlt]
    have h1z : (r : ℤ) = (q₁ : ℤ) ^ 2 + q₁ + 1 := by exact_mod_cast hr1.symm
    have h2z : 3 * (r : ℤ) = (q₂ : ℤ) ^ 2 + q₂ + 1 := by exact_mod_cast hr2.symm
    nlinarith
  have hr_eq : r = m * (q₂ + q₁ + 1) := by
    rw [hm] at h2r
    nlinarith
  rcases hr.eq_one_or_self_of_dvd m ⟨q₂ + q₁ + 1, hr_eq⟩ with hm1 | hmr
  · have hq2_eq : q₂ = q₁ + 2 := by omega
    rw [hm1, one_mul, hq2_eq] at hr_eq
    nlinarith
  · rw [hmr] at hr_eq
    have hr_pos : 0 < r := hr.pos
    nlinarith

/-! ### Part 6 — Impossibility of 2-Factor Products in `Q₁ ∪ Q₂` -/

private theorem not_forms_Q1_Q1 (q₁ q₂ : ℕ) (h1 : 5 ≤ q₁) (h2 : 5 ≤ q₂)
    (hm1 : q₁ % 3 = 2) (hm2 : q₂ % 3 = 2) :
    ¬ IsPhi3Form (eisMul (eisQ1 q₁) (eisQ1 q₂)) ∧
    ¬ IsPhi3Div3Form (eisMul (eisQ1 q₁) (eisQ1 q₂)) ∧
    ¬ IsPhi3Form (eisMul (eisQ1 q₁) (eisConj (eisQ1 q₂))) ∧
    ¬ IsPhi3Div3Form (eisMul (eisQ1 q₁) (eisConj (eisQ1 q₂))) := by
  have hq1 : (5 : ℤ) ≤ q₁ := by exact_mod_cast h1
  have hq2 : (5 : ℤ) ≤ q₂ := by exact_mod_cast h2
  have hmod : ((q₂ : ℤ) - (q₁ : ℤ)) % 3 = 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [IsPhi3Form, eisMul, eisQ1]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Div3Form, eisMul, eisQ1]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Form, eisMul, eisConj, eisQ1]
    rintro (h | h | h | h | h | h)
    · nlinarith
    · nlinarith
    · have : (q₂ : ℤ) - (q₁ : ℤ) = 1 := by linarith
      omega
    · have : (q₂ : ℤ) - (q₁ : ℤ) = -1 := by linarith
      omega
    · nlinarith
    · nlinarith
  · dsimp only [IsPhi3Div3Form, eisMul, eisConj, eisQ1]
    rintro (h | h | h | h | h | h) <;> nlinarith

private theorem not_forms_Q1_Q2 (q k : ℕ) (hq5 : 5 ≤ q) (hq_odd : Odd q)
    (hk2 : 2 ≤ k) (hk_even : Even k) :
    ¬ IsPhi3Form (eisMul (eisQ1 q) (eisQ2 k)) ∧
    ¬ IsPhi3Div3Form (eisMul (eisQ1 q) (eisQ2 k)) ∧
    ¬ IsPhi3Form (eisMul (eisQ1 q) (eisConj (eisQ2 k))) ∧
    ¬ IsPhi3Div3Form (eisMul (eisQ1 q) (eisConj (eisQ2 k))) := by
  have hqz : (5 : ℤ) ≤ q := by exact_mod_cast hq5
  have hkz : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  rcases hq_odd with ⟨a, ha⟩
  rcases hk_even with ⟨b, hb⟩
  have hpar : ((q : ℤ) - 3 * (k : ℤ) - 1) % 2 = 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [IsPhi3Form, eisMul, eisQ1, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Div3Form, eisMul, eisQ1, eisQ2]
    rintro (h | h | h | h | h | h)
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · have : (q : ℤ) - 3 * (k : ℤ) - 1 = 1 := by linarith
      omega
    · have : (q : ℤ) - 3 * (k : ℤ) - 1 = -1 := by linarith
      omega
  · dsimp only [IsPhi3Form, eisMul, eisConj, eisQ1, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Div3Form, eisMul, eisConj, eisQ1, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith

private theorem not_forms_Q2_Q2 (k₁ k₂ : ℕ) (hk1 : 2 ≤ k₁) (hk2 : 2 ≤ k₂)
    (he1 : Even k₁) (he2 : Even k₂) :
    ¬ IsPhi3Form (eisMul (eisQ2 k₁) (eisQ2 k₂)) ∧
    ¬ IsPhi3Div3Form (eisMul (eisQ2 k₁) (eisQ2 k₂)) ∧
    ¬ IsPhi3Form (eisMul (eisQ2 k₁) (eisConj (eisQ2 k₂))) ∧
    ¬ IsPhi3Div3Form (eisMul (eisQ2 k₁) (eisConj (eisQ2 k₂))) := by
  have hk1z : (2 : ℤ) ≤ k₁ := by exact_mod_cast hk1
  have hk2z : (2 : ℤ) ≤ k₂ := by exact_mod_cast hk2
  rcases he1 with ⟨a, ha⟩
  rcases he2 with ⟨b, hb⟩
  have hpar : ((k₁ : ℤ) - (k₂ : ℤ)) % 2 = 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [IsPhi3Form, eisMul, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Div3Form, eisMul, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Form, eisMul, eisConj, eisQ2]
    rintro (h | h | h | h | h | h)
    · nlinarith
    · nlinarith
    · have : (k₁ : ℤ) - (k₂ : ℤ) = 1 := by linarith
      omega
    · have : (k₁ : ℤ) - (k₂ : ℤ) = -1 := by linarith
      omega
    · nlinarith
    · nlinarith
  · dsimp only [IsPhi3Div3Form, eisMul, eisConj, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith

private theorem eis_two_factor_reduce {r₁ r₂ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    {γ π₁ π₂ : Eis} (hγ : eisNorm γ = (r₁ : ℤ) * (r₂ : ℤ))
    (hπ₁ : eisNorm π₁ = (r₁ : ℤ)) (hπ₂ : eisNorm π₂ = (r₂ : ℤ))
    {P : Eis → Prop} (hconj : ∀ z, P z → P (eisConj z))
    (hunit : ∀ u z, eisNorm u = 1 → P (eisMul u z) → P z) (hPγ : P γ) :
    P (eisMul π₁ π₂) ∨ P (eisMul π₁ (eisConj π₂)) := by
  obtain ⟨u, π₁', π₂', hu, h1, h2, hγ_eq⟩ :=
    eis_factor_norm_prod_two hr₁ hr₂ hγ hπ₁ hπ₂
  have hP1 : P (eisMul π₁' π₂') := hunit u _ hu (hγ_eq ▸ hPγ)
  rcases h1 with rfl | rfl
  · rcases h2 with rfl | rfl
    · exact Or.inl hP1
    · exact Or.inr hP1
  · have hP2 : P (eisMul π₁ (eisConj π₂')) := by
      have hc := hconj _ hP1
      rwa [eisConj_mul, eisConj_conj] at hc
    rcases h2 with rfl | rfl
    · exact Or.inr hP2
    · rw [eisConj_conj] at hP2
      exact Or.inl hP2

private theorem no_form_prod_two_Q12 {r₁ r₂ : ℕ}
    (h1 : IsQ1Prime r₁ ∨ IsQ2Prime r₁) (h2 : IsQ1Prime r₂ ∨ IsQ2Prime r₂)
    {γ : Eis} (hγ : eisNorm γ = (r₁ : ℤ) * (r₂ : ℤ))
    (hform : IsPhi3Form γ ∨ IsPhi3Div3Form γ) : False := by
  have handle : ∀ (a b : ℕ), IsQ1Prime a ∨ IsQ2Prime a → IsQ1Prime b ∨ IsQ2Prime b →
      eisNorm γ = (a : ℤ) * (b : ℤ) → False := by
    intro a b ha hb hnorm
    rcases ha with ha1 | ha2
    · rcases ha1 with ⟨hra, q₁, hq₁, hq₁_5, hq₁_3, hq₁_eq⟩
      have hπ₁ : eisNorm (eisQ1 q₁) = (a : ℤ) := by rw [eisNorm_eisQ1, hq₁_eq]
      rcases hb with hb1 | hb2
      · rcases hb1 with ⟨hrb, q₂, hq₂, hq₂_5, hq₂_3, hq₂_eq⟩
        have hπ₂ : eisNorm (eisQ1 q₂) = (b : ℤ) := by rw [eisNorm_eisQ1, hq₂_eq]
        have hnf := not_forms_Q1_Q1 q₁ q₂ hq₁_5 hq₂_5 hq₁_3 hq₂_3
        rcases hform with hf | hf
        · rcases eis_two_factor_reduce (P := IsPhi3Form) hra hrb hnorm hπ₁ hπ₂
              (fun _ h ↦ isPhi3Form_conj h) (fun _ _ hu h ↦ isPhi3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.1 h
          · exact hnf.2.2.1 h
        · rcases eis_two_factor_reduce (P := IsPhi3Div3Form) hra hrb hnorm hπ₁ hπ₂
              (fun _ h ↦ isPhi3Div3Form_conj h) (fun _ _ hu h ↦ isPhi3Div3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.2.1 h
          · exact hnf.2.2.2 h
      · obtain ⟨k₂, hk₂_2, hk₂_ev, _, hk₂_eq⟩ := isQ2Prime_param hb2
        have hπ₂ : eisNorm (eisQ2 k₂) = (b : ℤ) := by rw [eisNorm_eisQ2, hk₂_eq]
        have hnf := not_forms_Q1_Q2 q₁ k₂ hq₁_5 (hq₁.odd_of_ne_two (by omega)) hk₂_2 hk₂_ev
        rcases hform with hf | hf
        · rcases eis_two_factor_reduce (P := IsPhi3Form) hra hb2.1 hnorm hπ₁ hπ₂
              (fun _ h ↦ isPhi3Form_conj h) (fun _ _ hu h ↦ isPhi3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.1 h
          · exact hnf.2.2.1 h
        · rcases eis_two_factor_reduce (P := IsPhi3Div3Form) hra hb2.1 hnorm hπ₁ hπ₂
              (fun _ h ↦ isPhi3Div3Form_conj h) (fun _ _ hu h ↦ isPhi3Div3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.2.1 h
          · exact hnf.2.2.2 h
    · obtain ⟨k₁, hk₁_2, hk₁_ev, _, hk₁_eq⟩ := isQ2Prime_param ha2
      have hπ₁ : eisNorm (eisQ2 k₁) = (a : ℤ) := by rw [eisNorm_eisQ2, hk₁_eq]
      rcases hb with hb1 | hb2
      · rcases hb1 with ⟨hrb, q₂, hq₂, hq₂_5, _, hq₂_eq⟩
        have hπ₂ : eisNorm (eisQ1 q₂) = (b : ℤ) := by rw [eisNorm_eisQ1, hq₂_eq]
        have hnorm' : eisNorm γ = (b : ℤ) * (a : ℤ) := by linarith
        have hnf := not_forms_Q1_Q2 q₂ k₁ hq₂_5 (hq₂.odd_of_ne_two (by omega)) hk₁_2 hk₁_ev
        rcases hform with hf | hf
        · rcases eis_two_factor_reduce (P := IsPhi3Form) hrb ha2.1 hnorm' hπ₂ hπ₁
              (fun _ h ↦ isPhi3Form_conj h) (fun _ _ hu h ↦ isPhi3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.1 h
          · exact hnf.2.2.1 h
        · rcases eis_two_factor_reduce (P := IsPhi3Div3Form) hrb ha2.1 hnorm' hπ₂ hπ₁
              (fun _ h ↦ isPhi3Div3Form_conj h) (fun _ _ hu h ↦ isPhi3Div3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.2.1 h
          · exact hnf.2.2.2 h
      · obtain ⟨k₂, hk₂_2, hk₂_ev, _, hk₂_eq⟩ := isQ2Prime_param hb2
        have hπ₂ : eisNorm (eisQ2 k₂) = (b : ℤ) := by rw [eisNorm_eisQ2, hk₂_eq]
        have hnf := not_forms_Q2_Q2 k₁ k₂ hk₁_2 hk₂_2 hk₁_ev hk₂_ev
        rcases hform with hf | hf
        · rcases eis_two_factor_reduce (P := IsPhi3Form) ha2.1 hb2.1 hnorm hπ₁ hπ₂
              (fun _ h ↦ isPhi3Form_conj h) (fun _ _ hu h ↦ isPhi3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.1 h
          · exact hnf.2.2.1 h
        · rcases eis_two_factor_reduce (P := IsPhi3Div3Form) ha2.1 hb2.1 hnorm hπ₁ hπ₂
              (fun _ h ↦ isPhi3Div3Form_conj h) (fun _ _ hu h ↦ isPhi3Div3Form_of_unit_mul hu h) hf with h | h
          · exact hnf.2.1 h
          · exact hnf.2.2.2 h
  exact handle r₁ r₂ h1 h2 hγ

/-- `s² + s + 1 ≠ r₁ * r₂` whenever `r₁, r₂ ∈ Q₁ ∪ Q₂`. -/
theorem no_phi3_eq_prod_two_Q12 {s r₁ r₂ : ℕ}
    (h1 : IsQ1Prime r₁ ∨ IsQ2Prime r₁) (h2 : IsQ1Prime r₂ ∨ IsQ2Prime r₂) :
    s ^ 2 + s + 1 ≠ r₁ * r₂ := by
  intro heq
  have hγ : eisNorm ⟨(s : ℤ), -1⟩ = (r₁ : ℤ) * (r₂ : ℤ) := by
    dsimp only [eisNorm]
    have hcast : ((s ^ 2 + s + 1 : ℕ) : ℤ) = ((r₁ * r₂ : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at hcast
    linarith
  exact no_form_prod_two_Q12 h1 h2 hγ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- `3 s² + 3 s + 1 ≠ r₁ * r₂` whenever `r₁, r₂ ∈ Q₁ ∪ Q₂`. -/
theorem no_phi3_div3_eq_prod_two_Q12 {s r₁ r₂ : ℕ}
    (h1 : IsQ1Prime r₁ ∨ IsQ2Prime r₁) (h2 : IsQ1Prime r₂ ∨ IsQ2Prime r₂) :
    3 * s ^ 2 + 3 * s + 1 ≠ r₁ * r₂ := by
  intro heq
  have hγ : eisNorm ⟨2 * (s : ℤ) + 1, (s : ℤ)⟩ = (r₁ : ℤ) * (r₂ : ℤ) := by
    dsimp only [eisNorm]
    have hcast : ((3 * s ^ 2 + 3 * s + 1 : ℕ) : ℤ) = ((r₁ * r₂ : ℕ) : ℤ) := by
      exact_mod_cast heq
    push_cast at hcast
    linarith
  refine no_form_prod_two_Q12 h1 h2 hγ (Or.inr ?_)
  dsimp only [IsPhi3Div3Form]
  right; right; right; right; left; ring

/-! ### Part 7 — Impossibility of 3-Factor Products `(Q₁,Q₁,Q₁)`, `(Q₁,Q₁,Q₂)`, `(Q₂,Q₂,Q₂)` -/

private theorem not_phi3_Q111_ppp {q₁ q₂ q₃ : ℕ} (h1 : 5 ≤ q₁) (h2 : 5 ≤ q₂) (h3 : 5 ≤ q₃) :
    ¬ IsPhi3Form (eisMul (eisMul (eisQ1 q₁) (eisQ1 q₂)) (eisQ1 q₃)) := by
  have h1z : (5 : ℤ) ≤ q₁ := by exact_mod_cast h1
  have h2z : (5 : ℤ) ≤ q₂ := by exact_mod_cast h2
  have h3z : (5 : ℤ) ≤ q₃ := by exact_mod_cast h3
  have hp12 : (25 : ℤ) ≤ (q₁ : ℤ) * q₂ := by nlinarith
  have hp13 : (25 : ℤ) ≤ (q₁ : ℤ) * q₃ := by nlinarith
  have hp23 : (25 : ℤ) ≤ (q₂ : ℤ) * q₃ := by nlinarith
  dsimp only [IsPhi3Form, eisMul, eisQ1]
  rintro (h | h | h | h | h | h) <;> nlinarith

private theorem not_phi3_Q111_ppc {q₁ q₂ q₃ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (h1 : 5 ≤ q₁) (h2 : 5 ≤ q₂) (h3 : 5 ≤ q₃)
    (hm1 : q₁ % 3 = 2) (hm2 : q₂ % 3 = 2) (hm3 : q₃ % 3 = 2) :
    ¬ IsPhi3Form (eisMul (eisMul (eisQ1 q₁) (eisQ1 q₂)) (eisConj (eisQ1 q₃))) := by
  have h1z : (5 : ℤ) ≤ q₁ := by exact_mod_cast h1
  have h2z : (5 : ℤ) ≤ q₂ := by exact_mod_cast h2
  have h3z : (5 : ℤ) ≤ q₃ := by exact_mod_cast h3
  have hp12 : (25 : ℤ) ≤ (q₁ : ℤ) * q₂ := by nlinarith
  dsimp only [IsPhi3Form, eisMul, eisConj, eisQ1]
  rintro (h | h | h | h | h | h)
  · nlinarith
  · nlinarith
  · have heq_int : (q₃ : ℤ) * ((q₁ : ℤ) + q₂ + 1) = (q₁ : ℤ) * q₂ := by linarith
    have heq_nat : q₃ * (q₁ + q₂ + 1) = q₁ * q₂ := by exact_mod_cast heq_int
    have hdvd : q₃ ∣ q₁ * q₂ := ⟨q₁ + q₂ + 1, heq_nat.symm⟩
    rcases hq₃.dvd_mul.mp hdvd with h31 | h32
    · have hqeq : q₃ = q₁ := (hq₁.eq_one_or_self_of_dvd q₃ h31).resolve_left hq₃.ne_one
      rw [hqeq] at heq_nat
      nlinarith
    · have hqeq : q₃ = q₂ := (hq₂.eq_one_or_self_of_dvd q₃ h32).resolve_left hq₃.ne_one
      rw [hqeq] at heq_nat
      nlinarith
  · have heq_int : (q₃ : ℤ) * ((q₁ : ℤ) + q₂ + 1) + 2 = (q₁ : ℤ) * q₂ := by linarith
    have heq_nat : q₃ * (q₁ + q₂ + 1) + 2 = q₁ * q₂ := by exact_mod_cast heq_int
    have ha : q₁ = 3 * (q₁ / 3) + 2 := by omega
    have hb : q₂ = 3 * (q₂ / 3) + 2 := by omega
    have hc : q₃ = 3 * (q₃ / 3) + 2 := by omega
    set a := q₁ / 3
    set b := q₂ / 3
    set c := q₃ / 3
    rw [ha, hb, hc] at heq_nat
    have hcontra : 3 * (3 * c * a + 3 * c * b + 5 * c + 2 * a + 2 * b + 4) =
        3 * (3 * a * b + 2 * a + 2 * b + 1) + 1 := by linarith
    omega
  · nlinarith
  · nlinarith

private theorem not_phi3_Q112_all {q₁ q₂ k₃ : ℕ}
    (h1 : 5 ≤ q₁) (h2 : 5 ≤ q₂) (h3 : 2 ≤ k₃) :
    ¬ IsPhi3Form (eisMul (eisMul (eisQ1 q₁) (eisQ1 q₂)) (eisQ2 k₃)) ∧
    ¬ IsPhi3Form (eisMul (eisMul (eisQ1 q₁) (eisQ1 q₂)) (eisConj (eisQ2 k₃))) ∧
    ¬ IsPhi3Form (eisMul (eisMul (eisQ1 q₁) (eisConj (eisQ1 q₂))) (eisQ2 k₃)) := by
  have h1z : (5 : ℤ) ≤ q₁ := by exact_mod_cast h1
  have h2z : (5 : ℤ) ≤ q₂ := by exact_mod_cast h2
  have h3z : (2 : ℤ) ≤ k₃ := by exact_mod_cast h3
  have hp12 : (25 : ℤ) ≤ (q₁ : ℤ) * q₂ := by nlinarith
  have hq12 : (13 : ℤ) ≤ (q₁ : ℤ) * q₂ - q₁ - q₂ - 2 := by nlinarith
  have hk_q12 : 2 * ((q₁ : ℤ) * q₂ - q₁ - q₂ - 2) ≤
      (k₃ : ℤ) * ((q₁ : ℤ) * q₂ - q₁ - q₂ - 2) := by nlinarith
  have hq1_k : (8 : ℤ) ≤ (k₃ : ℤ) * ((q₁ : ℤ) - 1) := by nlinarith
  have hq2_k : (8 : ℤ) ≤ (k₃ : ℤ) * ((q₂ : ℤ) - 1) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [IsPhi3Form, eisMul, eisQ1, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Form, eisMul, eisConj, eisQ1, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Form, eisMul, eisConj, eisQ1, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith

private theorem not_phi3_Q222_all {k₁ k₂ k₃ : ℕ}
    (h1 : 2 ≤ k₁) (h2 : 2 ≤ k₂) (h3 : 2 ≤ k₃) :
    ¬ IsPhi3Form (eisMul (eisMul (eisQ2 k₁) (eisQ2 k₂)) (eisQ2 k₃)) ∧
    ¬ IsPhi3Form (eisMul (eisMul (eisQ2 k₁) (eisQ2 k₂)) (eisConj (eisQ2 k₃))) := by
  have h1z : (2 : ℤ) ≤ k₁ := by exact_mod_cast h1
  have h2z : (2 : ℤ) ≤ k₂ := by exact_mod_cast h2
  have h3z : (2 : ℤ) ≤ k₃ := by exact_mod_cast h3
  have hp12 : (4 : ℤ) ≤ (k₁ : ℤ) * k₂ := by nlinarith
  have hp13 : (4 : ℤ) ≤ (k₁ : ℤ) * k₃ := by nlinarith
  have hp23 : (4 : ℤ) ≤ (k₂ : ℤ) * k₃ := by nlinarith
  refine ⟨?_, ?_⟩
  · dsimp only [IsPhi3Form, eisMul, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith
  · dsimp only [IsPhi3Form, eisMul, eisConj, eisQ2]
    rintro (h | h | h | h | h | h) <;> nlinarith

private theorem eis_three_factor_reduce {r₁ r₂ r₃ : ℕ}
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hr₃ : r₃.Prime)
    {γ π₁ π₂ π₃ : Eis} (hγ : eisNorm γ = (r₁ : ℤ) * (r₂ : ℤ) * (r₃ : ℤ))
    (hπ₁ : eisNorm π₁ = (r₁ : ℤ)) (hπ₂ : eisNorm π₂ = (r₂ : ℤ))
    (hπ₃ : eisNorm π₃ = (r₃ : ℤ)) (hPγ : IsPhi3Form γ) :
    IsPhi3Form (eisMul (eisMul π₁ π₂) π₃) ∨
    IsPhi3Form (eisMul (eisMul π₁ π₂) (eisConj π₃)) ∨
    IsPhi3Form (eisMul (eisMul π₁ (eisConj π₂)) π₃) ∨
    IsPhi3Form (eisMul (eisMul (eisConj π₁) π₂) π₃) := by
  obtain ⟨u, π₁', π₂', π₃', hu, h1, h2, h3, hγ_eq⟩ :=
    eis_factor_norm_prod_three hr₁ hr₂ hr₃ hγ hπ₁ hπ₂ hπ₃
  have hP : IsPhi3Form (eisMul (eisMul π₁' π₂') π₃') :=
    isPhi3Form_of_unit_mul hu (hγ_eq ▸ hPγ)
  have hPc : IsPhi3Form (eisMul (eisMul (eisConj π₁') (eisConj π₂')) (eisConj π₃')) := by
    have hc := isPhi3Form_conj hP
    rwa [eisConj_mul, eisConj_mul] at hc
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exact Or.inl hP
  · exact Or.inr (Or.inl hP)
  · exact Or.inr (Or.inr (Or.inl hP))
  · rw [eisConj_conj, eisConj_conj] at hPc
    exact Or.inr (Or.inr (Or.inr hPc))
  · exact Or.inr (Or.inr (Or.inr hP))
  · rw [eisConj_conj, eisConj_conj] at hPc
    exact Or.inr (Or.inr (Or.inl hPc))
  · rw [eisConj_conj, eisConj_conj] at hPc
    exact Or.inr (Or.inl hPc)
  · rw [eisConj_conj, eisConj_conj, eisConj_conj] at hPc
    exact Or.inl hPc

private theorem eisMul_swap12 (x y z : Eis) :
    eisMul (eisMul x y) z = eisMul (eisMul y x) z := by
  rw [eisMul_comm x y]

private theorem eisMul_rot23 (x y z : Eis) :
    eisMul (eisMul x y) z = eisMul (eisMul x z) y := by
  ext <;> dsimp only [eisMul] <;> ring

private theorem eisMul_rot13 (x y z : Eis) :
    eisMul (eisMul x y) z = eisMul (eisMul z y) x := by
  ext <;> dsimp only [eisMul] <;> ring

/-- `s² + s + 1 ≠ r₁ * r₂ * r₃` for triples of type `(Q₁,Q₁,Q₁)`, `(Q₁,Q₁,Q₂)`, or `(Q₂,Q₂,Q₂)`. -/
theorem no_phi3_eq_prod_three_Q111_Q112_Q222 {s r₁ r₂ r₃ : ℕ}
    (htype :
      (IsQ1Prime r₁ ∧ IsQ1Prime r₂ ∧ IsQ1Prime r₃) ∨
      (IsQ1Prime r₁ ∧ IsQ1Prime r₂ ∧ IsQ2Prime r₃) ∨
      (IsQ2Prime r₁ ∧ IsQ2Prime r₂ ∧ IsQ2Prime r₃)) :
    s ^ 2 + s + 1 ≠ r₁ * r₂ * r₃ := by
  intro heq
  have hγ : eisNorm ⟨(s : ℤ), -1⟩ = (r₁ : ℤ) * (r₂ : ℤ) * (r₃ : ℤ) := by
    dsimp only [eisNorm]
    have hcast : ((s ^ 2 + s + 1 : ℕ) : ℤ) = ((r₁ * r₂ * r₃ : ℕ) : ℤ) := by
      exact_mod_cast heq
    push_cast at hcast
    linarith
  have hPγ : IsPhi3Form ⟨(s : ℤ), -1⟩ := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  rcases htype with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases h1 with ⟨hr₁, q₁, hq₁, h51, hm1, he1⟩
    rcases h2 with ⟨hr₂, q₂, hq₂, h52, hm2, he2⟩
    rcases h3 with ⟨hr₃, q₃, hq₃, h53, hm3, he3⟩
    have hπ₁ : eisNorm (eisQ1 q₁) = (r₁ : ℤ) := by rw [eisNorm_eisQ1, he1]
    have hπ₂ : eisNorm (eisQ1 q₂) = (r₂ : ℤ) := by rw [eisNorm_eisQ1, he2]
    have hπ₃ : eisNorm (eisQ1 q₃) = (r₃ : ℤ) := by rw [eisNorm_eisQ1, he3]
    rcases eis_three_factor_reduce hr₁ hr₂ hr₃ hγ hπ₁ hπ₂ hπ₃ hPγ with h | h | h | h
    · exact not_phi3_Q111_ppp h51 h52 h53 h
    · exact not_phi3_Q111_ppc hq₁ hq₂ hq₃ h51 h52 h53 hm1 hm2 hm3 h
    · rw [eisMul_rot23] at h
      exact not_phi3_Q111_ppc hq₁ hq₃ hq₂ h51 h53 h52 hm1 hm3 hm2 h
    · rw [eisMul_rot13] at h
      exact not_phi3_Q111_ppc hq₃ hq₂ hq₁ h53 h52 h51 hm3 hm2 hm1 h
  · rcases h1 with ⟨hr₁, q₁, _, h51, _, he1⟩
    rcases h2 with ⟨hr₂, q₂, _, h52, _, he2⟩
    obtain ⟨k₃, hk₃, _, _, he3⟩ := isQ2Prime_param h3
    have hπ₁ : eisNorm (eisQ1 q₁) = (r₁ : ℤ) := by rw [eisNorm_eisQ1, he1]
    have hπ₂ : eisNorm (eisQ1 q₂) = (r₂ : ℤ) := by rw [eisNorm_eisQ1, he2]
    have hπ₃ : eisNorm (eisQ2 k₃) = (r₃ : ℤ) := by rw [eisNorm_eisQ2, he3]
    rcases eis_three_factor_reduce hr₁ hr₂ h3.1 hγ hπ₁ hπ₂ hπ₃ hPγ with h | h | h | h
    · exact (not_phi3_Q112_all h51 h52 hk₃).1 h
    · exact (not_phi3_Q112_all h51 h52 hk₃).2.1 h
    · exact (not_phi3_Q112_all h51 h52 hk₃).2.2 h
    · rw [eisMul_swap12] at h
      exact (not_phi3_Q112_all h52 h51 hk₃).2.2 h
  · obtain ⟨k₁, hk₁, _, _, he1⟩ := isQ2Prime_param h1
    obtain ⟨k₂, hk₂, _, _, he2⟩ := isQ2Prime_param h2
    obtain ⟨k₃, hk₃, _, _, he3⟩ := isQ2Prime_param h3
    have hπ₁ : eisNorm (eisQ2 k₁) = (r₁ : ℤ) := by rw [eisNorm_eisQ2, he1]
    have hπ₂ : eisNorm (eisQ2 k₂) = (r₂ : ℤ) := by rw [eisNorm_eisQ2, he2]
    have hπ₃ : eisNorm (eisQ2 k₃) = (r₃ : ℤ) := by rw [eisNorm_eisQ2, he3]
    rcases eis_three_factor_reduce h1.1 h2.1 h3.1 hγ hπ₁ hπ₂ hπ₃ hPγ with h | h | h | h
    · exact (not_phi3_Q222_all hk₁ hk₂ hk₃).1 h
    · exact (not_phi3_Q222_all hk₁ hk₂ hk₃).2 h
    · rw [eisMul_rot23] at h
      exact (not_phi3_Q222_all hk₁ hk₃ hk₂).2 h
    · rw [eisMul_rot13] at h
      exact (not_phi3_Q222_all hk₃ hk₂ hk₁).2 h

end Strategy.Proofs
