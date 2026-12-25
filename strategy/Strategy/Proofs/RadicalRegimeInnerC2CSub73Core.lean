module

public import Strategy.Proofs.RadicalRegimeC2BAnnihilation
public import Strategy.Proofs.RadicalRegimeSub73Resultants
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Inner Case `C2-C` Sub-`73/122` Core Reduction Engine (`RadicalRegimeInnerC2CSub73Core`)

Unconditional `55/92` (`< 73/122`) reduction engine for inner Case `C2-C`
(`P.α = 1`, `e_q = e_{r₁} = e_{r₂} = 1`, `p ∣ σ(q^2)`, `q ∣ r₁^2 + r₁ + 1`,
`q ∣ r₂^2 + r₂ + 1`, `r₁ < r₂`, `r₂ ∣ h`, `¬ (r₁ ∣ h)`), with zero `sorry`, zero `axiom`,
zero `native_decide`, zero `10^17` dependency, and standard axioms only.

Architecture:
- **Block 1**: `K`-preserving `(radical n)^92 < n^55` closers, `54 * r < K^4`, sharp `r₁ ≥ 17`
  twin-root disjunction (`q^5 < 2187 * r₂^4`), sharp `r₂^2 < 2 * t^3` mutual reciprocity, and the
  sign-invariant `7b2-S4` resultant (`p^2 * r₁^4 < 108 * t^7`).
- **Block 2**: Maximal `Φ₃`-chain structure (`Phi3ChainC2C`, `IsMaximalPhi3Chain`), chain
  invariants (`IA`, `IB`, `S4a` super-invariants), canonical `C2-C` decomposition of `P.m`/`h`,
  3-way unitary `V₁`-absorbing escape lemma, and reusable `EXFALSO` kills.
- **Block 3**: Complete closures of Exits 1, 2, 3, Exit 7b (`|L| = 2` and `|L| ≥ 3`), and
  `|L| ≥ 3` under Exits 4 & 5.
- **Block 4**: Complete closures of all non-`S3` sources on `|L| ∈ {1, 2}` under Exits 4 & 5,
  and the master core reduction theorem `odd_perfect_case_C2_C_reduce_to_tight`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — `K`-Preserving `55/92` Closers, `54 * r < K^4`, & Sharp Resultants -/

theorem sigma_one_prime_sq_c2c {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

theorem sigma_prime_pow_pos_c2c {r e : ℕ} (hr : r.Prime) : 0 < σ 1 (r ^ e) := by
  rw [sigma_one_prime_pow hr]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

theorem two_mul_sigma_prime_pow_lt_three_mul_c2c {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (e : ℕ) : 2 * σ 1 (r ^ e) < 3 * r ^ e := by
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hodd; omega
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr e
  have hpred : (r - 1) * σ 1 (r ^ e) < r * r ^ e := by rw [pow_succ'] at hgeom; omega
  have hle : 2 * r ≤ 3 * (r - 1) := by omega
  have hmul : (r - 1) * (2 * σ 1 (r ^ e)) < (r - 1) * (3 * r ^ e) := by
    calc (r - 1) * (2 * σ 1 (r ^ e)) = 2 * ((r - 1) * σ 1 (r ^ e)) := by ring
      _ < 2 * (r * r ^ e) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
      _ = (2 * r) * r ^ e := by ring
      _ ≤ (3 * (r - 1)) * r ^ e := Nat.mul_le_mul_right _ hle
      _ = (r - 1) * (3 * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

theorem two_mul_quad_lt_three_sq_c2c {r : ℕ} (hr : r.Prime) (hodd : Odd r) :
    2 * (r ^ 2 + r + 1) < 3 * r ^ 2 := by
  rw [← sigma_one_prime_sq_c2c hr]
  exact two_mul_sigma_prime_pow_lt_three_mul_c2c hr hodd 2

theorem prime_mod3_eq_one_of_dvd_quad_c2c {a b : ℕ} (ha : a.Prime) (ha3 : a ≠ 3)
    (hdvd : a ∣ b ^ 2 + b + 1) : a % 3 = 1 := by
  have hne0 : a % 3 ≠ 0 := fun h0 ↦
    ha3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hne2 : a % 3 ≠ 2 := fun h2 ↦
    not_dvd_phi3_of_prime_mod_three_eq_two_v4 ha h2 b hdvd
  omega

theorem three_dvd_quad_of_mod3_eq_one_c2c {r : ℕ} (hr1 : r % 3 = 1) :
    3 ∣ r ^ 2 + r + 1 := by
  have hmod : (r ^ 2 + r + 1) % 3 = 0 := by
    rw [Nat.add_mod, Nat.add_mod (r ^ 2), sq, Nat.mul_mod, hr1]
  exact Nat.dvd_of_mod_eq_zero hmod

theorem two_mul_lt_sq_of_mod3_c2c {r d : ℕ} (hr : r.Prime) (hodd : Odd r) (hr1 : r % 3 = 1)
    (hd : d ∣ r ^ 2 + r + 1) (hcop : Nat.Coprime 3 d) : 2 * d < r ^ 2 := by
  have h3d : 3 * d ∣ r ^ 2 + r + 1 :=
    hcop.mul_dvd_of_dvd_of_dvd (three_dvd_quad_of_mod3_eq_one_c2c hr1) hd
  have hle : 3 * d ≤ r ^ 2 + r + 1 := Nat.le_of_dvd (by omega) h3d
  have h2 : 2 * (r ^ 2 + r + 1) < 3 * r ^ 2 := two_mul_quad_lt_three_sq_c2c hr hodd
  omega

theorem prime_dvd_quad_pair_bounds_c2c {q r₁ r₂ : ℕ} (hq : q.Prime)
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
    · have := Nat.le_of_dvd hδ_pos hqδ; omega
    · exact Nat.le_of_dvd (by omega) hqsum
  exact ⟨hq_le, by omega⟩

theorem prime_dvd_of_sq_dvd_mul_c2c {r A B : ℕ} (hr : r.Prime)
    (hdvd : r ^ 2 ∣ A * B) (hnot : ¬ (r ^ 2 ∣ A)) : r ∣ B := by
  by_cases hrA : r ∣ A
  · obtain ⟨w, hw⟩ := hrA
    have hnw : ¬ (r ∣ w) := fun h ↦ hnot (by rw [sq, hw]; exact mul_dvd_mul_left r h)
    have h1 : r * r ∣ r * (w * B) := by rw [← sq, ← mul_assoc, ← hw]; exact hdvd
    exact (hr.coprime_iff_not_dvd.mpr hnw).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hr.pos).mp h1)
  · have h2 : r ^ 2 ∣ B := ((hr.coprime_iff_not_dvd.mpr hrA).pow_left 2).dvd_of_dvd_mul_left hdvd
    exact dvd_trans (dvd_pow_self r (by decide)) h2

theorem dvd_prime_mul_of_dvd_prime_sq_mul_c2c {r h A : ℕ} (hr : r.Prime)
    (hdvd : h ∣ r ^ 2 * A) (hnot : ¬ (r ^ 2 ∣ h)) : h ∣ r * A := by
  by_cases hrh : r ∣ h
  · obtain ⟨h', hh'⟩ := hrh
    have hnot' : ¬ (r ∣ h') := fun hdiv ↦ hnot (by rw [sq, hh']; exact mul_dvd_mul_left r hdiv)
    have hdvd' : h' ∣ r * A := by
      have : r * h' ∣ r * (r * A) := by rw [← hh', ← mul_assoc, ← sq]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hr.pos).mp this
    rw [hh']
    exact mul_dvd_mul_left r ((hr.coprime_iff_not_dvd.mpr hnot').symm.dvd_of_dvd_mul_left hdvd')
  · exact dvd_mul_of_dvd_right
      (((hr.coprime_iff_not_dvd.mpr hrh).symm.pow_right 2).dvd_of_dvd_mul_left hdvd) r

/-- **[Small-`p` Closer (`P.p ≤ 224`, Zero `10^17`)]**:
Since `15 ≤ K` and `K^2 * rad(n)^2 = P.p * n`, any `P.p ≤ 224` immediately gives
`(radical n) ^ 2 < n`, hence `(radical n) ^ 92 < n ^ 55`. -/
theorem rad92_of_p_le_224 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : P.p ≤ 224) :
    (radical n) ^ 92 < n ^ 55 := by
  obtain ⟨h15, hK2⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  have hrad2_lt : (radical n) ^ 2 < n := by
    have hmul : 225 * (radical n) ^ 2 < 225 * n := by
      calc 225 * (radical n) ^ 2 = 15 ^ 2 * (radical n) ^ 2 := by ring
        _ ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h15 2)
        _ = P.p * n := hK2
        _ ≤ 224 * n := Nat.mul_le_mul_right n hp224
        _ < 225 * n := Nat.mul_lt_mul_of_pos_right (by decide) hperf.2
    exact Nat.lt_of_mul_lt_mul_left hmul
  calc (radical n) ^ 92 = ((radical n) ^ 2) ^ 46 := by ring
    _ < n ^ 46 := Nat.pow_lt_pow_left hrad2_lt (by decide)
    _ ≤ n ^ 55 := Nat.pow_le_pow_right hperf.2 (by decide)

/-- **[Small-`p` Closer (`P.p ≤ 223`, Zero `10^17`)]**: wrapper around `rad92_of_p_le_224`. -/
theorem rad92_of_small_p_223 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp223 : P.p ≤ 223) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_p_le_224 hodd hperf P hα1 (by omega)

/-- **[Master `K`-Preserving `55/92` Closer (Zero `10^17`)]**:
From `C₀ * P.p ^ a < D₀ * n ^ b * K ^ k` with `0 < a`, `46 * b ≤ 9 * a`, `k ≤ 2 * a`,
and `D₀ ≤ C₀ * 15 ^ (2 * a - k)`, proves `(radical n) ^ 92 < n ^ 55`. -/
theorem rad92_of_p_n_K_ineq {n a b k C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 46 * b ≤ 9 * a) (hk : k ≤ 2 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a - k))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b * (P.m / radical P.m) ^ k) :
    (radical n) ^ 92 < n ^ 55 := by
  obtain ⟨h15, hK2⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hK_pos : 0 < K := by omega
  have hD_pos : 0 < D₀ := by
    by_contra h0; have : D₀ = 0 := by omega
    rw [this, zero_mul, zero_mul] at hineq; omega
  have hraw : C₀ * K ^ (2 * a - k) * (radical n) ^ (2 * a) < D₀ * n ^ (a + b) := by
    refine Nat.lt_of_mul_lt_mul_left (a := K ^ k) ?_
    calc K ^ k * (C₀ * K ^ (2 * a - k) * (radical n) ^ (2 * a))
        = C₀ * (K ^ k * K ^ (2 * a - k)) * (radical n) ^ (2 * a) := by ring
      _ = C₀ * K ^ (2 * a) * (radical n) ^ (2 * a) := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ = C₀ * (K ^ 2 * (radical n) ^ 2) ^ a := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = C₀ * (P.p * n) ^ a := by rw [hK2]
      _ = (C₀ * P.p ^ a) * n ^ a := by rw [mul_pow]; ring
      _ < (D₀ * n ^ b * K ^ k) * n ^ a := Nat.mul_lt_mul_of_pos_right hineq (pow_pos hperf.2 a)
      _ = K ^ k * (D₀ * (n ^ a * n ^ b)) := by ring
      _ = K ^ k * (D₀ * n ^ (a + b)) := by rw [← pow_add]
  have hK15 : D₀ ≤ C₀ * K ^ (2 * a - k) :=
    le_trans hconst (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left h15 _))
  have hrad_2a : (radical n) ^ (2 * a) < n ^ (a + b) := by
    refine Nat.lt_of_mul_lt_mul_left (a := D₀) ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hK15) hraw
  have hpow46 : ((radical n) ^ 92) ^ a < (n ^ 55) ^ a := by
    calc ((radical n) ^ 92) ^ a = ((radical n) ^ (2 * a)) ^ 46 := by
          rw [← pow_mul, ← pow_mul, show 92 * a = 2 * a * 46 by ring]
      _ < (n ^ (a + b)) ^ 46 := Nat.pow_lt_pow_left hrad_2a (by decide)
      _ = n ^ (46 * (a + b)) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (55 * a) := Nat.pow_le_pow_right hperf.2 (by omega)
      _ = (n ^ 55) ^ a := by rw [← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) hpow46

/-- **[Pure `(p, n)` `55/92` Closer (Zero `10^17`)]**: specialization `k = 0` of `rad92_of_p_n_K_ineq`. -/
theorem rad92_of_p_n_ineq {n a b C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 46 * b ≤ 9 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_p_n_K_ineq hodd hperf P hα1 hexp (Nat.zero_le _)
    (by simpa only [Nat.sub_zero] using hconst) (by simpa only [pow_zero, mul_one] using hineq)

/-- **[Pure `(p, m)` `55/92` Closer (Zero `10^17`)]**:
From `C₀ * P.p ^ a < D₀ * P.m ^ (2 * b)` with `37 * b ≤ 9 * a`,
and `D₀ ≤ C₀ * 15 ^ (2 * (a + b))`, proves `(radical n) ^ 92 < n ^ 55`. -/
theorem rad92_of_p_m_ineq_c2c {n a b C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 37 * b ≤ 9 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * (a + b)))
    (hineq : C₀ * P.p ^ a < D₀ * P.m ^ (2 * b)) :
    (radical n) ^ 92 < n ^ 55 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_oc P hα1).1
  have hpn : C₀ * P.p ^ (a + b) < D₀ * n ^ b := by
    calc C₀ * P.p ^ (a + b) = (C₀ * P.p ^ a) * P.p ^ b := by rw [pow_add]; ring
      _ < (D₀ * P.m ^ (2 * b)) * P.p ^ b :=
          Nat.mul_lt_mul_of_pos_right hineq (pow_pos P.hp_prime.pos b)
      _ = D₀ * (P.p * P.m ^ 2) ^ b := by rw [mul_pow P.p (P.m ^ 2) b, ← pow_mul P.m 2 b]; ring
      _ = D₀ * n ^ b := by rw [← hn1]
  exact rad92_of_p_n_ineq hodd hperf P hα1 (by omega) hconst hpn

/-- **[Bounded-`p` Closer under `2 * P.p ^ 4 < n` (Zero `10^17`)]**:
Whenever `2 * P.p ^ 4 < n` (which holds unconditionally throughout `C2-C` with `224 ≤ P.p`)
and `P.p ≤ 10 ^ 11`, we immediately obtain `(radical n) ^ 92 < n ^ 55`. -/
theorem rad92_of_p_upper_and_p4_lt_n {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp4 : 2 * P.p ^ 4 < n) (hp_le : P.p ≤ 10 ^ 11) :
    (radical n) ^ 92 < n ^ 55 := by
  have hp46 : 512 * P.p ^ 46 < (10 ^ 11) ^ 10 * n ^ 9 := by
    have h9 := Nat.pow_lt_pow_left hp4 (by decide : 9 ≠ 0)
    have h10 := Nat.pow_le_pow_left hp_le 10
    calc 512 * P.p ^ 46 = P.p ^ 10 * (2 * P.p ^ 4) ^ 9 := by ring
      _ < P.p ^ 10 * n ^ 9 := Nat.mul_lt_mul_of_pos_left h9 (pow_pos P.hp_prime.pos 10)
      _ ≤ (10 ^ 11) ^ 10 * n ^ 9 := Nat.mul_le_mul_right _ h10
  exact rad92_of_p_n_ineq hodd hperf P hα1 (a := 46) (b := 9) (by decide)
    (by norm_num) hp46

private theorem rad92_of_rad82_c2c {n : ℕ} (hn_pos : 0 < n) (h82 : (radical n) ^ 82 < n ^ 49) :
    (radical n) ^ 92 < n ^ 55 := by
  have hpow : ((radical n) ^ 92) ^ 41 < (n ^ 55) ^ 41 := by
    calc ((radical n) ^ 92) ^ 41 = ((radical n) ^ 82) ^ 46 := by rw [← pow_mul, ← pow_mul]
      _ < (n ^ 49) ^ 46 := Nat.pow_lt_pow_left h82 (by decide)
      _ = n ^ (49 * 46) := by rw [← pow_mul]
      _ ≤ n ^ (55 * 41) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 55) ^ 41 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 41 (Nat.zero_le _) hpow

/-- **[Small-`p` `49/82` Closer (`P.p ≤ 224`, Zero `10^17`)]**:
Since `15 ≤ K` and `K^2 * rad(n)^2 = P.p * n`, any `P.p ≤ 224` immediately gives
`(radical n) ^ 2 < n`, hence `(radical n) ^ 82 < n ^ 49`. -/
theorem rad82_of_p_le_224 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : P.p ≤ 224) :
    (radical n) ^ 82 < n ^ 49 := by
  obtain ⟨h15, hK2⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  have hrad2_lt : (radical n) ^ 2 < n := by
    have hmul : 225 * (radical n) ^ 2 < 225 * n := by
      calc 225 * (radical n) ^ 2 = 15 ^ 2 * (radical n) ^ 2 := by ring
        _ ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h15 2)
        _ = P.p * n := hK2
        _ ≤ 224 * n := Nat.mul_le_mul_right n hp224
        _ < 225 * n := Nat.mul_lt_mul_of_pos_right (by decide) hperf.2
    exact Nat.lt_of_mul_lt_mul_left hmul
  calc (radical n) ^ 82 = ((radical n) ^ 2) ^ 41 := by ring
    _ < n ^ 41 := Nat.pow_lt_pow_left hrad2_lt (by decide)
    _ ≤ n ^ 49 := Nat.pow_le_pow_right hperf.2 (by decide)

/-- **[Small-`p` `49/82` Closer (`P.p ≤ 223`, Zero `10^17`)]**: wrapper around `rad82_of_p_le_224`. -/
theorem rad82_of_small_p_223 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp223 : P.p ≤ 223) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_p_le_224 hodd hperf P hα1 (by omega)

/-- **[Master `K`-Preserving `49/82` Closer (Zero `10^17`)]**:
From `C₀ * P.p ^ a < D₀ * n ^ b * K ^ k` with `41 * b ≤ 8 * a`, `k ≤ 2 * a`,
and `D₀ ≤ C₀ * 15 ^ (2 * a - k)`, proves `(radical n) ^ 82 < n ^ 49`. -/
theorem rad82_of_p_n_K_ineq {n a b k C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 41 * b ≤ 8 * a) (hk : k ≤ 2 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a - k))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b * (P.m / radical P.m) ^ k) :
    (radical n) ^ 82 < n ^ 49 := by
  obtain ⟨h15, hK2⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hK_pos : 0 < K := by omega
  have hD_pos : 0 < D₀ := by
    by_contra h0; have : D₀ = 0 := by omega
    rw [this, zero_mul, zero_mul] at hineq; omega
  have hraw : C₀ * K ^ (2 * a - k) * (radical n) ^ (2 * a) < D₀ * n ^ (a + b) := by
    refine Nat.lt_of_mul_lt_mul_left (a := K ^ k) ?_
    calc K ^ k * (C₀ * K ^ (2 * a - k) * (radical n) ^ (2 * a))
        = C₀ * (K ^ k * K ^ (2 * a - k)) * (radical n) ^ (2 * a) := by ring
      _ = C₀ * K ^ (2 * a) * (radical n) ^ (2 * a) := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ = C₀ * (K ^ 2 * (radical n) ^ 2) ^ a := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = C₀ * (P.p * n) ^ a := by rw [hK2]
      _ = (C₀ * P.p ^ a) * n ^ a := by rw [mul_pow]; ring
      _ < (D₀ * n ^ b * K ^ k) * n ^ a := Nat.mul_lt_mul_of_pos_right hineq (pow_pos hperf.2 a)
      _ = K ^ k * (D₀ * (n ^ a * n ^ b)) := by ring
      _ = K ^ k * (D₀ * n ^ (a + b)) := by rw [← pow_add]
  have hK15 : D₀ ≤ C₀ * K ^ (2 * a - k) :=
    le_trans hconst (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left h15 _))
  have hrad_2a : (radical n) ^ (2 * a) < n ^ (a + b) := by
    refine Nat.lt_of_mul_lt_mul_left (a := D₀) ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hK15) hraw
  have hpow41 : ((radical n) ^ 82) ^ a < (n ^ 49) ^ a := by
    calc ((radical n) ^ 82) ^ a = ((radical n) ^ (2 * a)) ^ 41 := by
          rw [← pow_mul, ← pow_mul, show 82 * a = 2 * a * 41 by ring]
      _ < (n ^ (a + b)) ^ 41 := Nat.pow_lt_pow_left hrad_2a (by decide)
      _ = n ^ (41 * (a + b)) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (49 * a) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by omega)
      _ = (n ^ 49) ^ a := by rw [← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) hpow41

/-- **[Pure `(p, n)` `49/82` Closer (Zero `10^17`)]**: specialization `k = 0` of `rad82_of_p_n_K_ineq`. -/
theorem rad82_of_p_n_ineq {n a b C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 41 * b ≤ 8 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_p_n_K_ineq hodd hperf P hα1 hexp (Nat.zero_le _)
    (by simpa only [Nat.sub_zero] using hconst) (by simpa only [pow_zero, mul_one] using hineq)

/-- **[Pure `(p, m)` `49/82` Closer (Zero `10^17`)]**:
From `C₀ * P.p ^ a < D₀ * P.m ^ (2 * b)` with `33 * b ≤ 8 * a`,
and `D₀ ≤ C₀ * 15 ^ (2 * (a + b))`, proves `(radical n) ^ 82 < n ^ 49`. -/
theorem rad82_of_p_m_ineq_c2c {n a b C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 33 * b ≤ 8 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * (a + b)))
    (hineq : C₀ * P.p ^ a < D₀ * P.m ^ (2 * b)) :
    (radical n) ^ 82 < n ^ 49 := by
  have hn1 : n = P.p * P.m ^ 2 := (alpha_one_basic_eqs_oc P hα1).1
  have hpn : C₀ * P.p ^ (a + b) < D₀ * n ^ b := by
    calc C₀ * P.p ^ (a + b) = (C₀ * P.p ^ a) * P.p ^ b := by rw [pow_add]; ring
      _ < (D₀ * P.m ^ (2 * b)) * P.p ^ b :=
          Nat.mul_lt_mul_of_pos_right hineq (pow_pos P.hp_prime.pos b)
      _ = D₀ * (P.p * P.m ^ 2) ^ b := by rw [mul_pow P.p (P.m ^ 2) b, ← pow_mul P.m 2 b]; ring
      _ = D₀ * n ^ b := by rw [← hn1]
  exact rad82_of_p_n_ineq hodd hperf P hα1 (by omega) hconst hpn

/-- **[Bounded-`p` `49/82` Closer under `2 * P.p ^ 4 < n` (Zero `10^17`)]**:
Whenever `2 * P.p ^ 4 < n` and `P.p ≤ 10 ^ 10`, we immediately obtain `(radical n) ^ 82 < n ^ 49`. -/
theorem rad82_of_p_upper_and_p4_lt_n {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp4 : 2 * P.p ^ 4 < n) (hp_le : P.p ≤ 10 ^ 10) :
    (radical n) ^ 82 < n ^ 49 := by
  have hp41 : 256 * P.p ^ 41 < (10 ^ 10) ^ 9 * n ^ 8 := by
    have h8 := Nat.pow_lt_pow_left hp4 (by decide : 8 ≠ 0)
    have h9 := Nat.pow_le_pow_left hp_le 9
    calc 256 * P.p ^ 41 = P.p ^ 9 * (2 * P.p ^ 4) ^ 8 := by ring
      _ < P.p ^ 9 * n ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (pow_pos P.hp_prime.pos 9)
      _ ≤ (10 ^ 10) ^ 9 * n ^ 8 := Nat.mul_le_mul_right _ h9
  exact rad82_of_p_n_ineq hodd hperf P hα1 (a := 41) (b := 8) (by decide)
    (by norm_num) hp41

/-- **[Small-`p` `43/72` Closer (`P.p ≤ 224`, Zero `10^17`)]**:
From `15 ≤ K` and `P.p ≤ 224`, `225 * rad(n)^2 ≤ K^2 * rad(n)^2 = P.p * n < 225 * n`, so
`(radical n) ^ 2 < n`, hence `(radical n) ^ 72 < n ^ 43`. -/
theorem rad72_of_p_le_224 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : P.p ≤ 224) :
    (radical n) ^ 72 < n ^ 43 := by
  obtain ⟨h15, hK2⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  have hrad2_lt : (radical n) ^ 2 < n := by
    have hmul : 225 * (radical n) ^ 2 < 225 * n := by
      calc 225 * (radical n) ^ 2 = 15 ^ 2 * (radical n) ^ 2 := by ring
        _ ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h15 2)
        _ = P.p * n := hK2
        _ ≤ 224 * n := Nat.mul_le_mul_right n hp224
        _ < 225 * n := Nat.mul_lt_mul_of_pos_right (by decide) hperf.2
    exact Nat.lt_of_mul_lt_mul_left hmul
  calc (radical n) ^ 72 = ((radical n) ^ 2) ^ 36 := by ring
    _ < n ^ 36 := Nat.pow_lt_pow_left hrad2_lt (by decide)
    _ ≤ n ^ 43 := Nat.pow_le_pow_right hperf.2 (by decide)

/-- **[Small-`p` `43/72` Closer (`P.p ≤ 223`, Zero `10^17`)]**: wrapper around `rad72_of_p_le_224`. -/
theorem rad72_of_small_p_223 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp223 : P.p ≤ 223) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_p_le_224 hodd hperf P hα1 (by omega)

/-- **[Master `K`-Preserving `43/72` Closer (Zero `10^17`)]**:
From `C₀ * P.p ^ a < D₀ * n ^ b * K ^ k` with `36 * b ≤ 7 * a`, `k ≤ 2 * a`,
and `D₀ ≤ C₀ * 15 ^ (2 * a - k)`, proves `(radical n) ^ 72 < n ^ 43`. -/
theorem rad72_of_p_n_K_ineq {n a b k C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 36 * b ≤ 7 * a) (hk : k ≤ 2 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a - k))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b * (P.m / radical P.m) ^ k) :
    (radical n) ^ 72 < n ^ 43 := by
  obtain ⟨h15, hK2⟩ := K_sq_mul_rad_sq_eq_oc hodd hperf P hα1
  set K : ℕ := P.m / radical P.m
  have hK_pos : 0 < K := by omega
  have hD_pos : 0 < D₀ := by
    by_contra h0; have : D₀ = 0 := by omega
    rw [this, zero_mul, zero_mul] at hineq; omega
  have hraw : C₀ * K ^ (2 * a - k) * (radical n) ^ (2 * a) < D₀ * n ^ (a + b) := by
    refine Nat.lt_of_mul_lt_mul_left (a := K ^ k) ?_
    calc K ^ k * (C₀ * K ^ (2 * a - k) * (radical n) ^ (2 * a))
        = C₀ * (K ^ k * K ^ (2 * a - k)) * (radical n) ^ (2 * a) := by ring
      _ = C₀ * K ^ (2 * a) * (radical n) ^ (2 * a) := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ = C₀ * (K ^ 2 * (radical n) ^ 2) ^ a := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = C₀ * (P.p * n) ^ a := by rw [hK2]
      _ = (C₀ * P.p ^ a) * n ^ a := by rw [mul_pow]; ring
      _ < (D₀ * n ^ b * K ^ k) * n ^ a := Nat.mul_lt_mul_of_pos_right hineq (pow_pos hperf.2 a)
      _ = K ^ k * (D₀ * (n ^ a * n ^ b)) := by ring
      _ = K ^ k * (D₀ * n ^ (a + b)) := by rw [← pow_add]
  have hK15 : D₀ ≤ C₀ * K ^ (2 * a - k) :=
    le_trans hconst (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left h15 _))
  have hrad_2a : (radical n) ^ (2 * a) < n ^ (a + b) := by
    refine Nat.lt_of_mul_lt_mul_left (a := D₀) ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hK15) hraw
  have hpow36 : ((radical n) ^ 72) ^ a < (n ^ 43) ^ a := by
    calc ((radical n) ^ 72) ^ a = ((radical n) ^ (2 * a)) ^ 36 := by
          rw [← pow_mul, ← pow_mul, show 72 * a = 2 * a * 36 by ring]
      _ < (n ^ (a + b)) ^ 36 := Nat.pow_lt_pow_left hrad_2a (by decide)
      _ = n ^ (36 * (a + b)) := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ (43 * a) := pow_le_pow_right₀ (Nat.succ_le_of_lt hperf.2) (by omega)
      _ = (n ^ 43) ^ a := by rw [← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) hpow36

/-- **[Pure `(p, n)` `43/72` Closer (Zero `10^17`)]**: specialization `k = 0` of `rad72_of_p_n_K_ineq`. -/
theorem rad72_of_p_n_ineq {n a b C₀ D₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hexp : 36 * b ≤ 7 * a)
    (hconst : D₀ ≤ C₀ * 15 ^ (2 * a))
    (hineq : C₀ * P.p ^ a < D₀ * n ^ b) :
    (radical n) ^ 72 < n ^ 43 :=
  rad72_of_p_n_K_ineq hodd hperf P hα1 hexp (Nat.zero_le _)
    (by simpa only [Nat.sub_zero] using hconst)
    (by simpa only [pow_zero, mul_one] using hineq)

/-- **[Bounded-`p` `43/72` Closer under `2 * P.p ^ 4 < n` (Zero `10^17`)]**:
Whenever `2 * P.p ^ 4 < n` and `P.p ≤ 10 ^ 10`, we immediately obtain `(radical n) ^ 72 < n ^ 43`. -/
theorem rad72_of_p_upper_and_p4_lt_n {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp4 : 2 * P.p ^ 4 < n) (hp_le : P.p ≤ 10 ^ 10) :
    (radical n) ^ 72 < n ^ 43 := by
  have hp36 : 128 * P.p ^ 36 < (10 ^ 10) ^ 8 * n ^ 7 := by
    have h7 := Nat.pow_lt_pow_left hp4 (by decide : 7 ≠ 0)
    have h8 := Nat.pow_le_pow_left hp_le 8
    calc 128 * P.p ^ 36 = P.p ^ 8 * (2 * P.p ^ 4) ^ 7 := by ring
      _ < P.p ^ 8 * n ^ 7 := Nat.mul_lt_mul_of_pos_left h7 (pow_pos P.hp_prime.pos 8)
      _ ≤ (10 ^ 10) ^ 8 * n ^ 7 := Nat.mul_le_mul_right _ h8
  exact rad72_of_p_n_ineq hodd hperf P hα1 (a := 36) (b := 7) (by decide)
    (by norm_num) hp36

/-- Monotonicity converter `(radical n) ^ 72 < n ^ 43 → (radical n) ^ 82 < n ^ 49`. -/
theorem rad82_of_rad72_c2c {n : ℕ} (hn_pos : 0 < n) (h72 : (radical n) ^ 72 < n ^ 43) :
    (radical n) ^ 82 < n ^ 49 := by
  have hpow : ((radical n) ^ 82) ^ 36 < (n ^ 49) ^ 36 := by
    calc ((radical n) ^ 82) ^ 36 = ((radical n) ^ 72) ^ 41 := by rw [← pow_mul, ← pow_mul]
      _ < (n ^ 43) ^ 41 := Nat.pow_lt_pow_left h72 (by decide)
      _ = n ^ (43 * 41) := by rw [← pow_mul]
      _ ≤ n ^ (49 * 36) := pow_le_pow_right₀ (Nat.succ_le_of_lt hn_pos) (by decide)
      _ = (n ^ 49) ^ 36 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 36 (Nat.zero_le _) hpow

private theorem pow_pred_mul_radical_le_c2c {m q : ℕ} (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) :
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

private theorem brauer_three_mul_r_rad_le_c2c {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors) (hf2 : P.m.factorization r = 2) :
    3 * r * radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set K : ℕ := P.m / radical P.m
  have hm_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hm_eq; omega
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hrad_fact : ∀ t : ℕ, (radical P.m).factorization t = if t ∈ P.m.primeFactors then 1 else 0 := by
    intro t; unfold radical
    rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsum : ∑ p ∈ P.m.primeFactors, p.factorization t =
        ∑ p ∈ P.m.primeFactors, if t = p then 1 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
  have hfact : ∀ t ∈ P.m.primeFactors, P.m.factorization t = K.factorization t + 1 := fun t ht ↦ by
    rw [← hm_eq, Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply, hrad_fact t]
    simp only [ht, ↓reduceIte]
  have hr_dvd_K : r ∣ K := by
    have hKr : K.factorization r = 1 := by have := hfact r hr_mem; omega
    exact (hr_p.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)
  obtain ⟨t, ht⟩ := hr_dvd_K
  have hK_dvd_n : K ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical P.m, hm_eq.symm⟩ (by decide)) _
  have ht_odd : Odd t := odd_of_dvd_odd_oc hodd (dvd_trans ⟨r, by rw [ht, mul_comm]⟩ hK_dvd_n)
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by
    have hK_eq_r : K = r := by rw [ht, h1, mul_one]
    have hrest : ∀ s ∈ P.m.primeFactors, s ≠ r → P.m.factorization s = 1 := fun s hs hne ↦ by
      have hs_p : s.Prime := Nat.prime_of_mem_primeFactors hs
      have hKs : K.factorization s = 0 := by
        rw [hK_eq_r, Nat.factorization_eq_zero_iff]; right; left
        intro hdvd; exact hne ((Nat.prime_dvd_prime_iff_eq hs_p hr_p).mp hdvd)
      rw [hfact s hs, hKs, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hr_mem hf2 hrest
  have ht3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have h3r_le : 3 * r ≤ K := by rw [ht, mul_comm r t]; exact Nat.mul_le_mul_right r ht3
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  calc 3 * r * radical n = P.p * (3 * r * radical P.m) := by rw [hrad_eq]; ring
    _ ≤ P.p * (K * radical P.m) := Nat.mul_le_mul_left P.p (Nat.mul_le_mul_right _ h3r_le)
    _ = P.p * P.m := by rw [hm_eq]

/-- **[Uniform `m₂` Bound (`54 * r < K ^ 4`)]**:
Whenever `t ∈ P.m.primeFactors` has `2 ≤ P.m.factorization t` and `r ∣ σ 1 (t ^ (2 * e_t))`,
we unconditionally have `54 * r < (P.m / radical P.m) ^ 4`. -/
theorem uniform_fiftyfour_lt_K_pow4_c2c {n r t : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (ht_mem : t ∈ P.m.primeFactors) (het2 : 2 ≤ P.m.factorization t)
    (hr_dvd : r ∣ σ 1 (t ^ (2 * P.m.factorization t))) :
    54 * r < (P.m / radical P.m) ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_oc P
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  set K : ℕ := P.m / radical P.m
  have hK_eq : K * radical P.m = P.m := by
    rw [mul_comm]; exact Nat.mul_div_cancel' (radical_dvd_self hm_pos.ne').1
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_mem
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc hodd P ht_mem
  have ht3 : 3 ≤ t := by have := ht_p.two_le; have := Nat.odd_iff.mp ht_odd; omega
  set e : ℕ := P.m.factorization t
  have h2r : 2 * r < 3 * t ^ (2 * e) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_prime_pow_pos_c2c ht_p) hr_dvd))
      (two_mul_sigma_prime_pow_lt_three_mul_c2c ht_p ht_odd (2 * e))
  have h54r : 54 * r < 81 * t ^ (2 * e) := by
    calc 54 * r = 27 * (2 * r) := by ring
      _ < 27 * (3 * t ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2r (by decide)
      _ = 81 * t ^ (2 * e) := by ring
  have h81_K4 : 81 * t ^ (2 * e) ≤ K ^ 4 := by
    by_cases he2 : e = 2
    · have h3t_rad := brauer_three_mul_r_rad_le_c2c hodd hperf P ht_mem he2
      have h3t_K : 3 * t ≤ K := by
        have hmul : (P.p * radical P.m) * (3 * t) ≤ (P.p * radical P.m) * K := by
          calc (P.p * radical P.m) * (3 * t) = 3 * t * radical n := by rw [hrad_eq]; ring
            _ ≤ P.p * P.m := h3t_rad
            _ = P.p * (K * radical P.m) := by rw [hK_eq]
            _ = (P.p * radical P.m) * K := by ring
        exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos P.hp_prime.pos hrad_m_pos)
      calc 81 * t ^ (2 * e) = (3 * t) ^ 4 := by rw [he2]; ring
        _ ≤ K ^ 4 := Nat.pow_le_pow_left h3t_K 4
    · by_cases he3 : e = 3
      · have h3t2_rad := (hagis_mcdaniel_cubic_three_mul_q_sq_rad_le hodd hperf P ht_mem he3).2
        have h3t2_K : 3 * t ^ 2 ≤ K := by
          have hmul : (P.p * radical P.m) * (3 * t ^ 2) ≤ (P.p * radical P.m) * K := by
            calc (P.p * radical P.m) * (3 * t ^ 2) = 3 * t ^ 2 * radical n := by rw [hrad_eq]; ring
              _ ≤ P.p * P.m := h3t2_rad
              _ = P.p * (K * radical P.m) := by rw [hK_eq]
              _ = (P.p * radical P.m) * K := by ring
          exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos P.hp_prime.pos hrad_m_pos)
        calc 81 * t ^ (2 * e) = 81 * t ^ 6 := by rw [he3]
          _ ≤ 81 * t ^ 8 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right ht_p.pos (by decide))
          _ = (3 * t ^ 2) ^ 4 := by ring
          _ ≤ K ^ 4 := Nat.pow_le_pow_left h3t2_K 4
      · have he4 : 4 ≤ e := by omega
        have ht_K : t ^ (e - 1) ≤ K := by
          have h1 : t ^ (e - 1) * radical P.m ≤ K * radical P.m := by
            rw [hK_eq]; exact pow_pred_mul_radical_le_c2c hm_pos.ne' ht_mem
          exact Nat.le_of_mul_le_mul_right h1 hrad_m_pos
        have h81_t4 : 81 ≤ t ^ 4 := le_trans (by decide) (Nat.pow_le_pow_left ht3 4)
        calc 81 * t ^ (2 * e) ≤ t ^ 4 * t ^ (2 * e) := Nat.mul_le_mul_right _ h81_t4
          _ = t ^ (4 + 2 * e) := (pow_add t 4 (2 * e)).symm
          _ ≤ t ^ (4 * (e - 1)) := Nat.pow_le_pow_right ht_p.pos (by omega)
          _ = (t ^ (e - 1)) ^ 4 := by rw [mul_comm 4 (e - 1), pow_mul]
          _ ≤ K ^ 4 := Nat.pow_le_pow_left ht_K 4
  exact lt_of_lt_of_le h54r h81_K4

/-- **[Sharp `r₁ ≥ 17` Twin-Root Disjunction (`2187` in `Tw1`)]**:
Under `17 ≤ r₁`, `c = 1` is impossible in `Tw1`, so `tw1_not_tw2_q5_lt_r2_pow4_of_c_ge2` yields
`q ^ 5 < 2187 * r₂ ^ 4 ∨ q * r₂ ≤ 4 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2`. -/
theorem c2c_twin_root_disjunction_r17
    {p q r₁ r₂ k a₁ : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hr1_odd : Odd r₁) (hr2_odd : Odd r₂)
    (hq19 : 19 ≤ q) (hr1_17 : 17 ≤ r₁) (hr12 : r₁ < r₂) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr2_p1 : r₂ ∣ p + 1) :
    q ^ 5 < 2187 * r₂ ^ 4 ∨ q * r₂ ≤ 4 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2 := by
  obtain ⟨c, hc1, hsign, hr2_le⟩ :=
    twin_root_congruence_unified hq hq_odd hr1_odd hr2_odd hr12 hk ha1 hq_r2 hr2_p1
  have hsign' : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁ := by
    rcases hsign with hp_s | ⟨_, hm_s⟩
    · exact Or.inl hp_s
    · exact Or.inr hm_s
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign' with hp_s | hm_s <;> omega
  have hr2_pos : 0 < r₂ := by omega
  set T₁ : ℕ := (c ^ 2 + c) * r₁ + c ^ 2
  set T₂ : ℕ := a₁ * (r₁ + 1)
  set T₃ : ℕ := c ^ 3 * (k + 1)
  have hsum : r₂ ≤ T₁ + T₂ + T₃ := by
    have : (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ = T₁ + T₂ + T₃ := by
      dsimp only [T₁, T₂, T₃]; ring
    omega
  by_cases h1 : T₂ ≤ T₁ ∧ T₃ ≤ T₁
  · left
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      have hc1_eq : c = 1 := by omega
      have hT1_eq : T₁ = 2 * r₁ + 1 := by dsimp only [T₁]; rw [hc1_eq]; ring
      have ha1_le : a₁ ≤ 1 := by
        have h2 : a₁ * (r₁ + 1) ≤ 2 * r₁ + 1 := by simpa only [T₂, hT1_eq] using h1.1
        nlinarith only [h2, hr1_17]
      have hr2_le6 : r₂ ≤ 6 * r₁ + 3 := by omega
      have hq_le : q ≤ 7 * r₁ + 4 := by
        rcases hsign with hp_s | ⟨h2c, _⟩
        · rw [hc1_eq, one_mul] at hp_s; omega
        · rw [hc1_eq] at h2c; norm_num at h2c
      have hcontra : r₁ ^ 2 + r₁ + 1 ≤ 7 * r₁ + 4 := by
        rw [ha1]; exact le_trans (Nat.mul_le_mul_right q ha1_le) (by omega)
      nlinarith only [hcontra, hr1_17]
    exact tw1_not_tw2_q5_lt_r2_pow4_of_c_ge2 (by omega) hr12 hc2 hsign' ha1 (by omega) h1.1
  · by_cases h2 : T₃ ≤ T₂ ∧ T₁ ≤ T₂
    · right; left
      have hr2_3T2 : r₂ ≤ 3 * T₂ := by omega
      have hrat : 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) ≤ 4 * r₁ ^ 3 := by
        have h1' : 121 * (r₁ ^ 2 + r₁ + 1) ≤ 133 * r₁ ^ 2 := by nlinarith only [hr1_17]
        have h2' : 11 * (r₁ + 1) ≤ 12 * r₁ := by omega
        have h3' := Nat.mul_le_mul h1' h2'
        nlinarith only [h3']
      calc q * r₂ ≤ q * (3 * (a₁ * (r₁ + 1))) := Nat.mul_le_mul_left q hr2_3T2
        _ = 3 * (a₁ * q) * (r₁ + 1) := by ring
        _ = 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) := by rw [← ha1]
        _ ≤ 4 * r₁ ^ 3 := hrat
    · right; right
      have hr2_3T3 : r₂ ≤ 3 * T₃ := by omega
      have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
      have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
      have hmul : (361 * q ^ 2 * r₂) * (p * q) ≤ (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by
        calc (361 * q ^ 2 * r₂) * (p * q) = 361 * p * q ^ 3 * r₂ := by ring
          _ ≤ 361 * p * q ^ 3 * (3 * (c ^ 3 * (k + 1))) := Nat.mul_le_mul_left _ hr2_3T3
          _ = 361 * (3 * (k + 1)) * p * (c * q) ^ 3 := by ring
          _ ≤ 361 * (4 * k) * p * (2 * r₂) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1))
                (Nat.pow_le_pow_left hcq_le 3)
          _ = 32 * r₂ ^ 3 * (361 * (k * p)) := by ring
          _ ≤ 32 * r₂ ^ 3 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
          _ = (32 * 381) * q ^ 2 * r₂ ^ 3 := by ring
          _ ≤ (34 * 361) * q ^ 2 * r₂ ^ 3 := by
              have : 0 ≤ q ^ 2 * r₂ ^ 3 := Nat.zero_le _
              nlinarith only [this]
          _ = (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **[Sharp `r₁ ≥ 17` Twin-Root Disjunction with `Tw1A` (`q ^ 2 ≤ 24 * r₁ * r₂`)]**:
Retains the in-scope `Tw1` bound `q ^ 2 ≤ 24 * r₁ * r₂` alongside `q ^ 5 < 2187 * r₂ ^ 4`. -/
theorem c2c_twin_root_disjunction_r17_sharp
    {p q r₁ r₂ k a₁ : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hr1_odd : Odd r₁) (hr2_odd : Odd r₂)
    (hq19 : 19 ≤ q) (hr1_17 : 17 ≤ r₁) (hr12 : r₁ < r₂) (hk3 : 3 ≤ k)
    (hk : q ^ 2 + q + 1 = k * p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1) (hr2_p1 : r₂ ∣ p + 1) :
    (q ^ 5 < 2187 * r₂ ^ 4 ∧ q ^ 2 ≤ 24 * r₁ * r₂) ∨
      q * r₂ ≤ 4 * r₁ ^ 3 ∨ p * q ≤ 34 * r₂ ^ 2 := by
  obtain ⟨c, hc1, hsign, hr2_le⟩ :=
    twin_root_congruence_unified hq hq_odd hr1_odd hr2_odd hr12 hk ha1 hq_r2 hr2_p1
  have hsign' : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁ := by
    rcases hsign with hp_s | ⟨_, hm_s⟩
    · exact Or.inl hp_s
    · exact Or.inr hm_s
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign' with hp_s | hm_s <;> omega
  have hr2_pos : 0 < r₂ := by omega
  set T₁ : ℕ := (c ^ 2 + c) * r₁ + c ^ 2
  set T₂ : ℕ := a₁ * (r₁ + 1)
  set T₃ : ℕ := c ^ 3 * (k + 1)
  have hsum : r₂ ≤ T₁ + T₂ + T₃ := by
    have : (c ^ 2 + c + a₁) * r₁ + c ^ 3 * (k + 1) + c ^ 2 + a₁ = T₁ + T₂ + T₃ := by
      dsimp only [T₁, T₂, T₃]; ring
    omega
  by_cases h1 : T₂ ≤ T₁ ∧ T₃ ≤ T₁
  · left
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      have hc1_eq : c = 1 := by omega
      have hT1_eq : T₁ = 2 * r₁ + 1 := by dsimp only [T₁]; rw [hc1_eq]; ring
      have ha1_le : a₁ ≤ 1 := by
        have h2 : a₁ * (r₁ + 1) ≤ 2 * r₁ + 1 := by simpa only [T₂, hT1_eq] using h1.1
        nlinarith only [h2, hr1_17]
      have hr2_le6 : r₂ ≤ 6 * r₁ + 3 := by omega
      have hq_le : q ≤ 7 * r₁ + 4 := by
        rcases hsign with hp_s | ⟨h2c, _⟩
        · rw [hc1_eq, one_mul] at hp_s; omega
        · rw [hc1_eq] at h2c; norm_num at h2c
      have hcontra : r₁ ^ 2 + r₁ + 1 ≤ 7 * r₁ + 4 := by
        rw [ha1]; exact le_trans (Nat.mul_le_mul_right q ha1_le) (by omega)
      nlinarith only [hcontra, hr1_17]
    refine ⟨tw1_not_tw2_q5_lt_r2_pow4_of_c_ge2 (by omega) hr12 hc2 hsign' ha1 (by omega) h1.1, ?_⟩
    have hT1_le : T₁ ≤ 2 * c ^ 2 * r₁ := by
      dsimp only [T₁]
      have hcr : c * r₁ ≤ c ^ 2 * r₁ := by
        rw [sq]; exact Nat.mul_le_mul_right r₁ (Nat.le_mul_of_pos_left c (by omega))
      have hc2r : c ^ 2 ≤ c ^ 2 * r₁ := Nat.le_mul_of_pos_right (c ^ 2) (by omega)
      have h2cr : 2 * (c * r₁) ≤ c ^ 2 * r₁ := by
        rw [sq, mul_assoc]; exact Nat.mul_le_mul_right (c * r₁) hc2
      have h2c2 : 2 * c ^ 2 ≤ c ^ 2 * r₁ := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (c ^ 2) (by omega)
      linarith
    have hr2_6c2 : r₂ ≤ 6 * c ^ 2 * r₁ := by linarith
    have hmul : q ^ 2 * r₂ ≤ (24 * r₁ * r₂) * r₂ := by
      calc q ^ 2 * r₂ ≤ q ^ 2 * (6 * c ^ 2 * r₁) := Nat.mul_le_mul_left _ hr2_6c2
        _ = 6 * (c * q) ^ 2 * r₁ := by ring
        _ ≤ 6 * (2 * r₂) ^ 2 * r₁ := Nat.mul_le_mul_right r₁ (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hcq_le 2))
        _ = (24 * r₁ * r₂) * r₂ := by ring
    exact Nat.le_of_mul_le_mul_right hmul hr2_pos
  · by_cases h2 : T₃ ≤ T₂ ∧ T₁ ≤ T₂
    · right; left
      have hr2_3T2 : r₂ ≤ 3 * T₂ := by omega
      have hrat : 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) ≤ 4 * r₁ ^ 3 := by
        have h1' : 121 * (r₁ ^ 2 + r₁ + 1) ≤ 133 * r₁ ^ 2 := by nlinarith only [hr1_17]
        have h2' : 11 * (r₁ + 1) ≤ 12 * r₁ := by omega
        have h3' := Nat.mul_le_mul h1' h2'
        nlinarith only [h3']
      calc q * r₂ ≤ q * (3 * (a₁ * (r₁ + 1))) := Nat.mul_le_mul_left q hr2_3T2
        _ = 3 * (a₁ * q) * (r₁ + 1) := by ring
        _ = 3 * (r₁ ^ 2 + r₁ + 1) * (r₁ + 1) := by rw [← ha1]
        _ ≤ 4 * r₁ ^ 3 := hrat
    · right; right
      have hr2_3T3 : r₂ ≤ 3 * T₃ := by omega
      have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
      have hq361 : 361 * (k * p) ≤ 381 * q ^ 2 := by rw [← hk]; nlinarith only [hq19]
      have hmul : (361 * q ^ 2 * r₂) * (p * q) ≤ (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by
        calc (361 * q ^ 2 * r₂) * (p * q) = 361 * p * q ^ 3 * r₂ := by ring
          _ ≤ 361 * p * q ^ 3 * (3 * (c ^ 3 * (k + 1))) := Nat.mul_le_mul_left _ hr2_3T3
          _ = 361 * (3 * (k + 1)) * p * (c * q) ^ 3 := by ring
          _ ≤ 361 * (4 * k) * p * (2 * r₂) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 361 hk1))
                (Nat.pow_le_pow_left hcq_le 3)
          _ = 32 * r₂ ^ 3 * (361 * (k * p)) := by ring
          _ ≤ 32 * r₂ ^ 3 * (381 * q ^ 2) := Nat.mul_le_mul_left _ hq361
          _ = (32 * 381) * q ^ 2 * r₂ ^ 3 := by ring
          _ ≤ (34 * 361) * q ^ 2 * r₂ ^ 3 := by
              have : 0 ≤ q ^ 2 * r₂ ^ 3 := Nat.zero_le _
              nlinarith only [this]
          _ = (361 * q ^ 2 * r₂) * (34 * r₂ ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **[Sharp `Φ₃` Mutual Reciprocity (`r₂ ^ 2 < 2 * t ^ 3` when `7 ≤ t` and `3 ≤ j`)]**: -/
theorem c2c_phi3_mutual_reciprocity_lt2
    {r₂ t j : ℕ} (ht7 : 7 ≤ t) (hj3 : 3 ≤ j)
    (hj : t ^ 2 + t + 1 = j * r₂) (ht_dvd : t ∣ r₂ ^ 2 + r₂ + 1) :
    r₂ ^ 2 < 2 * t ^ 3 := by
  have ht_dvd_j : t ∣ j ^ 2 + j + 1 :=
    (phi3_mutual_reciprocity_bound (by omega) hj ht_dvd).1
  have ht_le : t ≤ j ^ 2 + j + 1 := Nat.le_of_dvd (by positivity) ht_dvd_j
  have h9t : 9 * t ≤ 13 * j ^ 2 := by nlinarith only [ht_le, hj3]
  have ht49 : 49 * (t ^ 2 + t + 1) ≤ 57 * t ^ 2 := by nlinarith only [ht7]
  have hc : 13 * 57 ^ 2 < 2 * 9 * 49 ^ 2 := by norm_num
  have hmul : (9 * 49 ^ 2 * t) * r₂ ^ 2 < (9 * 49 ^ 2 * t) * (2 * t ^ 3) := by
    calc (9 * 49 ^ 2 * t) * r₂ ^ 2 = 49 ^ 2 * r₂ ^ 2 * (9 * t) := by ring
      _ ≤ 49 ^ 2 * r₂ ^ 2 * (13 * j ^ 2) := Nat.mul_le_mul_left _ h9t
      _ = 13 * (49 * (j * r₂)) ^ 2 := by ring
      _ = 13 * (49 * (t ^ 2 + t + 1)) ^ 2 := by rw [← hj]
      _ ≤ 13 * (57 * t ^ 2) ^ 2 := Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left ht49 2)
      _ = (13 * 57 ^ 2) * t ^ 4 := by ring
      _ < (2 * 9 * 49 ^ 2) * t ^ 4 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _ = (9 * 49 ^ 2 * t) * (2 * t ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem res_7b2_S4_plus_upper {c j₀ k : ℤ} (hc : 1 ≤ c) (hj : 1 ≤ j₀) (hk : 3 ≤ k) :
    let U : ℤ := c * j₀ * (c * j₀ + j₀ - 1)
    let v : ℤ := (j₀ - 1) ^ 2 - c ^ 2 * j₀ ^ 2 * (k + 1)
    v ^ 2 + U * v + (k + 1) * U ^ 2 ≤ 2 * c ^ 4 * j₀ ^ 4 * (k + 1) ^ 2 := by
  intro U v
  set X : ℤ := c * j₀
  set Y : ℤ := j₀ - 1
  set K : ℤ := k + 1
  have hX1 : 1 ≤ X := by dsimp only [X]; nlinarith only [hc, hj]
  have hY0 : 0 ≤ Y := by dsimp only [Y]; omega
  have hYX : Y ≤ X := by dsimp only [X, Y]; nlinarith only [hc, hj]
  have hK4 : 4 ≤ K := by dsimp only [K]; omega
  have hexp : v ^ 2 + U * v + K * U ^ 2 =
      K ^ 2 * X ^ 4 + K * X ^ 2 * Y * (X - Y) + (X ^ 2 * Y ^ 2 + X * Y ^ 3 + Y ^ 4) := by
    dsimp only [U, v, X, Y, K]; ring
  rw [hexp]
  have hX2_nn : 0 ≤ X ^ 2 := sq_nonneg X
  have hX4_nn : 0 ≤ X ^ 4 := by positivity
  have ht1 : K * X ^ 2 * Y * (X - Y) ≤ K * X ^ 4 := by
    have hYX2 : Y * (X - Y) ≤ X ^ 2 := by nlinarith only [hY0, hYX, hX1]
    have := mul_le_mul_of_nonneg_left hYX2 (by positivity : 0 ≤ K * X ^ 2)
    linarith only [this]
  have ht2 : X ^ 2 * Y ^ 2 + X * Y ^ 3 + Y ^ 4 ≤ 3 * X ^ 4 := by
    have hY2 : Y ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    have hY3 : Y ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hY0 hYX 3
    have hY4 : Y ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ hY0 hYX 4
    have hXY3 : X * Y ^ 3 ≤ X ^ 4 := by
      have := mul_le_mul_of_nonneg_left hY3 (by omega : 0 ≤ X); linarith only [this]
    have hX2Y2 : X ^ 2 * Y ^ 2 ≤ X ^ 4 := by
      have := mul_le_mul_of_nonneg_left hY2 hX2_nn; linarith only [this]
    linarith only [hX2Y2, hXY3, hY4]
  have hK_sq : K + 3 ≤ K ^ 2 := by nlinarith only [hK4]
  have hmul := mul_le_mul_of_nonneg_right hK_sq hX4_nn
  have htarget : 2 * c ^ 4 * j₀ ^ 4 * (k + 1) ^ 2 = 2 * K ^ 2 * X ^ 4 := by dsimp only [X, K]; ring
  rw [htarget]
  linarith only [ht1, ht2, hmul]

private theorem res_7b2_S4_minus_upper {c j₀ k : ℤ} (hc : 2 ≤ c) (hj : 1 ≤ j₀) (hk : 3 ≤ k) :
    let U : ℤ := c * j₀ * (c * j₀ - j₀ + 1)
    let v : ℤ := (j₀ ^ 2 + j₀ + 1) - c ^ 2 * j₀ ^ 2 * (k + 1)
    v ^ 2 + U * v + (k + 1) * U ^ 2 ≤ 2 * c ^ 4 * j₀ ^ 4 * (k + 1) ^ 2 := by
  intro U v
  set X : ℤ := c * j₀
  set K : ℤ := k + 1
  have hX2 : 2 ≤ X := by dsimp only [X]; nlinarith only [hc, hj]
  have hjX : j₀ ≤ X := by dsimp only [X]; nlinarith only [hc, hj]
  have hK4 : 4 ≤ K := by dsimp only [K]; omega
  have hexp : v ^ 2 + U * v + K * U ^ 2 =
      K ^ 2 * X ^ 4 - K * X ^ 2 * (X * (j₀ - 1) + j₀ ^ 2 + 4 * j₀ + 1) - X * j₀ ^ 3 +
      (X ^ 2 * j₀ ^ 2 + X ^ 2 * j₀ + X ^ 2 + X + j₀ ^ 4 + 2 * j₀ ^ 3 + 3 * j₀ ^ 2 + 2 * j₀ + 1) := by
    dsimp only [U, v, X, K]; ring
  rw [hexp]
  have hX4_nn : 0 ≤ X ^ 4 := by positivity
  have hdrop1 : 0 ≤ K * X ^ 2 * (X * (j₀ - 1) + j₀ ^ 2 + 4 * j₀ + 1) := by
    have : 0 ≤ X * (j₀ - 1) := mul_nonneg (by omega) (by omega)
    have : 0 ≤ j₀ ^ 2 + 4 * j₀ + 1 := by positivity
    exact mul_nonneg (by positivity) (by linarith)
  have hdrop2 : 0 ≤ X * j₀ ^ 3 := by positivity
  have h1X : 1 ≤ X := by omega
  have hX_X2 : X ≤ X ^ 2 := by nlinarith only [h1X]
  have hX2_X3 : X ^ 2 ≤ X ^ 3 := by nlinarith only [h1X, hX_X2]
  have hX3_X4 : X ^ 3 ≤ X ^ 4 := by nlinarith only [h1X, hX2_X3]
  have hj2 : j₀ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by omega) hjX 2
  have hj3 : j₀ ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by omega) hjX 3
  have hj4 : j₀ ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by omega) hjX 4
  have hX2j2 : X ^ 2 * j₀ ^ 2 ≤ X ^ 4 := by
    have := mul_le_mul_of_nonneg_left hj2 (sq_nonneg X); linarith only [this]
  have hX2j : X ^ 2 * j₀ ≤ X ^ 4 := by
    have := mul_le_mul_of_nonneg_left hjX (sq_nonneg X); linarith only [this, hX3_X4]
  have htail : X ^ 2 * j₀ ^ 2 + X ^ 2 * j₀ + X ^ 2 + X + j₀ ^ 4 + 2 * j₀ ^ 3 + 3 * j₀ ^ 2 + 2 * j₀ + 1 ≤
      13 * X ^ 4 := by
    linarith only [h1X, hX_X2, hX2_X3, hX3_X4, hjX, hj2, hj3, hj4, hX2j2, hX2j]
  have hK16 : 13 ≤ K ^ 2 := by nlinarith only [hK4]
  have hmul := mul_le_mul_of_nonneg_right hK16 hX4_nn
  have htarget : 2 * c ^ 4 * j₀ ^ 4 * (k + 1) ^ 2 = 2 * K ^ 2 * X ^ 4 := by dsimp only [X, K]; ring
  rw [htarget]
  linarith only [hdrop1, hdrop2, htail, hmul]

/-- **[`7b2-S4` Positive-Definite Modular Resultant (`p ^ 2 * r₁ ^ 4 < 108 * t ^ 7`)]**:
In a length-2 cyclic chain `L = [r₂, t]` with `r₁ * r₂ ∣ t^2 + t + 1` (`t^2 + t + 1 = j₀ * r₁ * r₂`),
`t ∣ r₂^2 + r₂ + 1`, `q ∣ r₁^2 + r₁ + 1, r₂^2 + r₂ + 1`, `q^2 + q + 1 = k * p`, and `t ∣ p + 1`
(`73 ≤ q`, `7 ≤ t`, `r₁ < r₂`, `3 ≤ k`, `1 ≤ j₀`, `Odd q, Odd r₁, Odd r₂`), both twin signs yield a
strictly positive resultant divisible by `t`, proving `p ^ 2 * r₁ ^ 4 < 108 * t ^ 7`. -/
theorem c2c_7b2_S4_resultant
    {p q r₁ r₂ t k j₀ : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hr1_odd : Odd r₁) (hr2_odd : Odd r₂)
    (hq73 : 73 ≤ q) (ht7 : 7 ≤ t) (hr12 : r₁ < r₂) (hk3 : 3 ≤ k) (hj₀1 : 1 ≤ j₀)
    (hk : q ^ 2 + q + 1 = k * p) (hq_r1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hj₀ : t ^ 2 + t + 1 = j₀ * r₁ * r₂) (ht_r2 : t ∣ r₂ ^ 2 + r₂ + 1) (ht_p1 : t ∣ p + 1) :
    p ^ 2 * r₁ ^ 4 < 108 * t ^ 7 := by
  have hsub : (r₂ - r₁) * (r₁ + r₂ + 1) + (r₁ ^ 2 + r₁ + 1) = r₂ ^ 2 + r₂ + 1 := by
    zify [le_of_lt hr12]; ring
  have hdvd_diff : q ∣ (r₂ - r₁) * (r₁ + r₂ + 1) :=
    (Nat.dvd_add_left hq_r1).mp (hsub.symm ▸ hq_r2)
  have hsign_ex : ∃ c : ℕ, 1 ≤ c ∧ (r₁ + r₂ + 1 = c * q ∨ (2 ∣ c ∧ r₂ = c * q + r₁)) := by
    rcases hq.dvd_mul.mp hdvd_diff with h1 | h2
    · obtain ⟨c, hc⟩ := h1
      have hc1 : 1 ≤ c := by
        by_contra h0; have : c = 0 := by omega
        rw [this, mul_zero] at hc; omega
      have h2c : 2 ∣ c := by
        have hev : Even (c * q) := by
          obtain ⟨u, hu⟩ := hr1_odd; obtain ⟨v, hv⟩ := hr2_odd
          have : r₂ - r₁ = c * q := by rw [mul_comm]; exact hc
          exact ⟨v - u, by omega⟩
        rcases Nat.even_or_odd c with hc_ev | hc_od
        · exact even_iff_two_dvd.mp hc_ev
        · exfalso; exact (Nat.not_even_iff_odd.mpr (hc_od.mul hq_odd)) hev
      exact ⟨c, hc1, Or.inr ⟨h2c, by rw [mul_comm]; omega⟩⟩
    · obtain ⟨c, hc⟩ := h2
      have hc1 : 1 ≤ c := by
        by_contra h0; have : c = 0 := by omega
        rw [this, mul_zero] at hc; omega
      exact ⟨c, hc1, Or.inl (by rw [mul_comm]; exact hc)⟩
  obtain ⟨c, hc1, hsign⟩ := hsign_ex
  have hQ1 : (t : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) := by
    have hp1z : (t : ℤ) ∣ (p : ℤ) + 1 := Int.ofNat_dvd.mpr ht_p1
    have hkz : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hk
    have : (q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1) = (k : ℤ) * ((p : ℤ) + 1) := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hp1z _
  have hR2 : (t : ℤ) ∣ (r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1 := Int.ofNat_dvd.mpr ht_r2
  have hJ1 : (t : ℤ) ∣ (j₀ : ℤ) * (r₁ : ℤ) * (r₂ : ℤ) - 1 := by
    have hjz : (t : ℤ) ^ 2 + (t : ℤ) + 1 = (j₀ : ℤ) * (r₁ : ℤ) * (r₂ : ℤ) := by exact_mod_cast hj₀
    refine ⟨(t : ℤ) + 1, ?_⟩; linarith
  have ht_le_res : t ≤ 2 * c ^ 4 * j₀ ^ 4 * (k + 1) ^ 2 := by
    suffices hZ : (t : ℤ) ≤ 2 * (c : ℤ) ^ 4 * (j₀ : ℤ) ^ 4 * ((k : ℤ) + 1) ^ 2 by exact_mod_cast hZ
    rcases hsign with hp_s | ⟨h2c, hm_s⟩
    · set A : ℤ := (c : ℤ) * (j₀ : ℤ) * (q : ℤ)
      set B : ℤ := (j₀ : ℤ) - 1
      have hAr2 : (t : ℤ) ∣ A * (r₂ : ℤ) + B := by
        have hr1z : (r₁ : ℤ) = (c : ℤ) * (q : ℤ) - (r₂ : ℤ) - 1 := by
          have : (r₁ : ℤ) + (r₂ : ℤ) + 1 = (c : ℤ) * (q : ℤ) := by exact_mod_cast hp_s
          linarith
        have hid : A * (r₂ : ℤ) + B =
            ((j₀ : ℤ) * (r₁ : ℤ) * (r₂ : ℤ) - 1) + (j₀ : ℤ) * ((r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1) := by
          dsimp only [A, B]; rw [hr1z]; ring
        rw [hid]; exact dvd_add hJ1 (dvd_mul_of_dvd_right hR2 _)
      have hP2 : (t : ℤ) ∣ B ^ 2 - A * B + A ^ 2 := by
        have hid : B ^ 2 - A * B + A ^ 2 =
            A ^ 2 * ((r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1) +
            (A * (r₂ : ℤ) + B) * (B - A * (r₂ : ℤ) - A) := by ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hR2 _) (dvd_mul_of_dvd_left hAr2 _)
      set U : ℤ := (c : ℤ) * (j₀ : ℤ) * ((c : ℤ) * (j₀ : ℤ) + (j₀ : ℤ) - 1)
      set v : ℤ := ((j₀ : ℤ) - 1) ^ 2 - (c : ℤ) ^ 2 * (j₀ : ℤ) ^ 2 * ((k : ℤ) + 1)
      set Res : ℤ := v ^ 2 + U * v + ((k : ℤ) + 1) * U ^ 2
      have hL : (t : ℤ) ∣ v - U * (q : ℤ) := by
        have hid : v - U * (q : ℤ) = (B ^ 2 - A * B + A ^ 2) -
            (c : ℤ) ^ 2 * (j₀ : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by
          dsimp only [U, v, A, B]; ring
        rw [hid]; exact dvd_sub hP2 (dvd_mul_of_dvd_right hQ1 _)
      have hRes_dvd : (t : ℤ) ∣ Res := by
        have hid : Res = U ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
            (v - U * (q : ℤ)) * (v + U * (q : ℤ) + U) := by dsimp only [Res]; ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
      have hRes_pos : 0 < Res := by
        have h4 : 4 * Res = (2 * v + U) ^ 2 + (4 * (k : ℤ) + 3) * U ^ 2 := by dsimp only [Res]; ring
        have hU_pos : 0 < U := by
          have h1 : (1 : ℤ) ≤ (c : ℤ) * (j₀ : ℤ) := by
            have : 1 ≤ c * j₀ := Nat.mul_pos hc1 hj₀1; exact_mod_cast this
          have h2 : (1 : ℤ) ≤ (c : ℤ) * (j₀ : ℤ) + (j₀ : ℤ) - 1 := by omega
          dsimp only [U]; nlinarith only [h1, h2]
        have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
        have hk_pos : 0 < 4 * (k : ℤ) + 3 := by omega
        nlinarith only [h4, sq_nonneg (2 * v + U), mul_pos hk_pos hU2]
      exact le_trans (Int.le_of_dvd hRes_pos hRes_dvd)
        (res_7b2_S4_plus_upper (by exact_mod_cast hc1) (by exact_mod_cast hj₀1) (by exact_mod_cast hk3))
    · have hc2 : 2 ≤ c := by obtain ⟨m, hm⟩ := h2c; omega
      set A : ℤ := (j₀ : ℤ) * ((c : ℤ) * (q : ℤ) + 1)
      set B : ℤ := (j₀ : ℤ) + 1
      have hAr2 : (t : ℤ) ∣ A * (r₂ : ℤ) + B := by
        have hr1z : (r₁ : ℤ) = (r₂ : ℤ) - (c : ℤ) * (q : ℤ) := by
          have : (r₂ : ℤ) = (c : ℤ) * (q : ℤ) + (r₁ : ℤ) := by exact_mod_cast hm_s
          linarith
        have hid : A * (r₂ : ℤ) + B =
            (j₀ : ℤ) * ((r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1) - ((j₀ : ℤ) * (r₁ : ℤ) * (r₂ : ℤ) - 1) := by
          dsimp only [A, B]; rw [hr1z]; ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hR2 _) hJ1
      have hP2 : (t : ℤ) ∣ B ^ 2 - A * B + A ^ 2 := by
        have hid : B ^ 2 - A * B + A ^ 2 =
            A ^ 2 * ((r₂ : ℤ) ^ 2 + (r₂ : ℤ) + 1) +
            (A * (r₂ : ℤ) + B) * (B - A * (r₂ : ℤ) - A) := by ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hR2 _) (dvd_mul_of_dvd_left hAr2 _)
      set U : ℤ := (c : ℤ) * (j₀ : ℤ) * ((c : ℤ) * (j₀ : ℤ) - (j₀ : ℤ) + 1)
      set v : ℤ := ((j₀ : ℤ) ^ 2 + (j₀ : ℤ) + 1) - (c : ℤ) ^ 2 * (j₀ : ℤ) ^ 2 * ((k : ℤ) + 1)
      set Res : ℤ := v ^ 2 + U * v + ((k : ℤ) + 1) * U ^ 2
      have hL : (t : ℤ) ∣ v - U * (q : ℤ) := by
        have hid : v - U * (q : ℤ) = (B ^ 2 - A * B + A ^ 2) -
            (c : ℤ) ^ 2 * (j₀ : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) := by
          dsimp only [U, v, A, B]; ring
        rw [hid]; exact dvd_sub hP2 (dvd_mul_of_dvd_right hQ1 _)
      have hRes_dvd : (t : ℤ) ∣ Res := by
        have hid : Res = U ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + ((k : ℤ) + 1)) +
            (v - U * (q : ℤ)) * (v + U * (q : ℤ) + U) := by dsimp only [Res]; ring
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hQ1 _) (dvd_mul_of_dvd_left hL _)
      have hRes_pos : 0 < Res := by
        have h4 : 4 * Res = (2 * v + U) ^ 2 + (4 * (k : ℤ) + 3) * U ^ 2 := by dsimp only [Res]; ring
        have hU_pos : 0 < U := by
          have hc2z : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc2
          have hj1z : (1 : ℤ) ≤ (j₀ : ℤ) := by exact_mod_cast hj₀1
          have h1 : (2 : ℤ) ≤ (c : ℤ) * (j₀ : ℤ) := by nlinarith only [hc2z, hj1z]
          have h2 : (2 : ℤ) ≤ (c : ℤ) * (j₀ : ℤ) - (j₀ : ℤ) + 1 := by nlinarith only [hc2z, hj1z]
          dsimp only [U]; nlinarith only [h1, h2]
        have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU_pos
        have hk_pos : 0 < 4 * (k : ℤ) + 3 := by omega
        nlinarith only [h4, sq_nonneg (2 * v + U), mul_pos hk_pos hU2]
      exact le_trans (Int.le_of_dvd hRes_pos hRes_dvd)
        (res_7b2_S4_minus_upper (by exact_mod_cast hc2) (by exact_mod_cast hj₀1) (by exact_mod_cast hk3))
  have hcq_le : c * q ≤ 2 * r₂ := by rcases hsign with hp_s | ⟨_, hm_s⟩ <;> omega
  have ht49 : 49 * (j₀ * r₁ * r₂) ≤ 57 * t ^ 2 := by rw [← hj₀]; nlinarith only [ht7]
  have hq5329 : 5329 * (k * p) ≤ 5403 * q ^ 2 := by rw [← hk]; nlinarith only [hq73]
  have hk1 : 3 * (k + 1) ≤ 4 * k := by omega
  have hkp1 : (3 * 5329) * ((k + 1) * p) ≤ (4 * 5403) * q ^ 2 := by
    calc (3 * 5329) * ((k + 1) * p) = 5329 * (3 * (k + 1)) * p := by ring
      _ ≤ 5329 * (4 * k) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 5329 hk1)
      _ = 4 * (5329 * (k * p)) := by ring
      _ ≤ 4 * (5403 * q ^ 2) := Nat.mul_le_mul_left 4 hq5329
      _ = (4 * 5403) * q ^ 2 := by ring
  have hcoef : 2 * 16 * 57 ^ 4 * (4 * 5403) ^ 2 < 108 * 49 ^ 4 * (3 * 5329) ^ 2 := by norm_num
  have hr2_pos : 0 < r₂ := by omega
  have hmul : (49 ^ 4 * (3 * 5329) ^ 2 * q ^ 4 * r₂ ^ 4 * t) * (p ^ 2 * r₁ ^ 4) <
      (49 ^ 4 * (3 * 5329) ^ 2 * q ^ 4 * r₂ ^ 4 * t) * (108 * t ^ 7) := by
    calc (49 ^ 4 * (3 * 5329) ^ 2 * q ^ 4 * r₂ ^ 4 * t) * (p ^ 2 * r₁ ^ 4)
        = 49 ^ 4 * (3 * 5329) ^ 2 * q ^ 4 * r₂ ^ 4 * p ^ 2 * r₁ ^ 4 * t := by ring
      _ ≤ 49 ^ 4 * (3 * 5329) ^ 2 * q ^ 4 * r₂ ^ 4 * p ^ 2 * r₁ ^ 4 * (2 * c ^ 4 * j₀ ^ 4 * (k + 1) ^ 2) :=
          Nat.mul_le_mul_left _ ht_le_res
      _ = 2 * (c * q) ^ 4 * (49 * (j₀ * r₁ * r₂)) ^ 4 * ((3 * 5329) * ((k + 1) * p)) ^ 2 := by ring
      _ ≤ 2 * (2 * r₂) ^ 4 * (57 * t ^ 2) ^ 4 * ((4 * 5403) * q ^ 2) ^ 2 :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcq_le 4))
              (Nat.pow_le_pow_left ht49 4))
            (Nat.pow_le_pow_left hkp1 2)
      _ = (2 * 16 * 57 ^ 4 * (4 * 5403) ^ 2) * (q ^ 4 * r₂ ^ 4 * t ^ 8) := by ring
      _ < (108 * 49 ^ 4 * (3 * 5329) ^ 2) * (q ^ 4 * r₂ ^ 4 * t ^ 8) :=
          Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
      _ = (49 ^ 4 * (3 * 5329) ^ 2 * q ^ 4 * r₂ ^ 4 * t) * (108 * t ^ 7) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Block 2 — Maximal `Φ₃`-Chain, Canonical Decomposition, 3-Way Escape & `EXFALSO` Kills -/

theorem sigma_m_prod_c2c {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ s ∈ P.m.primeFactors, σ 1 (s ^ (2 * P.m.factorization s)) := by
  have hm_pos : 0 < P.m := m_pos_oc P
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]

theorem prime_dvd_finset_prod_c2c {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

theorem sigma_coprime_dvd_m_sq_lt_two_mul_c2c {n M : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hM_dvd : M ∣ P.m) (hcop : Nat.Coprime M (P.m / M)) :
    σ 1 (M ^ 2) < 2 * M ^ 2 := by
  obtain ⟨_, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  set C : ℕ := P.m / M
  have hm_eq : M * C = P.m := Nat.mul_div_cancel' hM_dvd
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hm_eq; have := m_pos_oc P; omega
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (M ^ 2) * σ 1 (C ^ 2) := by
    rw [← hm_eq, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hC2_le : C ^ 2 ≤ σ 1 (C ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hC_pos 2).ne'⟩)
  have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hmul : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by rw [hp1, hσm_eq, hm2_eq]; ring
    have hpos : 0 < σ 1 (P.m ^ 2) := by
      rw [hσm_eq]; exact Nat.mul_pos P.hp_prime.pos (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
    exact Nat.lt_of_mul_lt_mul_left (show P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) by linarith)
  have hmul : C ^ 2 * σ 1 (M ^ 2) < C ^ 2 * (2 * M ^ 2) := by
    calc C ^ 2 * σ 1 (M ^ 2) = σ 1 (M ^ 2) * C ^ 2 := by ring
      _ ≤ σ 1 (M ^ 2) * σ 1 (C ^ 2) := Nat.mul_le_mul_left _ hC2_le
      _ = σ 1 (P.m ^ 2) := hσ_mul.symm
      _ < 2 * P.m ^ 2 := hσm_lt
      _ = C ^ 2 * (2 * M ^ 2) := by rw [← hm_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

theorem q_dvd_h_contra_c2c {n q : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hqh : q ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_dvd_quad : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_c2c hq_p] at hp_dvd_σq
  obtain ⟨k, hk⟩ := hp_dvd_quad
  have hk_odd : Odd k := by
    have hq2_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hq2_odd ⟨P.p, by rw [hk, mul_comm]⟩
  have hq_dvd_p1 : q ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right hqh 2
  have hq_dvd_k1 : q ∣ k + 1 := by
    have hid : k * (P.p + 1) = q * (q + 1) + (k + 1) := by
      calc k * (P.p + 1) = P.p * k + k := by ring
        _ = (q ^ 2 + q + 1) + k := by rw [← hk]
        _ = q * (q + 1) + (k + 1) := by ring
    exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).mp
      (hid ▸ dvd_mul_of_dvd_right hq_dvd_p1 k)
  have h2_dvd_k1 : 2 ∣ k + 1 := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t + 1, by omega⟩
  have h2q_le : 2 * q ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k)
      (hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_k1 hq_dvd_k1)
  have h2q_le_p1 : 2 * q ≤ P.p + 1 := by
    have := Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hqh; omega
  have hprod : (2 * q - 1) * (2 * q - 1) ≤ P.p * k := Nat.mul_le_mul (by omega) (by omega)
  have hq2_le : (2 * q - 1) * (2 * q - 1) + 4 * q = 4 * q ^ 2 + 1 := by
    zify [show 1 ≤ 2 * q by omega]; ring
  have hq2_ge : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
  omega

theorem exists_prime_dvd_sigma_of_dvd_index_c2c {n r : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hr_mem : r ∈ P.m.primeFactors)
    (hr_h : r ∣ P.s * P.v ^ 2) (hr2_nh : ¬ (r ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ t ∈ P.m.primeFactors, t ≠ r ∧ r ∣ σ 1 (t ^ (2 * P.m.factorization t)) := by
  obtain ⟨_, _, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_mem) 2
  obtain ⟨h', hh'⟩ := hr_h
  have hr_nh' : ¬ (r ∣ h') := fun h ↦ hr2_nh (by rw [sq, hh']; exact mul_dvd_mul_left r h)
  have hr_dvd_h'idx : r ∣ h' * P.index := by
    have h1 : r * r ∣ r * (h' * P.index) := by
      rw [← sq, ← mul_assoc, ← hh', ← hm2_eq]; exact hr2_dvd_m2
    exact (Nat.mul_dvd_mul_iff_left hr_prime.pos).mp h1
  have hr_dvd_idx : r ∣ P.index :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_nh').dvd_of_dvd_mul_left hr_dvd_h'idx
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := by rw [hσm_eq]; exact dvd_mul_of_dvd_right hr_dvd_idx P.p
  have hσm_split :
      σ 1 (P.m ^ 2) = σ 1 (r ^ (2 * P.m.factorization r)) *
        ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) := by
    rw [sigma_m_prod_c2c P, ← Finset.mul_prod_erase P.m.primeFactors
      (fun t ↦ σ 1 (t ^ (2 * P.m.factorization t))) hr_mem]
  have hr_rest : r ∣ ∏ t ∈ P.m.primeFactors.erase r, σ 1 (t ^ (2 * P.m.factorization t)) :=
    (coprime_prime_sigma_one_prime_pow hr_prime _).dvd_of_dvd_mul_left (hσm_split ▸ hr_dvd_σm)
  obtain ⟨t, ht_er, hrt⟩ := prime_dvd_finset_prod_c2c _ _ hr_prime hr_rest
  exact ⟨t, (Finset.mem_erase.mp ht_er).2, (Finset.mem_erase.mp ht_er).1, hrt⟩

theorem list_prod_pos_c2c {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hpos a (List.mem_cons_self ..)) (ih fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))

theorem list_coprime_prod_c2c {a : ℕ} {L : List ℕ} (hcop : ∀ x ∈ L, Nat.Coprime a x) :
    Nat.Coprime a L.prod := by
  induction L with
  | nil => simp
  | cons b t ih =>
    rw [List.prod_cons]
    exact (hcop b (List.mem_cons_self ..)).mul_right (ih fun x hx ↦ hcop x (List.mem_cons_of_mem _ hx))

theorem list_prod_dvd_of_nodup_primes_c2c {M : ℕ} {L : List ℕ}
    (hnodup : L.Nodup) (hpr : ∀ x ∈ L, x.Prime ∧ x ∣ M) : L.prod ∣ M := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.prod_cons]
    have ha := hpr a (List.mem_cons_self ..)
    have ht_dvd := ih hnodup.2 (fun x hx ↦ hpr x (List.mem_cons_of_mem _ hx))
    have hcop : Nat.Coprime a t.prod := list_coprime_prod_c2c fun x hx ↦
      (Nat.coprime_primes ha.1 (hpr x (List.mem_cons_of_mem _ hx)).1).mpr (fun h ↦ hnodup.1 (h ▸ hx))
    exact hcop.mul_dvd_of_dvd_of_dvd ha.2 ht_dvd

theorem sigma_list_prod_sq_c2c {L : List ℕ}
    (hnodup : L.Nodup) (hpr : ∀ x ∈ L, x.Prime) :
    σ 1 (L.prod ^ 2) = (L.map (fun x ↦ σ 1 (x ^ 2))).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.prod_cons, mul_pow, List.map_cons, List.prod_cons]
    have ha := hpr a (List.mem_cons_self ..)
    have hcop : Nat.Coprime a t.prod := list_coprime_prod_c2c fun x hx ↦
      (Nat.coprime_primes ha (hpr x (List.mem_cons_of_mem _ hx))).mpr (fun h ↦ hnodup.1 (h ▸ hx))
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2),
      ih hnodup.2 (fun x hx ↦ hpr x (List.mem_cons_of_mem _ hx))]

theorem coprime_prime_list_prod_c2c {r : ℕ} {L : List ℕ} {f : ℕ → ℕ} (hr : r.Prime)
    (hnot : ∀ x ∈ L, ¬ (r ∣ f x)) : Nat.Coprime r (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hr.coprime_iff_not_dvd.mpr (hnot a (List.mem_cons_self ..))).mul_right
      (ih fun x hx ↦ hnot x (List.mem_cons_of_mem _ hx))

/-- `Φ₃`-divisibility chain `y₀ ∣ y₁^2 + y₁ + 1`, `y₁ ∣ y₂^2 + y₂ + 1`, ... -/
inductive Phi3ChainC2C : List ℕ → Prop
  | nil : Phi3ChainC2C []
  | singleton (a : ℕ) : Phi3ChainC2C [a]
  | cons {a b : ℕ} {t : List ℕ} : a ∣ b ^ 2 + b + 1 → Phi3ChainC2C (b :: t) →
      Phi3ChainC2C (a :: b :: t)

theorem phi3ChainC2C_append_singleton {L : List ℕ} {u : ℕ}
    (hL : Phi3ChainC2C L) (hne : L ≠ []) (hlast : L.getLast hne ∣ u ^ 2 + u + 1) :
    Phi3ChainC2C (L ++ [u]) := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a => exact .cons hlast (.singleton u)
  | cons hab hbt ih =>
    exact .cons hab
      (ih (List.cons_ne_nil _ _)
        (by simpa only [List.getLast_cons (List.cons_ne_nil _ _)] using hlast))

theorem phi3ChainC2C_split {A B : List ℕ} {x : ℕ} (h : Phi3ChainC2C (A ++ x :: B)) :
    Phi3ChainC2C A ∧ Phi3ChainC2C (x :: B) ∧ ∀ (hA : A ≠ []), A.getLast hA ∣ x ^ 2 + x + 1 := by
  induction A with
  | nil => exact ⟨.nil, h, fun h0 ↦ absurd rfl h0⟩
  | cons a t ih =>
    cases t with
    | nil =>
      cases h with
      | cons hax hxb => exact ⟨.singleton a, hxb, fun _ ↦ hax⟩
    | cons b rest =>
      cases h with
      | cons hab hrest =>
        obtain ⟨hbt, hxb, hlast⟩ := ih hrest
        refine ⟨.cons hab hbt, hxb, fun _ ↦ ?_⟩
        simpa only [List.getLast_cons (List.cons_ne_nil b rest)] using hlast (List.cons_ne_nil b rest)

theorem phi3ChainC2C_all_mod3_eq_one {L : List ℕ} (hL : Phi3ChainC2C L) (hne : L ≠ [])
    (hpr : ∀ x ∈ L, x.Prime ∧ x ≠ 3) (hlast : (L.getLast hne) % 3 = 1) :
    ∀ x ∈ L, x % 3 = 1 := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a =>
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hlast
  | cons hab hbt ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact prime_mod3_eq_one_of_dvd_quad_c2c
        (hpr _ (List.mem_cons_self ..)).1 (hpr _ (List.mem_cons_self ..)).2 hab
    · exact ih (List.cons_ne_nil _ _) (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        (by simpa only [List.getLast_cons (List.cons_ne_nil _ _)] using hlast) x hxt

/-- Chain Invariant (I-A): unconditionally, `2 * (L.head hne)^2 ≤ 3 * L.prod * L.getLast hne`. -/
theorem phi3ChainC2C_inv_IA {L : List ℕ} (hL : Phi3ChainC2C L) (hne : L ≠ [])
    (hpr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3) :
    2 * (L.head hne) ^ 2 ≤ 3 * L.prod * L.getLast hne := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a =>
    simp only [List.head_cons, List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton]
    nlinarith
  | @cons a b t hab hbt ih =>
    simp only [List.head_cons, List.prod_cons, List.getLast_cons (List.cons_ne_nil b t)]
    have ha := hpr a (List.mem_cons_self ..)
    have hb := hpr b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases t with
    | nil =>
      simp only [List.prod_nil, mul_one, List.getLast_singleton]
      have h2a_3b2 : 2 * a < 3 * b ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hab))
          (two_mul_quad_lt_three_sq_c2c hb.1 hb.2.1)
      calc 2 * a ^ 2 = (2 * a) * a := by ring
        _ ≤ (3 * b ^ 2) * a := Nat.mul_le_mul_right a h2a_3b2.le
        _ = 3 * (a * b) * b := by ring
    | cons c rest =>
      cases hbt with
      | cons hbc hcrest =>
        have hb1 : b % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hb.1 hb.2.2 hbc
        have hcop3a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha.1).mpr ha.2.2.symm
        have h2a_b2 : 2 * a < b ^ 2 := two_mul_lt_sq_of_mod3_c2c hb.1 hb.2.1 hb1 hab hcop3a
        have hih := ih (List.cons_ne_nil b (c :: rest)) (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        simp only [List.head_cons, List.prod_cons] at hih
        calc 2 * a ^ 2 ≤ 4 * a ^ 2 := by nlinarith
          _ = 2 * a * (2 * a) := by ring
          _ ≤ 2 * a * b ^ 2 := Nat.mul_le_mul_left _ h2a_b2.le
          _ = a * (2 * b ^ 2) := by ring
          _ ≤ a * (3 * (b * (c :: rest).prod) *
                (b :: c :: rest).getLast (List.cons_ne_nil b (c :: rest))) :=
              Nat.mul_le_mul_left a hih
          _ = 3 * (a * (b * (c :: rest).prod)) *
                (b :: c :: rest).getLast (List.cons_ne_nil b (c :: rest)) := by ring

/-- Chain Invariant (I-B): when `(L.getLast hne) % 3 = 1`,
`2 ^ (L.length - 1) * (L.head hne) ^ 2 ≤ L.prod * L.getLast hne`. -/
theorem phi3ChainC2C_inv_IB {L : List ℕ} (hL : Phi3ChainC2C L) (hne : L ≠ [])
    (hpr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3) (hlast1 : (L.getLast hne) % 3 = 1) :
    2 ^ (L.length - 1) * (L.head hne) ^ 2 ≤ L.prod * L.getLast hne := by
  induction hL with
  | nil => exact absurd rfl hne
  | singleton a =>
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul, List.head_cons,
      List.prod_cons, List.prod_nil, mul_one, List.getLast_singleton, sq, le_refl]
  | @cons a b t hab hbt ih =>
    have hall1 := phi3ChainC2C_all_mod3_eq_one (.cons hab hbt) (List.cons_ne_nil a (b :: t))
      (fun x hx ↦ ⟨(hpr x hx).1, (hpr x hx).2.2⟩) hlast1
    have ha := hpr a (List.mem_cons_self ..)
    have hb := hpr b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hb1 : b % 3 = 1 := hall1 b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hcop3a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha.1).mpr ha.2.2.symm
    have h2a_b2 : 2 * a < b ^ 2 := two_mul_lt_sq_of_mod3_c2c hb.1 hb.2.1 hb1 hab hcop3a
    have hih := ih (List.cons_ne_nil b t) (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
      (by simpa only [List.getLast_cons (List.cons_ne_nil b t)] using hlast1)
    simp only [List.length_cons, Nat.add_sub_cancel, List.head_cons, List.prod_cons,
      List.getLast_cons (List.cons_ne_nil b t)] at hih ⊢
    calc 2 ^ (t.length + 1) * a ^ 2
        = a * (2 ^ t.length * (2 * a)) := by rw [pow_succ]; ring
      _ ≤ a * (2 ^ t.length * b ^ 2) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left _ h2a_b2.le)
      _ ≤ a * (b * t.prod * (b :: t).getLast (List.cons_ne_nil b t)) := Nat.mul_le_mul_left a hih
      _ = a * (b * t.prod) * (b :: t).getLast (List.cons_ne_nil b t) := by ring

theorem phi3ChainC2C_inv_IB_tail {a : ℕ} {t : List ℕ} (hL : Phi3ChainC2C (a :: t))
    (hpr : ∀ x ∈ a :: t, x.Prime ∧ Odd x ∧ x ≠ 3)
    (hlast1 : ((a :: t).getLast (List.cons_ne_nil a t)) % 3 = 1) :
    2 ^ t.length * a ≤ t.prod * (a :: t).getLast (List.cons_ne_nil a t) := by
  have hIB := phi3ChainC2C_inv_IB hL (List.cons_ne_nil a t) hpr hlast1
  simp only [List.length_cons, Nat.add_sub_cancel, List.head_cons, List.prod_cons] at hIB
  have ha_pos : 0 < a := (hpr a (List.mem_cons_self ..)).1.pos
  refine Nat.le_of_mul_le_mul_left ?_ ha_pos
  calc a * (2 ^ t.length * a) = 2 ^ t.length * a ^ 2 := by ring
    _ ≤ a * t.prod * (a :: t).getLast (List.cons_ne_nil a t) := hIB
    _ = a * (t.prod * (a :: t).getLast (List.cons_ne_nil a t)) := by ring

/-- **[`S4a` Super-Invariant (Unconditional — works even in Exit 1 without `y_last % 3 = 1`)]**:
If `L = r₂ :: L₂`, `x ∈ L₂`, and `r₁ ∣ x ^ 2 + x + 1` (`r₁` prime, `r₁ ∉ L`), then
`4 * r₁ * r₂ ^ 2 < 9 * L.prod * L.getLast _`. -/
theorem phi3ChainC2C_super_inv_A {r₁ r₂ x : ℕ} {L₂ : List ℕ}
    (hL : Phi3ChainC2C (r₂ :: L₂))
    (hpr : ∀ y ∈ r₂ :: L₂, y.Prime ∧ Odd y ∧ y ≠ 3)
    (hr₁_p : r₁.Prime) (hr₁_notin : r₁ ∉ r₂ :: L₂)
    (hx_mem : x ∈ L₂) (hr₁_x : r₁ ∣ x ^ 2 + x + 1) :
    4 * r₁ * r₂ ^ 2 < 9 * (r₂ :: L₂).prod * (r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂) := by
  obtain ⟨A', B, hL₂_sp⟩ := List.append_of_mem hx_mem
  set A : List ℕ := r₂ :: A'
  have hA_ne : A ≠ [] := List.cons_ne_nil r₂ A'
  have hL_sp : r₂ :: L₂ = A ++ x :: B := by rw [hL₂_sp]; rfl
  have hsp := phi3ChainC2C_split (hL_sp ▸ hL)
  set a : ℕ := A.getLast hA_ne
  have ha_dvd_x2 : a ∣ x ^ 2 + x + 1 := hsp.2.2 hA_ne
  have hA_sub : ∀ y ∈ A, y ∈ r₂ :: L₂ := fun y hy ↦ hL_sp ▸ List.mem_append_left _ hy
  have hxB_sub : ∀ y ∈ x :: B, y ∈ r₂ :: L₂ := fun y hy ↦ hL_sp ▸ List.mem_append_right _ hy
  have ha_in_A : a ∈ A := List.getLast_mem hA_ne
  have ha_pr := hpr a (hA_sub a ha_in_A)
  have hx_pr := hpr x (hxB_sub x (List.mem_cons_self ..))
  have ha_mod3 : a % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c ha_pr.1 ha_pr.2.2 ha_dvd_x2
  have hr₁_nea : r₁ ≠ a := fun h ↦ hr₁_notin (h ▸ hA_sub a ha_in_A)
  have h2r1a_3x2 : 2 * r₁ * a < 3 * x ^ 2 := by
    have hcop : Nat.Coprime r₁ a := (Nat.coprime_primes hr₁_p ha_pr.1).mpr hr₁_nea
    have hd : r₁ * a ∣ x ^ 2 + x + 1 := hcop.mul_dvd_of_dvd_of_dvd hr₁_x ha_dvd_x2
    exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c hx_pr.1 hx_pr.2.1)
  have hIB_A : r₂ ^ 2 ≤ A.prod * a := by
    have h := phi3ChainC2C_inv_IB hsp.1 hA_ne (fun y hy ↦ hpr y (hA_sub y hy)) ha_mod3
    have h1 : r₂ ^ 2 ≤ 2 ^ (A.length - 1) * r₂ ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    exact le_trans h1 (by simpa only [A, List.head_cons] using h)
  have hlast_eq : (r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂) =
      (x :: B).getLast (List.cons_ne_nil x B) := by
    simp only [hL_sp, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x B)]
  have hIA_xB : 2 * x ≤ 3 * B.prod * (x :: B).getLast (List.cons_ne_nil x B) := by
    have h := phi3ChainC2C_inv_IA hsp.2.1 (List.cons_ne_nil x B) (fun y hy ↦ hpr y (hxB_sub y hy))
    simp only [List.head_cons, List.prod_cons] at h
    refine Nat.le_of_mul_le_mul_left ?_ hx_pr.1.pos
    calc x * (2 * x) = 2 * x ^ 2 := by ring
      _ ≤ 3 * (x * B.prod) * (x :: B).getLast (List.cons_ne_nil x B) := h
      _ = x * (3 * B.prod * (x :: B).getLast (List.cons_ne_nil x B)) := by ring
  have hP_sp : (r₂ :: L₂).prod = A.prod * x * B.prod := by
    simp only [hL_sp, List.prod_append, List.prod_cons]; ring
  have hA_pos : 0 < A.prod := list_prod_pos_c2c fun y hy ↦ (hpr y (hA_sub y hy)).1.pos
  have hB_pos : 0 < B.prod :=
    list_prod_pos_c2c fun y hy ↦ (hpr y (hxB_sub y (List.mem_cons_of_mem x hy))).1.pos
  have hlast_pos : 0 < (x :: B).getLast (List.cons_ne_nil x B) :=
    (hpr _ (hxB_sub _ (List.getLast_mem (List.cons_ne_nil x B)))).1.pos
  have ha_pos : 0 < a := ha_pr.1.pos
  rw [hlast_eq]
  refine Nat.lt_of_mul_lt_mul_right (a := a * x) ?_
  calc (4 * r₁ * r₂ ^ 2) * (a * x) = r₂ ^ 2 * (2 * x) * (2 * r₁ * a) := by ring
    _ ≤ (A.prod * a) * (3 * B.prod * (x :: B).getLast (List.cons_ne_nil x B)) * (2 * r₁ * a) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hIB_A hIA_xB)
    _ = (3 * A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * (2 * r₁ * a) := by ring
    _ < (3 * A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * (3 * x ^ 2) :=
        Nat.mul_lt_mul_of_pos_left h2r1a_3x2 (by positivity)
    _ = (9 * (A.prod * x * B.prod) * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by ring
    _ = (9 * (r₂ :: L₂).prod * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by rw [← hP_sp]

/-- **[`S4a` Super-Invariant (Sharp, when `y_last % 3 = 1`)]**:
Under `((r₂ :: L₂).getLast _ ) % 3 = 1` and `r₁ ∣ x ^ 2 + x + 1` for `x ∈ L₂` (`r₁` prime,
`r₁ ≠ 3`, `r₁ ∉ r₂ :: L₂`), proves `2 ^ L₂.length * r₁ * r₂ ^ 2 < (r₂ :: L₂).prod * y_last`. -/
theorem phi3ChainC2C_super_inv_B {r₁ r₂ x : ℕ} {L₂ : List ℕ}
    (hL : Phi3ChainC2C (r₂ :: L₂))
    (hpr : ∀ y ∈ r₂ :: L₂, y.Prime ∧ Odd y ∧ y ≠ 3)
    (hlast1 : ((r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂)) % 3 = 1)
    (hr₁_p : r₁.Prime) (hr₁_ne3 : r₁ ≠ 3) (hr₁_notin : r₁ ∉ r₂ :: L₂)
    (hx_mem : x ∈ L₂) (hr₁_x : r₁ ∣ x ^ 2 + x + 1) :
    2 ^ L₂.length * r₁ * r₂ ^ 2 <
      (r₂ :: L₂).prod * (r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂) := by
  obtain ⟨A', B, hL₂_sp⟩ := List.append_of_mem hx_mem
  set A : List ℕ := r₂ :: A'
  have hA_ne : A ≠ [] := List.cons_ne_nil r₂ A'
  have hL_sp : r₂ :: L₂ = A ++ x :: B := by rw [hL₂_sp]; rfl
  have hsp := phi3ChainC2C_split (hL_sp ▸ hL)
  set a : ℕ := A.getLast hA_ne
  have ha_dvd_x2 : a ∣ x ^ 2 + x + 1 := hsp.2.2 hA_ne
  have hA_sub : ∀ y ∈ A, y ∈ r₂ :: L₂ := fun y hy ↦ hL_sp ▸ List.mem_append_left _ hy
  have hxB_sub : ∀ y ∈ x :: B, y ∈ r₂ :: L₂ := fun y hy ↦ hL_sp ▸ List.mem_append_right _ hy
  have hall1 := phi3ChainC2C_all_mod3_eq_one hL (List.cons_ne_nil r₂ L₂)
    (fun y hy ↦ ⟨(hpr y hy).1, (hpr y hy).2.2⟩) hlast1
  have ha_in_A : a ∈ A := List.getLast_mem hA_ne
  have ha_pr := hpr a (hA_sub a ha_in_A)
  have hx_pr := hpr x (hxB_sub x (List.mem_cons_self ..))
  have ha_mod3 : a % 3 = 1 := hall1 a (hA_sub a ha_in_A)
  have hx_mod3 : x % 3 = 1 := hall1 x (hxB_sub x (List.mem_cons_self ..))
  have hr₁_nea : r₁ ≠ a := fun h ↦ hr₁_notin (h ▸ hA_sub a ha_in_A)
  have h2r1a_x2 : 2 * r₁ * a < x ^ 2 := by
    have hcop_r1a : Nat.Coprime r₁ a := (Nat.coprime_primes hr₁_p ha_pr.1).mpr hr₁_nea
    have hcop3_r1 : Nat.Coprime 3 r₁ := (Nat.coprime_primes Nat.prime_three hr₁_p).mpr hr₁_ne3.symm
    have hcop3_a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha_pr.1).mpr ha_pr.2.2.symm
    have hd : r₁ * a ∣ x ^ 2 + x + 1 := hcop_r1a.mul_dvd_of_dvd_of_dvd hr₁_x ha_dvd_x2
    have h := two_mul_lt_sq_of_mod3_c2c hx_pr.1 hx_pr.2.1 hx_mod3 hd (hcop3_r1.mul_right hcop3_a)
    linarith
  have hIB_A : 2 ^ (A.length - 1) * r₂ ^ 2 ≤ A.prod * a := by
    have h := phi3ChainC2C_inv_IB hsp.1 hA_ne (fun y hy ↦ hpr y (hA_sub y hy)) ha_mod3
    simpa only [A, List.head_cons] using h
  have hlast_eq : (r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂) =
      (x :: B).getLast (List.cons_ne_nil x B) := by
    simp only [hL_sp, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x B)]
  have hIB_xB : 2 ^ B.length * x ≤ B.prod * (x :: B).getLast (List.cons_ne_nil x B) :=
    phi3ChainC2C_inv_IB_tail hsp.2.1 (fun y hy ↦ hpr y (hxB_sub y hy)) (hlast_eq ▸ hlast1)
  have hP_sp : (r₂ :: L₂).prod = A.prod * x * B.prod := by
    simp only [hL_sp, List.prod_append, List.prod_cons]; ring
  have hlen_eq : L₂.length = A.length - 1 + B.length + 1 := by
    have h1 : (r₂ :: L₂).length = A.length + (B.length + 1) := by
      simp only [hL_sp, List.length_append, List.length_cons]
    have hA1 : 1 ≤ A.length := List.length_pos_of_ne_nil hA_ne
    simp only [List.length_cons] at h1; omega
  have hA_pos : 0 < A.prod := list_prod_pos_c2c fun y hy ↦ (hpr y (hA_sub y hy)).1.pos
  have hB_pos : 0 < B.prod :=
    list_prod_pos_c2c fun y hy ↦ (hpr y (hxB_sub y (List.mem_cons_of_mem x hy))).1.pos
  have hlast_pos : 0 < (x :: B).getLast (List.cons_ne_nil x B) :=
    (hpr _ (hxB_sub _ (List.getLast_mem (List.cons_ne_nil x B)))).1.pos
  have ha_pos : 0 < a := ha_pr.1.pos
  rw [hlast_eq, hlen_eq]
  refine Nat.lt_of_mul_lt_mul_right (a := a * x) ?_
  calc (2 ^ (A.length - 1 + B.length + 1) * r₁ * r₂ ^ 2) * (a * x)
      = (2 ^ (A.length - 1) * r₂ ^ 2) * (2 ^ B.length * x) * (2 * r₁ * a) := by
          rw [pow_add, pow_add, pow_one]; ring
    _ ≤ (A.prod * a) * (B.prod * (x :: B).getLast (List.cons_ne_nil x B)) * (2 * r₁ * a) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hIB_A hIB_xB)
    _ = (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * (2 * r₁ * a) := by ring
    _ < (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * x ^ 2 :=
        Nat.mul_lt_mul_of_pos_left h2r1a_x2 (by positivity)
    _ = ((A.prod * x * B.prod) * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by ring
    _ = ((r₂ :: L₂).prod * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by rw [← hP_sp]

/-- **[`S4a` Square Super-Invariant (`r₁ ^ 2 ∣ σ(L.tail^2)`)]**:
When `((r₂ :: L₂).getLast _) % 3 = 1` and `r₁ ^ 2 ∣ (L₂.map (fun x ↦ x ^ 2 + x + 1)).prod`,
proves `2 ^ L₂.length * r₁ ^ 2 * r₂ ^ 2 < (r₂ :: L₂).prod * y_last` (handling both
a single prime `x ∈ L₂` with `r₁^2 ∣ x^2 + x + 1` and two distinct primes `x₁, x₂ ∈ L₂`). -/
theorem phi3ChainC2C_super_inv_B_sq {r₁ r₂ : ℕ} {L₂ : List ℕ}
    (hL : Phi3ChainC2C (r₂ :: L₂))
    (hpr : ∀ y ∈ r₂ :: L₂, y.Prime ∧ Odd y ∧ y ≠ 3)
    (hlast1 : ((r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂)) % 3 = 1)
    (hr₁_p : r₁.Prime) (hr₁_ne3 : r₁ ≠ 3) (hr₁_notin : r₁ ∉ r₂ :: L₂)
    (hr₁sq : r₁ ^ 2 ∣ (L₂.map (fun x ↦ x ^ 2 + x + 1)).prod) :
    2 ^ L₂.length * r₁ ^ 2 * r₂ ^ 2 <
      (r₂ :: L₂).prod * (r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂) := by
  have hall1 := phi3ChainC2C_all_mod3_eq_one hL (List.cons_ne_nil r₂ L₂)
    (fun y hy ↦ ⟨(hpr y hy).1, (hpr y hy).2.2⟩) hlast1
  have hcop3_r1 : Nat.Coprime 3 r₁ := (Nat.coprime_primes Nat.prime_three hr₁_p).mpr hr₁_ne3.symm
  -- Find first `x ∈ L₂` with `r₁ ∣ x ^ 2 + x + 1`
  have hex1 : ∃ x ∈ L₂, r₁ ∣ x ^ 2 + x + 1 := by
    by_contra hnone
    push Not at hnone
    have hcop := coprime_prime_list_prod_c2c hr₁_p hnone
    have h1 : r₁ ∣ (L₂.map (fun x ↦ x ^ 2 + x + 1)).prod := dvd_trans (dvd_pow_self r₁ (by decide)) hr₁sq
    exact hr₁_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using h1))
  obtain ⟨x, hx_mem, hr₁_x⟩ := hex1
  obtain ⟨A', B, hL₂_sp⟩ := List.append_of_mem hx_mem
  set A : List ℕ := r₂ :: A'
  have hA_ne : A ≠ [] := List.cons_ne_nil r₂ A'
  have hL_sp : r₂ :: L₂ = A ++ x :: B := by rw [hL₂_sp]; rfl
  have hsp := phi3ChainC2C_split (hL_sp ▸ hL)
  set a : ℕ := A.getLast hA_ne
  have ha_dvd_x2 : a ∣ x ^ 2 + x + 1 := hsp.2.2 hA_ne
  have hA_sub : ∀ y ∈ A, y ∈ r₂ :: L₂ := fun y hy ↦ hL_sp ▸ List.mem_append_left _ hy
  have hxB_sub : ∀ y ∈ x :: B, y ∈ r₂ :: L₂ := fun y hy ↦ hL_sp ▸ List.mem_append_right _ hy
  have ha_in_A : a ∈ A := List.getLast_mem hA_ne
  have ha_pr := hpr a (hA_sub a ha_in_A)
  have hx_pr := hpr x (hxB_sub x (List.mem_cons_self ..))
  have ha_mod3 : a % 3 = 1 := hall1 a (hA_sub a ha_in_A)
  have hx_mod3 : x % 3 = 1 := hall1 x (hxB_sub x (List.mem_cons_self ..))
  have hr₁_nea : r₁ ≠ a := fun h ↦ hr₁_notin (h ▸ hA_sub a ha_in_A)
  have hcop_r1a : Nat.Coprime r₁ a := (Nat.coprime_primes hr₁_p ha_pr.1).mpr hr₁_nea
  have hcop3_a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha_pr.1).mpr ha_pr.2.2.symm
  have hlast_eq : (r₂ :: L₂).getLast (List.cons_ne_nil r₂ L₂) =
      (x :: B).getLast (List.cons_ne_nil x B) := by
    simp only [hL_sp, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x B)]
  have hP_sp : (r₂ :: L₂).prod = A.prod * x * B.prod := by
    simp only [hL_sp, List.prod_append, List.prod_cons]; ring
  have hlen_eq : L₂.length = A.length - 1 + B.length + 1 := by
    have h1 : (r₂ :: L₂).length = A.length + (B.length + 1) := by
      simp only [hL_sp, List.length_append, List.length_cons]
    have hA1 : 1 ≤ A.length := List.length_pos_of_ne_nil hA_ne
    simp only [List.length_cons] at h1; omega
  have hA_pos : 0 < A.prod := list_prod_pos_c2c fun y hy ↦ (hpr y (hA_sub y hy)).1.pos
  have hB_pos : 0 < B.prod :=
    list_prod_pos_c2c fun y hy ↦ (hpr y (hxB_sub y (List.mem_cons_of_mem x hy))).1.pos
  have hlast_pos : 0 < (x :: B).getLast (List.cons_ne_nil x B) :=
    (hpr _ (hxB_sub _ (List.getLast_mem (List.cons_ne_nil x B)))).1.pos
  have ha_pos : 0 < a := ha_pr.1.pos
  by_cases hr₁sq_x : r₁ ^ 2 ∣ x ^ 2 + x + 1
  · -- Single prime `x ∈ L₂` carries `r₁ ^ 2`
    have h2r12a_x2 : 2 * r₁ ^ 2 * a < x ^ 2 := by
      have hd : r₁ ^ 2 * a ∣ x ^ 2 + x + 1 := (hcop_r1a.pow_left 2).mul_dvd_of_dvd_of_dvd hr₁sq_x ha_dvd_x2
      have h := two_mul_lt_sq_of_mod3_c2c hx_pr.1 hx_pr.2.1 hx_mod3 hd
        ((hcop3_r1.pow_right 2).mul_right hcop3_a)
      linarith
    have hIB_A : 2 ^ (A.length - 1) * r₂ ^ 2 ≤ A.prod * a := by
      have h := phi3ChainC2C_inv_IB hsp.1 hA_ne (fun y hy ↦ hpr y (hA_sub y hy)) ha_mod3
      simpa only [A, List.head_cons] using h
    have hIB_xB : 2 ^ B.length * x ≤ B.prod * (x :: B).getLast (List.cons_ne_nil x B) :=
      phi3ChainC2C_inv_IB_tail hsp.2.1 (fun y hy ↦ hpr y (hxB_sub y hy)) (hlast_eq ▸ hlast1)
    rw [hlast_eq, hlen_eq]
    refine Nat.lt_of_mul_lt_mul_right (a := a * x) ?_
    calc (2 ^ (A.length - 1 + B.length + 1) * r₁ ^ 2 * r₂ ^ 2) * (a * x)
        = (2 ^ (A.length - 1) * r₂ ^ 2) * (2 ^ B.length * x) * (2 * r₁ ^ 2 * a) := by
            rw [pow_add, pow_add, pow_one]; ring
      _ ≤ (A.prod * a) * (B.prod * (x :: B).getLast (List.cons_ne_nil x B)) * (2 * r₁ ^ 2 * a) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hIB_A hIB_xB)
      _ = (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * (2 * r₁ ^ 2 * a) := by ring
      _ < (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * x ^ 2 :=
          Nat.mul_lt_mul_of_pos_left h2r12a_x2 (by positivity)
      _ = ((A.prod * x * B.prod) * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by ring
      _ = ((r₂ :: L₂).prod * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by rw [← hP_sp]
  · -- Second factor of `r₁` lies in `A'` or `B`!
    have hr₁_rest : r₁ ∣ (A'.map (fun y ↦ y ^ 2 + y + 1)).prod * (B.map (fun y ↦ y ^ 2 + y + 1)).prod := by
      have hprod_sp : (L₂.map (fun y ↦ y ^ 2 + y + 1)).prod =
          (x ^ 2 + x + 1) * ((A'.map (fun y ↦ y ^ 2 + y + 1)).prod * (B.map (fun y ↦ y ^ 2 + y + 1)).prod) := by
        rw [hL₂_sp, List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
      exact prime_dvd_of_sq_dvd_mul_c2c hr₁_p (hprod_sp ▸ hr₁sq) hr₁sq_x
    have h2r1a_x2 : 2 * r₁ * a < x ^ 2 := by
      have hd : r₁ * a ∣ x ^ 2 + x + 1 := hcop_r1a.mul_dvd_of_dvd_of_dvd hr₁_x ha_dvd_x2
      have h := two_mul_lt_sq_of_mod3_c2c hx_pr.1 hx_pr.2.1 hx_mod3 hd (hcop3_r1.mul_right hcop3_a)
      linarith
    rcases hr₁_p.dvd_mul.mp hr₁_rest with hr₁_A' | hr₁_B
    · -- Second factor lies in `A'` (`A = r₂ :: A'`)
      have hex_A' : ∃ y ∈ A', r₁ ∣ y ^ 2 + y + 1 := by
        by_contra hnone; push Not at hnone
        exact hr₁_p.not_dvd_one ((coprime_prime_list_prod_c2c hr₁_p hnone).dvd_of_dvd_mul_left
          (by simpa only [mul_one] using hr₁_A'))
      obtain ⟨y, hy_A', hr₁_y⟩ := hex_A'
      have hIB_A_sup : 2 ^ A'.length * r₁ * r₂ ^ 2 < A.prod * a :=
        phi3ChainC2C_super_inv_B hsp.1 (fun z hz ↦ hpr z (hA_sub z hz)) ha_mod3
          hr₁_p hr₁_ne3 (fun h ↦ hr₁_notin (hA_sub _ h)) hy_A' hr₁_y
      have hIB_xB : 2 ^ B.length * x ≤ B.prod * (x :: B).getLast (List.cons_ne_nil x B) :=
        phi3ChainC2C_inv_IB_tail hsp.2.1 (fun z hz ↦ hpr z (hxB_sub z hz)) (hlast_eq ▸ hlast1)
      have hAlen : A.length - 1 = A'.length := by simp [A]
      rw [hlast_eq, hlen_eq, hAlen]
      refine Nat.lt_of_mul_lt_mul_right (a := a * x) ?_
      calc (2 ^ (A'.length + B.length + 1) * r₁ ^ 2 * r₂ ^ 2) * (a * x)
          = (2 ^ A'.length * r₁ * r₂ ^ 2) * (2 ^ B.length * x) * (2 * r₁ * a) := by
              rw [pow_add, pow_add, pow_one]; ring
        _ ≤ (A.prod * a) * (B.prod * (x :: B).getLast (List.cons_ne_nil x B)) * (2 * r₁ * a) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hIB_A_sup.le hIB_xB)
        _ = (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * (2 * r₁ * a) := by ring
        _ < (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * x ^ 2 :=
            Nat.mul_lt_mul_of_pos_left h2r1a_x2 (by positivity)
        _ = ((A.prod * x * B.prod) * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by ring
        _ = ((r₂ :: L₂).prod * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by rw [← hP_sp]
    · -- Second factor lies in `B` (`x :: B`)
      have hex_B : ∃ y ∈ B, r₁ ∣ y ^ 2 + y + 1 := by
        by_contra hnone; push Not at hnone
        exact hr₁_p.not_dvd_one ((coprime_prime_list_prod_c2c hr₁_p hnone).dvd_of_dvd_mul_left
          (by simpa only [mul_one] using hr₁_B))
      obtain ⟨y, hy_B, hr₁_y⟩ := hex_B
      have hIB_xB_sup : 2 ^ B.length * r₁ * x < B.prod * (x :: B).getLast (List.cons_ne_nil x B) := by
        have h := phi3ChainC2C_super_inv_B hsp.2.1 (fun z hz ↦ hpr z (hxB_sub z hz))
          (hlast_eq ▸ hlast1) hr₁_p hr₁_ne3 (fun h ↦ hr₁_notin (hxB_sub _ h)) hy_B hr₁_y
        simp only [List.prod_cons] at h
        refine Nat.lt_of_mul_lt_mul_left (a := x) ?_
        calc x * (2 ^ B.length * r₁ * x) = 2 ^ B.length * r₁ * x ^ 2 := by ring
          _ < x * B.prod * (x :: B).getLast (List.cons_ne_nil x B) := h
          _ = x * (B.prod * (x :: B).getLast (List.cons_ne_nil x B)) := by ring
      have hIB_A : 2 ^ (A.length - 1) * r₂ ^ 2 ≤ A.prod * a := by
        have h := phi3ChainC2C_inv_IB hsp.1 hA_ne (fun z hz ↦ hpr z (hA_sub z hz)) ha_mod3
        simpa only [A, List.head_cons] using h
      rw [hlast_eq, hlen_eq]
      refine Nat.lt_of_mul_lt_mul_right (a := a * x) ?_
      calc (2 ^ (A.length - 1 + B.length + 1) * r₁ ^ 2 * r₂ ^ 2) * (a * x)
          = (2 ^ (A.length - 1) * r₂ ^ 2) * (2 ^ B.length * r₁ * x) * (2 * r₁ * a) := by
              rw [pow_add, pow_add, pow_one]; ring
        _ ≤ (A.prod * a) * (B.prod * (x :: B).getLast (List.cons_ne_nil x B)) * (2 * r₁ * a) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hIB_A hIB_xB_sup.le)
        _ = (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * (2 * r₁ * a) := by ring
        _ < (A.prod * B.prod * (x :: B).getLast (List.cons_ne_nil x B) * a) * x ^ 2 :=
            Nat.mul_lt_mul_of_pos_left h2r1a_x2 (by positivity)
        _ = ((A.prod * x * B.prod) * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by ring
        _ = ((r₂ :: L₂).prod * (x :: B).getLast (List.cons_ne_nil x B)) * (a * x) := by rw [← hP_sp]

/-- Maximal `Φ₃`-chain rooted at `r₂` inside `S₁ \ {3}` (`x ∥ h`, `e_x = 1`, `x ≠ 3`). -/
structure IsMaximalPhi3Chain {n : ℕ} (P : OddPerfectParams n) (r₂ : ℕ) (L : List ℕ) : Prop where
  hne : L ≠ []
  hhead : L.head hne = r₂
  hnodup : L.Nodup
  hval : ∀ x ∈ L, x ∈ P.m.primeFactors ∧ x ≠ 3 ∧ P.m.factorization x = 1 ∧
    (x ∣ P.s * P.v ^ 2) ∧ ¬ (x ^ 2 ∣ P.s * P.v ^ 2)
  hchain : Phi3ChainC2C L
  hmax : ∀ u ∈ P.m.primeFactors, u ≠ 3 → P.m.factorization u = 1 →
    (u ∣ P.s * P.v ^ 2) → ¬ (u ^ 2 ∣ P.s * P.v ^ 2) →
    (L.getLast hne ∣ u ^ 2 + u + 1) → u ∈ L

/-- Existence of a maximal `Φ₃`-chain rooted at `r₂` inside `S₁ \ {3}`. -/
theorem exists_maximal_phi3Chain_c2c {n r₂ : ℕ} (P : OddPerfectParams n)
    (hr₂_mem : r₂ ∈ P.m.primeFactors) (hr₂_ne3 : r₂ ≠ 3) (hf₂1 : P.m.factorization r₂ = 1)
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)) :
    ∃ L : List ℕ, IsMaximalPhi3Chain P r₂ L := by
  classical
  let Valid : List ℕ → Prop := fun M ↦ ∃ (hne : M ≠ []), M.head hne = r₂ ∧ M.Nodup ∧
    (∀ x ∈ M, x ∈ P.m.primeFactors ∧ x ≠ 3 ∧ P.m.factorization x = 1 ∧
      (x ∣ P.s * P.v ^ 2) ∧ ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) ∧ Phi3ChainC2C M
  have hlen_le : ∀ M, Valid M → M.length ≤ P.m.primeFactors.card := by
    intro M ⟨_, _, hnd, hv, _⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun x hx ↦ (hv x (List.mem_toFinset.mp hx)).1
  have hbase : Valid [r₂] := by
    refine ⟨List.cons_ne_nil r₂ [], rfl, List.nodup_singleton r₂, ?_, .singleton r₂⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨hr₂_mem, hr₂_ne3, hf₂1, hr₂_h, hr₂_sq_nh⟩
  have h1_le : 1 ≤ P.m.primeFactors.card := Finset.card_pos.mpr ⟨r₂, hr₂_mem⟩
  let Plen : ℕ → Prop := fun len ↦ ∃ M, M.length = len ∧ Valid M
  have hmax_spec : Plen (Nat.findGreatest Plen P.m.primeFactors.card) :=
    Nat.findGreatest_spec h1_le ⟨[r₂], rfl, hbase⟩
  obtain ⟨L, hL_len, hne, hhead, hnodup, hval, hchain⟩ := hmax_spec
  refine ⟨L, ⟨hne, hhead, hnodup, hval, hchain, ?_⟩⟩
  intro u hu_mem hu3 heu1 hu_h hu_sq hlast_u
  by_contra hu_not
  have hvalid_ext : Valid (L ++ [u]) := by
    refine ⟨List.append_ne_nil_of_left_ne_nil hne [u], ?_, ?_, ?_,
      phi3ChainC2C_append_singleton hchain hne hlast_u⟩
    · rw [List.head_append_of_ne_nil hne, hhead]
    · refine List.nodup_append.mpr ⟨hnodup, List.nodup_singleton u, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      exact fun h ↦ hu_not (h ▸ ha)
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxu
      · exact hval x hxL
      · simp only [List.mem_singleton] at hxu; subst hxu
        exact ⟨hu_mem, hu3, heu1, hu_h, hu_sq⟩
  have hle : (L ++ [u]).length ≤ L.length := by
    rw [hL_len]
    exact Nat.le_findGreatest (hlen_le (L ++ [u]) hvalid_ext) ⟨L ++ [u], rfl, hvalid_ext⟩
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- Chain length 3-way discreteness split: `|L| = 1`, `|L| = 2`, or `|L| ≥ 3`. -/
theorem maximal_chain_length_split {n r₂ : ℕ} {P : OddPerfectParams n} {L : List ℕ}
    (hM : IsMaximalPhi3Chain P r₂ L) :
    L = [r₂] ∨
    (∃ t, L = [r₂, t] ∧ r₂ ∣ t ^ 2 + t + 1) ∨
    (∃ y₁ y₂ rest, L = r₂ :: y₁ :: y₂ :: rest ∧
      r₂ ∣ y₁ ^ 2 + y₁ + 1 ∧ y₁ ∣ y₂ ^ 2 + y₂ + 1 ∧ r₂ * y₁ * y₂ ∣ L.prod) := by
  cases hL : L with
  | nil => exact absurd hL hM.hne
  | cons a t =>
    have ha : a = r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
    subst ha
    cases t with
    | nil => exact Or.inl rfl
    | cons y₁ t₂ =>
      have hc := hL ▸ hM.hchain
      cases hc with
      | cons hr2_y1 ht_ch =>
        cases t₂ with
        | nil => exact Or.inr (Or.inl ⟨y₁, rfl, hr2_y1⟩)
        | cons y₂ rest =>
          cases ht_ch with
          | cons hy1_y2 _ =>
            refine Or.inr (Or.inr ⟨y₁, y₂, rest, rfl, hr2_y1, hy1_y2, ?_⟩)
            rw [List.prod_cons, List.prod_cons, List.prod_cons]
            exact ⟨rest.prod, by ring⟩

/-- **[Canonical `C2-C` Decomposition of `P.m` and `h` Relative to a Chain `L`]**:
Given `IsMaximalPhi3Chain P r₂ L` and `q, r₁ ∈ W₁` (`q ≠ r₁`), yields pairwise coprime
`(s_rem, v₁, w_rem, m₂)` such that:
- `P.m = q * r₁ * L.prod * s_rem * v₁ * w_rem * m₂`,
- `s_rem`, `v₁`, `w_rem` are squarefree with prime sets `S_rem ⊆ S₁ \ L`, `V₁`, `W_rem ⊆ W₁ \ {q, r₁}`,
- `2 * L.prod * s_rem * v₁ ^ 2 ≤ P.p + 1`,
- `P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2 < 2 * n`,
- `L.prod * s_rem * σ 1 (v₁ ^ 2) < P.p`,
- `σ 1 (s_rem ^ 2) < 2 * s_rem ^ 2` and `σ 1 (w_rem ^ 2) < 2 * w_rem ^ 2`,
- `r₁ ^ 2 ∣ k * σ 1 (r₂ ^ 2) * (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) * σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2)`. -/
structure C2CChainDecomp {n q r₁ r₂ k : ℕ} (P : OddPerfectParams n) (L : List ℕ) where
  s_rem : ℕ
  v₁ : ℕ
  w_rem : ℕ
  m₂ : ℕ
  hs_pos : 0 < s_rem
  hv_pos : 0 < v₁
  hw_pos : 0 < w_rem
  hm₂_pos : 0 < m₂
  hs_sf : Squarefree s_rem
  hv_sf : Squarefree v₁
  hw_sf : Squarefree w_rem
  hs_pf : ∀ x ∈ s_rem.primeFactors, x ∈ P.m.primeFactors ∧ x ∉ L ∧
    P.m.factorization x = 1 ∧ (x ∣ P.s * P.v ^ 2) ∧ ¬ (x ^ 2 ∣ P.s * P.v ^ 2)
  hv_pf : ∀ x ∈ v₁.primeFactors, x ∈ P.m.primeFactors ∧
    P.m.factorization x = 1 ∧ x ^ 2 ∣ P.s * P.v ^ 2
  hw_pf : ∀ x ∈ w_rem.primeFactors, x ∈ P.m.primeFactors ∧ x ≠ q ∧ x ≠ r₁ ∧
    P.m.factorization x = 1 ∧ ¬ (x ∣ P.s * P.v ^ 2)
  hm₂_pf : ∀ x ∈ m₂.primeFactors, x ∈ P.m.primeFactors ∧ 2 ≤ P.m.factorization x ∧
    m₂.factorization x = P.m.factorization x
  hm_eq : P.m = q * r₁ * L.prod * s_rem * v₁ * w_rem * m₂
  hv_dvd_m : v₁ ∣ P.m
  hv2_dvd_h : v₁ ^ 2 ∣ P.s * P.v ^ 2
  hh_le : 2 * L.prod * s_rem * v₁ ^ 2 ≤ P.p + 1
  hn_main : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2 < 2 * n
  hv_sigma_lt : L.prod * s_rem * σ 1 (v₁ ^ 2) < P.p
  hσs_lt : σ 1 (s_rem ^ 2) < 2 * s_rem ^ 2
  hσw_lt : σ 1 (w_rem ^ 2) < 2 * w_rem ^ 2
  hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * (L.map (fun x ↦ σ 1 (x ^ 2))).prod *
    σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) * σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2)
  hr1sq_dvd : r₁ ^ 2 ∣ k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod *
    σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) * σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2)

private theorem prod_primes_squarefree_c2c {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    Squarefree (∏ x ∈ S, x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ x ∈ s, x.Prime := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime a (∏ x ∈ s, x) := Nat.Coprime.prod_right fun x hx ↦
      (Nat.coprime_primes ha_p (hs_p x hx)).mpr fun h ↦ ha (h ▸ hx)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩

private theorem primeFactors_prod_primes_c2c {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    (∏ x ∈ S, x).primeFactors = S := by
  have hpos : 0 < ∏ x ∈ S, x := Finset.prod_pos fun x hx ↦ (hS x hx).pos
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨x, hxS, hpx⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS x hxS)).mp hpx]
  · intro hpS
    exact ⟨hS p hpS, Finset.dvd_prod_of_mem _ hpS, hpos.ne'⟩

private theorem list_prod_toFinset_c2c {L : List ℕ} (hnd : L.Nodup) :
    ∏ x ∈ L.toFinset, x = L.prod := by
  classical
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by rw [List.mem_toFinset]; exact hnd.1), List.prod_cons, ih hnd.2]

private theorem finset_prod_dvd_of_primes_c2c {M : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ∣ M) : (∏ x ∈ S, x) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ x ∈ s, x) := Nat.Coprime.prod_right fun x hx ↦
      (Nat.coprime_primes ha'.1 (hS x (Finset.mem_insert_of_mem hx)).1).mpr fun h ↦ ha (h ▸ hx)
    exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 (ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))

private theorem strip_finset_c2c {h : ℕ} {S : Finset ℕ} (A : ℕ)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ (x ^ 2 ∣ h))
    (hd : h ∣ (∏ x ∈ S, x) ^ 2 * A) : h ∣ (∏ x ∈ S, x) * A := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => simpa using hd
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_pow] at hd
    rw [Finset.prod_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have hstep1 : h ∣ a * ((∏ x ∈ s, x) ^ 2 * A) :=
      dvd_prime_mul_of_dvd_prime_sq_mul_c2c ha'.1 (by rwa [mul_assoc] at hd) ha'.2
    have hstep2 : h ∣ (∏ x ∈ s, x) * (a * A) :=
      ih (a * A) (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
        (by rwa [show (∏ x ∈ s, x) ^ 2 * (a * A) = a * ((∏ x ∈ s, x) ^ 2 * A) by ring])
    rwa [show a * (∏ x ∈ s, x) * A = (∏ x ∈ s, x) * (a * A) by ring]

/-- Construction of the canonical `C2-C` decomposition for any maximal chain `L`. -/
theorem exists_c2c_chain_decomp {n q r₁ r₂ k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (hr₁_mem : r₁ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q = 1) (hf₁1 : P.m.factorization r₁ = 1)
    (hr₁_neq : r₁ ≠ q) (hk : q ^ 2 + q + 1 = k * P.p)
    (hq_nh : ¬ (q ∣ P.s * P.v ^ 2)) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    {L : List ℕ} (hM : IsMaximalPhi3Chain P r₂ L) :
    Nonempty (C2CChainDecomp (q := q) (r₁ := r₁) (r₂ := r₂) (k := k) P L) := by
  classical
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hn1, hp1, hm2_eq, hσm_eq⟩ := alpha_one_basic_eqs_oc P hα1
  set h := P.s * P.v ^ 2
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  let S_L : Finset ℕ := L.toFinset
  let S_rem : Finset ℕ := P.m.primeFactors.filter fun x ↦
    P.m.factorization x = 1 ∧ (x ∣ h) ∧ ¬ (x ^ 2 ∣ h) ∧ x ∉ L
  let V₁ : Finset ℕ := P.m.primeFactors.filter fun x ↦ P.m.factorization x = 1 ∧ x ^ 2 ∣ h
  let W_rem : Finset ℕ := P.m.primeFactors.filter fun x ↦
    P.m.factorization x = 1 ∧ ¬ (x ∣ h) ∧ x ≠ q ∧ x ≠ r₁
  let M₂ : Finset ℕ := P.m.primeFactors.filter fun x ↦ 2 ≤ P.m.factorization x
  set s_rem := ∏ x ∈ S_rem, x
  set v₁ := ∏ x ∈ V₁, x
  set w_rem := ∏ x ∈ W_rem, x
  set m₂ := ∏ x ∈ M₂, x ^ P.m.factorization x
  have hSL_prod : ∏ x ∈ S_L, x = L.prod := list_prod_toFinset_c2c hM.hnodup
  have hSL_p : ∀ x ∈ S_L, x.Prime := fun x hx ↦
    Nat.prime_of_mem_primeFactors (hM.hval x (List.mem_toFinset.mp hx)).1
  have hSrem_p : ∀ x ∈ S_rem, x.Prime := fun x hx ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have hV1_p : ∀ x ∈ V₁, x.Prime := fun x hx ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have hWrem_p : ∀ x ∈ W_rem, x.Prime := fun x hx ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have hM2_p : ∀ x ∈ M₂, x.Prime := fun x hx ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
  have hs_pos : 0 < s_rem := Finset.prod_pos fun x hx ↦ (hSrem_p x hx).pos
  have hv_pos : 0 < v₁ := Finset.prod_pos fun x hx ↦ (hV1_p x hx).pos
  have hw_pos : 0 < w_rem := Finset.prod_pos fun x hx ↦ (hWrem_p x hx).pos
  have hm₂_pos : 0 < m₂ := Finset.prod_pos fun x hx ↦ pow_pos (hM2_p x hx).pos _
  -- Partition `P.m.primeFactors` into 6 disjoint finsets: `{q, r₁}`, `S_L`, `S_rem`, `V₁`, `W_rem`, `M₂`
  let Q₀ : Finset ℕ := {q, r₁}
  have hQ0_prod : ∏ x ∈ Q₀, x ^ P.m.factorization x = q * r₁ := by
    rw [Finset.prod_pair hr₁_neq.symm, he1, hf₁1, pow_one, pow_one]
  have hSL_fprod : ∏ x ∈ S_L, x ^ P.m.factorization x = L.prod := by
    rw [← hSL_prod]; refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [(hM.hval x (List.mem_toFinset.mp hx)).2.2.1, pow_one]
  have hSrem_fprod : ∏ x ∈ S_rem, x ^ P.m.factorization x = s_rem :=
    Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2.1, pow_one]
  have hV1_fprod : ∏ x ∈ V₁, x ^ P.m.factorization x = v₁ :=
    Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2.1, pow_one]
  have hWrem_fprod : ∏ x ∈ W_rem, x ^ P.m.factorization x = w_rem :=
    Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2.1, pow_one]
  -- Pairwise disjointness of the 6 sets
  have hd_QL : Disjoint Q₀ S_L := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have hxh := (hM.hval x (List.mem_toFinset.mp hx2)).2.2.2.1
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hq_nh hxh
    · exact hr₁_nh hxh
  have hd_QS : Disjoint Q₀ S_rem := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have hxh := (Finset.mem_filter.mp hx2).2.2.1
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hq_nh hxh
    · exact hr₁_nh hxh
  have hd_QV : Disjoint Q₀ V₁ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have hxh : x ∣ h := dvd_trans (dvd_pow_self x (by decide)) (Finset.mem_filter.mp hx2).2.2
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hq_nh hxh
    · exact hr₁_nh hxh
  have hd_QW : Disjoint Q₀ W_rem := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h2 := (Finset.mem_filter.mp hx2).2.2.2
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact h2.1 rfl
    · exact h2.2 rfl
  have hd_QM : Disjoint Q₀ M₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h2 := (Finset.mem_filter.mp hx2).2
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl <;> omega
  have hd_LS : Disjoint S_L S_rem := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_filter.mp hx2).2.2.2.2 (List.mem_toFinset.mp hx1)
  have hd_LV : Disjoint S_L V₁ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (hM.hval x (List.mem_toFinset.mp hx1)).2.2.2.2 (Finset.mem_filter.mp hx2).2.2
  have hd_LW : Disjoint S_L W_rem := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_filter.mp hx2).2.2.1 (hM.hval x (List.mem_toFinset.mp hx1)).2.2.2.1
  have hd_LM : Disjoint S_L M₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := (hM.hval x (List.mem_toFinset.mp hx1)).2.2.1
    have := (Finset.mem_filter.mp hx2).2; omega
  have hd_SV : Disjoint S_rem V₁ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_filter.mp hx1).2.2.2.1 (Finset.mem_filter.mp hx2).2.2
  have hd_SW : Disjoint S_rem W_rem := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_filter.mp hx2).2.2.1 (Finset.mem_filter.mp hx1).2.2.1
  have hd_SM : Disjoint S_rem M₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := (Finset.mem_filter.mp hx1).2.1; have := (Finset.mem_filter.mp hx2).2; omega
  have hd_VW : Disjoint V₁ W_rem := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_filter.mp hx2).2.2.1
      (dvd_trans (dvd_pow_self x (by decide)) (Finset.mem_filter.mp hx1).2.2)
  have hd_VM : Disjoint V₁ M₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := (Finset.mem_filter.mp hx1).2.1; have := (Finset.mem_filter.mp hx2).2; omega
  have hd_WM : Disjoint W_rem M₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have := (Finset.mem_filter.mp hx1).2.1; have := (Finset.mem_filter.mp hx2).2; omega
  have hunion : P.m.primeFactors = Q₀ ∪ S_L ∪ S_rem ∪ V₁ ∪ W_rem ∪ M₂ := by
    ext x
    simp only [Finset.mem_union, Q₀, Finset.mem_insert, Finset.mem_singleton,
      S_L, List.mem_toFinset, S_rem, V₁, W_rem, M₂, Finset.mem_filter]
    constructor
    · intro hxm
      have hge1 : 1 ≤ P.m.factorization x :=
        ((Nat.prime_of_mem_primeFactors hxm).dvd_iff_one_le_factorization hm0).mp
          (Nat.dvd_of_mem_primeFactors hxm)
      by_cases hf2 : 2 ≤ P.m.factorization x
      · exact Or.inr ⟨hxm, hf2⟩
      · have hf1 : P.m.factorization x = 1 := by omega
        by_cases hxh : x ∣ h
        · by_cases hx2h : x ^ 2 ∣ h
          · exact Or.inl (Or.inl (Or.inr ⟨hxm, hf1, hx2h⟩))
          · by_cases hxL : x ∈ L
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hxL))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxm, hf1, hxh, hx2h, hxL⟩)))
        · by_cases hxq : x = q
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hxq)))))
          · by_cases hxr1 : x = r₁
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hxr1)))))
            · exact Or.inl (Or.inr ⟨hxm, hf1, hxh, hxq, hxr1⟩)
    · rintro ((((((rfl | rfl) | hxL) | ⟨hxm, _⟩) | ⟨hxm, _⟩) | ⟨hxm, _⟩) | ⟨hxm, _⟩)
      · exact hq_mem
      · exact hr₁_mem
      · exact (hM.hval x hxL).1
      · exact hxm
      · exact hxm
      · exact hxm
      · exact hxm
  have hm_eq : P.m = q * r₁ * L.prod * s_rem * v₁ * w_rem * m₂ := by
    have hfac : ∏ x ∈ P.m.primeFactors, x ^ P.m.factorization x = P.m := by
      rw [← Nat.support_factorization, ← Finsupp.prod]
      exact Nat.prod_factorization_pow_eq_self hm0
    rw [← hfac, hunion]
    have hdisj5 : Disjoint (Q₀ ∪ S_L ∪ S_rem ∪ V₁ ∪ W_rem) M₂ := by
      simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨hd_QM, hd_LM⟩, hd_SM⟩, hd_VM⟩, hd_WM⟩
    have hdisj4 : Disjoint (Q₀ ∪ S_L ∪ S_rem ∪ V₁) W_rem := by
      simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨hd_QW, hd_LW⟩, hd_SW⟩, hd_VW⟩
    have hdisj3 : Disjoint (Q₀ ∪ S_L ∪ S_rem) V₁ := by
      simp only [Finset.disjoint_union_left]; exact ⟨⟨hd_QV, hd_LV⟩, hd_SV⟩
    have hdisj2 : Disjoint (Q₀ ∪ S_L) S_rem := by
      simp only [Finset.disjoint_union_left]; exact ⟨hd_QS, hd_LS⟩
    rw [Finset.prod_union hdisj5, Finset.prod_union hdisj4, Finset.prod_union hdisj3,
      Finset.prod_union hdisj2, Finset.prod_union hd_QL,
      hQ0_prod, hSL_fprod, hSrem_fprod, hV1_fprod, hWrem_fprod]
  -- Helper: coprimality of products over disjoint sets of primes
  have mk_cop : ∀ {A B : Finset ℕ} {f g : ℕ → ℕ}, Disjoint A B →
      (∀ x ∈ A, x.Prime) → (∀ y ∈ B, y.Prime) →
      Nat.Coprime (∏ x ∈ A, x ^ f x) (∏ y ∈ B, y ^ g y) := fun hAB hAp hBp ↦
    Nat.Coprime.prod_left fun x hx ↦ Nat.Coprime.prod_right fun y hy ↦
      ((Nat.coprime_primes (hAp x hx) (hBp y hy)).mpr
        (fun hxy ↦ Finset.disjoint_left.mp hAB hx (hxy ▸ hy))).pow _ _
  have hQ0_p : ∀ x ∈ Q₀, x.Prime := fun x hx ↦ by
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcop_L_s : Nat.Coprime L.prod s_rem := by
    rw [← hSL_prod]; simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_LS hSL_p hSrem_p
  have hcop_Ls_v : Nat.Coprime (L.prod * s_rem) v₁ := by
    have h1 : Nat.Coprime L.prod v₁ := by
      rw [← hSL_prod]; simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_LV hSL_p hV1_p
    have h2 : Nat.Coprime s_rem v₁ := by
      simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_SV hSrem_p hV1_p
    exact h1.mul_left h2
  -- Divisibilities into `h`
  have hL_dvd_h : L.prod ∣ h :=
    list_prod_dvd_of_nodup_primes_c2c hM.hnodup fun x hx ↦
      ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1, (hM.hval x hx).2.2.2.1⟩
  have hs_dvd_h : s_rem ∣ h :=
    finset_prod_dvd_of_primes_c2c fun x hx ↦ ⟨hSrem_p x hx, (Finset.mem_filter.mp hx).2.2.1⟩
  have hv2_dvd_h : v₁ ^ 2 ∣ h := by
    have : ∀ T : Finset ℕ, (∀ x ∈ T, x.Prime ∧ x ^ 2 ∣ h) → (∏ x ∈ T, x) ^ 2 ∣ h := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, mul_pow]
        have ha' := hT a (Finset.mem_insert_self a s)
        have hcop : Nat.Coprime a (∏ x ∈ s, x) := Nat.Coprime.prod_right fun x hx ↦
          (Nat.coprime_primes ha'.1 (hT x (Finset.mem_insert_of_mem hx)).1).mpr (fun h ↦ ha (h ▸ hx))
        exact (hcop.pow 2 2).mul_dvd_of_dvd_of_dvd ha'.2 (ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx))
    exact this V₁ fun x hx ↦ ⟨hV1_p x hx, (Finset.mem_filter.mp hx).2.2⟩
  have hLsv2_dvd_h : L.prod * s_rem * v₁ ^ 2 ∣ h :=
    (hcop_Ls_v.pow_right 2).mul_dvd_of_dvd_of_dvd (hcop_L_s.mul_dvd_of_dvd_of_dvd hL_dvd_h hs_dvd_h) hv2_dvd_h
  have hh_le : 2 * L.prod * s_rem * v₁ ^ 2 ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos hLsv2_dvd_h; linarith
  -- `hh_dvd_Ls_v_m2`: `h ∣ L.prod * s_rem * v₁^2 * m₂^2`
  have hh_dvd_rest : h ∣ L.prod * s_rem * v₁ ^ 2 * m₂ ^ 2 := by
    have hcop_h_q : Nat.Coprime h q := (hq_p.coprime_iff_not_dvd.mpr hq_nh).symm
    have hcop_h_r1 : Nat.Coprime h r₁ := (hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).symm
    have hcop_h_w : Nat.Coprime h w_rem := Nat.Coprime.prod_right fun x hx ↦
      ((hWrem_p x hx).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hx).2.2.1).symm
    have h1 : h ∣ (q * r₁ * w_rem) ^ 2 * (L.prod ^ 2 * s_rem ^ 2 * v₁ ^ 2 * m₂ ^ 2) := by
      have : P.m ^ 2 = (q * r₁ * w_rem) ^ 2 * (L.prod ^ 2 * s_rem ^ 2 * v₁ ^ 2 * m₂ ^ 2) := by
        rw [hm_eq]; ring
      rw [← this, hm2_eq]; exact dvd_mul_right h P.index
    have h2 : h ∣ L.prod ^ 2 * (s_rem ^ 2 * (v₁ ^ 2 * m₂ ^ 2)) := by
      have hcop := ((hcop_h_q.mul_right hcop_h_r1).mul_right hcop_h_w).pow_right 2
      have := hcop.dvd_of_dvd_mul_left h1
      rwa [mul_assoc, mul_assoc] at this
    -- Strip one copy of `L.prod` and one copy of `s_rem` since no prime in `L ∪ S_rem` has `x^2 ∣ h`
    have strip_list : ∀ (M : List ℕ) (A : ℕ), (∀ x ∈ M, x.Prime ∧ ¬ (x ^ 2 ∣ h)) →
        h ∣ M.prod ^ 2 * A → h ∣ M.prod * A := by
      intro M
      induction M with
      | nil => intro A _ hd; simpa using hd
      | cons a t ih =>
        intro A hprM hd
        rw [List.prod_cons, mul_pow] at hd
        rw [List.prod_cons]
        have ha := hprM a (List.mem_cons_self ..)
        have hstep1 : h ∣ a * (t.prod ^ 2 * A) :=
          dvd_prime_mul_of_dvd_prime_sq_mul_c2c ha.1 (by rwa [mul_assoc] at hd) ha.2
        have hstep2 : h ∣ t.prod * (a * A) :=
          ih (a * A) (fun x hx ↦ hprM x (List.mem_cons_of_mem _ hx))
            (by rwa [show t.prod ^ 2 * (a * A) = a * (t.prod ^ 2 * A) by ring])
        rwa [show a * t.prod * A = t.prod * (a * A) by ring]
    have h3 : h ∣ L.prod * (s_rem ^ 2 * (v₁ ^ 2 * m₂ ^ 2)) :=
      strip_list L _ (fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1, (hM.hval x hx).2.2.2.2⟩) h2
    have h4 : h ∣ s_rem * (L.prod * (v₁ ^ 2 * m₂ ^ 2)) :=
      strip_finset_c2c (L.prod * (v₁ ^ 2 * m₂ ^ 2))
        (fun x hx ↦ ⟨hSrem_p x hx, (Finset.mem_filter.mp hx).2.2.2.1⟩)
        (by rwa [show s_rem ^ 2 * (L.prod * (v₁ ^ 2 * m₂ ^ 2)) =
          L.prod * (s_rem ^ 2 * (v₁ ^ 2 * m₂ ^ 2)) by ring])
    rwa [show L.prod * s_rem * v₁ ^ 2 * m₂ ^ 2 = s_rem * (L.prod * (v₁ ^ 2 * m₂ ^ 2)) by ring]
  have hn_main : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2 < 2 * n := by
    have hL_pos : 0 < L.prod := list_prod_pos_c2c fun x hx ↦ (Nat.prime_of_mem_primeFactors (hM.hval x hx).1).pos
    have hP_pos : 0 < P.p := P.hp_prime.pos
    have hq_pos : 0 < q := hq_p.pos
    have hr₁_pos : 0 < r₁ := hr₁_p.pos
    have hh_le_rest : h ≤ L.prod * s_rem * v₁ ^ 2 * m₂ ^ 2 := Nat.le_of_dvd (by positivity) hh_dvd_rest
    calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2
        = P.p * (q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2) * P.p := by ring
      _ < P.p * (q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
      _ = 2 * P.p * (q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2) * h := by rw [hp1]; ring
      _ ≤ 2 * P.p * (q ^ 2 * r₁ ^ 2 * L.prod * s_rem * w_rem ^ 2) * (L.prod * s_rem * v₁ ^ 2 * m₂ ^ 2) :=
          Nat.mul_le_mul_left _ hh_le_rest
      _ = 2 * (P.p * (q * r₁ * L.prod * s_rem * v₁ * w_rem * m₂) ^ 2) := by ring
      _ = 2 * (P.p * P.m ^ 2) := by rw [← hm_eq]
      _ = 2 * n := by rw [← hn1]
  -- `hv_sigma_lt`: `L.prod * s_rem * σ(v₁^2) < P.p`
  have hv_dvd_m : v₁ ∣ P.m := ⟨q * r₁ * L.prod * s_rem * w_rem * m₂, by rw [hm_eq]; ring⟩
  have hv_sf : Squarefree v₁ := prod_primes_squarefree_c2c hV1_p
  have hv_lt_m : v₁ < P.m := by
    have hv_dvd_rad : v₁ ∣ radical P.m := by
      unfold radical
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun x hx ↦ (Finset.mem_filter.mp hx).1
    have hrad_pos : 0 < radical P.m := (radical_dvd_self hm0).2
    have hle := Nat.le_of_dvd hrad_pos hv_dvd_rad
    have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
    omega
  have hv_sigma_lt : L.prod * s_rem * σ 1 (v₁ ^ 2) < P.p :=
    sigma_div_sq_lt_p_of_sq_dvd_h P hα1 hv_pos hv_dvd_m hv_lt_m
      (Nat.le_of_dvd hh_pos hLsv2_dvd_h)
  -- `hσs_lt` and `hσw_lt` via `sigma_coprime_dvd_m_sq_lt_two_mul_c2c`
  have hσs_lt : σ 1 (s_rem ^ 2) < 2 * s_rem ^ 2 := by
    have hs_dvd_m : s_rem ∣ P.m := ⟨q * r₁ * L.prod * v₁ * w_rem * m₂, by rw [hm_eq]; ring⟩
    have hdiv : P.m / s_rem = q * r₁ * L.prod * v₁ * w_rem * m₂ := by
      rw [show P.m = s_rem * (q * r₁ * L.prod * v₁ * w_rem * m₂) by rw [hm_eq]; ring,
        Nat.mul_div_cancel_left _ hs_pos]
    have hcop_s : Nat.Coprime s_rem (P.m / s_rem) := by
      rw [hdiv]
      have c1 : Nat.Coprime s_rem (q * r₁) := by
        rw [← hQ0_prod]
        simpa only [pow_one] using (mk_cop (f := fun _ ↦ 1) (g := fun x ↦ P.m.factorization x)
          hd_QS.symm hSrem_p hQ0_p)
      have c2 : Nat.Coprime s_rem L.prod := hcop_L_s.symm
      have c3 : Nat.Coprime s_rem v₁ := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_SV hSrem_p hV1_p
      have c4 : Nat.Coprime s_rem w_rem := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_SW hSrem_p hWrem_p
      have c5 : Nat.Coprime s_rem m₂ := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun x ↦ P.m.factorization x)
          hd_SM hSrem_p hM2_p
      have hmul : q * r₁ * L.prod * v₁ * w_rem * m₂ = (q * r₁) * L.prod * v₁ * w_rem * m₂ := by ring
      rw [hmul]
      exact (((c1.mul_right c2).mul_right c3).mul_right c4).mul_right c5
    exact sigma_coprime_dvd_m_sq_lt_two_mul_c2c P hα1 hs_dvd_m hcop_s
  have hσw_lt : σ 1 (w_rem ^ 2) < 2 * w_rem ^ 2 := by
    have hw_dvd_m : w_rem ∣ P.m := ⟨q * r₁ * L.prod * s_rem * v₁ * m₂, by rw [hm_eq]; ring⟩
    have hdiv : P.m / w_rem = q * r₁ * L.prod * s_rem * v₁ * m₂ := by
      rw [show P.m = w_rem * (q * r₁ * L.prod * s_rem * v₁ * m₂) by rw [hm_eq]; ring,
        Nat.mul_div_cancel_left _ hw_pos]
    have hcop_w : Nat.Coprime w_rem (P.m / w_rem) := by
      rw [hdiv]
      have c1 : Nat.Coprime w_rem (q * r₁) := by
        rw [← hQ0_prod]
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun x ↦ P.m.factorization x)
          hd_QW.symm hWrem_p hQ0_p
      have c2 : Nat.Coprime w_rem L.prod := by
        rw [← hSL_prod]; simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_LW.symm hWrem_p hSL_p
      have c3 : Nat.Coprime w_rem s_rem := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_SW.symm hWrem_p hSrem_p
      have c4 : Nat.Coprime w_rem v₁ := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_VW.symm hWrem_p hV1_p
      have c5 : Nat.Coprime w_rem m₂ := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun x ↦ P.m.factorization x)
          hd_WM hWrem_p hM2_p
      have hmul : q * r₁ * L.prod * s_rem * v₁ * m₂ = (q * r₁) * L.prod * s_rem * v₁ * m₂ := by ring
      rw [hmul]
      exact (((c1.mul_right c2).mul_right c3).mul_right c4).mul_right c5
    exact sigma_coprime_dvd_m_sq_lt_two_mul_c2c P hα1 hw_dvd_m hcop_w
  -- Factorization of `σ(P.m^2)` and `P.index`
  have hσm_fac : σ 1 (P.m ^ 2) = σ 1 (q ^ 2) * σ 1 (r₁ ^ 2) *
      (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) *
      σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2) := by
    have h_m : ∀ (A B : Finset ℕ) (f g : ℕ → ℕ), Disjoint A B →
        (∀ x ∈ A, x.Prime) → (∀ y ∈ B, y.Prime) →
        σ 1 (((∏ x ∈ A, x ^ f x) * (∏ y ∈ B, y ^ g y)) ^ 2) =
        σ 1 ((∏ x ∈ A, x ^ f x) ^ 2) * σ 1 ((∏ y ∈ B, y ^ g y) ^ 2) := fun A B f g hAB hAp hBp ↦ by
      rw [mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime ((mk_cop hAB hAp hBp).pow 2 2)
    have c_m2 : Nat.Coprime (q * r₁ * L.prod * s_rem * v₁ * w_rem) m₂ := by
      have cQ : Nat.Coprime (q * r₁) m₂ := by
        rw [← hQ0_prod]; exact mk_cop hd_QM hQ0_p hM2_p
      have cL : Nat.Coprime L.prod m₂ := by
        rw [← hSL_prod]; simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) hd_LM hSL_p hM2_p
      have cS : Nat.Coprime s_rem m₂ := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) hd_SM hSrem_p hM2_p
      have cV : Nat.Coprime v₁ m₂ := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) hd_VM hV1_p hM2_p
      have cW : Nat.Coprime w_rem m₂ := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) hd_WM hWrem_p hM2_p
      rw [show q * r₁ * L.prod * s_rem * v₁ * w_rem = (q * r₁) * L.prod * s_rem * v₁ * w_rem by ring]
      exact (((cQ.mul_left cL).mul_left cS).mul_left cV).mul_left cW
    have c_w : Nat.Coprime (q * r₁ * L.prod * s_rem * v₁) w_rem := by
      have cQ : Nat.Coprime (q * r₁) w_rem := by
        rw [← hQ0_prod]; simpa only [pow_one] using mk_cop (g := fun _ ↦ 1) hd_QW hQ0_p hWrem_p
      have cL : Nat.Coprime L.prod w_rem := by
        rw [← hSL_prod]; simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_LW hSL_p hWrem_p
      have cS : Nat.Coprime s_rem w_rem := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_SW hSrem_p hWrem_p
      have cV : Nat.Coprime v₁ w_rem := by
        simpa only [pow_one] using mk_cop (f := fun _ ↦ 1) (g := fun _ ↦ 1) hd_VW hV1_p hWrem_p
      rw [show q * r₁ * L.prod * s_rem * v₁ = (q * r₁) * L.prod * s_rem * v₁ by ring]
      exact ((cQ.mul_left cL).mul_left cS).mul_left cV
    have c_v : Nat.Coprime (q * r₁ * L.prod * s_rem) v₁ := by
      have cQ : Nat.Coprime (q * r₁) v₁ := by
        rw [← hQ0_prod]; simpa only [pow_one] using mk_cop (g := fun _ ↦ 1) hd_QV hQ0_p hV1_p
      rw [show q * r₁ * L.prod * s_rem = (q * r₁) * (L.prod * s_rem) by ring]
      exact cQ.mul_left hcop_Ls_v
    have c_s : Nat.Coprime (q * r₁ * L.prod) s_rem := by
      have cQ : Nat.Coprime (q * r₁) s_rem := by
        rw [← hQ0_prod]; simpa only [pow_one] using mk_cop (g := fun _ ↦ 1) hd_QS hQ0_p hSrem_p
      rw [show q * r₁ * L.prod = (q * r₁) * L.prod by ring]
      exact cQ.mul_left hcop_L_s
    have c_L : Nat.Coprime (q * r₁) L.prod := by
      rw [← hQ0_prod, ← hSL_prod]; simpa only [pow_one] using mk_cop (g := fun _ ↦ 1) hd_QL hQ0_p hSL_p
    have c_qr : Nat.Coprime q r₁ := (Nat.coprime_primes hq_p hr₁_p).mpr hr₁_neq.symm
    have _ := h_m
    rw [hm_eq, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (c_m2.pow 2 2),
      mul_pow, isMultiplicative_sigma.map_mul_of_coprime (c_w.pow 2 2),
      mul_pow, isMultiplicative_sigma.map_mul_of_coprime (c_v.pow 2 2),
      mul_pow, isMultiplicative_sigma.map_mul_of_coprime (c_s.pow 2 2),
      mul_pow, isMultiplicative_sigma.map_mul_of_coprime (c_L.pow 2 2),
      mul_pow, isMultiplicative_sigma.map_mul_of_coprime (c_qr.pow 2 2),
      sigma_list_prod_sq_c2c hM.hnodup (fun x hx ↦ Nat.prime_of_mem_primeFactors (hM.hval x hx).1)]
  have hidx_eq : P.index = k * σ 1 (r₁ ^ 2) * (L.map (fun x ↦ σ 1 (x ^ 2))).prod *
      σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) * σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2) := by
    refine Nat.eq_of_mul_eq_mul_left P.hp_prime.pos ?_
    rw [← hσm_eq, hσm_fac, sigma_one_prime_sq_c2c hq_p, hk]; ring
  have hr1sq_dvd : r₁ ^ 2 ∣ k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod *
      σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) * σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2) := by
    have hr1sq_idx : r₁ ^ 2 ∣ P.index :=
      ((hr₁_p.coprime_iff_not_dvd.mpr hr₁_nh).pow_left 2).dvd_of_dvd_mul_left
        (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr₁_mem) 2)
    have h1 : r₁ ^ 2 ∣ σ 1 (r₁ ^ 2) * (k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod *
        σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) * σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2)) := by
      have hid : σ 1 (r₁ ^ 2) * (k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod *
          σ 1 (s_rem ^ 2) * σ 1 (v₁ ^ 2) * σ 1 (w_rem ^ 2) * σ 1 (m₂ ^ 2)) = P.index := by
        rw [hidx_eq]; ring
      rwa [hid]
    exact ((coprime_prime_sigma_one_prime_pow hr₁_p 2).pow_left 2).dvd_of_dvd_mul_left h1
  have hm₂_pf_eq : m₂.primeFactors = M₂ := by
    ext x
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hxp, hdvd, _⟩
      obtain ⟨y, hyM, hxy⟩ := (hxp.prime.dvd_finsetProd_iff _).mp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hxp (hM2_p y hyM)).mp (hxp.dvd_of_dvd_pow hxy)]
    · intro hxM
      have hxp := hM2_p x hxM
      have hge2 := (Finset.mem_filter.mp hxM).2
      exact ⟨hxp, dvd_trans (dvd_pow_self x (by omega))
        (Finset.dvd_prod_of_mem (fun y ↦ y ^ P.m.factorization y) hxM), hm₂_pos.ne'⟩
  have hm₂_fac : ∀ x ∈ M₂, m₂.factorization x = P.m.factorization x := by
    intro x hxM
    dsimp only [m₂]
    rw [Nat.factorization_prod_apply fun y hy ↦ (pow_pos (hM2_p y hy).pos _).ne']
    have hsum : ∑ y ∈ M₂, (y ^ P.m.factorization y).factorization x =
        ∑ y ∈ M₂, if x = y then P.m.factorization y else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, (hM2_p y hy).factorization, Finsupp.single_apply]
      split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq]
    simp only [hxM, ↓reduceIte]
  refine ⟨⟨s_rem, v₁, w_rem, m₂, hs_pos, hv_pos, hw_pos, hm₂_pos,
    prod_primes_squarefree_c2c hSrem_p, hv_sf, prod_primes_squarefree_c2c hWrem_p,
    ?_, ?_, ?_, ?_, hm_eq, hv_dvd_m, hv2_dvd_h, hh_le, hn_main, hv_sigma_lt, hσs_lt, hσw_lt,
    hidx_eq, hr1sq_dvd⟩⟩
  · intro x hx
    rw [primeFactors_prod_primes_c2c hSrem_p] at hx
    have h1 := Finset.mem_filter.mp hx
    exact ⟨h1.1, h1.2.2.2.2, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  · intro x hx
    rw [primeFactors_prod_primes_c2c hV1_p] at hx
    have h1 := Finset.mem_filter.mp hx
    exact ⟨h1.1, h1.2.1, h1.2.2⟩
  · intro x hx
    rw [primeFactors_prod_primes_c2c hWrem_p] at hx
    have h1 := Finset.mem_filter.mp hx
    exact ⟨h1.1, h1.2.2.2.1, h1.2.2.2.2, h1.2.1, h1.2.2.1⟩
  · intro x hx
    rw [hm₂_pf_eq] at hx
    exact ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, hm₂_fac x hx⟩

/-- **[3-Way Unitary `V₁`-Absorbing Escape Lemma]**:
Given any set `S₀ ⊆ S₁ ∪ W₁` (`e_x = 1 ∧ ¬ (x^2 ∣ h)`), sets `B₀ = ∏ S₀`,
`d_B = B₀^2 / gcd(h, B₀^2)`, and extracts `x ∈ insert P.p S₀` and `z ∈ P.m.primeFactors`
(`z ∉ S₀`, `¬ (z^2 ∣ h ∧ e_z = 1)`) falling into one of three sharp outcomes:
1. `z ∈ M₂` (`2 ≤ e_z`): `54 * x < (P.m / radical P.m) ^ 4`, OR
2. `z ∈ S₁ \ S₀` (`e_z = 1, z ∥ h`): `x ∣ z^2 + z + 1`,
   `2 * (∏ y ∈ S₀.filter (· ∣ h), y) * z ≤ P.p + 1`, and `P.p ^ 2 * d_B * z < 2 * n`, OR
3. `z ∈ W₁ \ S₀` (`e_z = 1, ¬ (z ∣ h)`): `x ∣ z^2 + z + 1` and `P.p ^ 2 * d_B * z ^ 2 < 2 * n`. -/
theorem master_unitary_v1_escape_3way
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (S₀ : Finset ℕ)
    (hS₀ : ∀ x ∈ S₀, x ∈ P.m.primeFactors ∧ P.m.factorization x = 1 ∧
      ¬ (x ^ 2 ∣ P.s * P.v ^ 2)) :
    let h := P.s * P.v ^ 2
    let B₀ := ∏ x ∈ S₀, x
    let d_B := B₀ ^ 2 / Nat.gcd h (B₀ ^ 2)
    ∃ x ∈ insert P.p S₀, ∃ z ∈ P.m.primeFactors, z ∉ S₀ ∧
      (2 ≤ P.m.factorization z ∧ 54 * x < (P.m / radical P.m) ^ 4 ∨
       (P.m.factorization z = 1 ∧ (z ∣ h) ∧ ¬ (z ^ 2 ∣ h) ∧ x ∣ z ^ 2 + z + 1 ∧
         2 * (∏ y ∈ S₀.filter (· ∣ h), y) * z ≤ P.p + 1 ∧ P.p ^ 2 * d_B * z < 2 * n) ∨
       (P.m.factorization z = 1 ∧ ¬ (z ∣ h) ∧ x ∣ z ^ 2 + z + 1 ∧
         P.p ^ 2 * d_B * z ^ 2 < 2 * n)) := by
  classical
  intro h B₀ d_B
  have hm_pos : 0 < P.m := m_pos_oc P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hn1, hp1, hm2_eq, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  obtain ⟨⟨hcop_BA, hBA, _⟩, hdB_eq, ⟨x, hx_mem, z, hzA, hxz⟩, _, _⟩ :=
    master_unitary_v1_escape_bound hodd hperf P hα1 S₀ hS₀
  set V₁ := P.m.primeFactors.filter (fun y ↦ P.m.factorization y = 1 ∧ y ^ 2 ∣ h)
  set B := B₀ * (∏ y ∈ V₁, y)
  set A := P.m / B
  have hB_pos : 0 < B :=
    Nat.mul_pos (Finset.prod_pos fun y hy ↦ (Nat.prime_of_mem_primeFactors (hS₀ y hy).1).pos)
      (Finset.prod_pos fun y hy ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1).pos)
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hBA; exact hm0 hBA.symm
  have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hzA
  have hz_dvd_A : z ∣ A := Nat.dvd_of_mem_primeFactors hzA
  have hz_mem_m : z ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz_p, dvd_trans hz_dvd_A ⟨B, by rw [← hBA, mul_comm]⟩, hm0⟩
  have hz_not_B : ¬ (z ∣ B) := fun hzB ↦
    hz_p.not_dvd_one (hcop_BA.symm ▸ Nat.dvd_gcd hz_dvd_A hzB)
  have hz_not_S0 : z ∉ S₀ := fun hzS ↦
    hz_not_B (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hzS) _)
  have hz_not_V1 : z ∉ V₁ := fun hzV ↦
    hz_not_B (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hzV) _)
  have hz_ge1 : 1 ≤ P.m.factorization z :=
    (hz_p.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hz_mem_m)
  refine ⟨x, hx_mem, z, hz_mem_m, hz_not_S0, ?_⟩
  by_cases hz2 : 2 ≤ P.m.factorization z
  · exact Or.inl ⟨hz2, uniform_fiftyfour_lt_K_pow4_c2c hodd hperf P hz_mem_m hz2 hxz⟩
  · have hz1 : P.m.factorization z = 1 := by omega
    have hxz_quad : x ∣ z ^ 2 + z + 1 := by
      rwa [hz1, mul_one, sigma_one_prime_sq_c2c hz_p] at hxz
    have hz_sq_nh : ¬ (z ^ 2 ∣ h) := fun hz2h ↦
      hz_not_V1 (Finset.mem_filter.mpr ⟨hz_mem_m, hz1, hz2h⟩)
    -- Factor `A = z * A'` with `Nat.Coprime z A'`
    set A' := A / z
    have hA_eq : z * A' = A := Nat.mul_div_cancel' hz_dvd_A
    have hA'_pos : 0 < A' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hA_eq; omega
    have hcop_zA' : Nat.Coprime z A' := hz_p.coprime_iff_not_dvd.mpr fun ⟨w, hw⟩ ↦ by
      have hz2m : z ^ 2 ∣ P.m := ⟨B * w, by rw [← hBA, ← hA_eq, hw]; ring⟩
      have := (hz_p.pow_dvd_iff_le_factorization hm0).mp hz2m; omega
    -- Compute `h_B * d_B = B ^ 2` and `h_B * h_A = h`
    set h_B := Nat.gcd h (B ^ 2)
    set h_A := Nat.gcd h (A ^ 2)
    have hh_dvd : h ∣ B ^ 2 * A ^ 2 := by
      rw [← mul_pow, hBA, hm2_eq]; exact dvd_mul_right h P.index
    have hh_split : h_B * h_A = h :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (hcop_BA.pow 2 2)).mpr hh_dvd
    have hdB_B : B ^ 2 / h_B = d_B := hdB_eq
    have hB2_split : h_B * d_B = B ^ 2 := by
      rw [← hdB_B]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right h (B ^ 2))
    by_cases hzh : z ∣ h
    · right; left
      -- `2 * (∏ S₀_h) * z ≤ P.p + 1`
      set S₀_h := S₀.filter (· ∣ h)
      have hS0h_p : ∀ y ∈ S₀_h, y.Prime := fun y hy ↦
        Nat.prime_of_mem_primeFactors (hS₀ y (Finset.mem_filter.mp hy).1).1
      have hS0h_dvd : ∏ y ∈ S₀_h, y ∣ h :=
        finset_prod_dvd_of_primes_c2c fun y hy ↦ ⟨hS0h_p y hy, (Finset.mem_filter.mp hy).2⟩
      have hcop_S0h_z : Nat.Coprime (∏ y ∈ S₀_h, y) z :=
        Nat.Coprime.prod_left fun y hy ↦
          (Nat.coprime_primes (hS0h_p y hy) hz_p).mpr fun heq ↦
            hz_not_S0 (heq ▸ (Finset.mem_filter.mp hy).1)
      have hp1' : P.p + 1 = 2 * h := hp1
      have h2S0hz : 2 * (∏ y ∈ S₀_h, y) * z ≤ P.p + 1 := by
        have hle := Nat.le_of_dvd hh_pos (hcop_S0h_z.mul_dvd_of_dvd_of_dvd hS0h_dvd hzh)
        rw [hp1']; linarith
      -- `h_A ∣ z * A' ^ 2`, so `h_A ≤ z * A' ^ 2` ⇒ `P.p ^ 2 * d_B * z < 2 * n`
      have hhA_dvd : h_A ∣ z * A' ^ 2 := by
        have h1 : h_A ∣ z ^ 2 * A' ^ 2 := by
          rw [← mul_pow, hA_eq]; exact Nat.gcd_dvd_right h (A ^ 2)
        have hnot_sq : ¬ (z ^ 2 ∣ h_A) := fun hsq ↦ hz_sq_nh (dvd_trans hsq (Nat.gcd_dvd_left h (A ^ 2)))
        exact dvd_prime_mul_of_dvd_prime_sq_mul_c2c hz_p h1 hnot_sq
      have hP_pos : 0 < P.p := P.hp_prime.pos
      have hz_pos : 0 < z := hz_p.pos
      have hhA_le : h_A ≤ z * A' ^ 2 := Nat.le_of_dvd (by positivity) hhA_dvd
      have hbound : P.p ^ 2 * d_B * z < 2 * n := by
        have hdB_pos : 0 < d_B := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hB2_split; exact (pow_pos hB_pos 2).ne' hB2_split.symm
        calc P.p ^ 2 * d_B * z = P.p * (d_B * z) * P.p := by ring
          _ < P.p * (d_B * z) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * P.p * (d_B * z) * (h_B * h_A) := by rw [hp1', ← hh_split]; ring
          _ ≤ 2 * P.p * (d_B * z) * (h_B * (z * A' ^ 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left h_B hhA_le)
          _ = 2 * P.p * (h_B * d_B) * (z * A') ^ 2 := by ring
          _ = 2 * P.p * B ^ 2 * A ^ 2 := by rw [hB2_split, hA_eq]
          _ = 2 * (P.p * (B * A) ^ 2) := by ring
          _ = 2 * (P.p * P.m ^ 2) := by rw [hBA]
          _ = 2 * n := by rw [← hn1]
      exact ⟨hz1, hzh, hz_sq_nh, hxz_quad, h2S0hz, hbound⟩
    · right; right
      -- `¬ (z ∣ h)` ⇒ `h_A ∣ A' ^ 2`, so `h_A ≤ A' ^ 2` ⇒ `P.p ^ 2 * d_B * z ^ 2 < 2 * n`
      have hp1' : P.p + 1 = 2 * h := hp1
      have hhA_dvd : h_A ∣ A' ^ 2 := by
        have h1 : h_A ∣ z ^ 2 * A' ^ 2 := by
          rw [← mul_pow, hA_eq]; exact Nat.gcd_dvd_right h (A ^ 2)
        have hcop_hAz : Nat.Coprime h_A (z ^ 2) :=
          ((hz_p.coprime_iff_not_dvd.mpr fun hzd ↦ hzh (dvd_trans hzd (Nat.gcd_dvd_left h (A ^ 2)))).symm).pow_right 2
        exact hcop_hAz.dvd_of_dvd_mul_left h1
      have hP_pos : 0 < P.p := P.hp_prime.pos
      have hz_pos : 0 < z := hz_p.pos
      have hhA_le : h_A ≤ A' ^ 2 := Nat.le_of_dvd (pow_pos hA'_pos 2) hhA_dvd
      have hbound : P.p ^ 2 * d_B * z ^ 2 < 2 * n := by
        have hdB_pos : 0 < d_B := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hB2_split; exact (pow_pos hB_pos 2).ne' hB2_split.symm
        calc P.p ^ 2 * d_B * z ^ 2 = P.p * (d_B * z ^ 2) * P.p := by ring
          _ < P.p * (d_B * z ^ 2) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (by positivity)
          _ = 2 * P.p * (d_B * z ^ 2) * (h_B * h_A) := by rw [hp1', ← hh_split]; ring
          _ ≤ 2 * P.p * (d_B * z ^ 2) * (h_B * A' ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left h_B hhA_le)
          _ = 2 * P.p * (h_B * d_B) * (z * A') ^ 2 := by ring
          _ = 2 * P.p * B ^ 2 * A ^ 2 := by rw [hB2_split, hA_eq]
          _ = 2 * (P.p * (B * A) ^ 2) := by ring
          _ = 2 * (P.p * P.m ^ 2) := by rw [hBA]
          _ = 2 * n := by rw [← hn1]
      exact ⟨hz1, hzh, hxz_quad, hbound⟩

/-! #### Reusable `C2-C` `EXFALSO` Kills & `S6`/`S7` Splitting Helpers -/

/-- **[Exit 6 `EXFALSO` (`u ^ 2 ∣ h` exit of `y_last`)]**: -/
theorem c2c_exit6_exfalso {n r₂ u : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    {L : List ℕ} (hM : IsMaximalPhi3Chain P r₂ L)
    (hu_mem : u ∈ P.m.primeFactors) (hu3 : u ≠ 3)
    (hlast_u : L.getLast hM.hne ∣ u ^ 2 + u + 1) (hu_sq_h : u ^ 2 ∣ P.s * P.v ^ 2) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc hodd P hu_mem
  have hu5 : 5 ≤ u := by have := hu_p.two_le; have := Nat.odd_iff.mp hu_odd; omega
  have hL_pr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3 := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1,
     odd_of_mem_m_primeFactors_oc hodd P (hM.hval x hx).1, (hM.hval x hx).2.1⟩
  have hplast_val := hM.hval _ (List.getLast_mem hM.hne)
  have hplast_p : (L.getLast hM.hne).Prime := Nat.prime_of_mem_primeFactors hplast_val.1
  have hlast_mod3 : (L.getLast hM.hne) % 3 = 1 :=
    prime_mod3_eq_one_of_dvd_quad_c2c hplast_p hplast_val.2.1 hlast_u
  have hIB : 2 ^ (L.length - 1) * r₂ ^ 2 ≤ L.prod * L.getLast hM.hne := by
    have := phi3ChainC2C_inv_IB hM.hchain hM.hne hL_pr hlast_mod3; rwa [hM.hhead] at this
  have hP_dvd_h : L.prod ∣ P.s * P.v ^ 2 :=
    list_prod_dvd_of_nodup_primes_c2c hM.hnodup fun x hx ↦ ⟨(hL_pr x hx).1, (hM.hval x hx).2.2.2.1⟩
  have hP_pos : 0 < L.prod := list_prod_pos_c2c fun x hx ↦ (hL_pr x hx).1.pos
  have hcop_P_u : Nat.Coprime L.prod u := (list_coprime_prod_c2c fun x hx ↦
    (Nat.coprime_primes hu_p (hL_pr x hx).1).mpr fun h ↦ (hM.hval x hx).2.2.2.2 (h ▸ hu_sq_h)).symm
  have h2Pu2 : 2 * L.prod * u ^ 2 ≤ P.p + 1 := by
    have := Nat.le_of_dvd hh_pos ((hcop_P_u.pow_right 2).mul_dvd_of_dvd_of_dvd hP_dvd_h hu_sq_h)
    linarith
  have hp1_le : 101 * (P.p + 1) ≤ 102 * P.p := by omega
  have h2last_3u2 : 2 * L.getLast hM.hne < 3 * u ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hlast_u))
      (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)
  by_cases hlen2 : 2 ≤ L.length
  · have h2r2 : 2 * r₂ ^ 2 ≤ L.prod * L.getLast hM.hne := by
      have h2pow : 2 ≤ 2 ^ (L.length - 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (L.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans (Nat.mul_le_mul_right _ h2pow) hIB
    have h8r2 : 8 * r₂ ^ 2 < 3 * (P.p + 1) := by
      calc 8 * r₂ ^ 2 = 4 * (2 * r₂ ^ 2) := by ring
        _ ≤ 4 * (L.prod * L.getLast hM.hne) := Nat.mul_le_mul_left 4 h2r2
        _ = 2 * L.prod * (2 * L.getLast hM.hne) := by ring
        _ < 2 * L.prod * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2last_3u2 (by positivity)
        _ = 3 * (2 * L.prod * u ^ 2) := by ring
        _ ≤ 3 * (P.p + 1) := Nat.mul_le_mul_left 3 h2Pu2
    have hcontra : (8 * 361 * 101) * P.p < (3 * 508 * 102) * P.p := by
      calc (8 * 361 * 101) * P.p = 8 * 101 * (361 * P.p) := by ring
        _ < 8 * 101 * (508 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h361p_508r2 (by positivity)
        _ = 508 * 101 * (8 * r₂ ^ 2) := by ring
        _ < 508 * 101 * (3 * (P.p + 1)) := Nat.mul_lt_mul_of_pos_left h8r2 (by positivity)
        _ = 3 * 508 * (101 * (P.p + 1)) := by ring
        _ ≤ 3 * 508 * (102 * P.p) := Nat.mul_le_mul_left _ hp1_le
        _ = (3 * 508 * 102) * P.p := by ring
    have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc
  · have hL1 : L = [r₂] := by
      cases hL : L with
      | nil => exact absurd hL hM.hne
      | cons a t =>
        cases t with
        | nil => have := hM.hhead; simp only [hL, List.head_cons] at this; rw [this]
        | cons _ _ => simp only [hL, List.length_cons] at hlen2; omega
    have hP_eq : L.prod = r₂ := by rw [hL1]; simp
    have hlast_eq : L.getLast hM.hne = r₂ := by subst hL1; rfl
    have h25r2_31u2 : 25 * r₂ ≤ 31 * u ^ 2 := by
      have hle : r₂ ≤ u ^ 2 + u + 1 := by rw [← hlast_eq]; exact Nat.le_of_dvd (by omega) hlast_u
      have hid : 25 * (u ^ 2 + u + 1) + (u - 5) * (6 * u + 5) = 31 * u ^ 2 := by zify [hu5]; ring
      omega
    have h50r2 : 50 * r₂ ^ 2 ≤ 31 * (P.p + 1) := by
      calc 50 * r₂ ^ 2 = 2 * r₂ * (25 * r₂) := by ring
        _ ≤ 2 * r₂ * (31 * u ^ 2) := Nat.mul_le_mul_left _ h25r2_31u2
        _ = 31 * (2 * L.prod * u ^ 2) := by rw [hP_eq]; ring
        _ ≤ 31 * (P.p + 1) := Nat.mul_le_mul_left 31 h2Pu2
    have hcontra : (50 * 361 * 101) * P.p < (31 * 508 * 102) * P.p := by
      calc (50 * 361 * 101) * P.p = 50 * 101 * (361 * P.p) := by ring
        _ < 50 * 101 * (508 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h361p_508r2 (by positivity)
        _ = 508 * 101 * (50 * r₂ ^ 2) := by ring
        _ ≤ 508 * 101 * (31 * (P.p + 1)) := Nat.mul_le_mul_left _ h50r2
        _ = 31 * 508 * (101 * (P.p + 1)) := by ring
        _ ≤ 31 * 508 * (102 * P.p) := Nat.mul_le_mul_left _ hp1_le
        _ = (31 * 508 * 102) * P.p := by ring
    have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc

/-- **[Exit 7a `EXFALSO` (Non-root cycle `L = L₁ ++ u :: L₂` with `L₁ ≠ []`)]**: -/
theorem c2c_exit7a_exfalso {n r₂ u : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    {L L₁ L₂ : List ℕ} (hM : IsMaximalPhi3Chain P r₂ L)
    (hL_split : L = L₁ ++ u :: L₂) (hL₁_ne : L₁ ≠ []) (hL₂_ne : L₂ ≠ [])
    (hlast_u : L.getLast hM.hne ∣ u ^ 2 + u + 1) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hL_pr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3 := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1,
     odd_of_mem_m_primeFactors_oc hodd P (hM.hval x hx).1, (hM.hval x hx).2.1⟩
  have hP_dvd_h : L.prod ∣ P.s * P.v ^ 2 :=
    list_prod_dvd_of_nodup_primes_c2c hM.hnodup fun x hx ↦ ⟨(hL_pr x hx).1, (hM.hval x hx).2.2.2.1⟩
  have h2P_le : 2 * L.prod ≤ P.p + 1 := by have := Nat.le_of_dvd hh_pos hP_dvd_h; linarith
  have hplast_val := hM.hval _ (List.getLast_mem hM.hne)
  have hplast_p : (L.getLast hM.hne).Prime := Nat.prime_of_mem_primeFactors hplast_val.1
  have hlast_mod3 : (L.getLast hM.hne) % 3 = 1 :=
    prime_mod3_eq_one_of_dvd_quad_c2c hplast_p hplast_val.2.1 hlast_u
  have hall_mod3 := phi3ChainC2C_all_mod3_eq_one hM.hchain hM.hne
    (fun x hx ↦ ⟨(hL_pr x hx).1, (hL_pr x hx).2.2⟩) hlast_mod3
  have hchain_sp := phi3ChainC2C_split (hL_split ▸ hM.hchain)
  set a : ℕ := L₁.getLast hL₁_ne
  have ha_dvd_u2 : a ∣ u ^ 2 + u + 1 := hchain_sp.2.2 hL₁_ne
  have hL₁_sub : ∀ x ∈ L₁, x ∈ L := fun x hx ↦ hL_split ▸ List.mem_append_left _ hx
  have huL₂_sub : ∀ x ∈ u :: L₂, x ∈ L := fun x hx ↦ hL_split ▸ List.mem_append_right _ hx
  have ha_in_L₁ : a ∈ L₁ := List.getLast_mem hL₁_ne
  have ha_pr := hL_pr a (hL₁_sub a ha_in_L₁)
  have hu_in_L : u ∈ L := huL₂_sub u (List.mem_cons_self ..)
  have hu_pr := hL_pr u hu_in_L
  have hplast_eq_uL₂ : L.getLast hM.hne = (u :: L₂).getLast (List.cons_ne_nil u L₂) := by
    simp only [hL_split, List.getLast_append_of_ne_nil _ (List.cons_ne_nil u L₂)]
  have hplast_in_L₂ : L.getLast hM.hne ∈ L₂ := by
    rw [hplast_eq_uL₂, List.getLast_cons hL₂_ne]; exact List.getLast_mem hL₂_ne
  have ha_ne_last : a ≠ L.getLast hM.hne := by
    have hnd := hL_split ▸ hM.hnodup
    rw [List.nodup_append] at hnd
    exact hnd.2.2 a ha_in_L₁ (L.getLast hM.hne) (List.mem_cons_of_mem u hplast_in_L₂)
  have h2alast_u2 : 2 * a * L.getLast hM.hne < u ^ 2 := by
    have hcop_al : Nat.Coprime a (L.getLast hM.hne) := (Nat.coprime_primes ha_pr.1 hplast_p).mpr ha_ne_last
    have hcop3_a : Nat.Coprime 3 a := (Nat.coprime_primes Nat.prime_three ha_pr.1).mpr ha_pr.2.2.symm
    have hcop3_l : Nat.Coprime 3 (L.getLast hM.hne) :=
      (Nat.coprime_primes Nat.prime_three hplast_p).mpr hplast_val.2.1.symm
    have hd : a * L.getLast hM.hne ∣ u ^ 2 + u + 1 := hcop_al.mul_dvd_of_dvd_of_dvd ha_dvd_u2 hlast_u
    have h := two_mul_lt_sq_of_mod3_c2c hu_pr.1 hu_pr.2.1 (hall_mod3 u hu_in_L) hd
      (hcop3_a.mul_right hcop3_l)
    linarith
  have hL₁_head : L₁.head hL₁_ne = r₂ := by
    rw [← hM.hhead]; simp only [hL_split, List.head_append_of_ne_nil hL₁_ne]
  have hIB1 : r₂ ^ 2 ≤ L₁.prod * a := by
    have h := phi3ChainC2C_inv_IB hchain_sp.1 hL₁_ne (fun x hx ↦ hL_pr x (hL₁_sub x hx))
      (hall_mod3 a (hL₁_sub a ha_in_L₁))
    rw [hL₁_head] at h
    exact le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)) h
  have hIB2 : 2 * u ≤ L₂.prod * L.getLast hM.hne := by
    have h := phi3ChainC2C_inv_IB_tail hchain_sp.2.1 (fun x hx ↦ hL_pr x (huL₂_sub x hx))
      (by rwa [← hplast_eq_uL₂])
    rw [← hplast_eq_uL₂] at h
    have h2pow : 2 ≤ 2 ^ L₂.length := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ L₂.length := Nat.pow_le_pow_right (by decide) (List.length_pos_of_ne_nil hL₂_ne)
    exact le_trans (Nat.mul_le_mul_right u h2pow) h
  have hP_eq : L.prod = L₁.prod * u * L₂.prod := by
    rw [hL_split, List.prod_append, List.prod_cons]; ring
  have hL1L2_pos : 0 < L₁.prod * L₂.prod :=
    Nat.mul_pos (list_prod_pos_c2c fun x hx ↦ (hL_pr x (hL₁_sub x hx)).1.pos)
      (list_prod_pos_c2c fun x hx ↦ (hL_pr x (huL₂_sub x (List.mem_cons_of_mem u hx))).1.pos)
  have h4r2_lt_P : 4 * r₂ ^ 2 < L.prod := by
    refine Nat.lt_of_mul_lt_mul_right (a := u) ?_
    calc 4 * r₂ ^ 2 * u = 2 * (r₂ ^ 2 * (2 * u)) := by ring
      _ ≤ 2 * ((L₁.prod * a) * (L₂.prod * L.getLast hM.hne)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hIB1 hIB2)
      _ = (L₁.prod * L₂.prod) * (2 * a * L.getLast hM.hne) := by ring
      _ < (L₁.prod * L₂.prod) * u ^ 2 := Nat.mul_lt_mul_of_pos_left h2alast_u2 hL1L2_pos
      _ = (L₁.prod * u * L₂.prod) * u := by ring
      _ = L.prod * u := by rw [← hP_eq]
  have h8r2 : 8 * r₂ ^ 2 < P.p + 1 := by linarith
  have hp1_le : 101 * (P.p + 1) ≤ 102 * P.p := by omega
  have hcontra : (8 * 361 * 101) * P.p < (508 * 102) * P.p := by
    calc (8 * 361 * 101) * P.p = 8 * 101 * (361 * P.p) := by ring
      _ < 8 * 101 * (508 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h361p_508r2 (by positivity)
      _ = 508 * 101 * (8 * r₂ ^ 2) := by ring
      _ < 508 * 101 * (P.p + 1) := Nat.mul_lt_mul_of_pos_left h8r2 (by positivity)
      _ = 508 * (101 * (P.p + 1)) := by ring
      _ ≤ 508 * (102 * P.p) := Nat.mul_le_mul_left 508 hp1_le
      _ = (508 * 102) * P.p := by ring
  have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc

/-- **[Exit 7a (`|L| = 1`) `EXFALSO` (`¬ (r₂ ∣ r₂^2 + r₂ + 1)`)]**: -/
theorem c2c_exit7a_len1_exfalso {r₂ : ℕ} (hr₂ : r₂.Prime)
    (h : r₂ ∣ r₂ ^ 2 + r₂ + 1) : False := by
  have h1 : r₂ ∣ r₂ * (r₂ + 1) + 1 := by simpa only [show r₂ * (r₂ + 1) + 1 = r₂ ^ 2 + r₂ + 1 by ring] using h
  exact hr₂.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right r₂ (r₂ + 1))).mp h1)

/-- **[`S7` `EXFALSO` (`¬ (r₁^2 ∣ σ(v₁^2))`)]**: direct wrapper around `c2_r1_sq_ndvd_sigma_v1_sq`. -/
theorem c2c_S7_exfalso {n q r₁ r₂ v₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq : q.Prime) (hq_odd : Odd q) (hp_dvd : P.p ∣ q ^ 2 + q + 1)
    (hr₁ : r₁.Prime) (hr₁_odd : Odd r₁) (hr₂ : r₂.Prime) (hr₂_odd : Odd r₂) (hlt : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2)
    (hv₁_sf : Squarefree v₁) (hv₁_dvd : v₁ ∣ P.m) (hv₁_h : v₁ ^ 2 ∣ P.s * P.v ^ 2) :
    ¬ (r₁ ^ 2 ∣ σ 1 (v₁ ^ 2)) :=
  c2_r1_sq_ndvd_sigma_v1_sq hodd hperf P hα1 hq hq_odd hp_dvd hr₁ hr₁_odd hr₂ hr₂_odd hlt
    hd1 hd2 hr₂_h hv₁_sf hv₁_dvd hv₁_h

/-- **[`S4a @ E7b` (`|L| ≥ 3`) `EXFALSO`]**:
When `|L| ≥ 3`, `y_last ∣ r₂^2 + r₂ + 1`, and `∃ x ∈ L.tail, r₁ ∣ x^2 + x + 1`,
the `S4a` super-invariant `4 * r₁ * r₂^2 < P_L * y_last` combined with `r₂ * y₁ * y_last ≤ P_L`
and `2 * r₂ < y₁^2` forces `512 * r₁^2 * r₂^7 < (P.p + 1)^4`, contradiction! -/
theorem c2c_S4a_E7b_len3_exfalso {n q r₁ r₂ y₁ y₂ : ℕ} {rest : List ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp101 : 101 ≤ P.p)
    (h361 : 361 * P.p ≤ 127 * q ^ 2) (h361p_508r2 : 361 * P.p < 508 * r₂ ^ 2)
    (h121q_133r1 : 121 * q ≤ 133 * r₁ ^ 2)
    (hr₁_p : r₁.Prime) (hr₁_ne3 : r₁ ≠ 3) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2))
    (hM : IsMaximalPhi3Chain P r₂ (r₂ :: y₁ :: y₂ :: rest))
    (hlast_r2 : (r₂ :: y₁ :: y₂ :: rest).getLast hM.hne ∣ r₂ ^ 2 + r₂ + 1)
    (hx : ∃ x ∈ y₁ :: y₂ :: rest, r₁ ∣ x ^ 2 + x + 1) : False := by
  obtain ⟨_, hp1, _, _⟩ := alpha_one_basic_eqs_oc P hα1
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  set L := r₂ :: y₁ :: y₂ :: rest
  set p_last := L.getLast hM.hne
  have hL_pr : ∀ z ∈ L, z.Prime ∧ Odd z ∧ z ≠ 3 := fun z hz ↦
    ⟨Nat.prime_of_mem_primeFactors (hM.hval z hz).1,
     odd_of_mem_m_primeFactors_oc hodd P (hM.hval z hz).1, (hM.hval z hz).2.1⟩
  have hP_dvd_h : L.prod ∣ P.s * P.v ^ 2 :=
    list_prod_dvd_of_nodup_primes_c2c hM.hnodup fun z hz ↦ ⟨(hL_pr z hz).1, (hM.hval z hz).2.2.2.1⟩
  have h2P_le : 2 * L.prod ≤ P.p + 1 := by have := Nat.le_of_dvd hh_pos hP_dvd_h; linarith
  have hplast_val := hM.hval p_last (List.getLast_mem hM.hne)
  have hplast_p : p_last.Prime := Nat.prime_of_mem_primeFactors hplast_val.1
  have hlast_mod3 : p_last % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hplast_p hplast_val.2.1 hlast_r2
  have hall_mod3 := phi3ChainC2C_all_mod3_eq_one hM.hchain hM.hne
    (fun z hz ↦ ⟨(hL_pr z hz).1, (hL_pr z hz).2.2⟩) hlast_mod3
  have hr₂_pr := hL_pr r₂ (List.mem_cons_self ..)
  have hy₁_pr := hL_pr y₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hr₂_dvd_y1 : r₂ ∣ y₁ ^ 2 + y₁ + 1 := by
    have hch : Phi3ChainC2C (r₂ :: y₁ :: y₂ :: rest) := hM.hchain
    cases hch with | cons h _ => exact h
  have h2r2_y1sq : 2 * r₂ < y₁ ^ 2 :=
    two_mul_lt_sq_of_mod3_c2c hy₁_pr.1 hy₁_pr.2.1
      (hall_mod3 y₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hr₂_dvd_y1
      ((Nat.coprime_primes Nat.prime_three hr₂_pr.1).mpr hr₂_pr.2.2.symm)
  obtain ⟨x, hx_mem, hr₁_x⟩ := hx
  have hr₁_notin : r₁ ∉ L := fun h ↦ hr₁_nh (hM.hval r₁ h).2.2.2.1
  have hsup := phi3ChainC2C_super_inv_B hM.hchain hL_pr hlast_mod3 hr₁_p hr₁_ne3 hr₁_notin hx_mem hr₁_x
  have h4r1r2 : 4 * r₁ * r₂ ^ 2 < L.prod * p_last := by
    have h2pow : 4 ≤ 2 ^ (y₁ :: y₂ :: rest).length := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (y₁ :: y₂ :: rest).length := Nat.pow_le_pow_right (by decide) (by simp)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2pow)) hsup
  have hr2y1last_le : r₂ * y₁ * p_last ≤ L.prod := by
    have hlast_in : p_last ∈ y₂ :: rest := by
      have h : p_last = (y₂ :: rest).getLast (List.cons_ne_nil y₂ rest) := by
        simp only [p_last, L, List.getLast_cons (List.cons_ne_nil y₂ rest),
          List.getLast_cons (List.cons_ne_nil y₁ (y₂ :: rest))]
      rw [h]; exact List.getLast_mem _
    have hle : p_last ≤ (y₂ :: rest).prod :=
      Nat.le_of_dvd
        (list_prod_pos_c2c fun z hz ↦ (hL_pr z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).1.pos)
        (List.dvd_prod hlast_in)
    change r₂ * y₁ * p_last ≤ (r₂ :: y₁ :: y₂ :: rest).prod
    rw [List.prod_cons, List.prod_cons, mul_assoc]
    exact Nat.mul_le_mul_left r₂ (Nat.mul_le_mul_left y₁ hle)
  have hP2_gt : 4 * r₁ * r₂ ^ 3 * y₁ < L.prod ^ 2 := by
    calc 4 * r₁ * r₂ ^ 3 * y₁ = (r₂ * y₁) * (4 * r₁ * r₂ ^ 2) := by ring
      _ < (r₂ * y₁) * (L.prod * p_last) := Nat.mul_lt_mul_of_pos_left h4r1r2 (Nat.mul_pos hr₂_pr.1.pos hy₁_pr.1.pos)
      _ = (r₂ * y₁ * p_last) * L.prod := by ring
      _ ≤ L.prod * L.prod := Nat.mul_le_mul_right L.prod hr2y1last_le
      _ = L.prod ^ 2 := by ring
  have hP4_gt : 32 * r₁ ^ 2 * r₂ ^ 7 < L.prod ^ 4 := by
    have hsq := Nat.pow_lt_pow_left hP2_gt (by decide : 2 ≠ 0)
    have hR1pos := hr₁_p.pos; have hR2pos := hr₂_pr.1.pos
    calc 32 * r₁ ^ 2 * r₂ ^ 7 = 16 * r₁ ^ 2 * r₂ ^ 6 * (2 * r₂) := by ring
      _ < 16 * r₁ ^ 2 * r₂ ^ 6 * y₁ ^ 2 := Nat.mul_lt_mul_of_pos_left h2r2_y1sq (by positivity)
      _ = (4 * r₁ * r₂ ^ 3 * y₁) ^ 2 := by ring
      _ < (L.prod ^ 2) ^ 2 := hsq
      _ = L.prod ^ 4 := by ring
  have h512 : 512 * r₁ ^ 2 * r₂ ^ 7 < (P.p + 1) ^ 4 := by
    calc 512 * r₁ ^ 2 * r₂ ^ 7 = 16 * (32 * r₁ ^ 2 * r₂ ^ 7) := by ring
      _ < 16 * L.prod ^ 4 := Nat.mul_lt_mul_of_pos_left hP4_gt (by decide)
      _ = (2 * L.prod) ^ 4 := by ring
      _ ≤ (P.p + 1) ^ 4 := Nat.pow_le_pow_left h2P_le 4
  have hp1_le : 101 * (P.p + 1) ≤ 102 * P.p := by omega
  have hq_pos : 0 < q := by
    by_contra h0; have : q = 0 := by omega
    rw [this] at h361; omega
  have hR1pos := hr₁_p.pos; have hR2pos := hr₂_pr.1.pos
  have hcontra : (512 ^ 2 * 121 ^ 2 * 361 ^ 8 * 101 ^ 8) * P.p ^ 8 <
      (133 ^ 2 * 127 * 508 ^ 7 * 102 ^ 8) * P.p ^ 8 := by
    have hsq := Nat.pow_lt_pow_left h512 (by decide : 2 ≠ 0)
    have h7 := Nat.pow_lt_pow_left h361p_508r2 (by decide : 7 ≠ 0)
    have hq2 := Nat.pow_le_pow_left h121q_133r1 2
    have h8 := Nat.pow_le_pow_left hp1_le 8
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ 2 * r₁ ^ 4 * r₂ ^ 14) ?_
    calc (q ^ 2 * r₁ ^ 4 * r₂ ^ 14) * ((512 ^ 2 * 121 ^ 2 * 361 ^ 8 * 101 ^ 8) * P.p ^ 8)
        = 101 ^ 8 * (361 * P.p) * (121 * q) ^ 2 * ((361 * P.p) ^ 7 * (512 * r₁ ^ 2 * r₂ ^ 7) ^ 2) := by ring
      _ ≤ 101 ^ 8 * (127 * q ^ 2) * (133 * r₁ ^ 2) ^ 2 * ((361 * P.p) ^ 7 * (512 * r₁ ^ 2 * r₂ ^ 7) ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h361) hq2)
      _ < 101 ^ 8 * (127 * q ^ 2) * (133 * r₁ ^ 2) ^ 2 * ((508 * r₂ ^ 2) ^ 7 * ((P.p + 1) ^ 4) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 hsq) (by positivity)
      _ = q ^ 2 * r₁ ^ 4 * r₂ ^ 14 * (133 ^ 2 * 127 * 508 ^ 7 * (101 * (P.p + 1)) ^ 8) := by ring
      _ ≤ q ^ 2 * r₁ ^ 4 * r₂ ^ 14 * (133 ^ 2 * 127 * 508 ^ 7 * (102 * P.p) ^ 8) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h8)
      _ = (q ^ 2 * r₁ ^ 4 * r₂ ^ 14) * ((133 ^ 2 * 127 * 508 ^ 7 * 102 ^ 8) * P.p ^ 8) := by ring
  have hltc := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at hltc

/-- **[Twin-Root `S6 + S7` Split]**:
For distinct odd primes `y₀, v` both having `r₁ ∣ y₀^2 + y₀ + 1` and `r₁ ∣ v^2 + v + 1`,
we always have `r₁ < 2 * y₀ ∨ r₁ < 2 * v`. -/
theorem c2c_twin_root_s6_s7_split {r₁ y₀ v : ℕ} (hr₁ : r₁.Prime)
    (hy₀_odd : Odd y₀) (hv_odd : Odd v) (hne : y₀ ≠ v)
    (hd1 : r₁ ∣ y₀ ^ 2 + y₀ + 1) (hd2 : r₁ ∣ v ^ 2 + v + 1) :
    r₁ < 2 * y₀ ∨ r₁ < 2 * v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (prime_dvd_quad_pair_bounds_c2c hr₁ hy₀_odd hv_odd hlt hd1 hd2).2
  · exact Or.inl (prime_dvd_quad_pair_bounds_c2c hr₁ hv_odd hy₀_odd hgt hd2 hd1).2

/-- **[Single `S6` (`r₁ ∣ σ(s_rem^2)`) ⇒ `R3a` (`p ≤ 17 * s_rem^7`) + `2 * r₁ < 3 * s_rem^2`]**: -/
theorem c2c_s6_single_r3a {n p q r₁ s_rem k a₁ : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp_eq : p = P.p)
    (hq19 : 19 ≤ q) (hr1_17 : 17 ≤ r₁) (hk3 : 3 ≤ k)
    (hr₁_p : r₁.Prime) (hk : q ^ 2 + q + 1 = k * p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hs_sf : Squarefree s_rem)
    (hs_pf : ∀ x ∈ s_rem.primeFactors, x ∈ P.m.primeFactors ∧ (x ∣ P.s * P.v ^ 2))
    (hr₁_srem : r₁ ∣ σ 1 (s_rem ^ 2)) :
    ∃ y₀ ∈ s_rem.primeFactors, r₁ ∣ y₀ ^ 2 + y₀ + 1 ∧ p ≤ 17 * y₀ ^ 7 ∧
      p ≤ 17 * s_rem ^ 7 ∧ 2 * r₁ < 3 * y₀ ^ 2 ∧ 2 * r₁ < 3 * s_rem ^ 2 := by
  have hs0 : s_rem ≠ 0 := hs_sf.ne_zero
  have hσ_eq : σ 1 (s_rem ^ 2) = ∏ x ∈ s_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hs0), Nat.primeFactors_pow s_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : s_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hs0).mp hs_sf x
    have hge1 : 1 ≤ s_rem.factorization x :=
      (hxp.dvd_iff_one_le_factorization hs0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : s_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσ_eq] at hr₁_srem
  obtain ⟨y₀, hy₀_mem, hr₁_y₀⟩ := prime_dvd_finset_prod_c2c _ _ hr₁_p hr₁_srem
  have hy₀_p : y₀.Prime := Nat.prime_of_mem_primeFactors hy₀_mem
  have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc hodd P (hs_pf y₀ hy₀_mem).1
  have hy₀_le : y₀ ≤ s_rem := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) (Nat.dvd_of_mem_primeFactors hy₀_mem)
  have hy₀_ge5 : 5 ≤ y₀ := by
    have h2 := hy₀_p.two_le; have hmod := Nat.odd_iff.mp hy₀_odd
    by_contra hlt5; have hy3 : y₀ = 3 := by omega
    have h13 : r₁ ∣ 13 := by simpa [hy3] using hr₁_y₀
    have := Nat.le_of_dvd (by decide) h13; omega
  obtain ⟨c₀, hc₀⟩ := hr₁_y₀
  have hc₀1 : 1 ≤ c₀ := by
    by_contra h0; have : c₀ = 0 := by omega
    rw [this, mul_zero] at hc₀; omega
  have ha1_1 : 1 ≤ a₁ := by
    by_contra h0; have : a₁ = 0 := by omega
    rw [this, zero_mul] at ha1; omega
  have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
  have hy₀_p1 : y₀ ∣ p + 1 := by
    rw [hp_eq, hp1]; exact dvd_mul_of_dvd_right (hs_pf y₀ hy₀_mem).2 2
  have hr3a : p ≤ 17 * y₀ ^ 7 :=
    depth2_resultant_R3a_r11 hq19 (by omega) hy₀_ge5 hk3 ha1_1 hc₀1 hk ha1 (by rw [mul_comm]; exact hc₀) hy₀_p1
  have h2r1_y : 2 * r₁ < 3 * y₀ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨c₀, hc₀⟩))
      (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
  exact ⟨y₀, hy₀_mem, ⟨c₀, hc₀⟩, hr3a,
    le_trans hr3a (Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hy₀_le 7)),
    h2r1_y, lt_of_lt_of_le h2r1_y (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hy₀_le 2))⟩

/-- **[Square `S6` (`r₁^2 ∣ σ(s_rem^2)`) Split + `R3b`/`R3a`]**:
Splits `r₁^2 ∣ σ(s_rem^2)` into either a single prime `y₀ ∣ s_rem` with `r₁^2 ∣ y₀^2 + y₀ + 1`
(giving `p^2 ≤ 12 * y₀^7` and `3 * r₁^2 ≤ y₀^2 + y₀ + 1`, hence `r₁ < y₀`) OR two distinct primes
`y₀, y₀' ∣ s_rem` with `r₁ ∣ y₀^2+y₀+1, y₀'^2+y₀'+1` (giving `p^2 ≤ 289 * s_rem^7` and
`2 * r₁^3 < 3 * s_rem^2`, i.e., `r₁^2 < s_rem^2` and `s_rem ≥ r₁^{3/2}`). -/
theorem c2c_s6_sq_split {n q r₁ s_rem k a₁ : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq19 : 19 ≤ q) (hr1_17 : 17 ≤ r₁) (hk3 : 3 ≤ k)
    (hr₁_p : r₁.Prime) (hk : q ^ 2 + q + 1 = k * P.p) (ha1 : r₁ ^ 2 + r₁ + 1 = a₁ * q)
    (hs_sf : Squarefree s_rem)
    (hs_pf : ∀ x ∈ s_rem.primeFactors, x ∈ P.m.primeFactors ∧ (x ∣ P.s * P.v ^ 2))
    (hr₁sq_srem : r₁ ^ 2 ∣ σ 1 (s_rem ^ 2)) :
    (P.p ^ 2 ≤ 289 * s_rem ^ 7 ∧ r₁ ^ 2 < 2 * s_rem ^ 2) ∧
    ((∃ y₀ ∈ s_rem.primeFactors, r₁ ^ 2 ∣ y₀ ^ 2 + y₀ + 1 ∧
        P.p ^ 2 ≤ 12 * y₀ ^ 7 ∧ 2 * r₁ ^ 2 < y₀ ^ 2) ∨
     (∃ y₀ ∈ s_rem.primeFactors, ∃ y₁ ∈ s_rem.primeFactors, y₀ ≠ y₁ ∧
        y₀ * y₁ ∣ s_rem ∧ r₁ ∣ y₀ ^ 2 + y₀ + 1 ∧ r₁ ∣ y₁ ^ 2 + y₁ + 1 ∧
        2 * r₁ ^ 3 < 12 * s_rem ^ 2)) := by
  have hs0 : s_rem ≠ 0 := hs_sf.ne_zero
  have hs_pos : 0 < s_rem := Nat.pos_of_ne_zero hs0
  have hσ_eq : σ 1 (s_rem ^ 2) = ∏ x ∈ s_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hs0), Nat.primeFactors_pow s_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : s_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hs0).mp hs_sf x
    have hge1 : 1 ≤ s_rem.factorization x :=
      (hxp.dvd_iff_one_le_factorization hs0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : s_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  have ha1_1 : 1 ≤ a₁ := by
    by_contra h0; have : a₁ = 0 := by omega
    rw [this, zero_mul] at ha1; omega
  have hp1 := (alpha_one_basic_eqs_oc P hα1).2.1
  have hr₁_srem : r₁ ∣ σ 1 (s_rem ^ 2) := dvd_trans (dvd_pow_self r₁ (by decide)) hr₁sq_srem
  rw [hσ_eq] at hr₁sq_srem hr₁_srem
  obtain ⟨y₀, hy₀_mem, hr₁_y₀⟩ := prime_dvd_finset_prod_c2c _ _ hr₁_p hr₁_srem
  have hy₀_p : y₀.Prime := Nat.prime_of_mem_primeFactors hy₀_mem
  have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc hodd P (hs_pf y₀ hy₀_mem).1
  have hy₀_le : y₀ ≤ s_rem := Nat.le_of_dvd hs_pos (Nat.dvd_of_mem_primeFactors hy₀_mem)
  have hy₀_p1 : y₀ ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right (hs_pf y₀ hy₀_mem).2 2
  by_cases hr₁sq_y₀ : r₁ ^ 2 ∣ y₀ ^ 2 + y₀ + 1
  · obtain ⟨c₀, hc₀⟩ := hr₁sq_y₀
    have hc₀1 : 1 ≤ c₀ := by
      by_contra h0; have : c₀ = 0 := by omega
      rw [this, mul_zero] at hc₀; omega
    have hc₀3 : 3 ≤ c₀ := by
      have hc₀_ne1 : c₀ ≠ 1 := fun h1 ↦
        phi3_quotient_not_sq (c_a := 1) hy₀_p.pos hr₁_p.pos (by rw [hc₀, h1, mul_comm]) ⟨1, by ring⟩
      have hc₀_odd : Odd c₀ := by
        have hodd_q : Odd (y₀ ^ 2 + y₀ + 1) := by
          obtain ⟨u, rfl⟩ := hy₀_odd; exact ⟨2 * u ^ 2 + 3 * u + 1, by ring⟩
        exact odd_of_dvd_odd_oc hodd_q ⟨r₁ ^ 2, by rw [hc₀, mul_comm]⟩
      obtain ⟨u, hu⟩ := hc₀_odd; omega
    have hR3b : P.p ^ 2 ≤ 12 * y₀ ^ 7 :=
      depth2_resultant_R3b_r11 hq19 (by omega) hk3 ha1_1 hc₀1 hk ha1 (by rw [mul_comm]; exact hc₀) hy₀_p1
    have h2r12_y0 : 2 * r₁ ^ 2 < y₀ ^ 2 := by
      have h3 : 3 * r₁ ^ 2 ≤ y₀ ^ 2 + y₀ + 1 := by rw [hc₀]; nlinarith
      have h2 := two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd
      omega
    have hr12_lt : r₁ ^ 2 < 2 * s_rem ^ 2 := by
      have := Nat.pow_le_pow_left hy₀_le 2; omega
    have h289 : P.p ^ 2 ≤ 289 * s_rem ^ 7 :=
      calc P.p ^ 2 ≤ 12 * y₀ ^ 7 := hR3b
        _ ≤ 289 * y₀ ^ 7 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 289 * s_rem ^ 7 := Nat.mul_le_mul_left 289 (Nat.pow_le_pow_left hy₀_le 7)
    refine ⟨⟨h289, hr12_lt⟩,
      Or.inl ⟨y₀, hy₀_mem, ⟨c₀, hc₀⟩, hR3b, h2r12_y0⟩⟩
  · have hprod_er : ∏ x ∈ s_rem.primeFactors, (x ^ 2 + x + 1) =
        (y₀ ^ 2 + y₀ + 1) * ∏ x ∈ s_rem.primeFactors.erase y₀, (x ^ 2 + x + 1) :=
      (Finset.mul_prod_erase s_rem.primeFactors (fun x ↦ x ^ 2 + x + 1) hy₀_mem).symm
    have hr₁_er : r₁ ∣ ∏ x ∈ s_rem.primeFactors.erase y₀, (x ^ 2 + x + 1) :=
      prime_dvd_of_sq_dvd_mul_c2c hr₁_p (hprod_er ▸ hr₁sq_srem) hr₁sq_y₀
    obtain ⟨y₁, hy₁_er, hr₁_y₁⟩ := prime_dvd_finset_prod_c2c _ _ hr₁_p hr₁_er
    have hy₁_ne : y₁ ≠ y₀ := (Finset.mem_erase.mp hy₁_er).1
    have hy₁_mem : y₁ ∈ s_rem.primeFactors := (Finset.mem_erase.mp hy₁_er).2
    have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_mem
    have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc hodd P (hs_pf y₁ hy₁_mem).1
    have hy₁_p1 : y₁ ∣ P.p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_right (hs_pf y₁ hy₁_mem).2 2
    have hy₀_ge5 : 5 ≤ y₀ := by
      have h2 := hy₀_p.two_le; have hmod := Nat.odd_iff.mp hy₀_odd
      by_contra hlt5; have hy3 : y₀ = 3 := by omega
      have h13 : r₁ ∣ 13 := by simpa [hy3] using hr₁_y₀
      have := Nat.le_of_dvd (by decide) h13; omega
    have hy₁_ge5 : 5 ≤ y₁ := by
      have h2 := hy₁_p.two_le; have hmod := Nat.odd_iff.mp hy₁_odd
      by_contra hlt5; have hy3 : y₁ = 3 := by omega
      have h13 : r₁ ∣ 13 := by simpa [hy3] using hr₁_y₁
      have := Nat.le_of_dvd (by decide) h13; omega
    obtain ⟨c₀, hc₀⟩ := hr₁_y₀
    obtain ⟨c₁, hc₁⟩ := hr₁_y₁
    have hc₀1 : 1 ≤ c₀ := by
      by_contra h0; have hc0 : c₀ = 0 := by omega
      rw [hc0, mul_zero] at hc₀; exact Nat.succ_ne_zero _ hc₀
    have hc₁1 : 1 ≤ c₁ := by
      by_contra h0; have hc0 : c₁ = 0 := by omega
      rw [hc0, mul_zero] at hc₁; exact Nat.succ_ne_zero _ hc₁
    have hr3a0 : P.p ≤ 17 * y₀ ^ 7 :=
      depth2_resultant_R3a_r11 hq19 (by omega) hy₀_ge5 hk3 ha1_1 hc₀1 hk ha1 (by rw [mul_comm]; exact hc₀) hy₀_p1
    have hr3a1 : P.p ≤ 17 * y₁ ^ 7 :=
      depth2_resultant_R3a_r11 hq19 (by omega) hy₁_ge5 hk3 ha1_1 hc₁1 hk ha1 (by rw [mul_comm]; exact hc₁) hy₁_p1
    have hcop01 : Nat.Coprime y₀ y₁ := (Nat.coprime_primes hy₀_p hy₁_p).mpr hy₁_ne.symm
    have hy01_dvd : y₀ * y₁ ∣ s_rem :=
      hcop01.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hy₀_mem) (Nat.dvd_of_mem_primeFactors hy₁_mem)
    have hy01_le : y₀ * y₁ ≤ s_rem := Nat.le_of_dvd hs_pos hy01_dvd
    have hp2_le : P.p ^ 2 ≤ 289 * s_rem ^ 7 := by
      calc P.p ^ 2 = P.p * P.p := sq P.p
        _ ≤ (17 * y₀ ^ 7) * (17 * y₁ ^ 7) := Nat.mul_le_mul hr3a0 hr3a1
        _ = 289 * (y₀ * y₁) ^ 7 := by ring
        _ ≤ 289 * s_rem ^ 7 := Nat.mul_le_mul_left 289 (Nat.pow_le_pow_left hy01_le 7)
    have htwin := c2c_twin_root_s6_s7_split hr₁_p hy₀_odd hy₁_odd hy₁_ne.symm ⟨c₀, hc₀⟩ ⟨c₁, hc₁⟩
    have h2r1_y0 : 2 * r₁ < 3 * y₀ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨c₀, hc₀⟩))
        (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
    have h2r1_y1 : 2 * r₁ < 3 * y₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨c₁, hc₁⟩))
        (two_mul_quad_lt_three_sq_c2c hy₁_p hy₁_odd)
    have h2r13 : 2 * r₁ ^ 3 < 12 * s_rem ^ 2 := by
      have hsq : (y₀ * y₁) ^ 2 ≤ s_rem ^ 2 := Nat.pow_le_pow_left hy01_le 2
      rcases htwin with hlt0 | hlt1
      · have hr12 : r₁ ^ 2 < 4 * y₀ ^ 2 := by
          calc r₁ ^ 2 < (2 * y₀) ^ 2 := Nat.pow_lt_pow_left hlt0 (by decide)
            _ = 4 * y₀ ^ 2 := by ring
        calc 2 * r₁ ^ 3 = r₁ ^ 2 * (2 * r₁) := by ring
          _ < (4 * y₀ ^ 2) * (3 * y₁ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hr12 h2r1_y1
          _ = 12 * (y₀ * y₁) ^ 2 := by ring
          _ ≤ 12 * s_rem ^ 2 := Nat.mul_le_mul_left 12 hsq
      · have hr12 : r₁ ^ 2 < 4 * y₁ ^ 2 := by
          calc r₁ ^ 2 < (2 * y₁) ^ 2 := Nat.pow_lt_pow_left hlt1 (by decide)
            _ = 4 * y₁ ^ 2 := by ring
        calc 2 * r₁ ^ 3 = r₁ ^ 2 * (2 * r₁) := by ring
          _ < (4 * y₁ ^ 2) * (3 * y₀ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hr12 h2r1_y0
          _ = 12 * (y₀ * y₁) ^ 2 := by ring
          _ ≤ 12 * s_rem ^ 2 := Nat.mul_le_mul_left 12 hsq
    have hr12_lt : r₁ ^ 2 < 2 * s_rem ^ 2 := by
      have : 2 * 17 * r₁ ^ 2 ≤ 2 * r₁ ^ 3 := by
        have := Nat.mul_le_mul_left (2 * r₁ ^ 2) hr1_17; linarith
      omega
    exact ⟨⟨hp2_le, hr12_lt⟩, Or.inr ⟨y₀, hy₀_mem, y₁, hy₁_mem, hy₁_ne.symm, hy01_dvd,
      ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, h2r13⟩⟩

/-! ### Block 3 — Exits 1, 2, 3, Exit 7b, and `|L| ≥ 3` Complete Closures -/

private theorem sigma_one_pos_c2c {x : ℕ} (hx : 0 < x) : 0 < σ 1 x := by
  rw [sigma_one_apply]
  exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩

private theorem list_getLast_eq_of_eq_c2c {L L' : List ℕ} (h : L = L') (h1 : L ≠ []) (h2 : L' ≠ []) :
    L'.getLast h2 = L.getLast h1 := by
  subst h; rfl

theorem phi3_twin_sign_split_c2c {q r₁ r₂ : ℕ} (hq : q.Prime) (hr12 : r₁ < r₂)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1) :
    ∃ c : ℕ, 1 ≤ c ∧ (r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁) := by
  set δ : ℕ := r₂ - r₁
  have hδ_pos : 0 < δ := by omega
  have hr₂_eq : r₂ = r₁ + δ := (Nat.add_sub_of_le hr12.le).symm
  have hid : (r₁ ^ 2 + r₁ + 1) + δ * (r₁ + r₂ + 1) = r₂ ^ 2 + r₂ + 1 := by rw [hr₂_eq]; ring
  have hmul : q ∣ δ * (r₁ + r₂ + 1) := (Nat.dvd_add_right hd1).mp (hid.symm ▸ hd2)
  rcases hq.dvd_mul.mp hmul with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hc1 : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    exact ⟨c, hc1, Or.inr (by rw [hr₂_eq, hc]; ring)⟩
  · have hc1 : 1 ≤ c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    exact ⟨c, hc1, Or.inl (by rw [hc, mul_comm])⟩

/-- Canonical `C2-C` baseline context for `224 ≤ P.p`, pre-computing all numeric bounds
and the sharp `r₁ ≥ 17` twin-root disjunction once so every downstream closure stays short. -/
structure C2CBase (n : ℕ) where
  hodd : Odd n
  hperf : Nat.Perfect n
  P : OddPerfectParams n
  hα1 : P.α = 1
  q : ℕ
  r₁ : ℕ
  r₂ : ℕ
  k : ℕ
  a₁ : ℕ
  c : ℕ
  hp224 : 224 ≤ P.p
  hq73 : 73 ≤ q
  hr1_17 : 17 ≤ r₁
  hr2_19 : 19 ≤ r₂
  hk3 : 3 ≤ k
  ha1_1 : 1 ≤ a₁
  hc1 : 1 ≤ c
  hq_mem : q ∈ P.m.primeFactors
  hr₁_mem : r₁ ∈ P.m.primeFactors
  hr₂_mem : r₂ ∈ P.m.primeFactors
  he1 : P.m.factorization q = 1
  hf₁1 : P.m.factorization r₁ = 1
  hf₂1 : P.m.factorization r₂ = 1
  hr₁_neq : r₁ ≠ q
  hr₂_neq : r₂ ≠ q
  hr₁_lt_r₂ : r₁ < r₂
  hq_p : q.Prime
  hr₁_p : r₁.Prime
  hr₂_p : r₂.Prime
  hq_odd : Odd q
  hr₁_odd : Odd r₁
  hr₂_odd : Odd r₂
  hk_odd : Odd k
  hq_nh : ¬ (q ∣ P.s * P.v ^ 2)
  hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2)
  hr₂_h : r₂ ∣ P.s * P.v ^ 2
  hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)
  hk_eq : q ^ 2 + q + 1 = k * P.p
  ha1_eq : r₁ ^ 2 + r₁ + 1 = a₁ * q
  hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1
  hsign : r₁ + r₂ + 1 = c * q ∨ r₂ = c * q + r₁
  hp_q2 : 5329 * P.p ≤ 1801 * q ^ 2
  hq_r12 : 289 * q ≤ 307 * r₁ ^ 2
  hq_2r2 : q < 2 * r₂
  hp_r22 : 5329 * P.p < 7204 * r₂ ^ 2
  hp1_le : 224 * (P.p + 1) ≤ 225 * P.p
  hp4_n : 2 * P.p ^ 4 < n
  htwin : q ^ 5 < 2187 * r₂ ^ 4 ∨ q * r₂ ≤ 4 * r₁ ^ 3 ∨ P.p * q ≤ 34 * r₂ ^ 2
  hK15 : 15 ≤ P.m / radical P.m

/-- Construct `C2CBase` from the raw `C2-C` hypotheses whenever `224 ≤ P.p`. -/
theorem mkC2CBase {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp224 : 224 ≤ P.p)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hr₁_lt_r₂ : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hq_r1 : q ∣ r₁ ^ 2 + r₁ + 1) (hq_r2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_nh : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    ∃ B : C2CBase n, B.P = P ∧ B.q = q ∧ B.r₁ = r₁ ∧ B.r₂ = r₂ := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr₁_p : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁_mem
  have hr₂_p : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_oc hodd P hq_mem
  have hr₁_odd : Odd r₁ := odd_of_mem_m_primeFactors_oc hodd P hr₁_mem
  have hr₂_odd : Odd r₂ := odd_of_mem_m_primeFactors_oc hodd P hr₂_mem
  have hp_dvd_q2 : P.p ∣ q ^ 2 + q + 1 := by
    rwa [he1, mul_one, sigma_one_prime_sq_c2c hq_p] at hp_dvd_σq
  obtain ⟨hr1_17, hq73⟩ := c2_r1_ge_17_of_p_ge_101 P.hp_prime P.hp4 (by omega) hq_p hq_odd
    hr₁_p hr₁_odd hr₁_neq hp_dvd_q2 hq_r1
  have hr2_19 : 19 ≤ r₂ := by have := Nat.odd_iff.mp hr₂_odd; omega
  have hq_nh : ¬ (q ∣ P.s * P.v ^ 2) := fun hqh ↦
    q_dvd_h_contra_c2c hodd P hα1 hq_mem he1 hp_dvd_σq hqh
  obtain ⟨k, hk_raw⟩ := hp_dvd_q2
  have hk_eq : q ^ 2 + q + 1 = k * P.p := by rw [hk_raw, mul_comm]
  have hk_odd : Odd k := by
    have hq2_odd : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    exact odd_of_dvd_odd_oc hq2_odd ⟨P.p, hk_eq⟩
  have hq_mod3 : q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hq_p (by omega) hq_r1
  have hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2) := fun hsq ↦ by
    obtain ⟨B₂, hB₂⟩ := hq_r2
    exact lemma_A2_sq_not_dvd_h P.hp_prime P.hp4 hq_p hq_mod3 hr₂_p (by omega)
      hk_eq (by rw [hB₂, mul_comm]) (by rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact mul_dvd_mul_left 2 hsq)
  have h3_dvd_k : 3 ∣ k := by
    have h3q : 3 ∣ k * P.p := hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3
    have hp_ne3 : P.p ≠ 3 := by omega
    exact ((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr hp_ne3.symm).dvd_of_dvd_mul_right h3q
  have hk3 : 3 ≤ k := Nat.le_of_dvd (by
    by_contra h0; have : k = 0 := by omega
    rw [this, zero_mul] at hk_eq; omega) h3_dvd_k
  obtain ⟨a₁, ha1_raw⟩ := hq_r1
  have hq_r1' : q ∣ r₁ ^ 2 + r₁ + 1 := ⟨a₁, ha1_raw⟩
  have ha1_eq : r₁ ^ 2 + r₁ + 1 = a₁ * q := by rw [ha1_raw, mul_comm]
  have ha1_1 : 1 ≤ a₁ := by
    by_contra h0; have : a₁ = 0 := by omega
    rw [this, zero_mul] at ha1_eq; omega
  obtain ⟨c, hc1, hsign⟩ := phi3_twin_sign_split_c2c hq_p hr₁_lt_r₂ hq_r1' hq_r2
  have hp_q2 : 5329 * P.p ≤ 1801 * q ^ 2 := by
    have h1 : 3 * P.p ≤ q ^ 2 + q + 1 := by rw [hk_eq]; exact Nat.mul_le_mul_right P.p hk3
    have h2 : 5329 * (q ^ 2 + q + 1) ≤ 5403 * q ^ 2 := by nlinarith only [hq73]
    omega
  have hq_r12 : 289 * q ≤ 307 * r₁ ^ 2 := by
    have h1 : q ≤ r₁ ^ 2 + r₁ + 1 := by rw [ha1_eq]; exact Nat.le_mul_of_pos_left q ha1_1
    have h2 : 289 * (r₁ ^ 2 + r₁ + 1) ≤ 307 * r₁ ^ 2 := by nlinarith only [hr1_17]
    omega
  have hq_2r2 : q < 2 * r₂ := (prime_dvd_quad_pair_bounds_c2c hq_p hr₁_odd hr₂_odd hr₁_lt_r₂ hq_r1' hq_r2).2
  have hp_r22 : 5329 * P.p < 7204 * r₂ ^ 2 := by
    have hsq : q ^ 2 < 4 * r₂ ^ 2 := by
      calc q ^ 2 < (2 * r₂) ^ 2 := Nat.pow_lt_pow_left hq_2r2 (by decide)
        _ = 4 * r₂ ^ 2 := by ring
    calc 5329 * P.p ≤ 1801 * q ^ 2 := hp_q2
      _ < 1801 * (4 * r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 7204 * r₂ ^ 2 := by ring
  have hp1_le : 224 * (P.p + 1) ≤ 225 * P.p := by omega
  have htwin := c2c_twin_root_disjunction_r17 hq_p hq_odd hr₁_odd hr₂_odd (by omega) hr1_17 hr₁_lt_r₂
    hk3 hk_eq ha1_eq hq_r2 (by rw [(alpha_one_basic_eqs_oc P hα1).2.1]; exact dvd_mul_of_dvd_right hr₂_h 2)
  have hK15 : 15 ≤ P.m / radical P.m := (K_sq_mul_rad_sq_eq_oc hodd hperf P hα1).1
  -- Prove `2 * P.p ^ 4 < n` using `exists_maximal_phi3Chain_c2c` & `exists_c2c_chain_decomp`
  obtain ⟨L₀, hM₀⟩ := exists_maximal_phi3Chain_c2c P hr₂_mem (by omega) hf₂1 hr₂_h hr₂_sq_nh
  obtain ⟨D₀⟩ := exists_c2c_chain_decomp hodd hperf P hα1 hq_mem hr₁_mem he1 hf₁1 hr₁_neq
    hk_eq hq_nh hr₁_nh hM₀
  have hr₂_le_L0 : r₂ ≤ L₀.prod :=
    Nat.le_of_dvd (list_prod_pos_c2c fun x hx ↦ (Nat.prime_of_mem_primeFactors (hM₀.hval x hx).1).pos)
      (List.dvd_prod (by rw [← hM₀.hhead]; exact List.head_mem hM₀.hne))
  have hbase_n : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ < 2 * n := by
    have h1 : P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂ ≤
        P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L₀.prod * D₀.s_rem * D₀.w_rem ^ 2 := by
      have hsw : 1 ≤ D₀.s_rem * D₀.w_rem ^ 2 := Nat.mul_pos D₀.hs_pos (pow_pos D₀.hw_pos 2)
      calc P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂
          ≤ P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L₀.prod := Nat.mul_le_mul_left _ hr₂_le_L0
        _ = (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L₀.prod) * 1 := by ring
        _ ≤ (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L₀.prod) * (D₀.s_rem * D₀.w_rem ^ 2) :=
            Nat.mul_le_mul_left _ hsw
        _ = P.p ^ 2 * q ^ 2 * r₁ ^ 2 * L₀.prod * D₀.s_rem * D₀.w_rem ^ 2 := by ring
    exact lt_of_le_of_lt h1 D₀.hn_main
  have hp4_n : 2 * P.p ^ 4 < n := by
    have hq3 : P.p ^ 2 * q ^ 3 * r₁ ^ 2 < 4 * n := by
      have hPpos := P.hp_prime.pos; have hqpos := hq_p.pos; have hr1pos := hr₁_p.pos
      calc P.p ^ 2 * q ^ 3 * r₁ ^ 2 = (P.p ^ 2 * q ^ 2 * r₁ ^ 2) * q := by ring
        _ < (P.p ^ 2 * q ^ 2 * r₁ ^ 2) * (2 * r₂) := Nat.mul_lt_mul_of_pos_left hq_2r2 (by positivity)
        _ = 2 * (P.p ^ 2 * q ^ 2 * r₁ ^ 2 * r₂) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hbase_n (by decide)
        _ = 4 * n := by ring
    have hsq := Nat.pow_lt_pow_left hq3 (by decide : 2 ≠ 0)
    have hcoef : 4 * (16 * 307 ^ 2 * 1801 ^ 4) ≤ 289 ^ 2 * 5329 ^ 4 := by norm_num
    have h8 : (2 * P.p ^ 4) ^ 2 < n ^ 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 16 * 307 ^ 2 * 1801 ^ 4) ?_
      calc (16 * 307 ^ 2 * 1801 ^ 4) * (2 * P.p ^ 4) ^ 2
          = (4 * (16 * 307 ^ 2 * 1801 ^ 4)) * P.p ^ 8 := by ring
        _ ≤ (289 ^ 2 * 5329 ^ 4) * P.p ^ 8 := Nat.mul_le_mul_right _ hcoef
        _ = 289 ^ 2 * P.p ^ 4 * (5329 * P.p) ^ 4 := by ring
        _ ≤ 289 ^ 2 * P.p ^ 4 * (1801 * q ^ 2) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_q2 4)
        _ = 1801 ^ 4 * P.p ^ 4 * q ^ 6 * (289 * q) ^ 2 := by ring
        _ ≤ 1801 ^ 4 * P.p ^ 4 * q ^ 6 * (307 * r₁ ^ 2) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_r12 2)
        _ = (307 ^ 2 * 1801 ^ 4) * (P.p ^ 2 * q ^ 3 * r₁ ^ 2) ^ 2 := by ring
        _ < (307 ^ 2 * 1801 ^ 4) * (4 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ = (16 * 307 ^ 2 * 1801 ^ 4) * n ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le n) h8
  exact ⟨⟨hodd, hperf, P, hα1, q, r₁, r₂, k, a₁, c, hp224, hq73, hr1_17, hr2_19, hk3, ha1_1, hc1,
    hq_mem, hr₁_mem, hr₂_mem, he1, hf₁1, hf₂1, hr₁_neq, hr₂_neq, hr₁_lt_r₂,
    hq_p, hr₁_p, hr₂_p, hq_odd, hr₁_odd, hr₂_odd, hk_odd,
    hq_nh, hr₁_nh, hr₂_h, hr₂_sq_nh, hk_eq, ha1_eq, hq_r2, hsign,
    hp_q2, hq_r12, hq_2r2, hp_r22, hp1_le, hp4_n, htwin, hK15⟩, rfl, rfl, rfl, rfl⟩

/-- Sharp twin-root disjunction derived directly from `B : C2CBase n`, adding `q ^ 2 ≤ 24 * r₁ * r₂`
in `Tw1` without altering `C2CBase`. -/
theorem C2CBase.htwin_sharp {n : ℕ} (B : C2CBase n) :
    (B.q ^ 5 < 2187 * B.r₂ ^ 4 ∧ B.q ^ 2 ≤ 24 * B.r₁ * B.r₂) ∨
      B.q * B.r₂ ≤ 4 * B.r₁ ^ 3 ∨ B.P.p * B.q ≤ 34 * B.r₂ ^ 2 :=
  c2c_twin_root_disjunction_r17_sharp B.hq_p B.hq_odd B.hr₁_odd B.hr₂_odd (by have := B.hq73; omega)
    B.hr1_17 B.hr₁_lt_r₂ B.hk3 B.hk_eq B.ha1_eq B.hq_r2
    (by rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right B.hr₂_h 2)

/-- Helper: if prime `w ∉ L` divides `(L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod`,
then `4 * w * B.r₂ ^ 2 < 9 * L.prod * L.getLast hM.hne` (works for all chain lengths). -/
private theorem c2c_dvd_Ltail_super_inv_A {n w : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (hw_p : w.Prime) (hw_notin : w ∉ L)
    (hw_T : w ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod) :
    4 * w * B.r₂ ^ 2 < 9 * L.prod * L.getLast hM.hne := by
  have hL_eq : L = B.r₂ :: L.tail := by
    cases hL : L with
    | nil => exact absurd hL hM.hne
    | cons a t =>
      have ha : a = B.r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
      subst ha; rfl
  have hL_pr : ∀ y ∈ B.r₂ :: L.tail, y.Prime ∧ Odd y ∧ y ≠ 3 := fun y hy ↦ by
    have hy' : y ∈ L := hL_eq.symm ▸ hy
    exact ⟨Nat.prime_of_mem_primeFactors (hM.hval y hy').1,
      odd_of_mem_m_primeFactors_oc B.hodd B.P (hM.hval y hy').1, (hM.hval y hy').2.1⟩
  have hex : ∃ x ∈ L.tail, w ∣ x ^ 2 + x + 1 := by
    by_contra hnone; push Not at hnone
    have hcop : Nat.Coprime w (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod :=
      coprime_prime_list_prod_c2c hw_p fun x hx ↦ by
        rw [sigma_one_prime_sq_c2c (hL_pr x (List.mem_cons_of_mem B.r₂ hx)).1]
        exact hnone x hx
    exact hw_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hw_T))
  obtain ⟨x, hx_mem, hw_x⟩ := hex
  have hsup_raw := phi3ChainC2C_super_inv_A (hL_eq ▸ hM.hchain) hL_pr hw_p (hL_eq ▸ hw_notin) hx_mem hw_x
  have hlast_eq : (B.r₂ :: L.tail).getLast (List.cons_ne_nil B.r₂ L.tail) = L.getLast hM.hne :=
    list_getLast_eq_of_eq_c2c hL_eq hM.hne (List.cons_ne_nil B.r₂ L.tail)
  have hprod_eq : (B.r₂ :: L.tail).prod = L.prod := by rw [← hL_eq]
  rwa [hlast_eq, hprod_eq] at hsup_raw

/-- Helper: `54 * x < K ^ 4` whenever `x` is prime and `x ∣ σ 1 (D.m₂ ^ 2)`. -/
theorem c2c_K4_of_dvd_sigma_m2 {n x : ℕ} (B : C2CBase n) {L : List ℕ}
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hx_p : x.Prime) (hx_m2 : x ∣ σ 1 (D.m₂ ^ 2)) :
    54 * x < (B.P.m / radical B.P.m) ^ 4 := by
  have hm2_0 : D.m₂ ≠ 0 := D.hm₂_pos.ne'
  have hσm2 : σ 1 (D.m₂ ^ 2) = ∏ t ∈ D.m₂.primeFactors, σ 1 (t ^ (2 * D.m₂.factorization t)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm2_0), Nat.primeFactors_pow D.m₂ (by decide)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
  rw [hσm2] at hx_m2
  obtain ⟨z, hz_mem, hx_z⟩ := prime_dvd_finset_prod_c2c _ _ hx_p hx_m2
  have hz_pf := D.hm₂_pf z hz_mem
  rw [hz_pf.2.2] at hx_z
  exact uniform_fiftyfour_lt_K_pow4_c2c B.hodd B.hperf B.P hz_pf.1 hz_pf.2.1 hx_z

theorem C2CBase.sigma_v1_lt {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (_hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L) :
    σ 1 (D.v₁ ^ 2) < 2 * D.v₁ ^ 2 := by
  have hm0 : B.P.m ≠ 0 := (m_pos_oc B.P).ne'
  have hcop : Nat.Coprime D.v₁ (B.P.m / D.v₁) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨t, ht_p, ht_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have ht_v1 : t ∣ D.v₁ := dvd_trans ht_dvd (Nat.gcd_dvd_left _ _)
    have ht_div : t ∣ B.P.m / D.v₁ := dvd_trans ht_dvd (Nat.gcd_dvd_right _ _)
    have ht_v1_mem : t ∈ D.v₁.primeFactors := Nat.mem_primeFactors.mpr ⟨ht_p, ht_v1, D.hv_pos.ne'⟩
    have hf1 : B.P.m.factorization t = 1 := (D.hv_pf t ht_v1_mem).2.1
    have ht2_m : t ^ 2 ∣ B.P.m := by
      rw [← Nat.mul_div_cancel' D.hv_dvd_m, sq]
      exact mul_dvd_mul ht_v1 ht_div
    have := (ht_p.pow_dvd_iff_le_factorization hm0).mp ht2_m; omega
  exact sigma_coprime_dvd_m_sq_lt_two_mul_c2c B.P B.hα1 D.hv_dvd_m hcop

theorem C2CBase.r1_dvd_sigma_Ltail_mem {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (hdvd : B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod) :
    ∃ x ∈ L.tail, B.r₁ ∣ x ^ 2 + x + 1 := by
  have hpr : ∀ x ∈ L.tail, x.Prime := fun x hx ↦
    Nat.prime_of_mem_primeFactors (hM.hval x (List.mem_of_mem_tail hx)).1
  by_contra hnone; push Not at hnone
  have hcop : Nat.Coprime B.r₁ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod :=
    coprime_prime_list_prod_c2c B.hr₁_p fun x hx ↦ by
      rw [sigma_one_prime_sq_c2c (hpr x hx)]; exact hnone x hx
  exact B.hr₁_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hdvd))

/-- Canonical case-split of `r₁ ^ 2 ∣ P.index` across the 7 `C2-C` buckets
(using `c2c_S7_exfalso` to eliminate `r₁^2 ∣ σ(v₁^2)` automatically). -/
theorem c2c_r1_sq_source_split {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L) :
    (B.r₁ ∣ B.k) ∨
    (B.r₁ ∣ σ 1 (D.m₂ ^ 2)) ∨
    (B.r₁ ^ 2 ∣ B.r₂ ^ 2 + B.r₂ + 1) ∨
    (B.r₁ ^ 2 ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod) ∨
    (B.r₁ ^ 2 ∣ σ 1 (D.w_rem ^ 2)) ∨
    (B.r₁ ^ 2 ∣ σ 1 (D.s_rem ^ 2)) ∨
    (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 ∧ B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod) ∨
    (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 ∧ B.r₁ ∣ σ 1 (D.w_rem ^ 2)) ∨
    (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 ∧ B.r₁ ∣ σ 1 (D.s_rem ^ 2)) ∨
    (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 ∧ B.r₁ ∣ σ 1 (D.v₁ ^ 2)) ∨
    (B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod ∧ B.r₁ ∣ σ 1 (D.w_rem ^ 2)) ∨
    (B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod ∧ B.r₁ ∣ σ 1 (D.s_rem ^ 2)) ∨
    (B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod ∧ B.r₁ ∣ σ 1 (D.v₁ ^ 2)) ∨
    (B.r₁ ∣ σ 1 (D.w_rem ^ 2) ∧ B.r₁ ∣ σ 1 (D.s_rem ^ 2)) ∨
    (B.r₁ ∣ σ 1 (D.w_rem ^ 2) ∧ B.r₁ ∣ σ 1 (D.v₁ ^ 2)) ∨
    (B.r₁ ∣ σ 1 (D.s_rem ^ 2) ∧ B.r₁ ∣ σ 1 (D.v₁ ^ 2)) := by
  have hr1_p := B.hr₁_p
  by_cases hS1 : B.r₁ ∣ B.k
  · exact Or.inl hS1
  by_cases hS2 : B.r₁ ∣ σ 1 (D.m₂ ^ 2)
  · exact Or.inr (Or.inl hS2)
  have hL_eq : L = B.r₂ :: L.tail := by
    cases hL : L with
    | nil => exact absurd hL hM.hne
    | cons a t =>
      have ha : a = B.r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
      subst ha; rfl
  set A3 := B.r₂ ^ 2 + B.r₂ + 1
  set A4 := (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod
  set A5 := σ 1 (D.w_rem ^ 2)
  set A6 := σ 1 (D.s_rem ^ 2)
  set A7 := σ 1 (D.v₁ ^ 2)
  have hdvd5 : B.r₁ ^ 2 ∣ A3 * A4 * A5 * A6 * A7 := by
    have hL_prod : (L.map (fun x ↦ σ 1 (x ^ 2))).prod = A3 * A4 := by
      conv_lhs => rw [hL_eq]
      rw [List.map_cons, List.prod_cons, sigma_one_prime_sq_c2c B.hr₂_p]
    have h1 : B.r₁ ^ 2 ∣ (B.k * σ 1 (D.m₂ ^ 2)) * (A3 * A4 * A5 * A6 * A7) := by
      have hid : (B.k * σ 1 (D.m₂ ^ 2)) * (A3 * A4 * A5 * A6 * A7) =
          B.k * (L.map (fun x ↦ σ 1 (x ^ 2))).prod * σ 1 (D.s_rem ^ 2) *
          σ 1 (D.v₁ ^ 2) * σ 1 (D.w_rem ^ 2) * σ 1 (D.m₂ ^ 2) := by
        rw [hL_prod]; ring
      rw [hid]; exact D.hr1sq_dvd
    have hcop : Nat.Coprime (B.r₁ ^ 2) (B.k * σ 1 (D.m₂ ^ 2)) :=
      ((hr1_p.coprime_iff_not_dvd.mpr hS1).mul_right (hr1_p.coprime_iff_not_dvd.mpr hS2)).pow_left 2
    exact hcop.dvd_of_dvd_mul_left h1
  have hnotA7sq : ¬ (B.r₁ ^ 2 ∣ A7) :=
    c2c_S7_exfalso B.hodd B.hperf B.P B.hα1 B.hq_p B.hq_odd ⟨B.k, by rw [B.hk_eq, mul_comm]⟩
      B.hr₁_p B.hr₁_odd B.hr₂_p B.hr₂_odd B.hr₁_lt_r₂ ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
      B.hq_r2 B.hr₂_h D.hv_sf D.hv_dvd_m D.hv2_dvd_h
  by_cases h3sq : B.r₁ ^ 2 ∣ A3; · exact Or.inr (Or.inr (Or.inl h3sq))
  by_cases h4sq : B.r₁ ^ 2 ∣ A4; · exact Or.inr (Or.inr (Or.inr (Or.inl h4sq)))
  by_cases h5sq : B.r₁ ^ 2 ∣ A5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5sq))))
  by_cases h6sq : B.r₁ ^ 2 ∣ A6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6sq)))))
  -- At least two distinct buckets among A3, A4, A5, A6, A7 are divisible by `r₁`
  have split2 : ∀ {X Y : ℕ}, B.r₁ ^ 2 ∣ X * Y → ¬ (B.r₁ ^ 2 ∣ X) → ¬ (B.r₁ ^ 2 ∣ Y) →
      B.r₁ ∣ X ∧ B.r₁ ∣ Y := fun hd hnx hny ↦
    ⟨prime_dvd_of_sq_dvd_mul_c2c hr1_p (by rwa [mul_comm]) hny,
     prime_dvd_of_sq_dvd_mul_c2c hr1_p hd hnx⟩
  by_cases h3 : B.r₁ ∣ A3
  · have hrest : B.r₁ ∣ A4 * A5 * A6 * A7 :=
      prime_dvd_of_sq_dvd_mul_c2c hr1_p (by rwa [show A3 * (A4 * A5 * A6 * A7) = A3 * A4 * A5 * A6 * A7 by ring]) h3sq
    rcases hr1_p.dvd_mul.mp hrest with h456 | h7
    · rcases hr1_p.dvd_mul.mp h456 with h45 | h6
      · rcases hr1_p.dvd_mul.mp h45 with h4 | h5
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h5⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h6⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h7⟩)))))))))
  · have hd4 : B.r₁ ^ 2 ∣ A4 * (A5 * A6 * A7) :=
      ((hr1_p.coprime_iff_not_dvd.mpr h3).pow_left 2).dvd_of_dvd_mul_left
        (by rwa [show A3 * (A4 * (A5 * A6 * A7)) = A3 * A4 * A5 * A6 * A7 by ring])
    by_cases h4 : B.r₁ ∣ A4
    · have hrest : B.r₁ ∣ A5 * A6 * A7 := prime_dvd_of_sq_dvd_mul_c2c hr1_p hd4 h4sq
      rcases hr1_p.dvd_mul.mp hrest with h56 | h7
      · rcases hr1_p.dvd_mul.mp h56 with h5 | h6
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h5⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h6⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h7⟩))))))))))))
    · have hd5 : B.r₁ ^ 2 ∣ A5 * (A6 * A7) :=
        ((hr1_p.coprime_iff_not_dvd.mpr h4).pow_left 2).dvd_of_dvd_mul_left (by rwa [mul_assoc] at hd4)
      by_cases h5 : B.r₁ ∣ A5
      · have hrest : B.r₁ ∣ A6 * A7 := prime_dvd_of_sq_dvd_mul_c2c hr1_p hd5 h5sq
        rcases hr1_p.dvd_mul.mp hrest with h6 | h7
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h6⟩)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h7⟩))))))))))))))
      · have hd6 : B.r₁ ^ 2 ∣ A6 * A7 :=
          ((hr1_p.coprime_iff_not_dvd.mpr h5).pow_left 2).dvd_of_dvd_mul_left hd5
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (split2 hd6 h6sq hnotA7sq)))))))))))))))

/-! #### Universal Length Kills (`Tw3 + |L| ≥ 2`, `Tw1 + |L| ≥ 3`, `|L| ≥ 3 + S4`) -/

/-- **[Length Kill `Tw3 + |L| ≥ 2`]**:
Under `P.p * q ≤ 34 * r₂ ^ 2` and `2 ≤ L.length`, proves `P.p ≤ 10 ^ 11`,
closing `(radical n) ^ 92 < n ^ 55` unconditionally. -/
theorem c2c_tw3_len_ge2_close_43_72 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L) (hlen2 : 2 ≤ L.length)
    (htw3 : B.P.p * B.q ≤ 34 * B.r₂ ^ 2) : (radical n) ^ 72 < n ^ 43 := by
  obtain ⟨y₁, rest, hL_eq, hr2_y1⟩ : ∃ y₁ rest, L = B.r₂ :: y₁ :: rest ∧ B.r₂ ∣ y₁ ^ 2 + y₁ + 1 := by
    cases hL : L with
    | nil => exact absurd hL hM.hne
    | cons a t =>
      have ha : a = B.r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
      subst ha
      cases t with
      | nil => simp only [hL, List.length_singleton] at hlen2; omega
      | cons y₁ rest =>
        have hc : Phi3ChainC2C (B.r₂ :: y₁ :: rest) := hL ▸ hM.hchain
        cases hc with | cons h _ => exact ⟨y₁, rest, rfl, h⟩
  have hy₁_val := hM.hval y₁ (by rw [hL_eq]; simp)
  have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_val.1
  have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₁_val.1
  have h2r2_3y1 : 2 * B.r₂ < 3 * y₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr2_y1))
      (two_mul_quad_lt_three_sq_c2c hy₁_p hy₁_odd)
  have h2r2y1_le : 2 * B.r₂ * y₁ ≤ B.P.p + 1 := by
    have hh_pos : 0 < B.P.s * B.P.v ^ 2 := Nat.mul_pos B.P.hs_pos (pow_pos B.P.hv_pos 2)
    have hP_dvd : L.prod ∣ B.P.s * B.P.v ^ 2 :=
      list_prod_dvd_of_nodup_primes_c2c hM.hnodup fun x hx ↦
        ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1, (hM.hval x hx).2.2.2.1⟩
    have hr2y1_dvd : B.r₂ * y₁ ∣ L.prod := by
      rw [hL_eq, List.prod_cons, List.prod_cons]; exact ⟨rest.prod, by ring⟩
    have hle := Nat.le_of_dvd hh_pos (dvd_trans hr2y1_dvd hP_dvd)
    have hp1 := (alpha_one_basic_eqs_oc B.P B.hα1).2.1
    linarith
  have h8r23 : 8 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left h2r2y1_le 2
    have hr2pos := B.hr₂_p.pos
    calc 8 * B.r₂ ^ 3 = 4 * B.r₂ ^ 2 * (2 * B.r₂) := by ring
      _ < 4 * B.r₂ ^ 2 * (3 * y₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3y1 (by positivity)
      _ = 3 * (2 * B.r₂ * y₁) ^ 2 := by ring
      _ ≤ 3 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 3 hsq
  have hp3_r24 : 5329 * B.P.p ^ 3 ≤ 1801 * 1156 * B.r₂ ^ 4 := by
    have hsq := Nat.pow_le_pow_left htw3 2
    calc 5329 * B.P.p ^ 3 = B.P.p ^ 2 * (5329 * B.P.p) := by ring
      _ ≤ B.P.p ^ 2 * (1801 * B.q ^ 2) := Nat.mul_le_mul_left _ B.hp_q2
      _ = 1801 * (B.P.p * B.q) ^ 2 := by ring
      _ ≤ 1801 * (34 * B.r₂ ^ 2) ^ 2 := Nat.mul_le_mul_left 1801 hsq
      _ = 1801 * 1156 * B.r₂ ^ 4 := by ring
  have hPpos := B.P.hp_prime.pos; have hr2pos := B.hr₂_p.pos
  have hbound : (4096 * 5329 ^ 3 * 224 ^ 8) * B.P.p ^ 9 <
      (81 * (1801 * 1156) ^ 3 * 225 ^ 8) * B.P.p ^ 8 := by
    have h4 := Nat.pow_lt_pow_left h8r23 (by decide : 4 ≠ 0)
    have h3 := Nat.pow_le_pow_left hp3_r24 3
    have h8 := Nat.pow_le_pow_left B.hp1_le 8
    refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 12) ?_
    calc (4096 * 5329 ^ 3 * 224 ^ 8) * B.P.p ^ 9 * B.r₂ ^ 12
        = 224 ^ 8 * (5329 * B.P.p ^ 3) ^ 3 * (8 * B.r₂ ^ 3) ^ 4 := by ring
      _ < 224 ^ 8 * (1801 * 1156 * B.r₂ ^ 4) ^ 3 * (3 * (B.P.p + 1) ^ 2) ^ 4 :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left _ h3) h4 (by positivity)
      _ = (81 * (1801 * 1156) ^ 3) * (224 * (B.P.p + 1)) ^ 8 * B.r₂ ^ 12 := by ring
      _ ≤ (81 * (1801 * 1156) ^ 3) * (225 * B.P.p) ^ 8 * B.r₂ ^ 12 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8)
      _ = (81 * (1801 * 1156) ^ 3 * 225 ^ 8) * B.P.p ^ 8 * B.r₂ ^ 12 := by ring
  have hp_lt : B.P.p ≤ 10 ^ 10 := by
    have h1 : (4096 * 5329 ^ 3 * 224 ^ 8) * B.P.p < 81 * (1801 * 1156) ^ 3 * 225 ^ 8 := by
      refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 8) ?_
      simpa only [show B.P.p * B.P.p ^ 8 = B.P.p ^ 9 by ring, mul_assoc] using hbound
    have hcoef : 81 * (1801 * 1156) ^ 3 * 225 ^ 8 ≤ (4096 * 5329 ^ 3 * 224 ^ 8) * 10 ^ 10 := by
      norm_num
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
  exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_lt

theorem c2c_tw3_len_ge2_close_49_82 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L) (hlen2 : 2 ≤ L.length)
    (htw3 : B.P.p * B.q ≤ 34 * B.r₂ ^ 2) : (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_tw3_len_ge2_close_43_72 B hM hlen2 htw3)

/-- Core `|L| ≥ 3` lower bound: `32 * r₂ ^ 7 < 9 * L.prod ^ 4`. -/
theorem c2c_len3_PL4_gt {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest)) :
    32 * B.r₂ ^ 7 < 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := by
  have hch : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: rest) := hM.hchain
  have ⟨hr2_y1, hy1_y2⟩ : B.r₂ ∣ y₁ ^ 2 + y₁ + 1 ∧ y₁ ∣ y₂ ^ 2 + y₂ + 1 := by
    cases hch with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩
  have hy₁_val := hM.hval y₁ (by simp)
  have hy₂_val := hM.hval y₂ (by simp)
  have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_val.1
  have hy₂_p : y₂.Prime := Nat.prime_of_mem_primeFactors hy₂_val.1
  have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₁_val.1
  have hy₂_odd : Odd y₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₂_val.1
  have hy₁_mod3 : y₁ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hy₁_p hy₁_val.2.1 hy1_y2
  have h2r2_y1 : 2 * B.r₂ < y₁ ^ 2 :=
    two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3 hr2_y1
      ((Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega))
  have h2y1_3y2 : 2 * y₁ < 3 * y₂ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hy1_y2))
      (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
  have hprod_ge : B.r₂ * y₁ * y₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
    rw [List.prod_cons, List.prod_cons, List.prod_cons]
    have hrest_pos : 0 < rest.prod :=
      list_prod_pos_c2c fun x hx ↦ (Nat.prime_of_mem_primeFactors (hM.hval x (by simp [hx])).1).pos
    calc B.r₂ * y₁ * y₂ = (B.r₂ * (y₁ * (y₂ * 1))) := by ring
      _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_pos))
  have hr2pos := B.hr₂_p.pos; have hy1pos := hy₁_p.pos
  calc 32 * B.r₂ ^ 7 = 4 * B.r₂ ^ 4 * (2 * B.r₂) ^ 3 := by ring
    _ < 4 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r2_y1 (by decide)) (by positivity)
    _ = B.r₂ ^ 4 * y₁ ^ 4 * (2 * y₁) ^ 2 := by ring
    _ < B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_3y2 (by decide)) (by positivity)
    _ = 9 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
    _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge 4)

/-- **[Length Kill `Tw1 + |L| ≥ 3`]**: closes `(radical n) ^ 82 < n ^ 49` via `P.p ≤ 10 ^ 10`. -/
theorem c2c_tw1_len_ge3_close_43_72 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest))
    (htw1 : B.q ^ 5 < 2187 * B.r₂ ^ 4) : (radical n) ^ 72 < n ^ 43 := by
  have hPL4 := c2c_len3_PL4_gt B hM
  have h2PL : 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod ≤ B.P.p + 1 := by
    have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
    have h2 : 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod ≤
        2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * D.s_rem * D.v₁ ^ 2 := by
      calc 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod
          = 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * 1 := by ring
        _ ≤ 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * D.s_rem * D.v₁ ^ 2 := by ring
    exact le_trans h2 D.hh_le
  have h512 : 512 * B.r₂ ^ 7 < 9 * (B.P.p + 1) ^ 4 := by
    calc 512 * B.r₂ ^ 7 = 16 * (32 * B.r₂ ^ 7) := by ring
      _ < 16 * (9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4 (by decide)
      _ = 9 * (2 * (B.r₂ :: y₁ :: y₂ :: rest).prod) ^ 4 := by ring
      _ ≤ 9 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h2PL 4)
  have hPpos := B.P.hp_prime.pos; have hr2pos := B.hr₂_p.pos
  have hp3 : (512 ^ 8 * 5329 ^ 35 * 224 ^ 32) * B.P.p ^ 35 <
      (9 ^ 8 * 2187 ^ 14 * 1801 ^ 35 * 225 ^ 32) * B.P.p ^ 32 := by
    have h8 := Nat.pow_lt_pow_left h512 (by decide : 8 ≠ 0)
    have h14 := Nat.pow_lt_pow_left htw1 (by decide : 14 ≠ 0)
    have h35 := Nat.pow_le_pow_left B.hp_q2 35
    have h32 := Nat.pow_le_pow_left B.hp1_le 32
    refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 56) ?_
    calc (512 ^ 8 * 5329 ^ 35 * 224 ^ 32) * B.P.p ^ 35 * B.r₂ ^ 56
        = 512 ^ 8 * 224 ^ 32 * (5329 * B.P.p) ^ 35 * B.r₂ ^ 56 := by ring
      _ ≤ 512 ^ 8 * 224 ^ 32 * (1801 * B.q ^ 2) ^ 35 * B.r₂ ^ 56 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h35)
      _ = 1801 ^ 35 * 224 ^ 32 * ((B.q ^ 5) ^ 14 * (512 * B.r₂ ^ 7) ^ 8) := by ring
      _ < 1801 ^ 35 * 224 ^ 32 * ((2187 * B.r₂ ^ 4) ^ 14 * (9 * (B.P.p + 1) ^ 4) ^ 8) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h14 h8) (by positivity)
      _ = (9 ^ 8 * 2187 ^ 14 * 1801 ^ 35) * (224 * (B.P.p + 1)) ^ 32 * B.r₂ ^ 56 := by ring
      _ ≤ (9 ^ 8 * 2187 ^ 14 * 1801 ^ 35) * (225 * B.P.p) ^ 32 * B.r₂ ^ 56 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h32)
      _ = (9 ^ 8 * 2187 ^ 14 * 1801 ^ 35 * 225 ^ 32) * B.P.p ^ 32 * B.r₂ ^ 56 := by ring
  have hp_le : B.P.p ≤ 10 ^ 10 := by
    have h1 : (512 ^ 8 * 5329 ^ 35 * 224 ^ 32) * B.P.p ^ 3 < 9 ^ 8 * 2187 ^ 14 * 1801 ^ 35 * 225 ^ 32 := by
      refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 32) ?_
      simpa only [show B.P.p ^ 3 * B.P.p ^ 32 = B.P.p ^ 35 by ring, mul_assoc] using hp3
    have hcoef : 9 ^ 8 * 2187 ^ 14 * 1801 ^ 35 * 225 ^ 32 ≤
        (512 ^ 8 * 5329 ^ 35 * 224 ^ 32) * (10 ^ 10) ^ 3 := by norm_num
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
      (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
  exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

theorem c2c_tw1_len_ge3_close_49_82 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest))
    (htw1 : B.q ^ 5 < 2187 * B.r₂ ^ 4) : (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_tw1_len_ge3_close_43_72 B hM D htw1)

/-- **[Universal `|L| ≥ 3 + S4` Super-Lower-Bound (`32 * r₁^2 * r₂^7 < 9 * P_L^4`)]**:
Holds unconditionally for ANY `x ∈ y₁ :: y₂ :: rest` with `r₁ ∣ x ^ 2 + x + 1`
(without even needing `y_last % 3 = 1`!). -/
theorem c2c_len3_S4_PL4_gt {n y₁ y₂ x : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (hx_mem : x ∈ y₁ :: y₂ :: rest) (hr₁_x : B.r₁ ∣ x ^ 2 + x + 1) :
    32 * B.r₁ ^ 2 * B.r₂ ^ 7 < 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := by
  have hch : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: rest) := hM.hchain
  have ⟨hr2_y1, hy1_y2⟩ : B.r₂ ∣ y₁ ^ 2 + y₁ + 1 ∧ y₁ ∣ y₂ ^ 2 + y₂ + 1 := by
    cases hch with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩
  have hy₁_val := hM.hval y₁ (by simp)
  have hy₂_val := hM.hval y₂ (by simp)
  have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_val.1
  have hy₂_p : y₂.Prime := Nat.prime_of_mem_primeFactors hy₂_val.1
  have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₁_val.1
  have hy₂_odd : Odd y₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₂_val.1
  have hy₁_mod3 : y₁ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hy₁_p hy₁_val.2.1 hy1_y2
  have hr1_ne_r2 : B.r₁ ≠ B.r₂ := ne_of_lt B.hr₁_lt_r₂
  have hr1_ne_y1 : B.r₁ ≠ y₁ := fun h ↦ B.hr₁_nh (h ▸ hy₁_val.2.2.2.1)
  have hcop3_r1 : Nat.Coprime 3 B.r₁ := (Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)
  have hcop3_r2 : Nat.Coprime 3 B.r₂ := (Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)
  have h2r2_y1 : 2 * B.r₂ < y₁ ^ 2 :=
    two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3 hr2_y1 hcop3_r2
  have h2y1_3y2 : 2 * y₁ < 3 * y₂ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hy1_y2))
      (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
  have hprod_ge3 : B.r₂ * y₁ * y₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
    rw [List.prod_cons, List.prod_cons, List.prod_cons]
    have hrest_pos : 0 < rest.prod :=
      list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos
    calc B.r₂ * y₁ * y₂ = B.r₂ * (y₁ * (y₂ * 1)) := by ring
      _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_pos))
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have hy1pos := hy₁_p.pos
  rcases List.mem_cons.mp hx_mem with hxy1 | hx2
  · -- `x = y₁`: `2 * r₁ * r₂ < y₁ ^ 2`
    rw [hxy1] at hr₁_x
    have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr hr1_ne_r2
    have h2r1r2 : 2 * B.r₁ * B.r₂ < y₁ ^ 2 := by
      have h := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3
        (hcop_r1r2.mul_dvd_of_dvd_of_dvd hr₁_x hr2_y1) (hcop3_r1.mul_right hcop3_r2)
      linarith
    calc 32 * B.r₁ ^ 2 * B.r₂ ^ 7 ≤ 32 * B.r₁ ^ 3 * B.r₂ ^ 7 := by
          have : B.r₁ ^ 2 ≤ B.r₁ ^ 3 := Nat.pow_le_pow_right hr1pos (by decide)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 this)
      _ = 4 * B.r₂ ^ 4 * (2 * B.r₁ * B.r₂) ^ 3 := by ring
      _ < 4 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r1r2 (by decide)) (by positivity)
      _ = B.r₂ ^ 4 * y₁ ^ 4 * (2 * y₁) ^ 2 := by ring
      _ < B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_3y2 (by decide)) (by positivity)
      _ = 9 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
      _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 :=
          Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge3 4)
  · rcases List.mem_cons.mp hx2 with hxy2 | hxrest
    · -- `x = y₂`: `2 * r₁ * y₁ < 3 * y₂ ^ 2`
      rw [hxy2] at hr₁_x
      have hcop_r1y1 : Nat.Coprime B.r₁ y₁ := (Nat.coprime_primes B.hr₁_p hy₁_p).mpr hr1_ne_y1
      have h2r1y1 : 2 * B.r₁ * y₁ < 3 * y₂ ^ 2 := by
        have hd := hcop_r1y1.mul_dvd_of_dvd_of_dvd hr₁_x hy1_y2
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
        linarith
      calc 32 * B.r₁ ^ 2 * B.r₂ ^ 7 = 4 * B.r₁ ^ 2 * B.r₂ ^ 4 * (2 * B.r₂) ^ 3 := by ring
        _ < 4 * B.r₁ ^ 2 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r2_y1 (by decide)) (by positivity)
        _ = B.r₂ ^ 4 * y₁ ^ 4 * (2 * B.r₁ * y₁) ^ 2 := by ring
        _ < B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r1y1 (by decide)) (by positivity)
        _ = 9 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
        _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 :=
            Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge3 4)
    · -- `x ∈ rest`: `r₂ * y₁ * y₂ * x ≤ P_L` and `y₂ % 3 = 1` (since `rest ≠ []`)!
      have hx_val := hM.hval x (by simp [hxrest])
      have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_val.1
      have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc B.hodd B.P hx_val.1
      have h2r1_3x2 : 2 * B.r₁ < 3 * x ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr₁_x))
          (two_mul_quad_lt_three_sq_c2c hx_p hx_odd)
      have hy₂_mod3 : y₂ % 3 = 1 := by
        cases hrest : rest with
        | nil => simp [hrest] at hxrest
        | cons y₃ rest' =>
          have hch' : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: y₃ :: rest') := hrest ▸ hch
          have hy2_y3 : y₂ ∣ y₃ ^ 2 + y₃ + 1 := by
            cases hch' with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons h4 _ => exact h4
          exact prime_mod3_eq_one_of_dvd_quad_c2c hy₂_p hy₂_val.2.1 hy2_y3
      have h2y1_y2 : 2 * y₁ < y₂ ^ 2 :=
        two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd hy₂_mod3 hy1_y2
          ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm)
      have hprod_ge4 : B.r₂ * y₁ * y₂ * x ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
        rw [List.prod_cons, List.prod_cons, List.prod_cons]
        have hx_le : x ≤ rest.prod := Nat.le_of_dvd
          (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
          (List.dvd_prod hxrest)
        calc B.r₂ * y₁ * y₂ * x = B.r₂ * (y₁ * (y₂ * x)) := by ring
          _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
      have hxpos := hx_p.pos
      calc 32 * B.r₁ ^ 2 * B.r₂ ^ 7 ≤ 128 * B.r₁ ^ 2 * B.r₂ ^ 7 := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = 4 * B.r₂ ^ 4 * (2 * B.r₁) ^ 2 * (2 * B.r₂) ^ 3 := by ring
        _ < 4 * B.r₂ ^ 4 * (3 * x ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r1_3x2 (by decide)) (by positivity))
              (Nat.pow_lt_pow_left h2r2_y1 (by decide))
        _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (2 * y₁) ^ 2 := by ring
        _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
        _ = 9 * (B.r₂ * y₁ * y₂ * x) ^ 4 := by ring
        _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 :=
            Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge4 4)

/-- **[Universal `|L| ≥ 3 + Tw2 + S4` `EXFALSO`]**: kills `S4` on `|L| ≥ 3` across ALL exits! -/
theorem c2c_len3_S4_exfalso {n y₁ y₂ x : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest))
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hx_mem : x ∈ y₁ :: y₂ :: rest) (hr₁_x : B.r₁ ∣ x ^ 2 + x + 1) : False := by
  have hPL4 := c2c_len3_S4_PL4_gt B hM hx_mem hr₁_x
  have h2PL : 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod ≤ B.P.p + 1 := by
    have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
    have h2 : 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod ≤
        2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * D.s_rem * D.v₁ ^ 2 := by
      calc 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod
          = 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * 1 := by ring
        _ ≤ 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 2 * (B.r₂ :: y₁ :: y₂ :: rest).prod * D.s_rem * D.v₁ ^ 2 := by ring
    exact le_trans h2 D.hh_le
  have h512 : 512 * B.r₁ ^ 2 * B.r₂ ^ 7 < 9 * (B.P.p + 1) ^ 4 := by
    calc 512 * B.r₁ ^ 2 * B.r₂ ^ 7 = 16 * (32 * B.r₁ ^ 2 * B.r₂ ^ 7) := by ring
      _ < 16 * (9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4 (by decide)
      _ = 9 * (2 * (B.r₂ :: y₁ :: y₂ :: rest).prod) ^ 4 := by ring
      _ ≤ 9 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h2PL 4)
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hcontra : (512 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25 <
      (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24 := by
    have h6 := Nat.pow_lt_pow_left h512 (by decide : 6 ≠ 0)
    have htw4 := Nat.pow_le_pow_left htw2 4
    have hq2 := Nat.pow_le_pow_left B.hp_q2 2
    have hr23 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 23 ≠ 0)
    have h24 := Nat.pow_le_pow_left B.hp1_le 24
    refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) ?_
    calc (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) * ((512 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25)
        = 512 ^ 6 * 224 ^ 24 * B.r₁ ^ 12 * (5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 23 *
            (B.q ^ 4 * B.r₂ ^ 46) := by ring
      _ < 512 ^ 6 * 224 ^ 24 * B.r₁ ^ 12 * (1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 23 *
            (B.q ^ 4 * B.r₂ ^ 46) := by
          have hmul1 : (5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 23 <
              (1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 23 :=
            Nat.mul_lt_mul_of_le_of_lt hq2 hr23 (by positivity)
          have hmul2 := Nat.mul_lt_mul_of_pos_left hmul1 (by positivity : 0 < 512 ^ 6 * 224 ^ 24 * B.r₁ ^ 12)
          have hmul3 := Nat.mul_lt_mul_of_pos_right hmul2 (by positivity : 0 < B.q ^ 4 * B.r₂ ^ 46)
          simpa only [mul_assoc] using hmul3
      _ = 1801 ^ 2 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 4 * B.r₂ ^ 46 *
            ((B.q * B.r₂) ^ 4 * (512 * B.r₁ ^ 2 * B.r₂ ^ 7) ^ 6) := by ring
      _ < 1801 ^ 2 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 4 * B.r₂ ^ 46 *
            ((4 * B.r₁ ^ 3) ^ 4 * (9 * (B.P.p + 1) ^ 4) ^ 6) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_le_of_lt htw4 h6 (by positivity)) (by positivity)
      _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * (224 * (B.P.p + 1)) ^ 24) := by ring
      _ ≤ (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * (225 * B.P.p) ^ 24) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h24)
      _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            ((9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24) := by ring
  have hlt : (512 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p <
      9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24 := by
    refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 24) ?_
    simpa only [show B.P.p * B.P.p ^ 24 = B.P.p ^ 25 by ring, mul_assoc] using hcontra
  have hge : 9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24 ≤
      (512 ^ 6 * 5329 ^ 25 * 224 ^ 24) * 224 := by norm_num
  have := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hge)
  omega

/-! #### Exits 1 & 3 Unified Closure (`54 * y_last < K ^ 4`) -/

/-- Master linear `E1` inequality (`18 * p^2 * q^2 * r₁^2 * r₂^2 * s_rem * w_rem^2 < n * K^4`). -/
theorem c2c_E1_master {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4) :
    18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2 <
      n * (B.P.m / radical B.P.m) ^ 4 := by
  have hL_pr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3 := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1,
     odd_of_mem_m_primeFactors_oc B.hodd B.P (hM.hval x hx).1, (hM.hval x hx).2.1⟩
  have hIA : 2 * B.r₂ ^ 2 ≤ 3 * L.prod * L.getLast hM.hne := by
    have := phi3ChainC2C_inv_IA hM.hchain hM.hne hL_pr; rwa [hM.hhead] at this
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hspos := D.hs_pos; have hwpos := D.hw_pos
  have hLpos : 0 < L.prod := list_prod_pos_c2c fun x hx ↦ (hL_pr x hx).1.pos
  have hmul : 6 * (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2) <
      6 * (n * (B.P.m / radical B.P.m) ^ 4) := by
    calc 6 * (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2)
        = 54 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) * (2 * B.r₂ ^ 2) := by ring
      _ ≤ 54 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) *
            (3 * L.prod * L.getLast hM.hne) := Nat.mul_le_mul_left _ hIA
      _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) *
            (54 * L.getLast hM.hne) := by ring
      _ < 3 * (2 * n) * (B.P.m / radical B.P.m) ^ 4 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left D.hn_main (by decide)) hK4
      _ = 6 * (n * (B.P.m / radical B.P.m) ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Master `K^92`-weighted `E1` inequality (`224^14 * 2^28 * 18^23 * p^4 * q^18 * r₁^18 * r₂^46 *
s_rem^23 * v₁^28 * w_rem^18 < 225^14 * n^9 * K^92`). -/
theorem c2c_E1_K23_master {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4) :
    224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
      D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18 <
      225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
  have hL_pr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3 := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1,
     odd_of_mem_m_primeFactors_oc B.hodd B.P (hM.hval x hx).1, (hM.hval x hx).2.1⟩
  have hIA : 2 * B.r₂ ^ 2 ≤ 3 * L.prod * L.getLast hM.hne := by
    have := phi3ChainC2C_inv_IA hM.hchain hM.hne hL_pr; rwa [hM.hhead] at this
  have hhh : 224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2) ≤ 225 * B.P.p :=
    le_trans (Nat.mul_le_mul_left 224 D.hh_le) B.hp1_le
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos; have hr1pos := B.hr₁_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hLpos : 0 < L.prod := list_prod_pos_c2c fun x hx ↦ (hL_pr x hx).1.pos
  have hIA23 := Nat.pow_le_pow_left hIA 23
  have hK23 := Nat.pow_lt_pow_left hK4 (by decide : 23 ≠ 0)
  have hn9 := Nat.pow_lt_pow_left D.hn_main (by decide : 9 ≠ 0)
  have hh14 := Nat.pow_le_pow_left hhh 14
  have hmul : (3 ^ 23 * 2 ^ 9 * B.P.p ^ 14) *
      (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
        D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) <
      (3 ^ 23 * 2 ^ 9 * B.P.p ^ 14) * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) := by
    calc (3 ^ 23 * 2 ^ 9 * B.P.p ^ 14) *
          (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
            D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18)
        = (224 * 2 * D.s_rem * D.v₁ ^ 2) ^ 14 * 54 ^ 23 *
            (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 9 * (2 * B.r₂ ^ 2) ^ 23 := by ring
      _ ≤ (224 * 2 * D.s_rem * D.v₁ ^ 2) ^ 14 * 54 ^ 23 *
            (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 9 *
            (3 * L.prod * L.getLast hM.hne) ^ 23 := Nat.mul_le_mul_left _ hIA23
      _ = 3 ^ 23 * (224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2)) ^ 14 *
            ((B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 9 *
             (54 * L.getLast hM.hne) ^ 23) := by ring
      _ ≤ 3 ^ 23 * (225 * B.P.p) ^ 14 *
            ((B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 9 *
             (54 * L.getLast hM.hne) ^ 23) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh14)
      _ < 3 ^ 23 * (225 * B.P.p) ^ 14 *
            ((2 * n) ^ 9 * ((B.P.m / radical B.P.m) ^ 4) ^ 23) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hn9 hK23) (by positivity)
      _ = (3 ^ 23 * 2 ^ 9 * B.P.p ^ 14) * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Helper: `E1` under `Tw1` (`q^5 < 2187 * r₂^4`) closes unconditionally to `43/72`
via `(w_n, w_h) = (7, 11)` (`a = 36, b = 7, k = 72`, `+14.50` decades margin). -/
private theorem c2c_E1_close_tw1 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4)
    (htw1 : B.q ^ 5 < 2187 * B.r₂ ^ 4) : (radical n) ^ 72 < n ^ 43 := by
  have hL_pr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3 := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1,
     odd_of_mem_m_primeFactors_oc B.hodd B.P (hM.hval x hx).1, (hM.hval x hx).2.1⟩
  have hIA : 2 * B.r₂ ^ 2 ≤ 3 * L.prod * L.getLast hM.hne := by
    have := phi3ChainC2C_inv_IA hM.hchain hM.hne hL_pr; rwa [hM.hhead] at this
  have hhh : 224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2) ≤ 225 * B.P.p :=
    le_trans (Nat.mul_le_mul_left 224 D.hh_le) B.hp1_le
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hLpos : 0 < L.prod := list_prod_pos_c2c fun x hx ↦ (hL_pr x hx).1.pos
  have hM18 : 224 ^ 11 * 2 ^ 22 * 18 ^ 18 * B.P.p ^ 3 * B.q ^ 14 * B.r₁ ^ 14 * B.r₂ ^ 36 <
      225 ^ 11 * n ^ 7 * (B.P.m / radical B.P.m) ^ 72 := by
    have hIA18 := Nat.pow_le_pow_left hIA 18
    have hK18 := Nat.pow_lt_pow_left hK4 (by decide : 18 ≠ 0)
    have hn7 := Nat.pow_lt_pow_left D.hn_main (by decide : 7 ≠ 0)
    have hh11 := Nat.pow_le_pow_left hhh 11
    have h1 : 1 ≤ D.s_rem ^ 18 * D.v₁ ^ 22 * D.w_rem ^ 14 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hspos 18) (pow_pos hvpos 22)) (pow_pos hwpos 14)
    refine Nat.lt_of_mul_lt_mul_left (a := 3 ^ 18 * 2 ^ 7 * B.P.p ^ 11) ?_
    calc (3 ^ 18 * 2 ^ 7 * B.P.p ^ 11) *
          (224 ^ 11 * 2 ^ 22 * 18 ^ 18 * B.P.p ^ 3 * B.q ^ 14 * B.r₁ ^ 14 * B.r₂ ^ 36)
        = (224 * 2) ^ 11 * 54 ^ 18 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2) ^ 7 * (2 * B.r₂ ^ 2) ^ 18 := by ring
      _ ≤ ((224 * 2) ^ 11 * 54 ^ 18 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2) ^ 7 * (2 * B.r₂ ^ 2) ^ 18) *
            (D.s_rem ^ 18 * D.v₁ ^ 22 * D.w_rem ^ 14) := Nat.le_mul_of_pos_right _ h1
      _ = (224 * 2 * D.s_rem * D.v₁ ^ 2) ^ 11 * 54 ^ 18 *
            (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 7 * (2 * B.r₂ ^ 2) ^ 18 := by ring
      _ ≤ (224 * 2 * D.s_rem * D.v₁ ^ 2) ^ 11 * 54 ^ 18 *
            (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 7 *
            (3 * L.prod * L.getLast hM.hne) ^ 18 := Nat.mul_le_mul_left _ hIA18
      _ = 3 ^ 18 * (224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2)) ^ 11 *
            ((B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 7 *
             (54 * L.getLast hM.hne) ^ 18) := by ring
      _ ≤ 3 ^ 18 * (225 * B.P.p) ^ 11 *
            ((B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 7 *
             (54 * L.getLast hM.hne) ^ 18) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh11)
      _ < 3 ^ 18 * (225 * B.P.p) ^ 11 *
            ((2 * n) ^ 7 * ((B.P.m / radical B.P.m) ^ 4) ^ 18) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hn7 hK18) (by positivity)
      _ = (3 ^ 18 * 2 ^ 7 * B.P.p ^ 11) * (225 ^ 11 * n ^ 7 * (B.P.m / radical B.P.m) ^ 72) := by ring
  have hfinal : (224 ^ 11 * 2 ^ 22 * 18 ^ 18 * 289 ^ 7 * 5329 ^ 33) * B.P.p ^ 36 <
      (225 ^ 11 * 307 ^ 7 * 2187 ^ 9 * 1801 ^ 33) * n ^ 7 * (B.P.m / radical B.P.m) ^ 72 := by
    have hr1_7 := Nat.pow_le_pow_left B.hq_r12 7
    have htw9 := Nat.pow_lt_pow_left htw1 (by decide : 9 ≠ 0)
    have hq33 := Nat.pow_le_pow_left B.hp_q2 33
    refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 66 * B.r₁ ^ 14 * B.r₂ ^ 36) ?_
    calc (224 ^ 11 * 2 ^ 22 * 18 ^ 18 * 289 ^ 7 * 5329 ^ 33) * B.P.p ^ 36 *
            (B.q ^ 66 * B.r₁ ^ 14 * B.r₂ ^ 36)
        = 224 ^ 11 * 2 ^ 22 * 18 ^ 18 * 289 ^ 7 * B.P.p ^ 3 * B.q ^ 66 * B.r₁ ^ 14 * B.r₂ ^ 36 *
            (5329 * B.P.p) ^ 33 := by ring
      _ ≤ 224 ^ 11 * 2 ^ 22 * 18 ^ 18 * 289 ^ 7 * B.P.p ^ 3 * B.q ^ 66 * B.r₁ ^ 14 * B.r₂ ^ 36 *
            (1801 * B.q ^ 2) ^ 33 := Nat.mul_le_mul_left _ hq33
      _ = 224 ^ 11 * 2 ^ 22 * 18 ^ 18 * 1801 ^ 33 * B.P.p ^ 3 * B.q ^ 80 * B.r₁ ^ 14 * B.r₂ ^ 36 *
            ((289 * B.q) ^ 7 * (B.q ^ 5) ^ 9) := by ring
      _ < 224 ^ 11 * 2 ^ 22 * 18 ^ 18 * 1801 ^ 33 * B.P.p ^ 3 * B.q ^ 80 * B.r₁ ^ 14 * B.r₂ ^ 36 *
            ((307 * B.r₁ ^ 2) ^ 7 * (2187 * B.r₂ ^ 4) ^ 9) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hr1_7 htw9 (by positivity)) (by positivity)
      _ = (307 ^ 7 * 2187 ^ 9 * 1801 ^ 33) * (B.q ^ 66 * B.r₁ ^ 14 * B.r₂ ^ 36) *
            (224 ^ 11 * 2 ^ 22 * 18 ^ 18 * B.P.p ^ 3 * B.q ^ 14 * B.r₁ ^ 14 * B.r₂ ^ 36) := by ring
      _ < (307 ^ 7 * 2187 ^ 9 * 1801 ^ 33) * (B.q ^ 66 * B.r₁ ^ 14 * B.r₂ ^ 36) *
            (225 ^ 11 * n ^ 7 * (B.P.m / radical B.P.m) ^ 72) :=
          Nat.mul_lt_mul_of_pos_left hM18 (by positivity)
      _ = (225 ^ 11 * 307 ^ 7 * 2187 ^ 9 * 1801 ^ 33) * n ^ 7 * (B.P.m / radical B.P.m) ^ 72 *
            (B.q ^ 66 * B.r₁ ^ 14 * B.r₂ ^ 36) := by ring
  exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 36) (b := 7) (k := 72)
    (by decide) (by decide) (by norm_num) hfinal

/-- Helper: `E1` under `Tw2` closes to `167/280 < 43/72` whenever we have an `r₁^14` bonus
on `E1_K23_master` (cubing `hineq` to retain the full `r₁^32` power instead of capping at `r₁^30`). -/
private theorem c2c_E1_Tw2_of_r1_bonus14 {n C₁ D₁ : ℕ} (B : C2CBase n)
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hconst : D₁ * 2 ^ 12 ≤ C₁)
    (hineq : C₁ * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46 <
      D₁ * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hC1_pos : 0 < C₁ := by
    by_contra h0; have : C₁ = 0 := by omega
    rw [this, zero_mul, zero_mul, zero_mul, zero_mul] at hineq
    have hD0 : D₁ = 0 := by
      have : D₁ * 2 ^ 12 ≤ 0 := by omega
      omega
    rw [hD0, zero_mul, zero_mul] at hineq; omega
  have hfinal : (C₁ ^ 3 * 5329 ^ 128) * B.P.p ^ 140 <
      (D₁ ^ 3 * 4 ^ 32 * 2 ^ 170 * 1801 ^ 128) * n ^ 27 * (B.P.m / radical B.P.m) ^ 276 := by
    have h3 := Nat.pow_lt_pow_left hineq (by decide : 3 ≠ 0)
    have hq128 := Nat.pow_le_pow_left B.hp_q2 128
    have htw32 := Nat.pow_le_pow_left htw2 32
    have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 170 ≠ 0)
    refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 256 * B.r₂ ^ 170) ?_
    calc (C₁ ^ 3 * 5329 ^ 128) * B.P.p ^ 140 * (B.q ^ 256 * B.r₂ ^ 170)
        = C₁ ^ 3 * B.P.p ^ 12 * B.q ^ 256 * B.r₂ ^ 170 * (5329 * B.P.p) ^ 128 := by ring
      _ ≤ C₁ ^ 3 * B.P.p ^ 12 * B.q ^ 256 * B.r₂ ^ 170 * (1801 * B.q ^ 2) ^ 128 :=
          Nat.mul_le_mul_left _ hq128
      _ = C₁ ^ 3 * 1801 ^ 128 * B.P.p ^ 12 * B.q ^ 54 * B.r₂ ^ 138 * B.q ^ 256 *
            (B.q * B.r₂) ^ 32 * B.q ^ 170 := by ring
      _ ≤ C₁ ^ 3 * 1801 ^ 128 * B.P.p ^ 12 * B.q ^ 54 * B.r₂ ^ 138 * B.q ^ 256 *
            (4 * B.r₁ ^ 3) ^ 32 * B.q ^ 170 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw32)
      _ < C₁ ^ 3 * 1801 ^ 128 * B.P.p ^ 12 * B.q ^ 54 * B.r₂ ^ 138 * B.q ^ 256 *
            (4 * B.r₁ ^ 3) ^ 32 * (2 * B.r₂) ^ 170 :=
          Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
      _ = (4 ^ 32 * 2 ^ 170 * 1801 ^ 128) * (B.q ^ 256 * B.r₂ ^ 170) *
            (C₁ * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46) ^ 3 := by ring
      _ < (4 ^ 32 * 2 ^ 170 * 1801 ^ 128) * (B.q ^ 256 * B.r₂ ^ 170) *
            (D₁ * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left h3 (by positivity)
      _ = (D₁ ^ 3 * 4 ^ 32 * 2 ^ 170 * 1801 ^ 128) * n ^ 27 * (B.P.m / radical B.P.m) ^ 276 *
            (B.q ^ 256 * B.r₂ ^ 170) := by ring
  have hconst_full : D₁ ^ 3 * 4 ^ 32 * 2 ^ 170 * 1801 ^ 128 ≤
      C₁ ^ 3 * 5329 ^ 128 * 15 ^ (2 * 140 - 276) := by
    have h16 : 2 ^ 25 * 1801 ^ 16 ≤ 5329 ^ 16 := by norm_num
    have h128 : 2 ^ 200 * 1801 ^ 128 ≤ 5329 ^ 128 := by
      calc 2 ^ 200 * 1801 ^ 128 = (2 ^ 25 * 1801 ^ 16) ^ 8 := by ring
        _ ≤ (5329 ^ 16) ^ 8 := Nat.pow_le_pow_left h16 8
        _ = 5329 ^ 128 := by ring
    have hD3 : D₁ ^ 3 * 2 ^ 34 ≤ C₁ ^ 3 * 15 ^ (2 * 140 - 276) := by
      have h3c : (D₁ * 2 ^ 12) ^ 3 ≤ C₁ ^ 3 := Nat.pow_le_pow_left hconst 3
      calc D₁ ^ 3 * 2 ^ 34 ≤ D₁ ^ 3 * 2 ^ 36 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide))
        _ = (D₁ * 2 ^ 12) ^ 3 := by ring
        _ ≤ C₁ ^ 3 := h3c
        _ = C₁ ^ 3 * 1 := (mul_one _).symm
        _ ≤ C₁ ^ 3 * 15 ^ (2 * 140 - 276) := Nat.mul_le_mul_left _ (by decide)
    calc D₁ ^ 3 * 4 ^ 32 * 2 ^ 170 * 1801 ^ 128
        = (D₁ ^ 3 * 2 ^ 34) * (2 ^ 200 * 1801 ^ 128) := by ring
      _ ≤ (C₁ ^ 3 * 15 ^ (2 * 140 - 276)) * 5329 ^ 128 := Nat.mul_le_mul hD3 h128
      _ = C₁ ^ 3 * 5329 ^ 128 * 15 ^ (2 * 140 - 276) := by ring
  exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 140) (b := 27) (k := 276)
    (by decide) (by decide) hconst_full hfinal

/-- **[Core 2 — 1-Step `w`-Chase for `E1 + Tw2 + SR1 + S5`]**:
Extracts `w ∣ D.w_rem` (`r₁ ∣ w^2 + w + 1`) and dispatches a single factor `w ∣ P.index` across
all 8 buckets (`k, m₂, v₁, s_rem, w', r₁, r₂, Tail`), closing every case strictly `< 43/72`. -/
private theorem c2c_E1_SR1_S5_w_chase {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4)
    (hM1 : 18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2 <
      n * (B.P.m / radical B.P.m) ^ 4)
    (hM23 : 224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
      D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18 < 225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92)
    (hSR1' : 289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4)
    (hS3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1) (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hw0 : D.w_rem ≠ 0 := hwpos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_ne3 : w ≠ 3 := fun h3 ↦ by
    have h13 : B.r₁ ∣ 13 := by simpa [h3] using hr1_w
    have := Nat.le_of_dvd (by decide) h13; have := B.hr1_17; omega
  have hw_notin : w ∉ L := fun h ↦ hw_pf.2.2.2.2 (hM.hval w h).2.2.2.1
  have hw_le_wrem : w ≤ D.w_rem := Nat.le_of_dvd hwpos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  have h2r1_3wrem2 : 2 * B.r₁ < 3 * D.w_rem ^ 2 :=
    lt_of_lt_of_le h2r1_3w2 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw_le_wrem 2))
  set w' := D.w_rem / w
  have hw_mul : w * w' = D.w_rem := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hw_mem)
  have hw'_pos : 0 < w' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hw_mul; omega
  have hcop_ww' : Nat.Coprime w w' := hw_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
    have hw2 : w ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw_mul, hz]; ring⟩
    exact hw_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf w (by rwa [sq] at hw2)))
  have hσw_sp : σ 1 (D.w_rem ^ 2) = σ 1 (w ^ 2) * σ 1 (w' ^ 2) := by
    rw [← hw_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ww'.pow 2 2)
  have hσw'_lt : σ 1 (w' ^ 2) < 2 * w' ^ 2 := by
    have hw2_le : w ^ 2 ≤ σ 1 (w ^ 2) := by rw [sigma_one_prime_sq_c2c hw_p]; omega
    have hmul : w ^ 2 * σ 1 (w' ^ 2) < w ^ 2 * (2 * w' ^ 2) := by
      calc w ^ 2 * σ 1 (w' ^ 2) ≤ σ 1 (w ^ 2) * σ 1 (w' ^ 2) := Nat.mul_le_mul_right _ hw2_le
        _ = σ 1 (D.w_rem ^ 2) := hσw_sp.symm
        _ < 2 * D.w_rem ^ 2 := D.hσw_lt
        _ = w ^ 2 * (2 * w' ^ 2) := by rw [← hw_mul]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hw_idx : w ∣ B.P.index := by
    have hm2_eq := (alpha_one_basic_eqs_oc B.P B.hα1).2.2.1
    exact (hw_p.coprime_iff_not_dvd.mpr hw_pf.2.2.2.2).dvd_of_dvd_mul_left
      (hm2_eq ▸ dvd_trans (Nat.dvd_of_mem_primeFactors hw_pf.1) (dvd_pow_self _ (by decide)))
  set Tail := (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod
  have hw_rest : w ∣ B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
      σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2) := by
    have hL_prod : (L.map (fun x ↦ σ 1 (x ^ 2))).prod = σ 1 (B.r₂ ^ 2) * Tail := by
      cases hL : L with
      | nil => exact absurd hL hM.hne
      | cons a t =>
        have ha : a = B.r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
        subst ha; dsimp only [Tail]; simp only [hL, List.map_cons, List.prod_cons, List.tail_cons]
    have hid : B.P.index = σ 1 (w ^ 2) *
        (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
          σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) := by
      rw [D.hidx_eq, hσw_sp, hL_prod]; ring
    exact (coprime_prime_sigma_one_prime_pow hw_p 2).dvd_of_dvd_mul_left (hid ▸ hw_idx)
  -- Shared baseline `h9` and `h9_q25`:
  have h9 : 9 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 < n * (B.P.m / radical B.P.m) ^ 4 := by
    have h1 : 2 * (9 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2) <
        2 * (n * (B.P.m / radical B.P.m) ^ 4) := by
      calc 2 * (9 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2)
          = (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) * B.r₁ := by ring
        _ < (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) * (2 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ ≤ (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * (2 * D.w_rem ^ 2)) * D.s_rem :=
            Nat.le_mul_of_pos_right _ hspos
        _ = 2 * (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 2 * (n * (B.P.m / radical B.P.m) ^ 4) := Nat.mul_lt_mul_of_pos_left hM1 (by decide)
    exact Nat.lt_of_mul_lt_mul_left h1
  have h9_q25 : (9 ^ 4 * 289 ^ 9) * B.P.p ^ 8 * B.q ^ 25 <
      ((27 * 307 ^ 3) ^ 3 * 2 ^ 8) * n ^ 4 * (B.P.m / radical B.P.m) ^ 16 := by
    have h4 := Nat.pow_lt_pow_left h9 (by decide : 4 ≠ 0)
    have hsr3 := Nat.pow_le_pow_left hSR1' 3
    have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 8 ≠ 0)
    refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 12 * B.r₂ ^ 8) ?_
    calc (9 ^ 4 * 289 ^ 9) * B.P.p ^ 8 * B.q ^ 25 * (B.r₁ ^ 12 * B.r₂ ^ 8)
        = 9 ^ 4 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8 * ((289 ^ 3 * B.q ^ 3) ^ 3 * B.q ^ 8) := by ring
      _ < 9 ^ 4 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8 * ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 3 * (2 * B.r₂) ^ 8) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr3 h2r2 (by positivity)) (by positivity)
      _ = ((27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (B.r₁ ^ 12 * B.r₂ ^ 8) *
            (9 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 4 := by ring
      _ < ((27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (B.r₁ ^ 12 * B.r₂ ^ 8) *
            (n * (B.P.m / radical B.P.m) ^ 4) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
      _ = ((27 * 307 ^ 3) ^ 3 * 2 ^ 8) * n ^ 4 * (B.P.m / radical B.P.m) ^ 16 *
            (B.r₁ ^ 12 * B.r₂ ^ 8) := by ring
  -- Shared finisher from `C_b * p^4 * q^4 * r₁^7 * r₂^4 < D_b * n^2 * K^8` (`a=85, b=16, k=64`):
  have close_r17_K8 : ∀ C_b D_b : ℕ, 0 < C_b → D_b ≤ 3 ^ 10 * C_b →
      C_b * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < D_b * n ^ 2 * (B.P.m / radical B.P.m) ^ 8 →
      (radical n) ^ 72 < n ^ 43 := fun C_b D_b hCb_pos hCD h7 ↦ by
    have hfinal : (C_b ^ 8 * 289 ^ 42 * 5329 ^ 53) * B.P.p ^ 85 <
        (D_b ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53) * n ^ 16 * (B.P.m / radical B.P.m) ^ 64 := by
      have h8 := Nat.pow_lt_pow_left h7 (by decide : 8 ≠ 0)
      have hsr14 := Nat.pow_le_pow_left hSR1' 14
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 32 ≠ 0)
      have hq53 := Nat.pow_le_pow_left B.hp_q2 53
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 106 * B.r₁ ^ 56 * B.r₂ ^ 32) ?_
      calc (C_b ^ 8 * 289 ^ 42 * 5329 ^ 53) * B.P.p ^ 85 * (B.q ^ 106 * B.r₁ ^ 56 * B.r₂ ^ 32)
          = C_b ^ 8 * 289 ^ 42 * B.P.p ^ 32 * B.q ^ 106 * B.r₁ ^ 56 * B.r₂ ^ 32 * (5329 * B.P.p) ^ 53 := by ring
        _ ≤ C_b ^ 8 * 289 ^ 42 * B.P.p ^ 32 * B.q ^ 106 * B.r₁ ^ 56 * B.r₂ ^ 32 * (1801 * B.q ^ 2) ^ 53 :=
            Nat.mul_le_mul_left _ hq53
        _ = C_b ^ 8 * 1801 ^ 53 * B.P.p ^ 32 * B.q ^ 138 * B.r₁ ^ 56 * B.r₂ ^ 32 *
              ((289 ^ 3 * B.q ^ 3) ^ 14 * B.q ^ 32) := by ring
        _ < C_b ^ 8 * 1801 ^ 53 * B.P.p ^ 32 * B.q ^ 138 * B.r₁ ^ 56 * B.r₂ ^ 32 *
              ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 14 * (2 * B.r₂) ^ 32) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr14 h2r2 (by positivity)) (by positivity)
        _ = ((27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53) * (B.q ^ 106 * B.r₁ ^ 56 * B.r₂ ^ 32) *
              (C_b * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) ^ 8 := by ring
        _ < ((27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53) * (B.q ^ 106 * B.r₁ ^ 56 * B.r₂ ^ 32) *
              (D_b * n ^ 2 * (B.P.m / radical B.P.m) ^ 8) ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = (D_b ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53) * n ^ 16 *
              (B.P.m / radical B.P.m) ^ 64 * (B.q ^ 106 * B.r₁ ^ 56 * B.r₂ ^ 32) := by ring
    have hconst : D_b ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53 ≤
        C_b ^ 8 * 289 ^ 42 * 5329 ^ 53 * 15 ^ (2 * 85 - 64) := by
      have hD8 : D_b ^ 8 ≤ (3 ^ 10) ^ 8 * C_b ^ 8 := by
        calc D_b ^ 8 ≤ (3 ^ 10 * C_b) ^ 8 := Nat.pow_le_pow_left hCD 8
          _ = (3 ^ 10) ^ 8 * C_b ^ 8 := by ring
      have hnum : (3 ^ 10) ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53 ≤
          289 ^ 42 * 5329 ^ 53 * 15 ^ (2 * 85 - 64) := by norm_num
      calc D_b ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53
          ≤ ((3 ^ 10) ^ 8 * C_b ^ 8) * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD8))
        _ = C_b ^ 8 * ((3 ^ 10) ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 53) := by ring
        _ ≤ C_b ^ 8 * (289 ^ 42 * 5329 ^ 53 * 15 ^ (2 * 85 - 64)) := Nat.mul_le_mul_left _ hnum
        _ = C_b ^ 8 * 289 ^ 42 * 5329 ^ 53 * 15 ^ (2 * 85 - 64) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 85) (b := 16) (k := 64)
      (by decide) (by decide) hconst hfinal
  by_cases hwk : w ∣ B.k
  · -- Bucket 1: `w ∣ k` ⇒ `p^8 < C * q^13` ⇒ `(a = 22, b = 4, k = 16)`
    have hw_le_k : w ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hwk
    have hwp : 5329 * w * B.P.p ≤ 5403 * B.q ^ 2 := by
      have h1 : w * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right _ hw_le_k
      have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
      calc 5329 * w * B.P.p = 5329 * (w * B.P.p) := by ring
        _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
        _ ≤ 5403 * B.q ^ 2 := h2
    have hp8_q13 : (16 * 5329 ^ 8 * 289 ^ 3) * B.P.p ^ 8 < (81 * 5403 ^ 8 * 27 * 307 ^ 3) * B.q ^ 13 := by
      have h2r1p2 : 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 < 3 * 5403 ^ 2 * B.q ^ 4 := by
        have hsq := Nat.pow_le_pow_left hwp 2
        calc 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 = 5329 ^ 2 * B.P.p ^ 2 * (2 * B.r₁) := by ring
          _ < 5329 ^ 2 * B.P.p ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
          _ = 3 * (5329 * w * B.P.p) ^ 2 := by ring
          _ ≤ 3 * (5403 * B.q ^ 2) ^ 2 := Nat.mul_le_mul_left 3 hsq
          _ = 3 * 5403 ^ 2 * B.q ^ 4 := by ring
      have h4 := Nat.pow_lt_pow_left h2r1p2 (by decide : 4 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 3 * B.r₁ ^ 4) ?_
      calc (16 * 5329 ^ 8 * 289 ^ 3) * B.P.p ^ 8 * (B.q ^ 3 * B.r₁ ^ 4)
          = (289 ^ 3 * B.q ^ 3) * (2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2) ^ 4 := by ring
        _ < (27 * 307 ^ 3 * B.r₁ ^ 4) * (3 * 5403 ^ 2 * B.q ^ 4) ^ 4 :=
            Nat.mul_lt_mul_of_le_of_lt hSR1' h4 (by positivity)
        _ = (81 * 5403 ^ 8 * 27 * 307 ^ 3) * B.q ^ 13 * (B.q ^ 3 * B.r₁ ^ 4) := by ring
    have hfinal : (9 ^ 4 * 289 ^ 9 * (16 * 5329 ^ 8 * 289 ^ 3) * 5329 ^ 6) * B.P.p ^ 22 <
        ((27 * 307 ^ 3) ^ 3 * 2 ^ 8 * (81 * 5403 ^ 8 * 27 * 307 ^ 3) * 1801 ^ 6) * n ^ 4 *
          (B.P.m / radical B.P.m) ^ 16 := by
      have hq6 := Nat.pow_le_pow_left B.hp_q2 6
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 25) ?_
      calc (9 ^ 4 * 289 ^ 9 * (16 * 5329 ^ 8 * 289 ^ 3) * 5329 ^ 6) * B.P.p ^ 22 * B.q ^ 25
          = (9 ^ 4 * 289 ^ 9 * B.P.p ^ 8 * B.q ^ 25) *
              (((16 * 5329 ^ 8 * 289 ^ 3) * B.P.p ^ 8) * (5329 * B.P.p) ^ 6) := by ring
        _ < ((27 * 307 ^ 3) ^ 3 * 2 ^ 8 * n ^ 4 * (B.P.m / radical B.P.m) ^ 16) *
              (((81 * 5403 ^ 8 * 27 * 307 ^ 3) * B.q ^ 13) * (1801 * B.q ^ 2) ^ 6) :=
            Nat.mul_lt_mul_of_lt_of_lt h9_q25
              (Nat.mul_lt_mul_of_lt_of_le' hp8_q13 hq6 (by positivity))
        _ = ((27 * 307 ^ 3) ^ 3 * 2 ^ 8 * (81 * 5403 ^ 8 * 27 * 307 ^ 3) * 1801 ^ 6) * n ^ 4 *
              (B.P.m / radical B.P.m) ^ 16 * B.q ^ 25 := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 22) (b := 4) (k := 16)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hwm2 : w ∣ σ 1 (D.m₂ ^ 2)
  · -- Bucket 2: `w ∣ σ(m₂^2)` ⇒ `1944^4 * 289^3 * q^3 < 27 * 307^3 * K^32` ⇒ `(a = 63, b = 12, k = 80)`
    have hK4_w : 54 * w < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D hw_p hwm2
    have hq3_K32 : (1944 ^ 4 * 289 ^ 3) * B.q ^ 3 < (27 * 307 ^ 3) * (B.P.m / radical B.P.m) ^ 32 := by
      have h1944 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
        have hsq := Nat.pow_lt_pow_left hK4_w (by decide : 2 ≠ 0)
        have hmul : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
          calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
            _ < 54 ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by decide)
            _ = 3 * (54 * w) ^ 2 := by ring
            _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h4 := Nat.pow_lt_pow_left h1944 (by decide : 4 ≠ 0)
      calc (1944 ^ 4 * 289 ^ 3) * B.q ^ 3 = 1944 ^ 4 * (289 ^ 3 * B.q ^ 3) := by ring
        _ ≤ 1944 ^ 4 * (27 * 307 ^ 3 * B.r₁ ^ 4) := Nat.mul_le_mul_left _ hSR1'
        _ = (27 * 307 ^ 3) * (1944 * B.r₁) ^ 4 := by ring
        _ < (27 * 307 ^ 3) * ((B.P.m / radical B.P.m) ^ 8) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
        _ = (27 * 307 ^ 3) * (B.P.m / radical B.P.m) ^ 32 := by ring
    have hfinal : ((9 ^ 4 * 289 ^ 9) ^ 3 * (1944 ^ 4 * 289 ^ 3) * 5329 ^ 39) * B.P.p ^ 63 <
        (((27 * 307 ^ 3) ^ 3 * 2 ^ 8) ^ 3 * (27 * 307 ^ 3) * 1801 ^ 39) * n ^ 12 *
          (B.P.m / radical B.P.m) ^ 80 := by
      have h3 := Nat.pow_lt_pow_left h9_q25 (by decide : 3 ≠ 0)
      have hq39 := Nat.pow_le_pow_left B.hp_q2 39
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 78) ?_
      calc ((9 ^ 4 * 289 ^ 9) ^ 3 * (1944 ^ 4 * 289 ^ 3) * 5329 ^ 39) * B.P.p ^ 63 * B.q ^ 78
          = ((9 ^ 4 * 289 ^ 9) * B.P.p ^ 8 * B.q ^ 25) ^ 3 *
              (((1944 ^ 4 * 289 ^ 3) * B.q ^ 3) * (5329 * B.P.p) ^ 39) := by ring
        _ < (((27 * 307 ^ 3) ^ 3 * 2 ^ 8) * n ^ 4 * (B.P.m / radical B.P.m) ^ 16) ^ 3 *
              (((27 * 307 ^ 3) * (B.P.m / radical B.P.m) ^ 32) * (1801 * B.q ^ 2) ^ 39) :=
            Nat.mul_lt_mul_of_lt_of_lt h3 (Nat.mul_lt_mul_of_lt_of_le' hq3_K32 hq39 (by positivity))
        _ = (((27 * 307 ^ 3) ^ 3 * 2 ^ 8) ^ 3 * (27 * 307 ^ 3) * 1801 ^ 39) * n ^ 12 *
              (B.P.m / radical B.P.m) ^ 80 * B.q ^ 78 := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 63) (b := 12) (k := 80)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hwv1 : w ∣ σ 1 (D.v₁ ^ 2)
  · -- Bucket 3: `w ∣ σ(v₁^2)` ⇒ `r₁ < 6 * v₁^4`, plug into `hM23^2` (`a = 97, b = 18, k = 184`)
    have hw_lt : w < 2 * D.v₁ ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hvpos 2)) hwv1) (B.sigma_v1_lt hM D)
    have hr1_6v4 : B.r₁ < 6 * D.v₁ ^ 4 := by
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have hmul : 2 * B.r₁ < 2 * (6 * D.v₁ ^ 4) := by
        calc 2 * B.r₁ < 3 * w ^ 2 := h2r1_3w2
          _ < 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2 * (6 * D.v₁ ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hM_r34 : (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 34 * B.r₂ ^ 46 <
        (225 ^ 14 * 6 ^ 7 * 3 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
      have hv7 := Nat.pow_lt_pow_left hr1_6v4 (by decide : 7 ≠ 0)
      have hw9 := Nat.pow_lt_pow_left h2r1_3wrem2 (by decide : 9 ≠ 0)
      calc (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 34 * B.r₂ ^ 46
          = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              (B.r₁ ^ 7 * (2 * B.r₁) ^ 9) := by ring
        _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              ((6 * D.v₁ ^ 4) ^ 7 * (3 * D.w_rem ^ 2) ^ 9) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hv7 hw9) (by positivity)
        _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
              ((6 * D.v₁ ^ 4) ^ 7 * (3 * D.w_rem ^ 2) ^ 9)) * D.s_rem ^ 23 :=
            Nat.le_mul_of_pos_right _ (pow_pos hspos 23)
        _ = (6 ^ 7 * 3 ^ 9) * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
              D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
        _ < (6 ^ 7 * 3 ^ 9) * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
            Nat.mul_lt_mul_of_pos_left hM23 (by positivity)
        _ = (225 ^ 14 * 6 ^ 7 * 3 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by ring
    have hfinal : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 51 * 5329 ^ 89) * B.P.p ^ 97 <
        ((225 ^ 14 * 6 ^ 7 * 3 ^ 9) ^ 2 * (27 * 307 ^ 3) ^ 17 * 2 ^ 91 * 1801 ^ 89) * n ^ 18 *
          (B.P.m / radical B.P.m) ^ 184 := by
      have h2 := Nat.pow_lt_pow_left hM_r34 (by decide : 2 ≠ 0)
      have hsr17 := Nat.pow_le_pow_left hSR1' 17
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 91 ≠ 0)
      have hq89 := Nat.pow_le_pow_left B.hp_q2 89
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 178 * B.r₁ ^ 68 * B.r₂ ^ 91) ?_
      calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 51 * 5329 ^ 89) * B.P.p ^ 97 *
              (B.q ^ 178 * B.r₁ ^ 68 * B.r₂ ^ 91)
          = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 51 * B.P.p ^ 8 * B.q ^ 178 *
              B.r₁ ^ 68 * B.r₂ ^ 91 * (5329 * B.P.p) ^ 89 := by ring
        _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 51 * B.P.p ^ 8 * B.q ^ 178 *
              B.r₁ ^ 68 * B.r₂ ^ 91 * (1801 * B.q ^ 2) ^ 89 := Nat.mul_le_mul_left _ hq89
        _ = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 1801 ^ 89 * B.P.p ^ 8 * B.q ^ 214 *
              B.r₁ ^ 68 * B.r₂ ^ 91 * ((289 ^ 3 * B.q ^ 3) ^ 17 * B.q ^ 91) := by ring
        _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 1801 ^ 89 * B.P.p ^ 8 * B.q ^ 214 *
              B.r₁ ^ 68 * B.r₂ ^ 91 * ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 17 * (2 * B.r₂) ^ 91) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr17 h2r2 (by positivity)) (by positivity)
        _ ≤ ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 1801 ^ 89 * B.P.p ^ 8 * B.q ^ 214 *
              B.r₁ ^ 68 * B.r₂ ^ 91 * ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 17 * (2 * B.r₂) ^ 91)) * B.r₂ :=
            Nat.le_mul_of_pos_right _ hr2pos
        _ = ((27 * 307 ^ 3) ^ 17 * 2 ^ 91 * 1801 ^ 89) * (B.q ^ 178 * B.r₁ ^ 68 * B.r₂ ^ 91) *
              ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 34 * B.r₂ ^ 46) ^ 2 := by ring
        _ < ((27 * 307 ^ 3) ^ 17 * 2 ^ 91 * 1801 ^ 89) * (B.q ^ 178 * B.r₁ ^ 68 * B.r₂ ^ 91) *
              ((225 ^ 14 * 6 ^ 7 * 3 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((225 ^ 14 * 6 ^ 7 * 3 ^ 9) ^ 2 * (27 * 307 ^ 3) ^ 17 * 2 ^ 91 * 1801 ^ 89) * n ^ 18 *
              (B.P.m / radical B.P.m) ^ 184 * (B.q ^ 178 * B.r₁ ^ 68 * B.r₂ ^ 91) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 97) (b := 18) (k := 184)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hws : w ∣ σ 1 (D.s_rem ^ 2)
  · -- Bucket 4: `w ∣ σ(s_rem^2)` ⇒ `r₁ < 6 * s_rem^4`, plug into `hM23^2` (`a = 96, b = 18, k = 184`)
    have hw_lt : w < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hws) D.hσs_lt
    have hr1_6s4 : B.r₁ < 6 * D.s_rem ^ 4 := by
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have hmul : 2 * B.r₁ < 2 * (6 * D.s_rem ^ 4) := by
        calc 2 * B.r₁ < 3 * w ^ 2 := h2r1_3w2
          _ < 3 * (2 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2 * (6 * D.s_rem ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hM2_r64 : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2) * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 64 * B.r₂ ^ 92 <
        ((225 ^ 14 * 3 ^ 9) ^ 2 * 6 ^ 11) * n ^ 18 * (B.P.m / radical B.P.m) ^ 184 := by
      have hM2 := Nat.pow_lt_pow_left hM23 (by decide : 2 ≠ 0)
      have hs11 := Nat.pow_lt_pow_left hr1_6s4 (by decide : 11 ≠ 0)
      have hw18 := Nat.pow_lt_pow_left h2r1_3wrem2 (by decide : 18 ≠ 0)
      have hrest : 1 ≤ D.s_rem ^ 2 * D.v₁ ^ 56 := Nat.mul_pos (pow_pos hspos 2) (pow_pos hvpos 56)
      calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2) * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 64 * B.r₂ ^ 92
          ≤ (((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2) * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 64 * B.r₂ ^ 92) * B.r₁ :=
            Nat.le_mul_of_pos_right _ hr1pos
        _ = ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 36 * B.r₂ ^ 92) *
              (B.r₁ ^ 11 * (2 * B.r₁) ^ 18) := by ring
        _ < ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 36 * B.r₂ ^ 92) *
              ((6 * D.s_rem ^ 4) ^ 11 * (3 * D.w_rem ^ 2) ^ 18) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hs11 hw18) (by positivity)
        _ ≤ ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 36 * B.r₂ ^ 92 *
              ((6 * D.s_rem ^ 4) ^ 11 * (3 * D.w_rem ^ 2) ^ 18)) * (D.s_rem ^ 2 * D.v₁ ^ 56) :=
            Nat.le_mul_of_pos_right _ hrest
        _ = (3 ^ 18 * 6 ^ 11) * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
              D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) ^ 2 := by ring
        _ < (3 ^ 18 * 6 ^ 11) * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hM2 (by positivity)
        _ = ((225 ^ 14 * 3 ^ 9) ^ 2 * 6 ^ 11) * n ^ 18 * (B.P.m / radical B.P.m) ^ 184 := by ring
    have hfinal : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 48 * 5329 ^ 88) * B.P.p ^ 96 <
        ((225 ^ 14 * 3 ^ 9) ^ 2 * 6 ^ 11 * (27 * 307 ^ 3) ^ 16 * 2 ^ 92 * 1801 ^ 88) * n ^ 18 *
          (B.P.m / radical B.P.m) ^ 184 := by
      have hsr16 := Nat.pow_le_pow_left hSR1' 16
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 92 ≠ 0)
      have hq88 := Nat.pow_le_pow_left B.hp_q2 88
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 176 * B.r₁ ^ 64 * B.r₂ ^ 92) ?_
      calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 48 * 5329 ^ 88) * B.P.p ^ 96 *
              (B.q ^ 176 * B.r₁ ^ 64 * B.r₂ ^ 92)
          = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 48 * B.P.p ^ 8 * B.q ^ 176 *
              B.r₁ ^ 64 * B.r₂ ^ 92 * (5329 * B.P.p) ^ 88 := by ring
        _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 289 ^ 48 * B.P.p ^ 8 * B.q ^ 176 *
              B.r₁ ^ 64 * B.r₂ ^ 92 * (1801 * B.q ^ 2) ^ 88 := Nat.mul_le_mul_left _ hq88
        _ = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 1801 ^ 88 * B.P.p ^ 8 * B.q ^ 212 *
              B.r₁ ^ 64 * B.r₂ ^ 92 * ((289 ^ 3 * B.q ^ 3) ^ 16 * B.q ^ 92) := by ring
        _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2 * 1801 ^ 88 * B.P.p ^ 8 * B.q ^ 212 *
              B.r₁ ^ 64 * B.r₂ ^ 92 * ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 16 * (2 * B.r₂) ^ 92) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr16 h2r2 (by positivity)) (by positivity)
        _ = ((27 * 307 ^ 3) ^ 16 * 2 ^ 92 * 1801 ^ 88) * (B.q ^ 176 * B.r₁ ^ 64 * B.r₂ ^ 92) *
              (((224 ^ 14 * 2 ^ 28 * 18 ^ 23 * 2 ^ 9) ^ 2) * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 64 * B.r₂ ^ 92) := by ring
        _ < ((27 * 307 ^ 3) ^ 16 * 2 ^ 92 * 1801 ^ 88) * (B.q ^ 176 * B.r₁ ^ 64 * B.r₂ ^ 92) *
              (((225 ^ 14 * 3 ^ 9) ^ 2 * 6 ^ 11) * n ^ 18 * (B.P.m / radical B.P.m) ^ 184) :=
            Nat.mul_lt_mul_of_pos_left hM2_r64 (by positivity)
        _ = ((225 ^ 14 * 3 ^ 9) ^ 2 * 6 ^ 11 * (27 * 307 ^ 3) ^ 16 * 2 ^ 92 * 1801 ^ 88) * n ^ 18 *
              (B.P.m / radical B.P.m) ^ 184 * (B.q ^ 176 * B.r₁ ^ 64 * B.r₂ ^ 92) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 96) (b := 18) (k := 184)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hww' : w ∣ σ 1 (w' ^ 2)
  · -- Bucket 5: `w ∣ σ(w'^2)` ⇒ `2 * r₁^3 < 27 * w_rem^4` ⇒ `close_r17_K8` (`85:16`)
    have hw_lt : w < 2 * w' ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2)) hww') hσw'_lt
    have hw_rem4 : 2 * B.r₁ ^ 3 < 27 * D.w_rem ^ 4 := by
      have h3 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 3 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have hmul : 4 * (2 * B.r₁ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
        calc 4 * (2 * B.r₁ ^ 3) = (2 * B.r₁) ^ 3 := by ring
          _ < (3 * w ^ 2) ^ 3 := h3
          _ = 27 * w ^ 4 * w ^ 2 := by ring
          _ < 27 * w ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 4 * (27 * (w * w') ^ 4) := by ring
          _ = 4 * (27 * D.w_rem ^ 4) := by rw [hw_mul]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h7 : (2 * 18 ^ 2) * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 <
        27 * n ^ 2 * (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hM1 (by decide : 2 ≠ 0)
      calc (2 * 18 ^ 2) * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4
          = (18 ^ 2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4) * (2 * B.r₁ ^ 3) := by ring
        _ < (18 ^ 2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4) * (27 * D.w_rem ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hw_rem4 (by positivity)
        _ ≤ (18 ^ 2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (27 * D.w_rem ^ 4)) * D.s_rem ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos hspos 2)
        _ = 27 * (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
        _ < 27 * (n * (B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * n ^ 2 * (B.P.m / radical B.P.m) ^ 8 := by ring
    exact close_r17_K8 (2 * 18 ^ 2) 27 (by decide) (by norm_num) h7
  by_cases hwr1 : w ∣ σ 1 (B.r₁ ^ 2)
  · -- Bucket 6: `w ∣ r₁^2+r₁+1` ⇒ `r₁^2 < 2 * w^3` ⇒ `(a = 63, b = 12, k = 48)`
    rw [sigma_one_prime_sq_c2c B.hr₁_p] at hwr1
    have hw_mod3 : w % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hw_p hw_ne3 hwr1
    have hw7 : 7 ≤ w := by have := hw_p.two_le; have := Nat.odd_iff.mp hw_odd; omega
    obtain ⟨j, hj_raw⟩ := hr1_w
    have hj : w ^ 2 + w + 1 = j * B.r₁ := by rw [hj_raw, mul_comm]
    have hj3 : 3 ≤ j := by
      have h3j : 3 ∣ j * B.r₁ := hj ▸ three_dvd_quad_of_mod3_eq_one_c2c hw_mod3
      have h3 : 3 ∣ j := ((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).dvd_of_dvd_mul_right h3j
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj; omega) h3
    have hrecip : B.r₁ ^ 2 < 2 * w ^ 3 := c2c_phi3_mutual_reciprocity_lt2 hw7 hj3 hj hwr1
    have h10 : 18 ^ 3 * B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 10 * B.r₂ ^ 6 <
        4 * n ^ 3 * (B.P.m / radical B.P.m) ^ 12 := by
      have h3 := Nat.pow_lt_pow_left hM1 (by decide : 3 ≠ 0)
      have hr4 : B.r₁ ^ 4 < 4 * D.w_rem ^ 6 := by
        have hsq := Nat.pow_lt_pow_left hrecip (by decide : 2 ≠ 0)
        calc B.r₁ ^ 4 = (B.r₁ ^ 2) ^ 2 := by ring
          _ < (2 * w ^ 3) ^ 2 := hsq
          _ = 4 * w ^ 6 := by ring
          _ ≤ 4 * D.w_rem ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hw_le_wrem 6)
      calc 18 ^ 3 * B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 10 * B.r₂ ^ 6
          = (18 ^ 3 * B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 6) * B.r₁ ^ 4 := by ring
        _ < (18 ^ 3 * B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 6) * (4 * D.w_rem ^ 6) :=
            Nat.mul_lt_mul_of_pos_left hr4 (by positivity)
        _ ≤ (18 ^ 3 * B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 6 * (4 * D.w_rem ^ 6)) * D.s_rem ^ 3 :=
            Nat.le_mul_of_pos_right _ (pow_pos hspos 3)
        _ = 4 * (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 3 := by ring
        _ < 4 * (n * (B.P.m / radical B.P.m) ^ 4) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
        _ = 4 * n ^ 3 * (B.P.m / radical B.P.m) ^ 12 := by ring
    have hfinal : (18 ^ 12 * 289 ^ 30 * 5329 ^ 39) * B.P.p ^ 63 <
        (16 ^ 2 * (27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 39) * n ^ 12 * (B.P.m / radical B.P.m) ^ 48 := by
      have h4 := Nat.pow_lt_pow_left h10 (by decide : 4 ≠ 0)
      have hsr10 := Nat.pow_le_pow_left hSR1' 10
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 24 ≠ 0)
      have hq39 := Nat.pow_le_pow_left B.hp_q2 39
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 78 * B.r₁ ^ 40 * B.r₂ ^ 24) ?_
      calc (18 ^ 12 * 289 ^ 30 * 5329 ^ 39) * B.P.p ^ 63 * (B.q ^ 78 * B.r₁ ^ 40 * B.r₂ ^ 24)
          = 18 ^ 12 * 289 ^ 30 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 40 * B.r₂ ^ 24 * (5329 * B.P.p) ^ 39 := by ring
        _ ≤ 18 ^ 12 * 289 ^ 30 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 40 * B.r₂ ^ 24 * (1801 * B.q ^ 2) ^ 39 :=
            Nat.mul_le_mul_left _ hq39
        _ = 18 ^ 12 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 40 * B.r₂ ^ 24 *
              ((289 ^ 3 * B.q ^ 3) ^ 10 * B.q ^ 24) := by ring
        _ < 18 ^ 12 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 40 * B.r₂ ^ 24 *
              ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 10 * (2 * B.r₂) ^ 24) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr10 h2r2 (by positivity)) (by positivity)
        _ = ((27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 40 * B.r₂ ^ 24) *
              (18 ^ 3 * B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 10 * B.r₂ ^ 6) ^ 4 := by ring
        _ < ((27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 40 * B.r₂ ^ 24) *
              (4 * n ^ 3 * (B.P.m / radical B.P.m) ^ 12) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ = (16 ^ 2 * (27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 39) * n ^ 12 *
              (B.P.m / radical B.P.m) ^ 48 * (B.q ^ 78 * B.r₁ ^ 40 * B.r₂ ^ 24) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 63) (b := 12) (k := 48)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hwr2 : w ∣ σ 1 (B.r₂ ^ 2)
  · -- Bucket 7: `w ∣ r₂^2+r₂+1` ⇒ `8 * q^2 * r₁^3 < 27 * r₂^4` ⇒ `(a = 83, b = 16, k = 64)`
    rw [sigma_one_prime_sq_c2c B.hr₂_p] at hwr2
    have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
    have hcop_qw : Nat.Coprime B.q w := (Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm
    have hcop_r1w : Nat.Coprime B.r₁ w := (Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm
    have hd : B.q * B.r₁ * w ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
      (hcop_qw.mul_left hcop_r1w).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hwr2
    have hwr2_b : 8 * B.q ^ 2 * B.r₁ ^ 3 < 27 * B.r₂ ^ 4 := by
      have h1 : 2 * (B.q * B.r₁ * w) < 3 * B.r₂ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
      have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      calc 8 * B.q ^ 2 * B.r₁ ^ 3 = 4 * B.q ^ 2 * B.r₁ ^ 2 * (2 * B.r₁) := by ring
        _ < 4 * B.q ^ 2 * B.r₁ ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ = 3 * (2 * (B.q * B.r₁ * w)) ^ 2 := by ring
        _ < 3 * (3 * B.r₂ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * B.r₂ ^ 4 := by ring
    have hfinal : (9 ^ 16 * 8 ^ 8 * 289 ^ 54 * 5329 ^ 51) * B.P.p ^ 83 <
        (27 ^ 8 * (27 * 307 ^ 3) ^ 18 * 1801 ^ 51) * n ^ 16 * (B.P.m / radical B.P.m) ^ 64 := by
      have h16 := Nat.pow_lt_pow_left h9 (by decide : 16 ≠ 0)
      have hw8 := Nat.pow_lt_pow_left hwr2_b (by decide : 8 ≠ 0)
      have hsr18 := Nat.pow_le_pow_left hSR1' 18
      have hq51 := Nat.pow_le_pow_left B.hp_q2 51
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 102 * B.r₁ ^ 72 * B.r₂ ^ 32) ?_
      calc (9 ^ 16 * 8 ^ 8 * 289 ^ 54 * 5329 ^ 51) * B.P.p ^ 83 * (B.q ^ 102 * B.r₁ ^ 72 * B.r₂ ^ 32)
          = 9 ^ 16 * 8 ^ 8 * 289 ^ 54 * B.P.p ^ 32 * B.q ^ 102 * B.r₁ ^ 72 * B.r₂ ^ 32 * (5329 * B.P.p) ^ 51 := by ring
        _ ≤ 9 ^ 16 * 8 ^ 8 * 289 ^ 54 * B.P.p ^ 32 * B.q ^ 102 * B.r₁ ^ 72 * B.r₂ ^ 32 * (1801 * B.q ^ 2) ^ 51 :=
            Nat.mul_le_mul_left _ hq51
        _ = 9 ^ 16 * 1801 ^ 51 * B.P.p ^ 32 * B.q ^ 134 * B.r₁ ^ 48 * B.r₂ ^ 32 *
              ((8 * B.q ^ 2 * B.r₁ ^ 3) ^ 8 * (289 ^ 3 * B.q ^ 3) ^ 18) := by ring
        _ < 9 ^ 16 * 1801 ^ 51 * B.P.p ^ 32 * B.q ^ 134 * B.r₁ ^ 48 * B.r₂ ^ 32 *
              ((27 * B.r₂ ^ 4) ^ 8 * (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 18) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_le' hw8 hsr18 (by positivity)) (by positivity)
        _ = (27 ^ 8 * (27 * 307 ^ 3) ^ 18 * 1801 ^ 51) * (B.q ^ 102 * B.r₁ ^ 72 * B.r₂ ^ 32) *
              (9 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 16 := by ring
        _ < (27 ^ 8 * (27 * 307 ^ 3) ^ 18 * 1801 ^ 51) * (B.q ^ 102 * B.r₁ ^ 72 * B.r₂ ^ 32) *
              (n * (B.P.m / radical B.P.m) ^ 4) ^ 16 := Nat.mul_lt_mul_of_pos_left h16 (by positivity)
        _ = (27 ^ 8 * (27 * 307 ^ 3) ^ 18 * 1801 ^ 51) * n ^ 16 * (B.P.m / radical B.P.m) ^ 64 *
              (B.q ^ 102 * B.r₁ ^ 72 * B.r₂ ^ 32) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 83) (b := 16) (k := 64)
      (by decide) (by decide) (by norm_num) hfinal
  · -- Bucket 8: `w ∣ Tail` ⇒ `4 * w * r₂^2 < 9 * L.prod * y_last` ⇒ `close_r17_K8` (`85:16`)!
    have hw_T : w ∣ Tail := by
      have hcop : Nat.Coprime w (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
          σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2) * σ 1 (D.s_rem ^ 2)) :=
        ((((((hw_p.coprime_iff_not_dvd.mpr hwk).mul_right (hw_p.coprime_iff_not_dvd.mpr hwr1)).mul_right
          (hw_p.coprime_iff_not_dvd.mpr hww')).mul_right (hw_p.coprime_iff_not_dvd.mpr hwv1)).mul_right
          (hw_p.coprime_iff_not_dvd.mpr hwm2)).mul_right (hw_p.coprime_iff_not_dvd.mpr hwr2)).mul_right
          (hw_p.coprime_iff_not_dvd.mpr hws)
      have hrew : B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
          σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2) =
          (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
            σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2) * σ 1 (D.s_rem ^ 2)) * Tail := by ring
      exact hcop.dvd_of_dvd_mul_left (hrew ▸ hw_rest)
    have hsup : 4 * w * B.r₂ ^ 2 < 9 * L.prod * L.getLast hM.hne :=
      c2c_dvd_Ltail_super_inv_A B hM hw_p hw_notin hw_T
    have h32 : 32 * B.r₁ * B.r₂ ^ 4 < 243 * L.prod ^ 2 * L.getLast hM.hne ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hsup (by decide : 2 ≠ 0)
      calc 32 * B.r₁ * B.r₂ ^ 4 = 16 * B.r₂ ^ 4 * (2 * B.r₁) := by ring
        _ < 16 * B.r₂ ^ 4 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ = 3 * (4 * w * B.r₂ ^ 2) ^ 2 := by ring
        _ < 3 * (9 * L.prod * L.getLast hM.hne) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 243 * L.prod ^ 2 * L.getLast hM.hne ^ 2 := by ring
    have h7 : (32 * 54 ^ 2) * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 <
        (243 * 9) * n ^ 2 * (B.P.m / radical B.P.m) ^ 8 := by
      have hn2 := Nat.pow_lt_pow_left D.hn_main (by decide : 2 ≠ 0)
      have hK2 := Nat.pow_lt_pow_left hK4 (by decide : 2 ≠ 0)
      have hw2 := Nat.pow_lt_pow_left h2r1_3wrem2 (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_left (a := 4) ?_
      calc 4 * ((32 * 54 ^ 2) * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
          = 54 ^ 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4) * ((32 * B.r₁ * B.r₂ ^ 4) * (2 * B.r₁) ^ 2) := by ring
        _ < 54 ^ 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4) *
              ((243 * L.prod ^ 2 * L.getLast hM.hne ^ 2) * (3 * D.w_rem ^ 2) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h32 hw2) (by positivity)
        _ ≤ (54 ^ 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4) *
              ((243 * L.prod ^ 2 * L.getLast hM.hne ^ 2) * (3 * D.w_rem ^ 2) ^ 2)) * D.s_rem ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos hspos 2)
        _ = (243 * 9) * ((B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 2 *
              (54 * L.getLast hM.hne) ^ 2) := by ring
        _ < (243 * 9) * ((2 * n) ^ 2 * ((B.P.m / radical B.P.m) ^ 4) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hn2 hK2) (by decide)
        _ = 4 * ((243 * 9) * n ^ 2 * (B.P.m / radical B.P.m) ^ 8) := by ring
    exact close_r17_K8 (32 * 54 ^ 2) (243 * 9) (by decide) (by norm_num) h7

/-- **[Master Unified Closure of Exit 1 (`e_u ≥ 2`) and Exit 3 (`u = 3`) — `43/72`]**:
Whenever `54 * y_last < (P.m / radical P.m) ^ 4`, proves `(radical n) ^ 72 < n ^ 43`. -/
theorem c2c_close_exit1_of_K4_43_72 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hM23 := c2c_E1_K23_master B hM D hK4
  have hM1 := c2c_E1_master B hM D hK4
  rcases B.htwin with htw1 | htw2 | htw3
  · exact c2c_E1_close_tw1 B hM D hK4 htw1
  · -- `Tw2`: `q * r₂ ≤ 4 * r₁ ^ 3`; dispatch on the canonical `r₁ ^ 2` source split
    have hsw1 : 1 ≤ D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos D.hs_pos 23) (pow_pos D.hv_pos 28)) (pow_pos D.hw_pos 18)
    have hM23_drop : 224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 <
        225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
      refine lt_of_le_of_lt ?_ hM23
      calc 224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46
          = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * 1 := by ring
        _ ≤ _ * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := Nat.mul_le_mul_left _ hsw1
        _ = _ := by ring
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS7 ↦ by
      have hv1 : B.r₁ < 2 * D.v₁ ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
      have hv14 := Nat.pow_lt_pow_left hv1 (by decide : 14 ≠ 0)
      have hsw' : 1 ≤ D.s_rem ^ 23 * D.w_rem ^ 18 := Nat.mul_pos (pow_pos D.hs_pos 23) (pow_pos D.hw_pos 18)
      have h32 : (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46 <
          (225 ^ 14 * 2 ^ 14) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
        calc (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46
            = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * B.r₁ ^ 14 := by ring
          _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) *
                (2 * D.v₁ ^ 2) ^ 14 := Nat.mul_lt_mul_of_pos_left hv14 (by positivity)
          _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                (2 * D.v₁ ^ 2) ^ 14) * (D.s_rem ^ 23 * D.w_rem ^ 18) := Nat.le_mul_of_pos_right _ hsw'
          _ = 2 ^ 14 * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
          _ < 2 ^ 14 * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
              Nat.mul_lt_mul_of_pos_left hM23 (by positivity)
          _ = (225 ^ 14 * 2 ^ 14) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by ring
      exact c2c_E1_Tw2_of_r1_bonus14 B htw2 (by norm_num) h32
    have close_S4 : B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod → (radical n) ^ 72 < n ^ 43 := fun hS4 ↦ by
      obtain ⟨x, hx_mem, hr₁_x⟩ := B.r1_dvd_sigma_Ltail_mem hM hS4
      have hL_eq : L = B.r₂ :: L.tail := by
        cases hL : L with
        | nil => exact absurd hL hM.hne
        | cons a t =>
          have ha : a = B.r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
          subst ha; rfl
      have hL_pr : ∀ y ∈ B.r₂ :: L.tail, y.Prime ∧ Odd y ∧ y ≠ 3 := fun y hy ↦ by
        have hy' : y ∈ L := hL_eq.symm ▸ hy
        exact ⟨Nat.prime_of_mem_primeFactors (hM.hval y hy').1,
          odd_of_mem_m_primeFactors_oc B.hodd B.P (hM.hval y hy').1, (hM.hval y hy').2.1⟩
      have hsup_raw := phi3ChainC2C_super_inv_A (hL_eq ▸ hM.hchain) hL_pr B.hr₁_p
        (fun h ↦ B.hr₁_nh (hM.hval B.r₁ (hL_eq.symm ▸ h)).2.2.2.1) hx_mem hr₁_x
      have hsup : 4 * B.r₁ * B.r₂ ^ 2 < 9 * L.prod * L.getLast hM.hne := by
        have hlast_eq : (B.r₂ :: L.tail).getLast (List.cons_ne_nil B.r₂ L.tail) = L.getLast hM.hne :=
          list_getLast_eq_of_eq_c2c hL_eq hM.hne (List.cons_ne_nil B.r₂ L.tail)
        have hprod_eq : (B.r₂ :: L.tail).prod = L.prod := by rw [← hL_eq]
        rwa [hlast_eq, hprod_eq] at hsup_raw
      have hhh : 224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2) ≤ 225 * B.P.p :=
        le_trans (Nat.mul_le_mul_left 224 D.hh_le) B.hp1_le
      have hLpos : 0 < L.prod := list_prod_pos_c2c fun y hy ↦ (hL_pr y (hL_eq ▸ hy)).1.pos
      have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
      have hS4_41 : 224 ^ 14 * 2 ^ 51 * 6 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 41 * B.r₂ ^ 46 <
          225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
        have hsup23 := Nat.pow_lt_pow_left hsup (by decide : 23 ≠ 0)
        have hK23 := Nat.pow_lt_pow_left hK4 (by decide : 23 ≠ 0)
        have hn9 := Nat.pow_lt_pow_left D.hn_main (by decide : 9 ≠ 0)
        have hh14 := Nat.pow_le_pow_left hhh 14
        refine Nat.lt_of_mul_lt_mul_left (a := 9 ^ 23 * 2 ^ 9 * B.P.p ^ 14) ?_
        calc (9 ^ 23 * 2 ^ 9 * B.P.p ^ 14) *
              (224 ^ 14 * 2 ^ 51 * 6 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 41 * B.r₂ ^ 46)
            = (224 * 2) ^ 14 * 54 ^ 23 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2) ^ 9 * (4 * B.r₁ * B.r₂ ^ 2) ^ 23 := by ring
          _ ≤ ((224 * 2) ^ 14 * 54 ^ 23 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2) ^ 9 * (4 * B.r₁ * B.r₂ ^ 2) ^ 23) *
                (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := Nat.le_mul_of_pos_right _ hsw1
          _ = (224 * 2 * D.s_rem * D.v₁ ^ 2) ^ 14 * 54 ^ 23 *
                (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 9 * (4 * B.r₁ * B.r₂ ^ 2) ^ 23 := by ring
          _ < (224 * 2 * D.s_rem * D.v₁ ^ 2) ^ 14 * 54 ^ 23 *
                (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 9 *
                (9 * L.prod * L.getLast hM.hne) ^ 23 := Nat.mul_lt_mul_of_pos_left hsup23 (by positivity)
          _ = 9 ^ 23 * (224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2)) ^ 14 *
                ((B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 9 *
                 (54 * L.getLast hM.hne) ^ 23) := by ring
          _ ≤ 9 ^ 23 * (225 * B.P.p) ^ 14 *
                ((B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 9 *
                 (54 * L.getLast hM.hne) ^ 23) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh14)
          _ < 9 ^ 23 * (225 * B.P.p) ^ 14 * ((2 * n) ^ 9 * ((B.P.m / radical B.P.m) ^ 4) ^ 23) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hn9 hK23) (by positivity)
          _ = (9 ^ 23 * 2 ^ 9 * B.P.p ^ 14) * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) := by ring
      have hS4_32 : (224 ^ 14 * 2 ^ 51 * 6 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46 <
          225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
        refine lt_of_le_of_lt ?_ hS4_41
        have h1 : B.r₁ ^ 32 ≤ B.r₁ ^ 41 := Nat.pow_le_pow_right hr1pos (by decide)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      exact c2c_E1_Tw2_of_r1_bonus14 B htw2 (by norm_num) hS4_32
    have close_S3_single : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 →
        (B.r₁ ∣ σ 1 (D.w_rem ^ 2) ∨ B.r₁ ∣ σ 1 (D.s_rem ^ 2)) → (radical n) ^ 72 < n ^ 43 := by
      intro hS3 hS56
      have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
      have hqr1 : B.q * B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 := hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3
      have hsr := c2_reciprocal_super_rigidity B.hq_p.pos B.hc1 B.hr₁_p.pos B.hr₁_lt_r₂
        B.ha1_eq B.hsign hqr1
      have hr1_quad : 289 * (B.r₁ ^ 2 + B.r₁ + 1) ≤ 307 * B.r₁ ^ 2 := by nlinarith only [B.hr1_17]
      rcases hsr with hSR1 | ⟨hSR2, hQR1⟩ | hQR2
      · -- `SR1`: `289^3 * q^3 ≤ 27 * 307^3 * r₁^4`
        have hSR1' : 289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4 := by
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₁ ^ 2 ≤ _ * B.r₁ ^ 2) (pow_pos hr1pos 2)
          calc 289 ^ 3 * B.q ^ 3 * B.r₁ ^ 2 = 289 ^ 3 * (B.q ^ 3 * B.r₁ ^ 2) := by ring
            _ ≤ 289 ^ 3 * (27 * (B.r₁ ^ 2 + B.r₁ + 1) ^ 3) := Nat.mul_le_mul_left _ hSR1
            _ = 27 * (289 * (B.r₁ ^ 2 + B.r₁ + 1)) ^ 3 := by ring
            _ ≤ 27 * (307 * B.r₁ ^ 2) ^ 3 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr1_quad 3)
            _ = 27 * 307 ^ 3 * B.r₁ ^ 4 * B.r₁ ^ 2 := by ring
        rcases hS56 with hS5 | hS6
        · -- `SR1 + S5`: Core 2 1-step `w`-chase closes strictly `< 43/72`!
          exact c2c_E1_SR1_S5_w_chase B hM D hK4 hM1 hM23 hSR1' hS3 hS5
        · -- `SR1 + S6`: `s_rem^2 > r₁ / 2`, plug into `E1_K23_master^2` (`a=93, b=18, k=184`)!
          have hs1 : B.r₁ < 2 * D.s_rem ^ 2 :=
            lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6) D.hσs_lt
          have hsq : (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 59 * B.r₂ ^ 92 <
              (225 ^ 28 * 2 ^ 23) * n ^ 18 * (B.P.m / radical B.P.m) ^ 184 := by
            have hM2 := Nat.pow_lt_pow_left hM23 (by decide : 2 ≠ 0)
            have hs23 := Nat.pow_lt_pow_left hs1 (by decide : 23 ≠ 0)
            have hvw : 1 ≤ D.v₁ ^ 56 * D.w_rem ^ 36 := Nat.mul_pos (pow_pos D.hv_pos 56) (pow_pos D.hw_pos 36)
            calc (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 59 * B.r₂ ^ 92
                = ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 36 * B.r₂ ^ 92) * B.r₁ ^ 23 := by ring
              _ < ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 36 * B.r₂ ^ 92) *
                    (2 * D.s_rem ^ 2) ^ 23 := Nat.mul_lt_mul_of_pos_left hs23 (by positivity)
              _ ≤ ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 36 * B.r₂ ^ 92 *
                    (2 * D.s_rem ^ 2) ^ 23) * (D.v₁ ^ 56 * D.w_rem ^ 36) := Nat.le_mul_of_pos_right _ hvw
              _ = 2 ^ 23 * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                    D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) ^ 2 := by ring
              _ < 2 ^ 23 * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) ^ 2 :=
                  Nat.mul_lt_mul_of_pos_left hM2 (by positivity)
              _ = (225 ^ 28 * 2 ^ 23) * n ^ 18 * (B.P.m / radical B.P.m) ^ 184 := by ring
          have hfinal : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * 17 ^ 3 * 289 ^ 42 * 5329 ^ 85) * B.P.p ^ 93 <
              (225 ^ 28 * 2 ^ 115 * 27 ^ 14 * 307 ^ 42 * 1801 ^ 85) * n ^ 18 * (B.P.m / radical B.P.m) ^ 184 := by
            have hsr14 := Nat.pow_le_pow_left hSR1' 14
            have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 92 ≠ 0)
            have hq85 := Nat.pow_le_pow_left B.hp_q2 85
            have hr1_3 : 17 ^ 3 ≤ B.r₁ ^ 3 := Nat.pow_le_pow_left B.hr1_17 3
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 170 * B.r₁ ^ 59 * B.r₂ ^ 92) ?_
            calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * 17 ^ 3 * 289 ^ 42 * 5329 ^ 85) * B.P.p ^ 93 *
                    (B.q ^ 170 * B.r₁ ^ 59 * B.r₂ ^ 92)
                = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * 17 ^ 3 * 289 ^ 42 * B.P.p ^ 8 * B.q ^ 170 * B.r₁ ^ 59 *
                    B.r₂ ^ 92 * (5329 * B.P.p) ^ 85 := by ring
              _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * 17 ^ 3 * 289 ^ 42 * B.P.p ^ 8 * B.q ^ 170 * B.r₁ ^ 59 *
                    B.r₂ ^ 92 * (1801 * B.q ^ 2) ^ 85 := Nat.mul_le_mul_left _ hq85
              _ = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * 1801 ^ 85 * B.P.p ^ 8 * B.q ^ 206 * B.r₁ ^ 59 * B.r₂ ^ 92 *
                    (17 ^ 3 * (289 ^ 3 * B.q ^ 3) ^ 14) * B.q ^ 92 := by ring
              _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * 1801 ^ 85 * B.P.p ^ 8 * B.q ^ 206 * B.r₁ ^ 59 * B.r₂ ^ 92 *
                    (B.r₁ ^ 3 * (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 14) * B.q ^ 92 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_3 hsr14))
              _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * 1801 ^ 85 * B.P.p ^ 8 * B.q ^ 206 * B.r₁ ^ 59 * B.r₂ ^ 92 *
                    (B.r₁ ^ 3 * (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 14) * (2 * B.r₂) ^ 92 :=
                  Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
              _ = (2 ^ 92 * 27 ^ 14 * 307 ^ 42 * 1801 ^ 85) * (B.q ^ 170 * B.r₁ ^ 59 * B.r₂ ^ 92) *
                    ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 2 * B.P.p ^ 8 * B.q ^ 36 * B.r₁ ^ 59 * B.r₂ ^ 92) := by ring
              _ < (2 ^ 92 * 27 ^ 14 * 307 ^ 42 * 1801 ^ 85) * (B.q ^ 170 * B.r₁ ^ 59 * B.r₂ ^ 92) *
                    ((225 ^ 28 * 2 ^ 23) * n ^ 18 * (B.P.m / radical B.P.m) ^ 184) :=
                  Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = (225 ^ 28 * 2 ^ 115 * 27 ^ 14 * 307 ^ 42 * 1801 ^ 85) * n ^ 18 *
                    (B.P.m / radical B.P.m) ^ 184 * (B.q ^ 170 * B.r₁ ^ 59 * B.r₂ ^ 92) := by ring
          exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 93) (b := 18) (k := 184)
            (by decide) (by decide) (by norm_num) hfinal
      · -- `SR2 + QR1`: `r₁^2 * q^3 < 48 * r₂^4` and `289^2 * q^2 ≤ 3 * 307^2 * r₁^3`
        have hSR2' : B.r₁ ^ 2 * B.q ^ 3 ≤ 48 * B.r₂ ^ 4 :=
          le_trans (Nat.mul_le_mul_right _ (by omega : B.r₁ ^ 2 ≤ B.r₁ ^ 2 + B.r₁ + 1)) hSR2
        have hQR1' : 289 ^ 2 * B.q ^ 2 ≤ 3 * 307 ^ 2 * B.r₁ ^ 3 := by
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₁ ≤ _ * B.r₁) hr1pos
          calc 289 ^ 2 * B.q ^ 2 * B.r₁ = 289 ^ 2 * (B.q ^ 2 * B.r₁) := by ring
            _ ≤ 289 ^ 2 * (3 * (B.r₁ ^ 2 + B.r₁ + 1) ^ 2) := Nat.mul_le_mul_left _ hQR1
            _ = 3 * (289 * (B.r₁ ^ 2 + B.r₁ + 1)) ^ 2 := by ring
            _ ≤ 3 * (307 * B.r₁ ^ 2) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hr1_quad 2)
            _ = 3 * 307 ^ 2 * B.r₁ ^ 3 * B.r₁ := by ring
        -- Both `S5` (`r₁ < 2 * w_rem^2 ⇒ r₁^9 < 2^9 * w_rem^18`) and `S6` (`r₁ < 2 * s_rem^2 ⇒ r₁^11 < 2^11 * s_rem^22`)
        -- give at least `r₁^9 < 2^9 * s_rem^23 * w_rem^18`! One unified proof!
        have hbonus9 : B.r₁ ^ 9 < 2 ^ 9 * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by
          have hv1 : 1 ≤ D.v₁ ^ 28 := pow_pos D.hv_pos 28
          rcases hS56 with hS5 | hS6
          · have hw1 : B.r₁ < 2 * D.w_rem ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5) D.hσw_lt
            have h9 := Nat.pow_lt_pow_left hw1 (by decide : 9 ≠ 0)
            have hs1 : 1 ≤ D.s_rem ^ 23 * D.v₁ ^ 28 := Nat.mul_pos (pow_pos D.hs_pos 23) hv1
            calc B.r₁ ^ 9 < (2 * D.w_rem ^ 2) ^ 9 := h9
              _ ≤ (2 * D.w_rem ^ 2) ^ 9 * (D.s_rem ^ 23 * D.v₁ ^ 28) := Nat.le_mul_of_pos_right _ hs1
              _ = 2 ^ 9 * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
          · have hs1 : B.r₁ < 2 * D.s_rem ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6) D.hσs_lt
            have h9 := Nat.pow_lt_pow_left hs1 (by decide : 9 ≠ 0)
            have hrest : 1 ≤ D.s_rem ^ 5 * D.v₁ ^ 28 * D.w_rem ^ 18 :=
              Nat.mul_pos (Nat.mul_pos (pow_pos D.hs_pos 5) hv1) (pow_pos D.hw_pos 18)
            calc B.r₁ ^ 9 < (2 * D.s_rem ^ 2) ^ 9 := h9
              _ ≤ (2 * D.s_rem ^ 2) ^ 9 * (D.s_rem ^ 5 * D.v₁ ^ 28 * D.w_rem ^ 18) :=
                  Nat.le_mul_of_pos_right _ hrest
              _ = 2 ^ 9 * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
        have h27 : (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 27 * B.r₂ ^ 46 <
            (225 ^ 14 * 2 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
          calc (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 27 * B.r₂ ^ 46
              = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * B.r₁ ^ 9 := by ring
            _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) *
                  (2 ^ 9 * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18)) :=
                Nat.mul_lt_mul_of_pos_left hbonus9 (by positivity)
            _ = 2 ^ 9 * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                  D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
            _ < 2 ^ 9 * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
                Nat.mul_lt_mul_of_pos_left hM23 (by positivity)
            _ = (225 ^ 14 * 2 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by ring
        have hfinal : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 4 * 17 ^ 2 * 289 ^ 132 * 5329 ^ 171) * B.P.p ^ 187 <
            (225 ^ 56 * 2 ^ 36 * 48 ^ 46 * 3 ^ 66 * 307 ^ 132 * 1801 ^ 171) * n ^ 36 *
              (B.P.m / radical B.P.m) ^ 368 := by
          have h4 := Nat.pow_lt_pow_left h27 (by decide : 4 ≠ 0)
          have hsr46 := Nat.pow_le_pow_left hSR2' 46
          have hqr66 := Nat.pow_le_pow_left hQR1' 66
          have hq171 := Nat.pow_le_pow_left B.hp_q2 171
          have hr1_2 : 17 ^ 2 ≤ B.r₁ ^ 2 := Nat.pow_le_pow_left B.hr1_17 2
          refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 342 * B.r₁ ^ 108 * B.r₂ ^ 184) ?_
          calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 4 * 17 ^ 2 * 289 ^ 132 * 5329 ^ 171) * B.P.p ^ 187 *
                  (B.q ^ 342 * B.r₁ ^ 108 * B.r₂ ^ 184)
              = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 4 * 17 ^ 2 * 289 ^ 132 * B.P.p ^ 16 * B.q ^ 342 *
                  B.r₁ ^ 108 * B.r₂ ^ 184 * (5329 * B.P.p) ^ 171 := by ring
            _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 4 * 17 ^ 2 * 289 ^ 132 * B.P.p ^ 16 * B.q ^ 342 *
                  B.r₁ ^ 108 * B.r₂ ^ 184 * (1801 * B.q ^ 2) ^ 171 := Nat.mul_le_mul_left _ hq171
            _ = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 4 * 1801 ^ 171 * B.P.p ^ 16 * B.q ^ 414 * B.r₁ ^ 16 *
                  B.r₂ ^ 184 * ((B.r₁ ^ 2 * B.q ^ 3) ^ 46 * (17 ^ 2 * (289 ^ 2 * B.q ^ 2) ^ 66)) := by ring
            _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) ^ 4 * 1801 ^ 171 * B.P.p ^ 16 * B.q ^ 414 * B.r₁ ^ 16 *
                  B.r₂ ^ 184 * ((48 * B.r₂ ^ 4) ^ 46 * (B.r₁ ^ 2 * (3 * 307 ^ 2 * B.r₁ ^ 3) ^ 66)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hsr46 (Nat.mul_le_mul hr1_2 hqr66))
            _ = (48 ^ 46 * 3 ^ 66 * 307 ^ 132 * 1801 ^ 171) * (B.q ^ 342 * B.r₁ ^ 108 * B.r₂ ^ 184) *
                  ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 27 * B.r₂ ^ 46) ^ 4 := by ring
            _ < (48 ^ 46 * 3 ^ 66 * 307 ^ 132 * 1801 ^ 171) * (B.q ^ 342 * B.r₁ ^ 108 * B.r₂ ^ 184) *
                  ((225 ^ 14 * 2 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) ^ 4 :=
                Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ = (225 ^ 56 * 2 ^ 36 * 48 ^ 46 * 3 ^ 66 * 307 ^ 132 * 1801 ^ 171) * n ^ 36 *
                  (B.P.m / radical B.P.m) ^ 368 * (B.q ^ 342 * B.r₁ ^ 108 * B.r₂ ^ 184) := by ring
        exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 187) (b := 36) (k := 368)
          (by decide) (by decide) (by norm_num) hfinal
      · -- `QR2`: `q^2 * r₁ ≤ 4 * r₂^2` closes ALONE (`a=49, b=9, k=92`)!
        have hq2_8r1 : B.q ^ 2 < 8 * B.r₁ ^ 3 := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.q * (2 * B.r₂) := Nat.mul_lt_mul_of_pos_left B.hq_2r2 hqpos
            _ = 2 * (B.q * B.r₂) := by ring
            _ ≤ 2 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left 2 htw2
            _ = 8 * B.r₁ ^ 3 := by ring
        have hfinal : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 17 ^ 2 * 5329 ^ 45) * B.P.p ^ 49 <
            (225 ^ 14 * 4 ^ 23 * 8 ^ 13 * 1801 ^ 45) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
          have hqr23 := Nat.pow_le_pow_left hQR2 23
          have hq13 := Nat.pow_lt_pow_left hq2_8r1 (by decide : 13 ≠ 0)
          have hq45 := Nat.pow_le_pow_left B.hp_q2 45
          have hr1_2 : 17 ^ 2 ≤ B.r₁ ^ 2 := Nat.pow_le_pow_left B.hr1_17 2
          refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 90 * B.r₁ ^ 41) ?_
          calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 17 ^ 2 * 5329 ^ 45) * B.P.p ^ 49 * (B.q ^ 90 * B.r₁ ^ 41)
              = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 17 ^ 2 * B.P.p ^ 4 * B.q ^ 90 * B.r₁ ^ 41 *
                  (5329 * B.P.p) ^ 45 := by ring
            _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 17 ^ 2 * B.P.p ^ 4 * B.q ^ 90 * B.r₁ ^ 41 *
                  (1801 * B.q ^ 2) ^ 45 := Nat.mul_le_mul_left _ hq45
            _ = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 1801 ^ 45 * B.P.p ^ 4 * B.q ^ 108 * B.r₁ ^ 18 *
                  (17 ^ 2 * (B.q ^ 2 * B.r₁) ^ 23) * (B.q ^ 2) ^ 13 := by ring
            _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 1801 ^ 45 * B.P.p ^ 4 * B.q ^ 108 * B.r₁ ^ 18 *
                  (B.r₁ ^ 2 * (4 * B.r₂ ^ 2) ^ 23) * (B.q ^ 2) ^ 13 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_2 hqr23))
            _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 1801 ^ 45 * B.P.p ^ 4 * B.q ^ 108 * B.r₁ ^ 18 *
                  (B.r₁ ^ 2 * (4 * B.r₂ ^ 2) ^ 23) * (8 * B.r₁ ^ 3) ^ 13 :=
                Nat.mul_lt_mul_of_pos_left hq13 (by positivity)
            _ = (4 ^ 23 * 8 ^ 13 * 1801 ^ 45) * (B.q ^ 90 * B.r₁ ^ 41) *
                  (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) := by ring
            _ < (4 ^ 23 * 8 ^ 13 * 1801 ^ 45) * (B.q ^ 90 * B.r₁ ^ 41) *
                  (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
                Nat.mul_lt_mul_of_pos_left hM23_drop (by positivity)
            _ = (225 ^ 14 * 4 ^ 23 * 8 ^ 13 * 1801 ^ 45) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 *
                  (B.q ^ 90 * B.r₁ ^ 41) := by ring
        exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 49) (b := 9) (k := 92)
          (by decide) (by decide) (by norm_num) hfinal
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨_, hS4⟩ | ⟨hS3, hS5⟩ | ⟨hS3, hS6⟩ | ⟨_, hS7⟩ |
      ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · -- `S1`: `r₁ ∣ k` ⇒ `3 * r₁ ≤ k` ⇒ `5329 * r₁ * p ≤ 1801 * q^2`!
      have h3r1_k : 3 * B.r₁ ≤ B.k := by
        have h3k : 3 ∣ B.k := by
          have hq73 := B.hq73; have hp224 := B.hp224
          have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
          have h3q : 3 ∣ B.k * B.P.p := B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3
          exact ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right h3q
        have hcop : Nat.Coprime 3 B.r₁ := (Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)
        exact Nat.le_of_dvd (by have := B.hk3; omega) (hcop.mul_dvd_of_dvd_of_dvd h3k hS1)
      have hr1p_q2 : 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := by
        have h1 : 3 * B.r₁ * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3r1_k
        have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
        have h3 : 3 * (5329 * B.r₁ * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
          calc 3 * (5329 * B.r₁ * B.P.p) = 5329 * (3 * B.r₁ * B.P.p) := by ring
            _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
            _ ≤ 5403 * B.q ^ 2 := h2
            _ = 3 * (1801 * B.q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      -- `q^3 ≥ (5329/1801) * p * q * r₁`, and `q * r₂ ≤ 4 * r₁^3`, `q < 2 * r₂` ⇒ `q^4 ≤ 8 * r₁^3 * q^2`
      -- Even simpler: `E1_K23_master` with `r₁ ≥ 17`, `r₂ > q/2`, `(5329 * r₁ * p ≤ 1801 * q^2)^32`!
      -- Check: `p^4 * q^18 * r₁^18 * r₂^46 > p^4 * q^64 * r₁^18 / 2^46 ≥ p^4 * (r₁*p)^32 * r₁^18 = p^36 * r₁^50`!
      -- Wait: `r₁^3 ≥ q^2 / 8` ⇒ `r₁^48 ≥ q^32 / 8^16 ≥ (r₁ * p)^16 / 8^16` ⇒ `r₁^32 ≥ p^16` ⇒ `r₁ ≥ p^{1/2}`!
      -- Use `q^2 < 8 * r₁^3` AND `5329 * r₁ * p ≤ 1801 * q^2` ⇒ `5329 * p < 8 * 1801 * r₁^2`!!
      have hp_r12 : 5329 * B.P.p < 14408 * B.r₁ ^ 2 := by
        have hq2_8r1 : B.q ^ 2 < 8 * B.r₁ ^ 3 := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.q * (2 * B.r₂) := Nat.mul_lt_mul_of_pos_left B.hq_2r2 hqpos
            _ = 2 * (B.q * B.r₂) := by ring
            _ ≤ 2 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left 2 htw2
            _ = 8 * B.r₁ ^ 3 := by ring
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁) ?_
        calc 5329 * B.P.p * B.r₁ = 5329 * B.r₁ * B.P.p := by ring
          _ ≤ 1801 * B.q ^ 2 := hr1p_q2
          _ < 1801 * (8 * B.r₁ ^ 3) := Nat.mul_lt_mul_of_pos_left hq2_8r1 (by decide)
          _ = 14408 * B.r₁ ^ 2 * B.r₁ := by ring
      -- Now `p^4 * q^18 * r₁^18 * r₂^46 > p^4 * q^64 * r₁^18 / 2^46 ≥ p^36 * r₁^50` ≥ `p^36 * p^25 = p^61`!!
      have hfinal : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 5329 ^ 57) * B.P.p ^ 61 <
          (225 ^ 14 * 2 ^ 46 * 1801 ^ 32 * 14408 ^ 25) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 46 ≠ 0)
        have h32 := Nat.pow_le_pow_left hr1p_q2 32
        have h25 := Nat.pow_lt_pow_left hp_r12 (by decide : 25 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 64 * B.r₁ ^ 50) ?_
        calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 5329 ^ 57) * B.P.p ^ 61 * (B.q ^ 64 * B.r₁ ^ 50)
            = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 64 * B.r₁ ^ 18 *
                ((5329 * B.r₁ * B.P.p) ^ 32 * (5329 * B.P.p) ^ 25) := by ring
          _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 64 * B.r₁ ^ 18 *
                ((1801 * B.q ^ 2) ^ 32 * (14408 * B.r₁ ^ 2) ^ 25) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_le_of_lt h32 h25 (by positivity)) (by positivity)
          _ = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 1801 ^ 32 * 14408 ^ 25 * B.P.p ^ 4 * B.q ^ 82 *
                B.r₁ ^ 68 * B.q ^ 46 := by ring
          _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 1801 ^ 32 * 14408 ^ 25 * B.P.p ^ 4 * B.q ^ 82 *
                B.r₁ ^ 68 * (2 * B.r₂) ^ 46 := Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
          _ = (2 ^ 46 * 1801 ^ 32 * 14408 ^ 25) * (B.q ^ 64 * B.r₁ ^ 50) *
                (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) := by ring
          _ < (2 ^ 46 * 1801 ^ 32 * 14408 ^ 25) * (B.q ^ 64 * B.r₁ ^ 50) *
                (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
              Nat.mul_lt_mul_of_pos_left hM23_drop (by positivity)
          _ = (225 ^ 14 * 2 ^ 46 * 1801 ^ 32 * 14408 ^ 25) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 *
                (B.q ^ 64 * B.r₁ ^ 50) := by ring
      exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 61) (b := 9) (k := 92)
        (by decide) (by decide) (by norm_num) hfinal
    · -- `S2`: `r₁ ∣ σ(m₂^2)` ⇒ `54 * r₁ < K^4`, combine with `c2c_E1_master` (`a=31, b=6, k=60`)!
      have hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4 := by
        have hm2_0 : D.m₂ ≠ 0 := D.hm₂_pos.ne'
        have hσm2 : σ 1 (D.m₂ ^ 2) = ∏ t ∈ D.m₂.primeFactors, σ 1 (t ^ (2 * D.m₂.factorization t)) := by
          rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm2_0), Nat.primeFactors_pow D.m₂ (by decide)]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
        rw [hσm2] at hS2
        obtain ⟨z, hz_mem, hr1_z⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS2
        have hz_pf := D.hm₂_pf z hz_mem
        rw [hz_pf.2.2] at hr1_z
        exact uniform_fiftyfour_lt_K_pow4_c2c B.hodd B.hperf B.P hz_pf.1 hz_pf.2.1 hr1_z
      have hM1_drop : 18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < n * (B.P.m / radical B.P.m) ^ 4 := by
        have h1 : 1 ≤ D.s_rem * D.w_rem ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hw_pos 2)
        refine lt_of_le_of_lt ?_ hM1
        calc 18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2
            = (18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) * 1 := by ring
          _ ≤ _ * (D.s_rem * D.w_rem ^ 2) := Nat.mul_le_mul_left _ h1
          _ = _ := by ring
      have hfinal : (18 ^ 6 * 54 ^ 9 * 5329 ^ 19) * B.P.p ^ 31 <
          (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 := by
        have h6 := Nat.pow_lt_pow_left hM1_drop (by decide : 6 ≠ 0)
        have hK9 := Nat.pow_lt_pow_left hK4_r1 (by decide : 9 ≠ 0)
        have htw7 := Nat.pow_le_pow_left htw2 7
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 19 ≠ 0)
        have hq19 := Nat.pow_le_pow_left B.hp_q2 19
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) ?_
        calc (18 ^ 6 * 54 ^ 9 * 5329 ^ 19) * B.P.p ^ 31 * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19)
            = 18 ^ 6 * 54 ^ 9 * B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19 * (5329 * B.P.p) ^ 19 := by ring
          _ ≤ 18 ^ 6 * 54 ^ 9 * B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19 * (1801 * B.q ^ 2) ^ 19 :=
              Nat.mul_le_mul_left _ hq19
          _ = 18 ^ 6 * 54 ^ 9 * 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 21 * B.r₂ ^ 12 *
                ((B.q * B.r₂) ^ 7 * B.q ^ 19) := by ring
          _ < 18 ^ 6 * 54 ^ 9 * 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 21 * B.r₂ ^ 12 *
                ((4 * B.r₁ ^ 3) ^ 7 * (2 * B.r₂) ^ 19) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw7 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) *
                ((18 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) ^ 6 * (54 * B.r₁) ^ 9) := by ring
          _ < (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) *
                ((n * (B.P.m / radical B.P.m) ^ 4) ^ 6 * ((B.P.m / radical B.P.m) ^ 4) ^ 9) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK9) (by positivity)
          _ = (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 *
                (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) := by ring
      exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (k := 60)
        (by decide) (by decide) (by norm_num) hfinal
    · -- `S3_sq`: `q * r₁^2 ∣ r₂^2+r₂+1` + `Tw2` ⇒ `q^5 < 54 * r₂^4 < 2187 * r₂^4` ⇒ `c2c_E1_close_tw1`!
      have hcop : Nat.Coprime B.q (B.r₁ ^ 2) := ((Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm).pow_right 2
      have hqr12 : 2 * B.q * B.r₁ ^ 2 < 3 * B.r₂ ^ 2 := by
        have hd := hcop.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3sq
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
        linarith
      have htw1' : B.q ^ 5 < 2187 * B.r₂ ^ 4 := by
        have h3 := Nat.pow_lt_pow_left hqr12 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw2 2
        refine Nat.lt_of_mul_lt_mul_left (a := 8 * B.r₂ ^ 2) ?_
        calc (8 * B.r₂ ^ 2) * B.q ^ 5 = 8 * B.q ^ 3 * (B.q * B.r₂) ^ 2 := by ring
          _ ≤ 8 * B.q ^ 3 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 16 * (2 * B.q * B.r₁ ^ 2) ^ 3 := by ring
          _ < 16 * (3 * B.r₂ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
          _ = 432 * B.r₂ ^ 6 := by ring
          _ ≤ (8 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by
              calc 432 * B.r₂ ^ 6 ≤ (8 * 2187) * B.r₂ ^ 6 := Nat.mul_le_mul_right _ (by decide)
                _ = (8 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by ring
      exact c2c_E1_close_tw1 B hM D hK4 htw1'
    · -- `S4_sq`
      exact close_S4 (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS4sq)
    · -- `S5_sq`: `r₁^2 < 2 * w_rem^2` ⇒ `r₁^18 < 2^9 * w_rem^18` ⇒ `c2c_E1_Tw2_of_r1_bonus14`!
      have hw2 : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
      have h9 := Nat.pow_lt_pow_left hw2 (by decide : 9 ≠ 0)
      have hsv : 1 ≤ D.s_rem ^ 23 * D.v₁ ^ 28 := Nat.mul_pos (pow_pos D.hs_pos 23) (pow_pos D.hv_pos 28)
      have h32 : (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46 <
          (225 ^ 14 * 2 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
        have hle14 : B.r₁ ^ 14 ≤ (B.r₁ ^ 2) ^ 9 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right hr1pos (by decide)
        calc (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46
            = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * B.r₁ ^ 14 := by ring
          _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * (B.r₁ ^ 2) ^ 9 :=
              Nat.mul_le_mul_left _ hle14
          _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) *
                (2 * D.w_rem ^ 2) ^ 9 := Nat.mul_lt_mul_of_pos_left h9 (by positivity)
          _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                (2 * D.w_rem ^ 2) ^ 9) * (D.s_rem ^ 23 * D.v₁ ^ 28) := Nat.le_mul_of_pos_right _ hsv
          _ = 2 ^ 9 * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
          _ < 2 ^ 9 * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
              Nat.mul_lt_mul_of_pos_left hM23 (by positivity)
          _ = (225 ^ 14 * 2 ^ 9) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by ring
      exact c2c_E1_Tw2_of_r1_bonus14 B htw2 (by norm_num) h32
    · -- `S6_sq`: `r₁^2 < 2 * s_rem^2` ⇒ `r₁^22 < 2^11 * s_rem^22 ≤ 2^11 * s_rem^23`!
      have hs2 : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
      have h7 := Nat.pow_lt_pow_left hs2 (by decide : 7 ≠ 0)
      have hvw : 1 ≤ D.s_rem ^ 9 * D.v₁ ^ 28 * D.w_rem ^ 18 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos D.hs_pos 9) (pow_pos D.hv_pos 28)) (pow_pos D.hw_pos 18)
      have h32 : (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46 <
          (225 ^ 14 * 2 ^ 7) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
        calc (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46
            = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * (B.r₁ ^ 2) ^ 7 := by ring
          _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) *
                (2 * D.s_rem ^ 2) ^ 7 := Nat.mul_lt_mul_of_pos_left h7 (by positivity)
          _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                (2 * D.s_rem ^ 2) ^ 7) * (D.s_rem ^ 9 * D.v₁ ^ 28 * D.w_rem ^ 18) := Nat.le_mul_of_pos_right _ hvw
          _ = 2 ^ 7 * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
          _ < 2 ^ 7 * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
              Nat.mul_lt_mul_of_pos_left hM23 (by positivity)
          _ = (225 ^ 14 * 2 ^ 7) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by ring
      exact c2c_E1_Tw2_of_r1_bonus14 B htw2 (by norm_num) h32
    · exact close_S4 hS4
    · exact close_S3_single hS3 (Or.inl hS5)
    · exact close_S3_single hS3 (Or.inr hS6)
    · exact close_S7 hS7
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S4 hS4
    · -- `S5 + S6`: `r₁ < 2 * w_rem^2` (`r₁^9 < 2^9 * w_rem^18`) and `r₁ < 2 * s_rem^2` (`r₁^11 < 2^11 * s_rem^22`)
      -- ⇒ `r₁^14 = r₁^9 * r₁^5 < 2^14 * w_rem^18 * s_rem^10 ≤ 2^14 * s_rem^23 * v₁^28 * w_rem^18`!
      have hw1 : B.r₁ < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5) D.hσw_lt
      have hs1 : B.r₁ < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6) D.hσs_lt
      have hprod14 : B.r₁ ^ 14 < 2 ^ 14 * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by
        have h9 := Nat.pow_lt_pow_left hw1 (by decide : 9 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hs1 (by decide : 5 ≠ 0)
        have hrest : 1 ≤ D.s_rem ^ 13 * D.v₁ ^ 28 := Nat.mul_pos (pow_pos D.hs_pos 13) (pow_pos D.hv_pos 28)
        calc B.r₁ ^ 14 = B.r₁ ^ 9 * B.r₁ ^ 5 := by ring
          _ < (2 * D.w_rem ^ 2) ^ 9 * (2 * D.s_rem ^ 2) ^ 5 := Nat.mul_lt_mul_of_lt_of_lt h9 h5
          _ ≤ ((2 * D.w_rem ^ 2) ^ 9 * (2 * D.s_rem ^ 2) ^ 5) * (D.s_rem ^ 13 * D.v₁ ^ 28) :=
              Nat.le_mul_of_pos_right _ hrest
          _ = 2 ^ 14 * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
      have h32 : (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46 <
          (225 ^ 14 * 2 ^ 14) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
        calc (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 32 * B.r₂ ^ 46
            = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * B.r₁ ^ 14 := by ring
          _ < (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) *
                (2 ^ 14 * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18)) :=
              Nat.mul_lt_mul_of_pos_left hprod14 (by positivity)
          _ = 2 ^ 14 * (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 *
                D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := by ring
          _ < 2 ^ 14 * (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
              Nat.mul_lt_mul_of_pos_left hM23 (by positivity)
          _ = (225 ^ 14 * 2 ^ 14) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by ring
      exact c2c_E1_Tw2_of_r1_bonus14 B htw2 (by norm_num) h32
    · exact close_S7 hS7
    · exact close_S7 hS7
  · -- `Tw3`: `P.p * q ≤ 34 * r₂^2` closes directly from `c2c_E1_K23_master` (`a=52, b=9, k=92`)!
    have hsw1 : 1 ≤ D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos D.hs_pos 23) (pow_pos D.hv_pos 28)) (pow_pos D.hw_pos 18)
    have hM23_drop : 224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46 <
        225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
      refine lt_of_le_of_lt ?_ hM23
      calc 224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46
          = (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) * 1 := by ring
        _ ≤ _ * (D.s_rem ^ 23 * D.v₁ ^ 28 * D.w_rem ^ 18) := Nat.mul_le_mul_left _ hsw1
        _ = _ := by ring
    have hfinal : ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 289 ^ 9 * 5329 ^ 25) * B.P.p ^ 52 <
        (225 ^ 14 * 307 ^ 9 * 34 ^ 23 * 1801 ^ 25) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 := by
      have htw23 := Nat.pow_le_pow_left htw3 23
      have hr1_9 := Nat.pow_le_pow_left B.hq_r12 9
      have hq25 := Nat.pow_le_pow_left B.hp_q2 25
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 46) ?_
      calc ((224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 289 ^ 9 * 5329 ^ 25) * B.P.p ^ 52 *
              (B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 46)
          = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 289 ^ 9 * B.P.p ^ 27 * B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 46 *
              (5329 * B.P.p) ^ 25 := by ring
        _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 289 ^ 9 * B.P.p ^ 27 * B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 46 *
              (1801 * B.q ^ 2) ^ 25 := Nat.mul_le_mul_left _ hq25
        _ = (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 1801 ^ 25 * B.P.p ^ 4 * B.q ^ 68 * B.r₁ ^ 18 * B.r₂ ^ 46 *
              ((289 * B.q) ^ 9 * (B.P.p * B.q) ^ 23) := by ring
        _ ≤ (224 ^ 14 * 2 ^ 28 * 18 ^ 23) * 1801 ^ 25 * B.P.p ^ 4 * B.q ^ 68 * B.r₁ ^ 18 * B.r₂ ^ 46 *
              ((307 * B.r₁ ^ 2) ^ 9 * (34 * B.r₂ ^ 2) ^ 23) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_9 htw23)
        _ = (307 ^ 9 * 34 ^ 23 * 1801 ^ 25) * (B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              (224 ^ 14 * 2 ^ 28 * 18 ^ 23 * B.P.p ^ 4 * B.q ^ 18 * B.r₁ ^ 18 * B.r₂ ^ 46) := by ring
        _ < (307 ^ 9 * 34 ^ 23 * 1801 ^ 25) * (B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              (225 ^ 14 * n ^ 9 * (B.P.m / radical B.P.m) ^ 92) :=
            Nat.mul_lt_mul_of_pos_left hM23_drop (by positivity)
        _ = (225 ^ 14 * 307 ^ 9 * 34 ^ 23 * 1801 ^ 25) * n ^ 9 * (B.P.m / radical B.P.m) ^ 92 *
              (B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 46) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 52) (b := 9) (k := 92)
      (by decide) (by decide) (by norm_num) hfinal

theorem c2c_close_exit1_of_K4_49_82 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_exit1_of_K4_43_72 B hM D hK4)

/-- **[Exit 3 (`u = 3 ⇒ y_last = 13`) Closure — `43/72`]**: reduces in 3 lines to `c2c_close_exit1_of_K4_43_72`. -/
theorem c2c_close_exit3_43_72 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_3 : L.getLast hM.hne ∣ 3 ^ 2 + 3 + 1) : (radical n) ^ 72 < n ^ 43 := by
  have hle : L.getLast hM.hne ≤ 13 := Nat.le_of_dvd (by decide) hlast_3
  have hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4 := by
    have h15 : 15 ^ 4 ≤ (B.P.m / radical B.P.m) ^ 4 := Nat.pow_le_pow_left B.hK15 4
    omega
  exact c2c_close_exit1_of_K4_43_72 B hM D hK4

/-- **[Exit 3 (`u = 3 ⇒ y_last = 13`) Closure]**: reduces in 1 line to `c2c_close_exit3_43_72`. -/
theorem c2c_close_exit3_49_82 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_3 : L.getLast hM.hne ∣ 3 ^ 2 + 3 + 1) : (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_exit3_43_72 B hM D hlast_3)

/-! #### Exit 2 Closure (`u = q ⇒ 2 * P.p * y_last < 3 * q ^ 2`) -/

/-- **Core 3: 1-step `w`-chase for `Exit 2 + Tw2 + SR1 + S5`** closing strictly below `43/72`. -/
private theorem c2c_E2_SR1_S5_w_chase {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (h2py_3q2 : 2 * B.P.p * L.getLast hM.hne < 3 * B.q ^ 2)
    (hE2_main : 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2 < 9 * n)
    (h1792_r2 : 1792 * B.r₂ ^ 2 < 2025 * B.q ^ 2)
    (hv1_eq : D.v₁ = 1) (hs_cases : D.s_rem = 1 ∨ D.s_rem = 3)
    (hSR1' : 289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4)
    (hS3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)
    (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2))
    (h3 : B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 < 9 * n) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hw0 : D.w_rem ≠ 0 := hwpos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x :=
      (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_ne3 : w ≠ 3 := fun h3' ↦ by
    have h13 : B.r₁ ∣ 13 := by simpa [h3'] using hr1_w
    have := Nat.le_of_dvd (by decide) h13; have := B.hr1_17; omega
  have hw_notin : w ∉ L := fun h ↦ hw_pf.2.2.2.2 (hM.hval w h).2.2.2.1
  have hw_le_wrem : w ≤ D.w_rem := Nat.le_of_dvd hwpos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  set w' := D.w_rem / w
  have hw_mul : w * w' = D.w_rem := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hw_mem)
  have hw'_pos : 0 < w' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hw_mul; omega
  have hcop_ww' : Nat.Coprime w w' := hw_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
    have hw2 : w ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw_mul, hz]; ring⟩
    exact hw_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf w (by rwa [sq] at hw2)))
  have hσw_sp : σ 1 (D.w_rem ^ 2) = σ 1 (w ^ 2) * σ 1 (w' ^ 2) := by
    rw [← hw_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ww'.pow 2 2)
  have hσw'_lt : σ 1 (w' ^ 2) < 2 * w' ^ 2 := by
    have hw2_le : w ^ 2 ≤ σ 1 (w ^ 2) := by rw [sigma_one_prime_sq_c2c hw_p]; omega
    have hmul : w ^ 2 * σ 1 (w' ^ 2) < w ^ 2 * (2 * w' ^ 2) := by
      calc w ^ 2 * σ 1 (w' ^ 2) ≤ σ 1 (w ^ 2) * σ 1 (w' ^ 2) := Nat.mul_le_mul_right _ hw2_le
        _ = σ 1 (D.w_rem ^ 2) := hσw_sp.symm
        _ < 2 * D.w_rem ^ 2 := D.hσw_lt
        _ = w ^ 2 * (2 * w' ^ 2) := by rw [← hw_mul]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hw_idx : w ∣ B.P.index := by
    have hm2_eq := (alpha_one_basic_eqs_oc B.P B.hα1).2.2.1
    exact (hw_p.coprime_iff_not_dvd.mpr hw_pf.2.2.2.2).dvd_of_dvd_mul_left
      (hm2_eq ▸ dvd_trans (Nat.dvd_of_mem_primeFactors hw_pf.1) (dvd_pow_self _ (by decide)))
  set Tail := (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod
  have hw_rest : w ∣ B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
      σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2) := by
    have hL_prod : (L.map (fun x ↦ σ 1 (x ^ 2))).prod = σ 1 (B.r₂ ^ 2) * Tail := by
      cases hL : L with
      | nil => exact absurd hL hM.hne
      | cons a t =>
        have ha : a = B.r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
        subst ha; dsimp only [Tail]; simp only [hL, List.map_cons, List.prod_cons, List.tail_cons]
    have hid : B.P.index = σ 1 (w ^ 2) *
        (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
         σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) := by
      rw [D.hidx_eq, hσw_sp, hL_prod]; ring
    exact (coprime_prime_sigma_one_prime_pow hw_p 2).dvd_of_dvd_mul_left (hid ▸ hw_idx)
  -- Shared bound from `hE2_main` + `2*r₁ < 3*w^2` + `SR1`: `256 * 289^9 * p^12 * q^17 < ... * n^4`
  have h4_q17 : (256 * 289 ^ 9) * B.P.p ^ 12 * B.q ^ 17 <
      (27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * n ^ 4 := by
    have h3w : 4 * B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 < 27 * n := by
      calc 4 * B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 = 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * (2 * B.r₁) := by ring
        _ < 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ ≤ 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * (3 * D.w_rem ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw_le_wrem 2))
        _ ≤ (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * (3 * D.w_rem ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ hspos
        _ = 3 * (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 3 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE2_main (by decide)
        _ = 27 * n := by ring
    have h4 := Nat.pow_lt_pow_left h3w (by decide : 4 ≠ 0)
    have hsr3 := Nat.pow_le_pow_left hSR1' 3
    have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 8 ≠ 0)
    refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 12 * B.r₂ ^ 8) ?_
    calc (256 * 289 ^ 9) * B.P.p ^ 12 * B.q ^ 17 * (B.r₁ ^ 12 * B.r₂ ^ 8)
        = 256 * B.P.p ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 8 * ((289 ^ 3 * B.q ^ 3) ^ 3 * B.q ^ 8) := by ring
      _ < 256 * B.P.p ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 8 * ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 3 * (2 * B.r₂) ^ 8) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr3 h2r2 (by positivity)) (by positivity)
      _ = ((27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (B.r₁ ^ 12 * B.r₂ ^ 8) * (4 * B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 4 := by ring
      _ < ((27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (B.r₁ ^ 12 * B.r₂ ^ 8) * (27 * n) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left h4 (by positivity)
      _ = (27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * n ^ 4 * (B.r₁ ^ 12 * B.r₂ ^ 8) := by ring
  -- Helper: if `w ≤ 13`, then `r₁ ≤ 253 ⇒ q < 5100 ⇒ P.p ≤ 10 ^ 10`
  have close_w_le13 : w ≤ 13 → (radical n) ^ 72 < n ^ 43 := fun hw13 ↦ by
    have hr1_le : B.r₁ ≤ 253 := by nlinarith only [h2r1_3w2, hw13]
    have hq_lt : B.q < 5100 := by
      have h1 : 289 ^ 3 * B.q ^ 3 < 289 ^ 3 * 5100 ^ 3 :=
        lt_of_le_of_lt hSR1' (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1_le 4)) (by norm_num))
      exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left h1)
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have : 3 * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right _ B.hk3
      nlinarith only [this, hq_lt]
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  by_cases hwk : w ∣ B.k
  · -- Bucket 1: `w ∣ k` ⇒ `(a = 22, b = 4)`
    have hw_le_k : w ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hwk
    have hwp : 5329 * w * B.P.p ≤ 5403 * B.q ^ 2 := by
      have h1 : w * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right _ hw_le_k
      have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
      calc 5329 * w * B.P.p = 5329 * (w * B.P.p) := by ring
        _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
        _ ≤ 5403 * B.q ^ 2 := h2
    have hp8_q13 : (16 * 5329 ^ 8 * 289 ^ 3) * B.P.p ^ 8 < (81 * 5403 ^ 8 * 27 * 307 ^ 3) * B.q ^ 13 := by
      have h2r1p2 : 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 < 3 * 5403 ^ 2 * B.q ^ 4 := by
        have hsq := Nat.pow_le_pow_left hwp 2
        calc 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 = 5329 ^ 2 * B.P.p ^ 2 * (2 * B.r₁) := by ring
          _ < 5329 ^ 2 * B.P.p ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
          _ = 3 * (5329 * w * B.P.p) ^ 2 := by ring
          _ ≤ 3 * (5403 * B.q ^ 2) ^ 2 := Nat.mul_le_mul_left 3 hsq
          _ = 3 * 5403 ^ 2 * B.q ^ 4 := by ring
      have h4 := Nat.pow_lt_pow_left h2r1p2 (by decide : 4 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 3 * B.r₁ ^ 4) ?_
      calc (16 * 5329 ^ 8 * 289 ^ 3) * B.P.p ^ 8 * (B.q ^ 3 * B.r₁ ^ 4)
          = (289 ^ 3 * B.q ^ 3) * (2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2) ^ 4 := by ring
        _ < (27 * 307 ^ 3 * B.r₁ ^ 4) * (3 * 5403 ^ 2 * B.q ^ 4) ^ 4 :=
            Nat.mul_lt_mul_of_le_of_lt hSR1' h4 (by positivity)
        _ = (81 * 5403 ^ 8 * 27 * 307 ^ 3) * B.q ^ 13 * (B.q ^ 3 * B.r₁ ^ 4) := by ring
    have hfinal : ((256 * 289 ^ 9) * (16 * 5329 ^ 8 * 289 ^ 3) * 5329 ^ 2) * B.P.p ^ 22 <
        ((27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (81 * 5403 ^ 8 * 27 * 307 ^ 3) * 1801 ^ 2) * n ^ 4 := by
      have hq2 := Nat.pow_le_pow_left B.hp_q2 2
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 17) ?_
      calc ((256 * 289 ^ 9) * (16 * 5329 ^ 8 * 289 ^ 3) * 5329 ^ 2) * B.P.p ^ 22 * B.q ^ 17
          = ((256 * 289 ^ 9) * B.P.p ^ 12 * B.q ^ 17) *
              (((16 * 5329 ^ 8 * 289 ^ 3) * B.P.p ^ 8) * (5329 * B.P.p) ^ 2) := by ring
        _ < ((27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * n ^ 4) *
              (((81 * 5403 ^ 8 * 27 * 307 ^ 3) * B.q ^ 13) * (1801 * B.q ^ 2) ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt h4_q17 (Nat.mul_lt_mul_of_lt_of_le' hp8_q13 hq2 (by positivity))
        _ = ((27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (81 * 5403 ^ 8 * 27 * 307 ^ 3) * 1801 ^ 2) * n ^ 4 * B.q ^ 17 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 22) (b := 4) (by decide) (by norm_num) hfinal
  by_cases hwm2 : w ∣ σ 1 (D.m₂ ^ 2)
  · -- Bucket 2: `w ∣ σ(m₂^2)` ⇒ `(a = 22, b = 4, k = 32)`
    have hK4_w : 54 * w < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D hw_p hwm2
    have hq3_K32 : (1944 ^ 4 * 289 ^ 3) * B.q ^ 3 < (27 * 307 ^ 3) * (B.P.m / radical B.P.m) ^ 32 := by
      have h1944 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
        have hsq := Nat.pow_lt_pow_left hK4_w (by decide : 2 ≠ 0)
        have hmul : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
          calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
            _ < 54 ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by decide)
            _ = 3 * (54 * w) ^ 2 := by ring
            _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h4 := Nat.pow_lt_pow_left h1944 (by decide : 4 ≠ 0)
      calc (1944 ^ 4 * 289 ^ 3) * B.q ^ 3 = 1944 ^ 4 * (289 ^ 3 * B.q ^ 3) := by ring
        _ ≤ 1944 ^ 4 * (27 * 307 ^ 3 * B.r₁ ^ 4) := Nat.mul_le_mul_left _ hSR1'
        _ = (27 * 307 ^ 3) * (1944 * B.r₁) ^ 4 := by ring
        _ < (27 * 307 ^ 3) * ((B.P.m / radical B.P.m) ^ 8) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
        _ = (27 * 307 ^ 3) * (B.P.m / radical B.P.m) ^ 32 := by ring
    have hfinal : ((256 * 289 ^ 9) * (1944 ^ 4 * 289 ^ 3) * 5329 ^ 10) * B.P.p ^ 22 <
        ((27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (27 * 307 ^ 3) * 1801 ^ 10) * n ^ 4 *
          (B.P.m / radical B.P.m) ^ 32 := by
      have hq10 := Nat.pow_le_pow_left B.hp_q2 10
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 20) ?_
      calc ((256 * 289 ^ 9) * (1944 ^ 4 * 289 ^ 3) * 5329 ^ 10) * B.P.p ^ 22 * B.q ^ 20
          = ((256 * 289 ^ 9) * B.P.p ^ 12 * B.q ^ 17) * ((1944 ^ 4 * 289 ^ 3) * B.q ^ 3) * (5329 * B.P.p) ^ 10 := by ring
        _ < ((27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * n ^ 4) * ((27 * 307 ^ 3) * (B.P.m / radical B.P.m) ^ 32) *
              (1801 * B.q ^ 2) ^ 10 :=
            Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_lt_of_lt h4_q17 hq3_K32) hq10 (by positivity)
        _ = ((27 ^ 4 * (27 * 307 ^ 3) ^ 3 * 2 ^ 8) * (27 * 307 ^ 3) * 1801 ^ 10) * n ^ 4 *
              (B.P.m / radical B.P.m) ^ 32 * B.q ^ 20 := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 22) (b := 4) (k := 32)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hww' : w ∣ σ 1 (w' ^ 2)
  · -- Bucket 3: `w ∣ σ(w'^2)` ⇒ `2 * r₁^3 < 27 * w_rem^4` ⇒ `(a = 85, b = 16)`
    have hw_lt : w < 2 * w' ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2)) hww') hσw'_lt
    have hw_rem4 : 2 * B.r₁ ^ 3 < 27 * D.w_rem ^ 4 := by
      have h3' := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 3 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have hmul : 4 * (2 * B.r₁ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
        calc 4 * (2 * B.r₁ ^ 3) = (2 * B.r₁) ^ 3 := by ring
          _ < (3 * w ^ 2) ^ 3 := h3'
          _ = 27 * w ^ 4 * w ^ 2 := by ring
          _ < 27 * w ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 4 * (27 * (w * w') ^ 4) := by ring
          _ = 4 * (27 * D.w_rem ^ 4) := by rw [hw_mul]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h8 : 8 * B.P.p ^ 6 * B.r₁ ^ 7 * B.r₂ ^ 4 < (81 * 27) * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hE2_main (by decide : 2 ≠ 0)
      calc 8 * B.P.p ^ 6 * B.r₁ ^ 7 * B.r₂ ^ 4 = (4 * B.P.p ^ 6 * B.r₁ ^ 4 * B.r₂ ^ 4) * (2 * B.r₁ ^ 3) := by ring
        _ < (4 * B.P.p ^ 6 * B.r₁ ^ 4 * B.r₂ ^ 4) * (27 * D.w_rem ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hw_rem4 (by positivity)
        _ ≤ (4 * B.P.p ^ 6 * B.r₁ ^ 4 * B.r₂ ^ 4 * (27 * D.w_rem ^ 4)) * D.s_rem ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos hspos 2)
        _ = 27 * (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
        _ < 27 * (9 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = (81 * 27) * n ^ 2 := by ring
    have hfinal : (8 ^ 8 * 289 ^ 42 * 5329 ^ 37) * B.P.p ^ 85 <
        ((81 * 27) ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 37) * n ^ 16 := by
      have h8_8 := Nat.pow_lt_pow_left h8 (by decide : 8 ≠ 0)
      have hsr14 := Nat.pow_le_pow_left hSR1' 14
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 32 ≠ 0)
      have hq37 := Nat.pow_le_pow_left B.hp_q2 37
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32) ?_
      calc (8 ^ 8 * 289 ^ 42 * 5329 ^ 37) * B.P.p ^ 85 * (B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32)
          = 8 ^ 8 * 289 ^ 42 * B.P.p ^ 48 * B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32 * (5329 * B.P.p) ^ 37 := by ring
        _ ≤ 8 ^ 8 * 289 ^ 42 * B.P.p ^ 48 * B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32 * (1801 * B.q ^ 2) ^ 37 :=
            Nat.mul_le_mul_left _ hq37
        _ = 8 ^ 8 * 1801 ^ 37 * B.P.p ^ 48 * B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32 *
              ((289 ^ 3 * B.q ^ 3) ^ 14 * B.q ^ 32) := by ring
        _ < 8 ^ 8 * 1801 ^ 37 * B.P.p ^ 48 * B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32 *
              ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 14 * (2 * B.r₂) ^ 32) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr14 h2r2 (by positivity)) (by positivity)
        _ = ((27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 37) * (B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32) *
              (8 * B.P.p ^ 6 * B.r₁ ^ 7 * B.r₂ ^ 4) ^ 8 := by ring
        _ < ((27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 37) * (B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32) *
              ((81 * 27) * n ^ 2) ^ 8 := Nat.mul_lt_mul_of_pos_left h8_8 (by positivity)
        _ = ((81 * 27) ^ 8 * (27 * 307 ^ 3) ^ 14 * 2 ^ 32 * 1801 ^ 37) * n ^ 16 *
              (B.q ^ 74 * B.r₁ ^ 56 * B.r₂ ^ 32) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 85) (b := 16) (by decide) (by norm_num) hfinal
  by_cases hwr1 : w ∣ σ 1 (B.r₁ ^ 2)
  · -- Bucket 4: `w ∣ r₁^2+r₁+1` ⇒ `r₁^2 < 2 * w^3` ⇒ `(a = 63, b = 12)`
    rw [sigma_one_prime_sq_c2c B.hr₁_p] at hwr1
    have hw_mod3 : w % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hw_p hw_ne3 hwr1
    have hw7 : 7 ≤ w := by have := hw_p.two_le; have := Nat.odd_iff.mp hw_odd; omega
    obtain ⟨j, hj_raw⟩ := hr1_w
    have hj : w ^ 2 + w + 1 = j * B.r₁ := by rw [hj_raw, mul_comm]
    have hj3 : 3 ≤ j := by
      have h3j : 3 ∣ j * B.r₁ := hj ▸ three_dvd_quad_of_mod3_eq_one_c2c hw_mod3
      have h3' : 3 ∣ j := ((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).dvd_of_dvd_mul_right h3j
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj; omega) h3'
    have hrecip : B.r₁ ^ 2 < 2 * w ^ 3 := c2c_phi3_mutual_reciprocity_lt2 hw7 hj3 hj hwr1
    have h2_10 : 2 * B.P.p ^ 9 * B.r₁ ^ 10 * B.r₂ ^ 6 < 729 * n ^ 3 := by
      have hcube := Nat.pow_lt_pow_left hE2_main (by decide : 3 ≠ 0)
      have hr4 := Nat.pow_lt_pow_left hrecip (by decide : 2 ≠ 0)
      calc 2 * B.P.p ^ 9 * B.r₁ ^ 10 * B.r₂ ^ 6 = 2 * B.P.p ^ 9 * B.r₁ ^ 6 * B.r₂ ^ 6 * (B.r₁ ^ 2) ^ 2 := by ring
        _ < 2 * B.P.p ^ 9 * B.r₁ ^ 6 * B.r₂ ^ 6 * (2 * w ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hr4 (by positivity)
        _ = 8 * B.P.p ^ 9 * B.r₁ ^ 6 * B.r₂ ^ 6 * w ^ 6 := by ring
        _ ≤ 8 * B.P.p ^ 9 * B.r₁ ^ 6 * B.r₂ ^ 6 * D.w_rem ^ 6 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le_wrem 6)
        _ ≤ (8 * B.P.p ^ 9 * B.r₁ ^ 6 * B.r₂ ^ 6 * D.w_rem ^ 6) * D.s_rem ^ 3 :=
            Nat.le_mul_of_pos_right _ (pow_pos hspos 3)
        _ = (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2) ^ 3 := by ring
        _ < (9 * n) ^ 3 := hcube
        _ = 729 * n ^ 3 := by ring
    have hfinal : (2 ^ 4 * 289 ^ 30 * 5329 ^ 27) * B.P.p ^ 63 <
        (729 ^ 4 * (27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 27) * n ^ 12 := by
      have h4 := Nat.pow_lt_pow_left h2_10 (by decide : 4 ≠ 0)
      have hsr10 := Nat.pow_le_pow_left hSR1' 10
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 24 ≠ 0)
      have hq27 := Nat.pow_le_pow_left B.hp_q2 27
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24) ?_
      calc (2 ^ 4 * 289 ^ 30 * 5329 ^ 27) * B.P.p ^ 63 * (B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24)
          = 2 ^ 4 * 289 ^ 30 * B.P.p ^ 36 * B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24 * (5329 * B.P.p) ^ 27 := by ring
        _ ≤ 2 ^ 4 * 289 ^ 30 * B.P.p ^ 36 * B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24 * (1801 * B.q ^ 2) ^ 27 :=
            Nat.mul_le_mul_left _ hq27
        _ = 2 ^ 4 * 1801 ^ 27 * B.P.p ^ 36 * B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24 *
              ((289 ^ 3 * B.q ^ 3) ^ 10 * B.q ^ 24) := by ring
        _ < 2 ^ 4 * 1801 ^ 27 * B.P.p ^ 36 * B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24 *
              ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 10 * (2 * B.r₂) ^ 24) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr10 h2r2 (by positivity)) (by positivity)
        _ = ((27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 27) * (B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24) *
              (2 * B.P.p ^ 9 * B.r₁ ^ 10 * B.r₂ ^ 6) ^ 4 := by ring
        _ < ((27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 27) * (B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24) *
              (729 * n ^ 3) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ = (729 ^ 4 * (27 * 307 ^ 3) ^ 10 * 2 ^ 24 * 1801 ^ 27) * n ^ 12 *
              (B.q ^ 54 * B.r₁ ^ 40 * B.r₂ ^ 24) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 63) (b := 12) (by decide) (by norm_num) hfinal
  by_cases hwr2 : w ∣ σ 1 (B.r₂ ^ 2)
  · -- Bucket 5: `w ∣ r₂^2+r₂+1` ⇒ `q < 12 * 10^6 ⇒ P.p ≤ 5 * 10^13`, multiply `p^41` ⇒ `(a = 42, b = 8)`
    rw [sigma_one_prime_sq_c2c B.hr₂_p] at hwr2
    have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
    have hcop_qw : Nat.Coprime B.q w := (Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm
    have hcop_r1w : Nat.Coprime B.r₁ w := (Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm
    have hd : B.q * B.r₁ * w ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
      (hcop_qw.mul_left hcop_r1w).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hwr2
    have hwr2_b : 8 * B.q ^ 2 * B.r₁ ^ 3 < 27 * B.r₂ ^ 4 := by
      have h1 : 2 * (B.q * B.r₁ * w) < 3 * B.r₂ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
      have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      calc 8 * B.q ^ 2 * B.r₁ ^ 3 = 4 * B.q ^ 2 * B.r₁ ^ 2 * (2 * B.r₁) := by ring
        _ < 4 * B.q ^ 2 * B.r₁ ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ = 3 * (2 * (B.q * B.r₁ * w)) ^ 2 := by ring
        _ < 3 * (3 * B.r₂ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * B.r₂ ^ 4 := by ring
    have hr13_q2 : 8 * 1792 ^ 2 * B.r₁ ^ 3 < 27 * 2025 ^ 2 * B.q ^ 2 := by
      have hsq := Nat.pow_lt_pow_left h1792_r2 (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 2) ?_
      calc 8 * 1792 ^ 2 * B.r₁ ^ 3 * B.q ^ 2 = 1792 ^ 2 * (8 * B.q ^ 2 * B.r₁ ^ 3) := by ring
        _ < 1792 ^ 2 * (27 * B.r₂ ^ 4) := Nat.mul_lt_mul_of_pos_left hwr2_b (by decide)
        _ = 27 * (1792 * B.r₂ ^ 2) ^ 2 := by ring
        _ < 27 * (2025 * B.q ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * 2025 ^ 2 * B.q ^ 2 * B.q ^ 2 := by ring
    have hq_lt : B.q < 12 * 10 ^ 6 := by
      have h4 := Nat.pow_lt_pow_left hr13_q2 (by decide : 4 ≠ 0)
      have hsr3 := Nat.pow_le_pow_left hSR1' 3
      have h1 : (8 * 1792 ^ 2) ^ 4 * 289 ^ 9 * B.q < (27 * 2025 ^ 2) ^ 4 * (27 * 307 ^ 3) ^ 3 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 8 * B.r₁ ^ 12) ?_
        calc (8 * 1792 ^ 2) ^ 4 * 289 ^ 9 * B.q * (B.q ^ 8 * B.r₁ ^ 12)
            = (289 ^ 3 * B.q ^ 3) ^ 3 * (8 * 1792 ^ 2 * B.r₁ ^ 3) ^ 4 := by ring
          _ < (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 3 * (27 * 2025 ^ 2 * B.q ^ 2) ^ 4 :=
              Nat.mul_lt_mul_of_le_of_lt hsr3 h4 (by positivity)
          _ = (27 * 2025 ^ 2) ^ 4 * (27 * 307 ^ 3) ^ 3 * (B.q ^ 8 * B.r₁ ^ 12) := by ring
      have hcoef : (27 * 2025 ^ 2) ^ 4 * (27 * 307 ^ 3) ^ 3 ≤
          (8 * 1792 ^ 2) ^ 4 * 289 ^ 9 * (12 * 10 ^ 6) := by norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)
    have hp_le : B.P.p ≤ 5 * 10 ^ 13 := by
      have : 3 * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right _ B.hk3
      nlinarith only [this, hq_lt]
    have hfinal : (289 ^ 18 * 5329 ^ 17) * B.P.p ^ 42 <
        (5 * 10 ^ 13 * 9 ^ 8 * 27 ^ 6 * 307 ^ 18 * 2 ^ 16 * 1801 ^ 17) * n ^ 8 := by
      have h8 := Nat.pow_lt_pow_left h3 (by decide : 8 ≠ 0)
      have hsr6 := Nat.pow_le_pow_left hSR1' 6
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 16 ≠ 0)
      have hq17 := Nat.pow_le_pow_left B.hp_q2 17
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16) ?_
      calc (289 ^ 18 * 5329 ^ 17) * B.P.p ^ 42 * (B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16)
          = 289 ^ 18 * B.P.p ^ 24 * B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16 * (B.P.p * (5329 * B.P.p) ^ 17) := by ring
        _ ≤ 289 ^ 18 * B.P.p ^ 24 * B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16 * ((5 * 10 ^ 13) * (1801 * B.q ^ 2) ^ 17) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hp_le hq17)
        _ = (5 * 10 ^ 13 * 1801 ^ 17) * B.P.p ^ 24 * B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16 *
              ((289 ^ 3 * B.q ^ 3) ^ 6 * B.q ^ 16) := by ring
        _ < (5 * 10 ^ 13 * 1801 ^ 17) * B.P.p ^ 24 * B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16 *
              ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 6 * (2 * B.r₂) ^ 16) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr6 h2r2 (by positivity)) (by positivity)
        _ = (5 * 10 ^ 13 * 27 ^ 6 * 307 ^ 18 * 2 ^ 16 * 1801 ^ 17) * (B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16) *
              (B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 8 := by ring
        _ < (5 * 10 ^ 13 * 27 ^ 6 * 307 ^ 18 * 2 ^ 16 * 1801 ^ 17) * (B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16) *
              (9 * n) ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = (5 * 10 ^ 13 * 9 ^ 8 * 27 ^ 6 * 307 ^ 18 * 2 ^ 16 * 1801 ^ 17) * n ^ 8 *
              (B.q ^ 34 * B.r₁ ^ 24 * B.r₂ ^ 16) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 42) (b := 8) (by decide) (by norm_num) hfinal
  have hnwv1 : ¬ (w ∣ σ 1 (D.v₁ ^ 2)) := fun h ↦ by
    rw [hv1_eq] at h; norm_num at h; exact hw_p.ne_one h
  have hw_Ts : w ∣ Tail * σ 1 (D.s_rem ^ 2) := by
    have hcop6 : Nat.Coprime w (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) *
        σ 1 (D.m₂ ^ 2) * σ 1 (B.r₂ ^ 2)) :=
      (((((hw_p.coprime_iff_not_dvd.mpr hwk).mul_right (hw_p.coprime_iff_not_dvd.mpr hwr1)).mul_right
        (hw_p.coprime_iff_not_dvd.mpr hww')).mul_right (hw_p.coprime_iff_not_dvd.mpr hnwv1)).mul_right
        (hw_p.coprime_iff_not_dvd.mpr hwm2)).mul_right (hw_p.coprime_iff_not_dvd.mpr hwr2)
    exact hcop6.dvd_of_dvd_mul_left (by rwa [mul_assoc] at hw_rest)
  rcases hw_p.dvd_mul.mp hw_Ts with hw_T | hw_s
  · -- Bucket 6: `w ∣ Tail` ⇒ `3584 * w < 24300` ⇒ `w ≤ 6 ≤ 13`
    have hsup := c2c_dvd_Ltail_super_inv_A B hM hw_p hw_notin hw_T
    have h2PL : 224 * (2 * L.prod) ≤ 225 * B.P.p := by
      have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos hspos (pow_pos hvpos 2)
      have h2 : 2 * L.prod ≤ B.P.p + 1 := le_trans (by
        calc 2 * L.prod = (2 * L.prod) * 1 := by ring
          _ ≤ (2 * L.prod) * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 2 * L.prod * D.s_rem * D.v₁ ^ 2 := by ring) D.hh_le
      exact le_trans (Nat.mul_le_mul_left 224 h2) B.hp1_le
    have hq2_lt : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
      calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
        _ = 4 * B.r₂ ^ 2 := by ring
    have hcontra : 16 * 224 * w * (B.P.p * B.r₂ ^ 2) < 27 * 225 * 4 * (B.P.p * B.r₂ ^ 2) := by
      calc 16 * 224 * w * (B.P.p * B.r₂ ^ 2) = 4 * 224 * B.P.p * (4 * w * B.r₂ ^ 2) := by ring
        _ < 4 * 224 * B.P.p * (9 * L.prod * L.getLast hM.hne) := Nat.mul_lt_mul_of_pos_left hsup (by positivity)
        _ = 9 * (224 * (2 * L.prod)) * (2 * B.P.p * L.getLast hM.hne) := by ring
        _ < 9 * (225 * B.P.p) * (3 * B.q ^ 2) :=
            Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left 9 h2PL) h2py_3q2 (by positivity)
        _ < 9 * (225 * B.P.p) * (3 * (4 * B.r₂ ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq2_lt (by decide)) (by positivity)
        _ = 27 * 225 * 4 * (B.P.p * B.r₂ ^ 2) := by ring
    have hlt := Nat.lt_of_mul_lt_mul_right hcontra
    exact close_w_le13 (by omega)
  · -- Bucket 7: `w ∣ σ(s_rem^2)` with `s_rem ∈ {1, 3}` ⇒ `w ≤ 13`
    rcases hs_cases with h1 | h3'
    · rw [h1] at hw_s; norm_num at hw_s; exact absurd hw_s hw_p.ne_one
    · rw [h3'] at hw_s
      have h13 : σ 1 (3 ^ 2) = 13 := by decide
      rw [h13] at hw_s
      exact close_w_le13 (Nat.le_of_dvd (by decide) hw_s)

/-- **[Exit 2 (`u = q`) Complete Closure — `43/72`]**:
From `y_last ∣ q ^ 2 + q + 1`, deduces `2 * p * y_last < 3 * q ^ 2`, `1792 * r₂^2 < 2025 * q^2`,
`s_rem * v₁^2 ≤ 4` (killing `S4, S6, S7, QR2` immediately), and closes `Tw1`, `Tw3`, and all `Tw2`
sources to `(radical n) ^ 72 < n ^ 43`. -/
theorem c2c_close_exit2_43_72 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_q : L.getLast hM.hne ∣ B.q ^ 2 + B.q + 1) : (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hL_pr : ∀ x ∈ L, x.Prime ∧ Odd x ∧ x ≠ 3 := fun x hx ↦
    ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1,
     odd_of_mem_m_primeFactors_oc B.hodd B.P (hM.hval x hx).1, (hM.hval x hx).2.1⟩
  have hLpos : 0 < L.prod := list_prod_pos_c2c fun x hx ↦ (hL_pr x hx).1.pos
  have hIA : 2 * B.r₂ ^ 2 ≤ 3 * L.prod * L.getLast hM.hne := by
    have := phi3ChainC2C_inv_IA hM.hchain hM.hne hL_pr; rwa [hM.hhead] at this
  have hlast_p : (L.getLast hM.hne).Prime := (hL_pr _ (List.getLast_mem hM.hne)).1
  have hlast_ne_p : L.getLast hM.hne ≠ B.P.p := fun h ↦
    B.P.hp_prime.not_dvd_one (B.P.hcop.dvd_of_dvd_mul_left
      (by rw [mul_one, ← h]; exact Nat.dvd_of_mem_primeFactors (hM.hval _ (List.getLast_mem hM.hne)).1))
  have h2py_3q2 : 2 * B.P.p * L.getLast hM.hne < 3 * B.q ^ 2 := by
    have hcop : Nat.Coprime B.P.p (L.getLast hM.hne) :=
      (Nat.coprime_primes B.P.hp_prime hlast_p).mpr hlast_ne_p.symm
    have hd : B.P.p * L.getLast hM.hne ∣ B.q ^ 2 + B.q + 1 :=
      hcop.mul_dvd_of_dvd_of_dvd ⟨B.k, by rw [B.hk_eq, mul_comm]⟩ hlast_q
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c B.hq_p B.hq_odd)
    linarith
  have hE2_main : 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2 < 9 * n := by
    have hspos := D.hs_pos; have hwpos := D.hw_pos
    refine Nat.lt_of_mul_lt_mul_left (a := 2 * B.q ^ 2) ?_
    calc (2 * B.q ^ 2) * (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2)
        = 2 * B.P.p ^ 3 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2 * (2 * B.r₂ ^ 2) := by ring
      _ ≤ 2 * B.P.p ^ 3 * B.q ^ 2 * B.r₁ ^ 2 * D.s_rem * D.w_rem ^ 2 *
            (3 * L.prod * L.getLast hM.hne) := Nat.mul_le_mul_left _ hIA
      _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) *
            (2 * B.P.p * L.getLast hM.hne) := by ring
      _ < 3 * (2 * n) * (3 * B.q ^ 2) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left D.hn_main (by decide)) h2py_3q2
      _ = (2 * B.q ^ 2) * (9 * n) := by ring
  have h1792 : 1792 * B.r₂ ^ 2 * D.s_rem * D.v₁ ^ 2 < 2025 * B.q ^ 2 := by
    have hspos := D.hs_pos; have hvpos := D.hv_pos
    have hhh : 224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2) ≤ 225 * B.P.p :=
      le_trans (Nat.mul_le_mul_left 224 D.hh_le) B.hp1_le
    refine Nat.lt_of_mul_lt_mul_left (a := B.P.p) ?_
    calc B.P.p * (1792 * B.r₂ ^ 2 * D.s_rem * D.v₁ ^ 2)
        = 4 * 224 * B.P.p * D.s_rem * D.v₁ ^ 2 * (2 * B.r₂ ^ 2) := by ring
      _ ≤ 4 * 224 * B.P.p * D.s_rem * D.v₁ ^ 2 * (3 * L.prod * L.getLast hM.hne) :=
          Nat.mul_le_mul_left _ hIA
      _ = 3 * (224 * (2 * L.prod * D.s_rem * D.v₁ ^ 2)) * (2 * B.P.p * L.getLast hM.hne) := by ring
      _ < 3 * (225 * B.P.p) * (3 * B.q ^ 2) :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left 3 hhh) h2py_3q2 (by positivity)
      _ = B.P.p * (2025 * B.q ^ 2) := by ring
  have h1792_r2 : 1792 * B.r₂ ^ 2 < 2025 * B.q ^ 2 := by
    have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
    refine lt_of_le_of_lt ?_ h1792
    calc 1792 * B.r₂ ^ 2 = (1792 * B.r₂ ^ 2) * 1 := by ring
      _ ≤ (1792 * B.r₂ ^ 2) * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 1792 * B.r₂ ^ 2 * D.s_rem * D.v₁ ^ 2 := by ring
  rcases B.htwin with htw1 | htw2 | htw3
  · -- `Tw1`: `1792^2 * q^5 < 2187 * 2025^2 * q^4` ⇒ `q < 2793` ⇒ `P.p ≤ 10 ^ 10`!
    have hq_lt : B.q < 2793 := by
      have hsq := Nat.pow_lt_pow_left h1792_r2 (by decide : 2 ≠ 0)
      have h1 : 1792 ^ 2 * B.q ^ 5 < 2187 * 2025 ^ 2 * B.q ^ 4 := by
        calc 1792 ^ 2 * B.q ^ 5 < 1792 ^ 2 * (2187 * B.r₂ ^ 4) := Nat.mul_lt_mul_of_pos_left htw1 (by decide)
          _ = 2187 * (1792 * B.r₂ ^ 2) ^ 2 := by ring
          _ < 2187 * (2025 * B.q ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2187 * 2025 ^ 2 * B.q ^ 4 := by ring
      have h2 : 1792 ^ 2 * B.q < 2187 * 2025 ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 4) ?_
        simpa only [show B.q * B.q ^ 4 = B.q ^ 5 by ring, mul_assoc] using h1
      omega
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have : 3 * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right _ B.hk3
      nlinarith only [this, hq_lt]
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- `Tw2`: first deduce `s_rem * v₁^2 ≤ 4` (so `v₁ = 1` and `s_rem ≤ 4`, killing `S6` and `S7`!)
    have hsv_le4 : D.s_rem * D.v₁ ^ 2 ≤ 4 := by
      have hq2_lt : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
        calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
          _ = 4 * B.r₂ ^ 2 := by ring
      have h1 : 1792 * (D.s_rem * D.v₁ ^ 2) * B.r₂ ^ 2 < 2025 * 4 * B.r₂ ^ 2 := by
        calc 1792 * (D.s_rem * D.v₁ ^ 2) * B.r₂ ^ 2 = 1792 * B.r₂ ^ 2 * D.s_rem * D.v₁ ^ 2 := by ring
          _ < 2025 * B.q ^ 2 := h1792
          _ < 2025 * (4 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_lt (by decide)
          _ = 2025 * 4 * B.r₂ ^ 2 := by ring
      have := Nat.lt_of_mul_lt_mul_right h1; omega
    have hn1_eq : n = B.P.p * B.P.m ^ 2 := (alpha_one_basic_eqs_oc B.P B.hα1).1
    have hm_dvd_n : B.P.m ∣ n := ⟨B.P.p * B.P.m, by (conv_lhs => rw [hn1_eq]); ring⟩
    have hv1_eq : D.v₁ = 1 := by
      have hv_odd : Odd D.v₁ := odd_of_dvd_odd_oc B.hodd (dvd_trans D.hv_dvd_m hm_dvd_n)
      have hv2 : D.v₁ ^ 2 ≤ 4 := le_trans (Nat.le_mul_of_pos_left _ D.hs_pos) hsv_le4
      obtain ⟨t, ht⟩ := hv_odd
      have ht0 : t = 0 := by rw [ht] at hv2; nlinarith only [hv2]
      omega
    have hs_cases : D.s_rem = 1 ∨ D.s_rem = 3 := by
      have hs4 : D.s_rem ≤ 4 := le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hsv_le4
      have hs_dvd_m : D.s_rem ∣ B.P.m := ⟨B.q * B.r₁ * L.prod * D.v₁ * D.w_rem * D.m₂, by rw [D.hm_eq]; ring⟩
      have hs_odd : Odd D.s_rem := odd_of_dvd_odd_oc B.hodd (dvd_trans hs_dvd_m hm_dvd_n)
      obtain ⟨t, ht⟩ := hs_odd; omega
    have hnot_S7 : ¬ (B.r₁ ∣ σ 1 (D.v₁ ^ 2)) := fun hS7 ↦ by
      rw [hv1_eq] at hS7; norm_num at hS7; exact B.hr₁_p.ne_one hS7
    have hnot_S6 : ¬ (B.r₁ ∣ σ 1 (D.s_rem ^ 2)) := fun hS6 ↦ by
      have hle : B.r₁ < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6) D.hσs_lt
      have hr1_17 := B.hr1_17
      rcases hs_cases with h1 | h3
      · rw [h1] at hle; omega
      · rw [h3] at hS6
        have h13 : σ 1 (3 ^ 2) = 13 := by decide
        rw [h13] at hS6; have := Nat.le_of_dvd (by decide) hS6; omega
    have hnot_S4 : ¬ (B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod) := fun hS4 ↦ by
      obtain ⟨x, hx_mem, hr₁_x⟩ := B.r1_dvd_sigma_Ltail_mem hM hS4
      have hL_eq : L = B.r₂ :: L.tail := by
        cases hL : L with
        | nil => exact absurd hL hM.hne
        | cons a t =>
          have ha : a = B.r₂ := by have := hM.hhead; simp only [hL, List.head_cons] at this; exact this
          subst ha; rfl
      have hL_pr' : ∀ y ∈ B.r₂ :: L.tail, y.Prime ∧ Odd y ∧ y ≠ 3 := fun y hy ↦ by
        have hy' : y ∈ L := hL_eq.symm ▸ hy
        exact ⟨Nat.prime_of_mem_primeFactors (hM.hval y hy').1,
          odd_of_mem_m_primeFactors_oc B.hodd B.P (hM.hval y hy').1, (hM.hval y hy').2.1⟩
      have hsup_raw := phi3ChainC2C_super_inv_A (hL_eq ▸ hM.hchain) hL_pr' B.hr₁_p
        (fun h ↦ B.hr₁_nh (hM.hval B.r₁ (hL_eq.symm ▸ h)).2.2.2.1) hx_mem hr₁_x
      have hsup : 4 * B.r₁ * B.r₂ ^ 2 < 9 * L.prod * L.getLast hM.hne := by
        have hlast_eq : (B.r₂ :: L.tail).getLast (List.cons_ne_nil B.r₂ L.tail) = L.getLast hM.hne :=
          list_getLast_eq_of_eq_c2c hL_eq hM.hne (List.cons_ne_nil B.r₂ L.tail)
        have hprod_eq : (B.r₂ :: L.tail).prod = L.prod := by rw [← hL_eq]
        rwa [hlast_eq, hprod_eq] at hsup_raw
      have h2PL : 224 * (2 * L.prod) ≤ 225 * B.P.p := by
        have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
        have h2 : 2 * L.prod ≤ B.P.p + 1 := le_trans (by
          calc 2 * L.prod = (2 * L.prod) * 1 := by ring
            _ ≤ (2 * L.prod) * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
            _ = 2 * L.prod * D.s_rem * D.v₁ ^ 2 := by ring) D.hh_le
        exact le_trans (Nat.mul_le_mul_left 224 h2) B.hp1_le
      have hq2_lt : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
        calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
          _ = 4 * B.r₂ ^ 2 := by ring
      have hcontra : 16 * 224 * B.r₁ * (B.P.p * B.r₂ ^ 2) < 27 * 225 * 4 * (B.P.p * B.r₂ ^ 2) := by
        calc 16 * 224 * B.r₁ * (B.P.p * B.r₂ ^ 2)
            = 4 * 224 * B.P.p * (4 * B.r₁ * B.r₂ ^ 2) := by ring
          _ < 4 * 224 * B.P.p * (9 * L.prod * L.getLast hM.hne) :=
              Nat.mul_lt_mul_of_pos_left hsup (by positivity)
          _ = 9 * (224 * (2 * L.prod)) * (2 * B.P.p * L.getLast hM.hne) := by ring
          _ < 9 * (225 * B.P.p) * (3 * B.q ^ 2) :=
              Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left 9 h2PL) h2py_3q2 (by positivity)
          _ < 9 * (225 * B.P.p) * (3 * (4 * B.r₂ ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq2_lt (by decide)) (by positivity)
          _ = 27 * 225 * 4 * (B.P.p * B.r₂ ^ 2) := by ring
      have hlt := Nat.lt_of_mul_lt_mul_right hcontra
      have hr1_17 := B.hr1_17; omega
    have hE2_drop : 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n := by
      have hsw : 1 ≤ D.s_rem * D.w_rem ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hw_pos 2)
      refine lt_of_le_of_lt ?_ hE2_main
      calc 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 = (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) * 1 := by ring
        _ ≤ _ * (D.s_rem * D.w_rem ^ 2) := Nat.mul_le_mul_left _ hsw
        _ = _ := by ring
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨_, hS4⟩ | ⟨hS3, hS5⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ |
      ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · -- `S1`: `5329 * r₁ * p ≤ 1801 * q^2` and `5329 * p < 14408 * r₁^2` ⇒ `p^3 * r₁^2 * r₂^2 ≥ p^{11/2}`!
      have h3r1_k : 3 * B.r₁ ≤ B.k := by
        have h3k : 3 ∣ B.k := by
          have hq73 := B.hq73; have hp224 := B.hp224
          have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
          have h3q : 3 ∣ B.k * B.P.p := B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3
          exact ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right h3q
        exact Nat.le_of_dvd (by have := B.hk3; omega)
          (((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).mul_dvd_of_dvd_of_dvd h3k hS1)
      have hr1p_q2 : 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := by
        have h1 : 3 * B.r₁ * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3r1_k
        have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
        have h3 : 3 * (5329 * B.r₁ * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
          calc 3 * (5329 * B.r₁ * B.P.p) = 5329 * (3 * B.r₁ * B.P.p) := by ring
            _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
            _ ≤ 5403 * B.q ^ 2 := h2
            _ = 3 * (1801 * B.q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      have hp_r12 : 5329 * B.P.p < 14408 * B.r₁ ^ 2 := by
        have hq2_8r1 : B.q ^ 2 < 8 * B.r₁ ^ 3 := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.q * (2 * B.r₂) := Nat.mul_lt_mul_of_pos_left B.hq_2r2 hqpos
            _ = 2 * (B.q * B.r₂) := by ring
            _ ≤ 2 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left 2 htw2
            _ = 8 * B.r₁ ^ 3 := by ring
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁) ?_
        calc 5329 * B.P.p * B.r₁ = 5329 * B.r₁ * B.P.p := by ring
          _ ≤ 1801 * B.q ^ 2 := hr1p_q2
          _ < 1801 * (8 * B.r₁ ^ 3) := Nat.mul_lt_mul_of_pos_left hq2_8r1 (by decide)
          _ = 14408 * B.r₁ ^ 2 * B.r₁ := by ring
      -- `2 * p^3 * r₁^2 * r₂^2 < 9 * n` squared: `4 * p^6 * r₁^4 * r₂^4 < 81 * n^2`,
      -- `r₂^4 > q^4/16 ≥ (r₁*p)^2`, so `p^8 * r₁^6 ≥ p^{11}`! `(a=11, b=2)`!
      have hfinal : (4 * 5329 ^ 5) * B.P.p ^ 11 < (81 * 16 * 1801 ^ 2 * 14408 ^ 3) * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hE2_drop (by decide : 2 ≠ 0)
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 4 ≠ 0)
        have h2 := Nat.pow_le_pow_left hr1p_q2 2
        have h3 := Nat.pow_lt_pow_left hp_r12 (by decide : 3 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 4 * B.r₁ ^ 6) ?_
        calc (4 * 5329 ^ 5) * B.P.p ^ 11 * (B.q ^ 4 * B.r₁ ^ 6)
            = 4 * B.P.p ^ 6 * B.q ^ 4 * B.r₁ ^ 4 * ((5329 * B.r₁ * B.P.p) ^ 2 * (5329 * B.P.p) ^ 3) := by ring
          _ < 4 * B.P.p ^ 6 * B.q ^ 4 * B.r₁ ^ 4 * ((1801 * B.q ^ 2) ^ 2 * (14408 * B.r₁ ^ 2) ^ 3) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt h2 h3 (by positivity)) (by positivity)
          _ = 4 * 1801 ^ 2 * 14408 ^ 3 * B.P.p ^ 6 * B.q ^ 4 * B.r₁ ^ 10 * B.q ^ 4 := by ring
          _ < 4 * 1801 ^ 2 * 14408 ^ 3 * B.P.p ^ 6 * B.q ^ 4 * B.r₁ ^ 10 * (2 * B.r₂) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
          _ = (16 * 1801 ^ 2 * 14408 ^ 3) * (B.q ^ 4 * B.r₁ ^ 6) * (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) ^ 2 := by ring
          _ < (16 * 1801 ^ 2 * 14408 ^ 3) * (B.q ^ 4 * B.r₁ ^ 6) * (9 * n) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = (81 * 16 * 1801 ^ 2 * 14408 ^ 3) * n ^ 2 * (B.q ^ 4 * B.r₁ ^ 6) := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 11) (b := 2) (by decide) (by norm_num) hfinal
    · -- `S2`: `54 * r₁ < K^4`, combine with `2 * p^3 * r₁^2 * r₂^2 < 9 * n` (`a=33, b=6, k=60`)!
      have hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4 := by
        have hm2_0 : D.m₂ ≠ 0 := D.hm₂_pos.ne'
        have hσm2 : σ 1 (D.m₂ ^ 2) = ∏ t ∈ D.m₂.primeFactors, σ 1 (t ^ (2 * D.m₂.factorization t)) := by
          rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm2_0), Nat.primeFactors_pow D.m₂ (by decide)]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul]
        rw [hσm2] at hS2
        obtain ⟨z, hz_mem, hr1_z⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS2
        have hz_pf := D.hm₂_pf z hz_mem
        rw [hz_pf.2.2] at hr1_z
        exact uniform_fiftyfour_lt_K_pow4_c2c B.hodd B.hperf B.P hz_pf.1 hz_pf.2.1 hr1_z
      -- `(2 * p^3 * r₁^2 * r₂^2)^6 * (54 * r₁)^15 < (9 * n)^6 * K^60`
      -- LHS = p^18 * r₁^27 * r₂^12 ≥ p^18 * (q*r₂/4)^9 * r₂^12 = p^18 * q^9 * r₂^21 / 4^9 > p^18 * q^30 / (4^9 * 2^21) ≥ p^33!
      have hfinal : (2 ^ 6 * 54 ^ 15 * 5329 ^ 15) * B.P.p ^ 33 <
          (9 ^ 6 * 4 ^ 9 * 2 ^ 21 * 1801 ^ 15) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 := by
        have h6 := Nat.pow_lt_pow_left hE2_drop (by decide : 6 ≠ 0)
        have hK15 := Nat.pow_lt_pow_left hK4_r1 (by decide : 15 ≠ 0)
        have htw9 := Nat.pow_le_pow_left htw2 9
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 21 ≠ 0)
        have hq15 := Nat.pow_le_pow_left B.hp_q2 15
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 21) ?_
        calc (2 ^ 6 * 54 ^ 15 * 5329 ^ 15) * B.P.p ^ 33 * (B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 21)
            = 2 ^ 6 * 54 ^ 15 * B.P.p ^ 18 * B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 21 * (5329 * B.P.p) ^ 15 := by ring
          _ ≤ 2 ^ 6 * 54 ^ 15 * B.P.p ^ 18 * B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 21 * (1801 * B.q ^ 2) ^ 15 :=
              Nat.mul_le_mul_left _ hq15
          _ = 2 ^ 6 * 54 ^ 15 * 1801 ^ 15 * B.P.p ^ 18 * B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 12 *
                ((B.q * B.r₂) ^ 9 * B.q ^ 21) := by ring
          _ < 2 ^ 6 * 54 ^ 15 * 1801 ^ 15 * B.P.p ^ 18 * B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 12 *
                ((4 * B.r₁ ^ 3) ^ 9 * (2 * B.r₂) ^ 21) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw9 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 9 * 2 ^ 21 * 1801 ^ 15) * (B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 21) *
                ((2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) ^ 6 * (54 * B.r₁) ^ 15) := by ring
          _ < (4 ^ 9 * 2 ^ 21 * 1801 ^ 15) * (B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 21) *
                ((9 * n) ^ 6 * ((B.P.m / radical B.P.m) ^ 4) ^ 15) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK15) (by positivity)
          _ = (9 ^ 6 * 4 ^ 9 * 2 ^ 21 * 1801 ^ 15) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 *
                (B.q ^ 30 * B.r₁ ^ 27 * B.r₂ ^ 21) := by ring
      exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 33) (b := 6) (k := 60)
        (by decide) (by decide) (by norm_num) hfinal
    · -- `S3_sq`: `q * r₁^2 ∣ r₂^2+r₂+1` + `1792 * r₂^2 < 2025 * q^2` + `Tw2` ⇒ `q < 316` ⇒ `P.p ≤ 10^11`!
      have hcop : Nat.Coprime B.q (B.r₁ ^ 2) := ((Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm).pow_right 2
      have hqr12 : 2 * B.q * B.r₁ ^ 2 < 3 * B.r₂ ^ 2 := by
        have hd := hcop.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3sq
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
        linarith
      have hr12_q : 3584 * B.r₁ ^ 2 < 6075 * B.q := by
        refine Nat.lt_of_mul_lt_mul_left (a := B.q) ?_
        calc B.q * (3584 * B.r₁ ^ 2) = 1792 * (2 * B.q * B.r₁ ^ 2) := by ring
          _ < 1792 * (3 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hqr12 (by decide)
          _ = 3 * (1792 * B.r₂ ^ 2) := by ring
          _ < 3 * (2025 * B.q ^ 2) := Nat.mul_lt_mul_of_pos_left h1792_r2 (by decide)
          _ = B.q * (6075 * B.q) := by ring
      have hq_lt : B.q < 1000 := by
        have h3 := Nat.pow_lt_pow_left hr12_q (by decide : 3 ≠ 0)
        have hq2_8r1 : B.q ^ 2 < 8 * B.r₁ ^ 3 := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.q * (2 * B.r₂) := Nat.mul_lt_mul_of_pos_left B.hq_2r2 hqpos
            _ = 2 * (B.q * B.r₂) := by ring
            _ ≤ 2 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left 2 htw2
            _ = 8 * B.r₁ ^ 3 := by ring
        have hsq := Nat.pow_lt_pow_left hq2_8r1 (by decide : 2 ≠ 0)
        have h1 : 3584 ^ 3 * B.q ^ 4 < 64 * 6075 ^ 3 * B.q ^ 3 := by
          calc 3584 ^ 3 * B.q ^ 4 = 3584 ^ 3 * (B.q ^ 2) ^ 2 := by ring
            _ < 3584 ^ 3 * (8 * B.r₁ ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 64 * (3584 * B.r₁ ^ 2) ^ 3 := by ring
            _ < 64 * (6075 * B.q) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
            _ = 64 * 6075 ^ 3 * B.q ^ 3 := by ring
        have h2 : 3584 ^ 3 * B.q < 64 * 6075 ^ 3 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 3) ?_
          simpa only [show B.q * B.q ^ 3 = B.q ^ 4 by ring, mul_assoc] using h1
        omega
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have : 3 * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right _ B.hk3
        nlinarith only [this, hq_lt]
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · exact absurd (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS4sq) hnot_S4
    · -- `S5_sq`: `r₁^2 < 2 * w_rem^2` ⇒ `p^3 * r₁^4 * r₂^2 < 9 * n` (`a=16, b=3`)!
      have hw2 : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
      have h4 : B.P.p ^ 3 * B.r₁ ^ 4 * B.r₂ ^ 2 < 9 * n := by
        have hspos := D.hs_pos
        calc B.P.p ^ 3 * B.r₁ ^ 4 * B.r₂ ^ 2 = (B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) * B.r₁ ^ 2 := by ring
          _ < (B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hw2 (by positivity)
          _ ≤ (B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * (2 * D.w_rem ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ hspos
          _ = 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2 := by ring
          _ < 9 * n := hE2_main
      have hfinal : 5329 ^ 7 * B.P.p ^ 16 < (9 ^ 3 * 4 ^ 4 * 2 ^ 10 * 1801 ^ 7) * n ^ 3 := by
        have h3 := Nat.pow_lt_pow_left h4 (by decide : 3 ≠ 0)
        have htw4 := Nat.pow_le_pow_left htw2 4
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 10 ≠ 0)
        have hq7 := Nat.pow_le_pow_left B.hp_q2 7
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 10) ?_
        calc 5329 ^ 7 * B.P.p ^ 16 * (B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 10)
            = B.P.p ^ 9 * B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 10 * (5329 * B.P.p) ^ 7 := by ring
          _ ≤ B.P.p ^ 9 * B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 10 * (1801 * B.q ^ 2) ^ 7 := Nat.mul_le_mul_left _ hq7
          _ = 1801 ^ 7 * B.P.p ^ 9 * B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 6 * ((B.q * B.r₂) ^ 4 * B.q ^ 10) := by ring
          _ < 1801 ^ 7 * B.P.p ^ 9 * B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 6 * ((4 * B.r₁ ^ 3) ^ 4 * (2 * B.r₂) ^ 10) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw4 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 4 * 2 ^ 10 * 1801 ^ 7) * (B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 10) *
                (B.P.p ^ 3 * B.r₁ ^ 4 * B.r₂ ^ 2) ^ 3 := by ring
          _ < (4 ^ 4 * 2 ^ 10 * 1801 ^ 7) * (B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 10) * (9 * n) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (9 ^ 3 * 4 ^ 4 * 2 ^ 10 * 1801 ^ 7) * n ^ 3 * (B.q ^ 14 * B.r₁ ^ 12 * B.r₂ ^ 10) := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 16) (b := 3) (by decide) (by norm_num) hfinal
    · exact absurd (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS6sq) hnot_S6
    · exact absurd hS4 hnot_S4
    · -- `S3 + S5`: split via `c2_reciprocal_super_rigidity` (`SR1`, `SR2`, `QR2`!)
      have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
      have hqr1 : B.q * B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 := hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3
      have hsr := c2_reciprocal_super_rigidity B.hq_p.pos B.hc1 B.hr₁_p.pos B.hr₁_lt_r₂
        B.ha1_eq B.hsign hqr1
      have hr1_quad : 289 * (B.r₁ ^ 2 + B.r₁ + 1) ≤ 307 * B.r₁ ^ 2 := by nlinarith only [B.hr1_17]
      have hw1 : B.r₁ < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5) D.hσw_lt
      have h3 : B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 < 9 * n := by
        have hspos := D.hs_pos
        calc B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 = (B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) * B.r₁ := by ring
          _ < (B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hw1 (by positivity)
          _ ≤ (B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * (2 * D.w_rem ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ hspos
          _ = 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem * D.w_rem ^ 2 := by ring
          _ < 9 * n := hE2_main
      rcases hsr with hSR1 | ⟨hSR2, hQR1⟩ | hQR2
      · -- `SR1`: Core 3 1-step `w`-chase closes strictly below `43/72`!
        have hSR1' : 289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4 := by
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₁ ^ 2 ≤ _ * B.r₁ ^ 2) (pow_pos hr1pos 2)
          calc 289 ^ 3 * B.q ^ 3 * B.r₁ ^ 2 = 289 ^ 3 * (B.q ^ 3 * B.r₁ ^ 2) := by ring
            _ ≤ 289 ^ 3 * (27 * (B.r₁ ^ 2 + B.r₁ + 1) ^ 3) := Nat.mul_le_mul_left _ hSR1
            _ = 27 * (289 * (B.r₁ ^ 2 + B.r₁ + 1)) ^ 3 := by ring
            _ ≤ 27 * (307 * B.r₁ ^ 2) ^ 3 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr1_quad 3)
            _ = 27 * 307 ^ 3 * B.r₁ ^ 4 * B.r₁ ^ 2 := by ring
        exact c2c_E2_SR1_S5_w_chase B hM D h2py_3q2 hE2_main h1792_r2 hv1_eq hs_cases hSR1' hS3 hS5 h3
      · -- `SR2 + QR1`: `1792^2 * r₁^2 * q^3 ≤ 48 * 2025^2 * q^4` ⇒ `r₁^2 < 62 * q`,
        -- AND `289^2 * q^2 ≤ 3 * 307^2 * r₁^3` ⇒ `q < 3 * 10^6`, `P.p ≤ 3 * 10^12`;
        -- combine with `p^3 * r₁^3 * r₂^2 < 9 * n` (`p^61 < D * n^12`) ⇒ `p^62 < (D * 3e12) * n^12`!
        have hSR2' : B.r₁ ^ 2 * B.q ^ 3 ≤ 48 * B.r₂ ^ 4 :=
          le_trans (Nat.mul_le_mul_right _ (by omega : B.r₁ ^ 2 ≤ B.r₁ ^ 2 + B.r₁ + 1)) hSR2
        have hQR1' : 289 ^ 2 * B.q ^ 2 ≤ 3 * 307 ^ 2 * B.r₁ ^ 3 := by
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₁ ≤ _ * B.r₁) hr1pos
          calc 289 ^ 2 * B.q ^ 2 * B.r₁ = 289 ^ 2 * (B.q ^ 2 * B.r₁) := by ring
            _ ≤ 289 ^ 2 * (3 * (B.r₁ ^ 2 + B.r₁ + 1) ^ 2) := Nat.mul_le_mul_left _ hQR1
            _ = 3 * (289 * (B.r₁ ^ 2 + B.r₁ + 1)) ^ 2 := by ring
            _ ≤ 3 * (307 * B.r₁ ^ 2) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hr1_quad 2)
            _ = 3 * 307 ^ 2 * B.r₁ ^ 3 * B.r₁ := by ring
        have hr12_62q : B.r₁ ^ 2 < 62 * B.q := by
          have hsq := Nat.pow_lt_pow_left h1792_r2 (by decide : 2 ≠ 0)
          have h1 : 1792 ^ 2 * B.r₁ ^ 2 * B.q ^ 3 < 48 * 2025 ^ 2 * B.q ^ 4 := by
            calc 1792 ^ 2 * B.r₁ ^ 2 * B.q ^ 3 = 1792 ^ 2 * (B.r₁ ^ 2 * B.q ^ 3) := by ring
              _ ≤ 1792 ^ 2 * (48 * B.r₂ ^ 4) := Nat.mul_le_mul_left _ hSR2'
              _ = 48 * (1792 * B.r₂ ^ 2) ^ 2 := by ring
              _ < 48 * (2025 * B.q ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 48 * 2025 ^ 2 * B.q ^ 4 := by ring
          have h2 : 1792 ^ 2 * B.r₁ ^ 2 < 48 * 2025 ^ 2 * B.q := by
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 3) ?_
            simpa only [show B.q * B.q ^ 3 = B.q ^ 4 by ring, mul_assoc] using h1
          have h3 : 48 * 2025 ^ 2 ≤ 1792 ^ 2 * 62 := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h2 (by
            calc 48 * 2025 ^ 2 * B.q ≤ (1792 ^ 2 * 62) * B.q := Nat.mul_le_mul_right B.q h3
              _ = 1792 ^ 2 * (62 * B.q) := by ring))
        have hq_lt : B.q < 3 * 10 ^ 6 := by
          have h2 := Nat.pow_le_pow_left hQR1' 2
          have h3' := Nat.pow_lt_pow_left hr12_62q (by decide : 3 ≠ 0)
          have h1 : 289 ^ 4 * B.q ^ 4 < (3 * 307 ^ 2) ^ 2 * 62 ^ 3 * B.q ^ 3 := by
            calc 289 ^ 4 * B.q ^ 4 = (289 ^ 2 * B.q ^ 2) ^ 2 := by ring
              _ ≤ (3 * 307 ^ 2 * B.r₁ ^ 3) ^ 2 := h2
              _ = (3 * 307 ^ 2) ^ 2 * (B.r₁ ^ 2) ^ 3 := by ring
              _ < (3 * 307 ^ 2) ^ 2 * (62 * B.q) ^ 3 := Nat.mul_lt_mul_of_pos_left h3' (by decide)
              _ = (3 * 307 ^ 2) ^ 2 * 62 ^ 3 * B.q ^ 3 := by ring
          have h2' : 289 ^ 4 * B.q < (3 * 307 ^ 2) ^ 2 * 62 ^ 3 := by
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 3) ?_
            simpa only [show B.q * B.q ^ 3 = B.q ^ 4 by ring, mul_assoc] using h1
          have h3'' : (3 * 307 ^ 2) ^ 2 * 62 ^ 3 ≤ 289 ^ 4 * (3 * 10 ^ 6) := by norm_num
          exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h2' h3'')
        have hp_le : B.P.p ≤ 3 * 10 ^ 12 := by
          have : 3 * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right _ B.hk3
          nlinarith only [this, hq_lt]
        -- `(p^3 * r₁^3 * r₂^2)^12 = p^36 * r₁^36 * r₂^24`:
        -- `r₂^24 ≥ (r₁^2 * q^3 / 48)^6 = r₁^12 * q^18 / 48^6`,
        -- `r₁^48 = (r₁^3)^16 ≥ (289^2 * q^2 / (3 * 307^2))^16 = ... * q^32`,
        -- total `q^50 ≥ (5329/1801)^25 * p^25` ⇒ `p^61 < D * n^12`; multiply by `p ≤ 3*10^12` ⇒ `a=62, b=12`!
        have hfinal : (289 ^ 32 * 5329 ^ 25) * B.P.p ^ 62 <
            (3 * 10 ^ 12 * 9 ^ 12 * 48 ^ 6 * 3 ^ 16 * 307 ^ 32 * 1801 ^ 25) * n ^ 12 := by
          have h12 := Nat.pow_lt_pow_left h3 (by decide : 12 ≠ 0)
          have hsr6 := Nat.pow_le_pow_left hSR2' 6
          have hqr16 := Nat.pow_le_pow_left hQR1' 16
          have hq25 := Nat.pow_le_pow_left B.hp_q2 25
          refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24) ?_
          calc (289 ^ 32 * 5329 ^ 25) * B.P.p ^ 62 * (B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24)
              = 289 ^ 32 * B.P.p * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24 * (5329 * B.P.p) ^ 25 := by ring
            _ ≤ 289 ^ 32 * (3 * 10 ^ 12) * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24 * (1801 * B.q ^ 2) ^ 25 := by
                have hA : B.P.p * (5329 * B.P.p) ^ 25 ≤ (3 * 10 ^ 12) * (1801 * B.q ^ 2) ^ 25 :=
                  Nat.mul_le_mul hp_le hq25
                calc 289 ^ 32 * B.P.p * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24 * (5329 * B.P.p) ^ 25
                    = (289 ^ 32 * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24) * (B.P.p * (5329 * B.P.p) ^ 25) := by ring
                  _ ≤ (289 ^ 32 * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24) * ((3 * 10 ^ 12) * (1801 * B.q ^ 2) ^ 25) :=
                      Nat.mul_le_mul_left _ hA
                  _ = 289 ^ 32 * (3 * 10 ^ 12) * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24 * (1801 * B.q ^ 2) ^ 25 := by ring
            _ = (3 * 10 ^ 12 * 1801 ^ 25) * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 36 * B.r₂ ^ 24 *
                  ((B.r₁ ^ 2 * B.q ^ 3) ^ 6 * (289 ^ 2 * B.q ^ 2) ^ 16) := by ring
            _ ≤ (3 * 10 ^ 12 * 1801 ^ 25) * B.P.p ^ 36 * B.q ^ 50 * B.r₁ ^ 36 * B.r₂ ^ 24 *
                  ((48 * B.r₂ ^ 4) ^ 6 * (3 * 307 ^ 2 * B.r₁ ^ 3) ^ 16) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hsr6 hqr16)
            _ = (3 * 10 ^ 12 * 48 ^ 6 * 3 ^ 16 * 307 ^ 32 * 1801 ^ 25) * (B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24) *
                  (B.P.p ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 12 := by ring
            _ < (3 * 10 ^ 12 * 48 ^ 6 * 3 ^ 16 * 307 ^ 32 * 1801 ^ 25) * (B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24) *
                  (9 * n) ^ 12 := Nat.mul_lt_mul_of_pos_left h12 (by positivity)
            _ = (3 * 10 ^ 12 * 9 ^ 12 * 48 ^ 6 * 3 ^ 16 * 307 ^ 32 * 1801 ^ 25) * n ^ 12 *
                  (B.q ^ 50 * B.r₁ ^ 48 * B.r₂ ^ 24) := by ring
        exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 62) (b := 12) (by decide) (by norm_num) hfinal
      · -- `QR2`: `q^2 * r₁ ≤ 4 * r₂^2` + `1792 * r₂^2 < 2025 * q^2` ⇒ `1792 * r₁ < 8100` ⇒ `r₁ ≤ 4`, contradicts `17 ≤ r₁`!
        have h1 : 1792 * B.r₁ * B.q ^ 2 < 4 * 2025 * B.q ^ 2 := by
          calc 1792 * B.r₁ * B.q ^ 2 = 1792 * (B.q ^ 2 * B.r₁) := by ring
            _ ≤ 1792 * (4 * B.r₂ ^ 2) := Nat.mul_le_mul_left 1792 hQR2
            _ = 4 * (1792 * B.r₂ ^ 2) := by ring
            _ < 4 * (2025 * B.q ^ 2) := Nat.mul_lt_mul_of_pos_left h1792_r2 (by decide)
            _ = 4 * 2025 * B.q ^ 2 := by ring
        have hlt := Nat.lt_of_mul_lt_mul_right h1
        have hr1_17 := B.hr1_17; omega
    · exact absurd hS6 hnot_S6
    · exact absurd hS7 hnot_S7
    · exact absurd hS4 hnot_S4
    · exact absurd hS4 hnot_S4
    · exact absurd hS4 hnot_S4
    · exact absurd hS6 hnot_S6
    · exact absurd hS7 hnot_S7
    · exact absurd hS7 hnot_S7
  · -- `Tw3`: `P.p * q ≤ 34 * r₂^2` + `1792 * r₂^2 < 2025 * q^2` ⇒ `1792 * p < 68850 * q` ⇒ `p^3 * r₁^2 * r₂^2 > c * p^6` (`a=6, b=1`)!
    have hp_q : 1792 * B.P.p < 68850 * B.q := by
      refine Nat.lt_of_mul_lt_mul_right (a := B.q) ?_
      calc 1792 * B.P.p * B.q = 1792 * (B.P.p * B.q) := by ring
        _ ≤ 1792 * (34 * B.r₂ ^ 2) := Nat.mul_le_mul_left 1792 htw3
        _ = 34 * (1792 * B.r₂ ^ 2) := by ring
        _ < 34 * (2025 * B.q ^ 2) := Nat.mul_lt_mul_of_pos_left h1792_r2 (by decide)
        _ = 68850 * B.q * B.q := by ring
    have hE2_drop : 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n := by
      have hsw : 1 ≤ D.s_rem * D.w_rem ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hw_pos 2)
      refine lt_of_le_of_lt ?_ hE2_main
      calc 2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2 = (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) * 1 := by ring
        _ ≤ _ * (D.s_rem * D.w_rem ^ 2) := Nat.mul_le_mul_left _ hsw
        _ = _ := by ring
    have hfinal : (2 * 289 * 1792 ^ 2) * B.P.p ^ 6 < (9 * 307 * 34 * 68850 ^ 2) * n ^ 1 := by
      have hsq := Nat.pow_lt_pow_left hp_q (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 2) ?_
      calc (2 * 289 * 1792 ^ 2) * B.P.p ^ 6 * B.q ^ 2
          = 2 * 289 * B.P.p ^ 3 * B.q * (B.P.p * B.q) * (1792 * B.P.p) ^ 2 := by ring
        _ ≤ 2 * 289 * B.P.p ^ 3 * B.q * (34 * B.r₂ ^ 2) * (1792 * B.P.p) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw3)
        _ < 2 * 289 * B.P.p ^ 3 * B.q * (34 * B.r₂ ^ 2) * (68850 * B.q) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ = 2 * 34 * 68850 ^ 2 * B.P.p ^ 3 * B.r₂ ^ 2 * B.q ^ 2 * (289 * B.q) := by ring
        _ ≤ 2 * 34 * 68850 ^ 2 * B.P.p ^ 3 * B.r₂ ^ 2 * B.q ^ 2 * (307 * B.r₁ ^ 2) :=
            Nat.mul_le_mul_left _ B.hq_r12
        _ = (307 * 34 * 68850 ^ 2) * B.q ^ 2 * (2 * B.P.p ^ 3 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
        _ < (307 * 34 * 68850 ^ 2) * B.q ^ 2 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE2_drop (by positivity)
        _ = (9 * 307 * 34 * 68850 ^ 2) * n ^ 1 * B.q ^ 2 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 6) (b := 1) (by decide) (by norm_num) hfinal

/-- Legacy `49/82` wrapper for Exit 2 closure. -/
theorem c2c_close_exit2_49_82 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_q : L.getLast hM.hne ∣ B.q ^ 2 + B.q + 1) : (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_exit2_43_72 B hM D hlast_q)

/-! #### Unconditional `|L| ≥ 3` Closure (All Exits Simultaneously) -/

/-- Generalized `|L| ≥ 3` super-lower-bound: for ANY prime `w ≠ 3` with `w ∉ L` and
`∃ x ∈ y₁ :: y₂ :: rest, w ∣ x ^ 2 + x + 1`, proves `32 * w ^ 2 * r₂ ^ 7 < 9 * L.prod ^ 4`. -/
theorem c2c_len3_dvd_Ltail_PL4_gt {n y₁ y₂ w x : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (hw_p : w.Prime) (hw_ne3 : w ≠ 3) (hw_notin : w ∉ B.r₂ :: y₁ :: y₂ :: rest)
    (hx_mem : x ∈ y₁ :: y₂ :: rest) (hw_x : w ∣ x ^ 2 + x + 1) :
    32 * w ^ 2 * B.r₂ ^ 7 < 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := by
  have hch : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: rest) := hM.hchain
  have ⟨hr2_y1, hy1_y2⟩ : B.r₂ ∣ y₁ ^ 2 + y₁ + 1 ∧ y₁ ∣ y₂ ^ 2 + y₂ + 1 := by
    cases hch with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩
  have hy₁_val := hM.hval y₁ (by simp)
  have hy₂_val := hM.hval y₂ (by simp)
  have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_val.1
  have hy₂_p : y₂.Prime := Nat.prime_of_mem_primeFactors hy₂_val.1
  have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₁_val.1
  have hy₂_odd : Odd y₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₂_val.1
  have hy₁_mod3 : y₁ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hy₁_p hy₁_val.2.1 hy1_y2
  have hw_ne_r2 : w ≠ B.r₂ := fun h ↦ hw_notin (by simp [h])
  have hw_ne_y1 : w ≠ y₁ := fun h ↦ hw_notin (by simp [h])
  have hcop3_w : Nat.Coprime 3 w := (Nat.coprime_primes Nat.prime_three hw_p).mpr hw_ne3.symm
  have hcop3_r2 : Nat.Coprime 3 B.r₂ := (Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)
  have h2r2_y1 : 2 * B.r₂ < y₁ ^ 2 :=
    two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3 hr2_y1 hcop3_r2
  have h2y1_3y2 : 2 * y₁ < 3 * y₂ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hy1_y2))
      (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
  have hprod_ge3 : B.r₂ * y₁ * y₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
    rw [List.prod_cons, List.prod_cons, List.prod_cons]
    have hrest_pos : 0 < rest.prod :=
      list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos
    calc B.r₂ * y₁ * y₂ = B.r₂ * (y₁ * (y₂ * 1)) := by ring
      _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_pos))
  have hwpos := hw_p.pos; have hr2pos := B.hr₂_p.pos; have hy1pos := hy₁_p.pos
  rcases List.mem_cons.mp hx_mem with hxy1 | hx2
  · rw [hxy1] at hw_x
    have hcop_wr2 : Nat.Coprime w B.r₂ := (Nat.coprime_primes hw_p B.hr₂_p).mpr hw_ne_r2
    have h2wr2 : 2 * w * B.r₂ < y₁ ^ 2 := by
      have h := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3
        (hcop_wr2.mul_dvd_of_dvd_of_dvd hw_x hr2_y1) (hcop3_w.mul_right hcop3_r2)
      linarith
    calc 32 * w ^ 2 * B.r₂ ^ 7 ≤ 32 * w ^ 3 * B.r₂ ^ 7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right hwpos (by decide)))
      _ = 4 * B.r₂ ^ 4 * (2 * w * B.r₂) ^ 3 := by ring
      _ < 4 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wr2 (by decide)) (by positivity)
      _ = B.r₂ ^ 4 * y₁ ^ 4 * (2 * y₁) ^ 2 := by ring
      _ < B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_3y2 (by decide)) (by positivity)
      _ = 9 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
      _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge3 4)
  · rcases List.mem_cons.mp hx2 with hxy2 | hxrest
    · rw [hxy2] at hw_x
      have hcop_wy1 : Nat.Coprime w y₁ := (Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1
      have h2wy1 : 2 * w * y₁ < 3 * y₂ ^ 2 := by
        have hd := hcop_wy1.mul_dvd_of_dvd_of_dvd hw_x hy1_y2
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
        linarith
      calc 32 * w ^ 2 * B.r₂ ^ 7 = 4 * w ^ 2 * B.r₂ ^ 4 * (2 * B.r₂) ^ 3 := by ring
        _ < 4 * w ^ 2 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r2_y1 (by decide)) (by positivity)
        _ = B.r₂ ^ 4 * y₁ ^ 4 * (2 * w * y₁) ^ 2 := by ring
        _ < B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wy1 (by decide)) (by positivity)
        _ = 9 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
        _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge3 4)
    · have hx_val := hM.hval x (by simp [hxrest])
      have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_val.1
      have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc B.hodd B.P hx_val.1
      have h2w_3x2 : 2 * w < 3 * x ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x))
          (two_mul_quad_lt_three_sq_c2c hx_p hx_odd)
      have hy₂_mod3 : y₂ % 3 = 1 := by
        cases hrest : rest with
        | nil => simp [hrest] at hxrest
        | cons y₃ rest' =>
          have hch' : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: y₃ :: rest') := hrest ▸ hch
          have hy2_y3 : y₂ ∣ y₃ ^ 2 + y₃ + 1 := by
            cases hch' with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons h4 _ => exact h4
          exact prime_mod3_eq_one_of_dvd_quad_c2c hy₂_p hy₂_val.2.1 hy2_y3
      have h2y1_y2 : 2 * y₁ < y₂ ^ 2 :=
        two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd hy₂_mod3 hy1_y2
          ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm)
      have hprod_ge4 : B.r₂ * y₁ * y₂ * x ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
        rw [List.prod_cons, List.prod_cons, List.prod_cons]
        have hx_le : x ≤ rest.prod := Nat.le_of_dvd
          (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
          (List.dvd_prod hxrest)
        calc B.r₂ * y₁ * y₂ * x = B.r₂ * (y₁ * (y₂ * x)) := by ring
          _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
      have hxpos := hx_p.pos
      calc 32 * w ^ 2 * B.r₂ ^ 7 ≤ 128 * w ^ 2 * B.r₂ ^ 7 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = 4 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * B.r₂) ^ 3 := by ring
        _ < 4 * B.r₂ ^ 4 * (3 * x ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w_3x2 (by decide)) (by positivity))
              (Nat.pow_lt_pow_left h2r2_y1 (by decide))
        _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (2 * y₁) ^ 2 := by ring
        _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
        _ = 9 * (B.r₂ * y₁ * y₂ * x) ^ 4 := by ring
        _ ≤ 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hprod_ge4 4)

/-- Square `|L| ≥ 3` super-lower-bound: if `w ^ 2 ∣ σ(L.tail^2)` (`w` prime, `w ≠ 3`, `w ∉ L`),
proves `256 * w ^ 4 * r₂ ^ 7 < 81 * L.prod ^ 4`. -/
private theorem c2c_len3_sq_dvd_Ltail_PL4_gt {n y₁ y₂ w : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (hw_p : w.Prime) (hw_ne3 : w ≠ 3) (hw_notin : w ∉ B.r₂ :: y₁ :: y₂ :: rest)
    (hw2_tail : w ^ 2 ∣ ((y₁ :: y₂ :: rest).map (fun z ↦ σ 1 (z ^ 2))).prod) :
    256 * w ^ 4 * B.r₂ ^ 7 < 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := by
  have hch : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: rest) := hM.hchain
  have ⟨hr2_y1, hy1_y2⟩ : B.r₂ ∣ y₁ ^ 2 + y₁ + 1 ∧ y₁ ∣ y₂ ^ 2 + y₂ + 1 := by
    cases hch with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩
  have hy₁_val := hM.hval y₁ (by simp)
  have hy₂_val := hM.hval y₂ (by simp)
  have hy₁_p : y₁.Prime := Nat.prime_of_mem_primeFactors hy₁_val.1
  have hy₂_p : y₂.Prime := Nat.prime_of_mem_primeFactors hy₂_val.1
  have hy₁_odd : Odd y₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₁_val.1
  have hy₂_odd : Odd y₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₂_val.1
  have hy₁_mod3 : y₁ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hy₁_p hy₁_val.2.1 hy1_y2
  have hw_ne_r2 : w ≠ B.r₂ := fun h ↦ hw_notin (by simp [h])
  have hw_ne_y1 : w ≠ y₁ := fun h ↦ hw_notin (by simp [h])
  have hcop3_w : Nat.Coprime 3 w := (Nat.coprime_primes Nat.prime_three hw_p).mpr hw_ne3.symm
  have hcop3_r2 : Nat.Coprime 3 B.r₂ := (Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)
  have h2r2_y1 : 2 * B.r₂ < y₁ ^ 2 := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3 hr2_y1 hcop3_r2
  have h2y1_3y2 : 2 * y₁ < 3 * y₂ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hy1_y2))
      (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
  have hprod_ge3 : B.r₂ * y₁ * y₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
    rw [List.prod_cons, List.prod_cons, List.prod_cons]
    have hrest_pos : 0 < rest.prod :=
      list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos
    calc B.r₂ * y₁ * y₂ = B.r₂ * (y₁ * (y₂ * 1)) := by ring
      _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_pos))
  have hwpos := hw_p.pos; have hr2pos := B.hr₂_p.pos; have hy1pos := hy₁_p.pos
  rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
    sigma_one_prime_sq_c2c hy₁_p, sigma_one_prime_sq_c2c hy₂_p] at hw2_tail
  -- Helper for extracting `x ∈ M` with `w ∣ x^2 + x + 1` from `w ∣ (M.map (σ(·^2))).prod`
  have mem_of_dvd_rest : ∀ {M : List ℕ}, (∀ z ∈ M, z ∈ rest) →
      w ∣ (M.map (fun z ↦ σ 1 (z ^ 2))).prod → ∃ x ∈ M, w ∣ x ^ 2 + x + 1 := fun {M} hMsub hd ↦ by
    by_contra hnone; push Not at hnone
    have hcop : Nat.Coprime w (M.map (fun z ↦ σ 1 (z ^ 2))).prod :=
      coprime_prime_list_prod_c2c hw_p fun z hz ↦ by
        rw [sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hMsub z hz])).1)]
        exact hnone z hz
    exact hw_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hd))
  have hhy2_mod3 : rest ≠ [] → y₂ % 3 = 1 := fun hne ↦ by
    cases hrest : rest with
    | nil => exact absurd hrest hne
    | cons y₃ rest' =>
      have hch' : Phi3ChainC2C (B.r₂ :: y₁ :: y₂ :: y₃ :: rest') := hrest ▸ hch
      have hy2_y3 : y₂ ∣ y₃ ^ 2 + y₃ + 1 := by
        cases hch' with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons h4 _ => exact h4
      exact prime_mod3_eq_one_of_dvd_quad_c2c hy₂_p hy₂_val.2.1 hy2_y3
  by_cases hw_y1 : w ∣ y₁ ^ 2 + y₁ + 1
  · by_cases hw2_y1 : w ^ 2 ∣ y₁ ^ 2 + y₁ + 1
    · have hcop : Nat.Coprime (w ^ 2) B.r₂ := ((Nat.coprime_primes hw_p B.hr₂_p).mpr hw_ne_r2).pow_left 2
      have h2w2r2 : 2 * w ^ 2 * B.r₂ < y₁ ^ 2 := by
        have h := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3
          (hcop.mul_dvd_of_dvd_of_dvd hw2_y1 hr2_y1) ((hcop3_w.pow_right 2).mul_right hcop3_r2)
        linarith
      calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 288 * w ^ 6 * B.r₂ ^ 7 := by
            have h1 : 256 * w ^ 4 ≤ 288 * w ^ 6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hwpos (by decide))
            exact Nat.mul_le_mul_right _ h1
        _ = 36 * B.r₂ ^ 4 * (2 * w ^ 2 * B.r₂) ^ 3 := by ring
        _ < 36 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w2r2 (by decide)) (by positivity)
        _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * (2 * y₁) ^ 2 := by ring
        _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_3y2 (by decide)) (by positivity)
        _ = 81 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
        _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge3 4)
    · have hcop_wr2 : Nat.Coprime w B.r₂ := (Nat.coprime_primes hw_p B.hr₂_p).mpr hw_ne_r2
      have h2wr2 : 2 * w * B.r₂ < y₁ ^ 2 := by
        have h := two_mul_lt_sq_of_mod3_c2c hy₁_p hy₁_odd hy₁_mod3
          (hcop_wr2.mul_dvd_of_dvd_of_dvd hw_y1 hr2_y1) (hcop3_w.mul_right hcop3_r2)
        linarith
      have hw_rem : w ∣ (y₂ ^ 2 + y₂ + 1) * (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
        prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_tail hw2_y1
      rcases hw_p.dvd_mul.mp hw_rem with hw_y2 | hw_rest
      · have hcop_wy1 : Nat.Coprime w y₁ := (Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1
        have h2wy1 : 2 * w * y₁ < 3 * y₂ ^ 2 := by
          have hd := hcop_wy1.mul_dvd_of_dvd_of_dvd hw_y2 hy1_y2
          have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
            (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
          linarith
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 288 * w ^ 5 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hwpos (by decide)))
          _ = 36 * w ^ 2 * B.r₂ ^ 4 * (2 * w * B.r₂) ^ 3 := by ring
          _ < 36 * w ^ 2 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wr2 (by decide)) (by positivity)
          _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * (2 * w * y₁) ^ 2 := by ring
          _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wy1 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge3 4)
      · obtain ⟨x, hx_rest, hw_x⟩ := mem_of_dvd_rest (fun _ h ↦ h) hw_rest
        have hx_val := hM.hval x (by simp [hx_rest])
        have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_val.1
        have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc B.hodd B.P hx_val.1
        have h2w_3x2 : 2 * w < 3 * x ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x))
            (two_mul_quad_lt_three_sq_c2c hx_p hx_odd)
        have h2y1_y2 : 2 * y₁ < y₂ ^ 2 :=
          two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd (hhy2_mod3 (List.ne_nil_of_mem hx_rest)) hy1_y2
            ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm)
        have hprod_ge4 : B.r₂ * y₁ * y₂ * x ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons]
          have hx_le : x ≤ rest.prod := Nat.le_of_dvd
            (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
            (List.dvd_prod hx_rest)
          calc B.r₂ * y₁ * y₂ * x = B.r₂ * (y₁ * (y₂ * x)) := by ring
            _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
        have hxpos := hx_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 1152 * w ^ 5 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hwpos (by decide)))
          _ = 36 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * w * B.r₂) ^ 3 := by ring
          _ < 36 * B.r₂ ^ 4 * (3 * x ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w_3x2 (by decide)) (by positivity))
                (Nat.pow_lt_pow_left h2wr2 (by decide))
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (2 * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge4 4)
  · have hw2_rem : w ^ 2 ∣ (y₂ ^ 2 + y₂ + 1) * (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
      ((hw_p.coprime_iff_not_dvd.mpr hw_y1).pow_left 2).dvd_of_dvd_mul_left hw2_tail
    by_cases hw_y2 : w ∣ y₂ ^ 2 + y₂ + 1
    · by_cases hw2_y2 : w ^ 2 ∣ y₂ ^ 2 + y₂ + 1
      · have hcop : Nat.Coprime (w ^ 2) y₁ := ((Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1).pow_left 2
        have h2w2y1 : 2 * w ^ 2 * y₁ < 3 * y₂ ^ 2 := by
          have hd := hcop.mul_dvd_of_dvd_of_dvd hw2_y2 hy1_y2
          have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
            (two_mul_quad_lt_three_sq_c2c hy₂_p hy₂_odd)
          linarith
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 288 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 36 * w ^ 4 * B.r₂ ^ 4 * (2 * B.r₂) ^ 3 := by ring
          _ < 36 * w ^ 4 * B.r₂ ^ 4 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2r2_y1 (by decide)) (by positivity)
          _ = 9 * B.r₂ ^ 4 * y₁ ^ 4 * (2 * w ^ 2 * y₁) ^ 2 := by ring
          _ < 9 * B.r₂ ^ 4 * y₁ ^ 4 * (3 * y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w2y1 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge3 4)
      · have hw_rest : w ∣ (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
          prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_rem hw2_y2
        obtain ⟨x, hx_rest, hw_x⟩ := mem_of_dvd_rest (fun _ h ↦ h) hw_rest
        have hx_val := hM.hval x (by simp [hx_rest])
        have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_val.1
        have hx_odd : Odd x := odd_of_mem_m_primeFactors_oc B.hodd B.P hx_val.1
        have h2w_3x2 : 2 * w < 3 * x ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x))
            (two_mul_quad_lt_three_sq_c2c hx_p hx_odd)
        have hcop_wy1 : Nat.Coprime w y₁ := (Nat.coprime_primes hw_p hy₁_p).mpr hw_ne_y1
        have h2wy1_y2 : 2 * w * y₁ < y₂ ^ 2 := by
          have h := two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd (hhy2_mod3 (List.ne_nil_of_mem hx_rest))
            (hcop_wy1.mul_dvd_of_dvd_of_dvd hw_y2 hy1_y2)
            (hcop3_w.mul_right ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm))
          linarith
        have hprod_ge4 : B.r₂ * y₁ * y₂ * x ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons]
          have hx_le : x ≤ rest.prod := Nat.le_of_dvd
            (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
            (List.dvd_prod hx_rest)
          calc B.r₂ * y₁ * y₂ * x = B.r₂ * (y₁ * (y₂ * x)) := by ring
            _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
        have hxpos := hx_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 1152 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 36 * w ^ 2 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * B.r₂) ^ 3 := by ring
          _ < 36 * w ^ 2 * B.r₂ ^ 4 * (3 * x ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w_3x2 (by decide)) (by positivity))
                (Nat.pow_lt_pow_left h2r2_y1 (by decide))
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (2 * w * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2wy1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge4 4)
    · have hw2_rest : w ^ 2 ∣ (rest.map (fun z ↦ σ 1 (z ^ 2))).prod :=
        ((hw_p.coprime_iff_not_dvd.mpr hw_y2).pow_left 2).dvd_of_dvd_mul_left hw2_rem
      obtain ⟨x₁, hx₁_rest, hw_x1⟩ := mem_of_dvd_rest (fun _ h ↦ h) (dvd_trans (dvd_pow_self w (by decide)) hw2_rest)
      have hx₁_val := hM.hval x₁ (by simp [hx₁_rest])
      have hx₁_p : x₁.Prime := Nat.prime_of_mem_primeFactors hx₁_val.1
      have hx₁_odd : Odd x₁ := odd_of_mem_m_primeFactors_oc B.hodd B.P hx₁_val.1
      have h2y1_y2 : 2 * y₁ < y₂ ^ 2 :=
        two_mul_lt_sq_of_mod3_c2c hy₂_p hy₂_odd (hhy2_mod3 (List.ne_nil_of_mem hx₁_rest)) hy1_y2
          ((Nat.coprime_primes Nat.prime_three hy₁_p).mpr hy₁_val.2.1.symm)
      by_cases hw2_x1 : w ^ 2 ∣ x₁ ^ 2 + x₁ + 1
      · have h2w2_3x1 : 2 * w ^ 2 < 3 * x₁ ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw2_x1))
            (two_mul_quad_lt_three_sq_c2c hx₁_p hx₁_odd)
        have hprod_ge4 : B.r₂ * y₁ * y₂ * x₁ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons]
          have hx_le : x₁ ≤ rest.prod := Nat.le_of_dvd
            (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hz])).1).pos)
            (List.dvd_prod hx₁_rest)
          calc B.r₂ * y₁ * y₂ * x₁ = B.r₂ * (y₁ * (y₂ * x₁)) := by ring
            _ ≤ B.r₂ * (y₁ * (y₂ * rest.prod)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx_le))
        have hx1pos := hx₁_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 1152 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 36 * B.r₂ ^ 4 * (2 * w ^ 2) ^ 2 * (2 * B.r₂) ^ 3 := by ring
          _ < 36 * B.r₂ ^ 4 * (3 * x₁ ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2w2_3x1 (by decide)) (by positivity))
                (Nat.pow_lt_pow_left h2r2_y1 (by decide))
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * (2 * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x₁) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge4 4)
      · obtain ⟨A, C, hrest_sp⟩ := List.append_of_mem hx₁_rest
        have hprod_sp : (rest.map (fun z ↦ σ 1 (z ^ 2))).prod =
            (x₁ ^ 2 + x₁ + 1) * ((A ++ C).map (fun z ↦ σ 1 (z ^ 2))).prod := by
          rw [hrest_sp, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            List.map_append, List.prod_append, sigma_one_prime_sq_c2c hx₁_p]; ring
        have hw_AC : w ∣ ((A ++ C).map (fun z ↦ σ 1 (z ^ 2))).prod :=
          prime_dvd_of_sq_dvd_mul_c2c hw_p (hprod_sp ▸ hw2_rest) hw2_x1
        have hAC_sub : ∀ z ∈ A ++ C, z ∈ rest := fun z hz ↦ by
          rw [hrest_sp]; rcases List.mem_append.mp hz with h | h <;> simp [h]
        obtain ⟨x₂, hx₂_AC, hw_x2⟩ := mem_of_dvd_rest hAC_sub hw_AC
        have hx₂_val := hM.hval x₂ (by simp [hAC_sub x₂ hx₂_AC])
        have hx₂_p : x₂.Prime := Nat.prime_of_mem_primeFactors hx₂_val.1
        have hx₂_odd : Odd x₂ := odd_of_mem_m_primeFactors_oc B.hodd B.P hx₂_val.1
        have h2w_3x1 : 2 * w < 3 * x₁ ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x1))
            (two_mul_quad_lt_three_sq_c2c hx₁_p hx₁_odd)
        have h2w_3x2 : 2 * w < 3 * x₂ ^ 2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hw_x2))
            (two_mul_quad_lt_three_sq_c2c hx₂_p hx₂_odd)
        have hprod_ge5 : B.r₂ * y₁ * y₂ * x₁ * x₂ ≤ (B.r₂ :: y₁ :: y₂ :: rest).prod := by
          rw [List.prod_cons, List.prod_cons, List.prod_cons, hrest_sp, List.prod_append, List.prod_cons]
          have hx₂_le : x₂ ≤ A.prod * C.prod := by
            rw [← List.prod_append]
            exact Nat.le_of_dvd
              (list_prod_pos_c2c fun z hz ↦ (Nat.prime_of_mem_primeFactors (hM.hval z (by simp [hAC_sub z hz])).1).pos)
              (List.dvd_prod hx₂_AC)
          calc B.r₂ * y₁ * y₂ * x₁ * x₂ = B.r₂ * y₁ * y₂ * x₁ * x₂ := rfl
            _ ≤ B.r₂ * y₁ * y₂ * x₁ * (A.prod * C.prod) := Nat.mul_le_mul_left _ hx₂_le
            _ = B.r₂ * (y₁ * (y₂ * (A.prod * (x₁ * C.prod)))) := by ring
        have hx1pos := hx₁_p.pos; have hx2pos := hx₂_p.pos
        calc 256 * w ^ 4 * B.r₂ ^ 7 ≤ 512 * w ^ 4 * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 4 * B.r₂ ^ 4 * (2 * w) ^ 2 * (2 * w) ^ 2 * (2 * B.r₂) ^ 3 := by ring
          _ < 4 * B.r₂ ^ 4 * (3 * x₁ ^ 2) ^ 2 * (3 * x₂ ^ 2) ^ 2 * (y₁ ^ 2) ^ 3 := by
              have hA := Nat.mul_lt_mul_of_lt_of_lt
                (Nat.pow_lt_pow_left h2w_3x1 (by decide : 2 ≠ 0))
                (Nat.pow_lt_pow_left h2w_3x2 (by decide : 2 ≠ 0))
              have hB := Nat.mul_lt_mul_of_pos_left hA (by positivity : 0 < 4 * B.r₂ ^ 4)
              have hC := Nat.mul_lt_mul_of_lt_of_lt hB (Nat.pow_lt_pow_left h2r2_y1 (by decide : 3 ≠ 0))
              simpa only [mul_assoc] using hC
          _ = 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * x₂ ^ 4 * (2 * y₁) ^ 2 := by ring
          _ < 81 * B.r₂ ^ 4 * y₁ ^ 4 * x₁ ^ 4 * x₂ ^ 4 * (y₂ ^ 2) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2y1_y2 (by decide)) (by positivity)
          _ = 81 * (B.r₂ * y₁ * y₂ * x₁ * x₂) ^ 4 := by ring
          _ ≤ 81 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hprod_ge5 4)

/-- Shared `|L| ≥ 3` closer from `128 * r₁^2 * r₂^7 < 81 * (p + 1)^4` + `Tw2` (`P.p ≤ 10 ^ 10`). -/
private theorem c2c_len3_close_of_r12_r27 {n : ℕ} (B : C2CBase n)
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hp25 : (128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25 <
      (81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24 := by
    have h6 := Nat.pow_lt_pow_left h128 (by decide : 6 ≠ 0)
    have htw4 := Nat.pow_le_pow_left htw2 4
    have hq2 := Nat.pow_le_pow_left B.hp_q2 2
    have hr23 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 23 ≠ 0)
    have h24 := Nat.pow_le_pow_left B.hp1_le 24
    refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) ?_
    calc (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) * ((128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25)
        = 128 ^ 6 * 224 ^ 24 * B.r₁ ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 23) *
            (B.q ^ 4 * B.r₂ ^ 46) := by ring
      _ < 128 ^ 6 * 224 ^ 24 * B.r₁ ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 23) *
            (B.q ^ 4 * B.r₂ ^ 46) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr23 (by positivity)) (by positivity))
            (by positivity)
      _ = 1801 ^ 2 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 4 * B.r₂ ^ 46 *
            ((B.q * B.r₂) ^ 4 * (128 * B.r₁ ^ 2 * B.r₂ ^ 7) ^ 6) := by ring
      _ < 1801 ^ 2 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 4 * B.r₂ ^ 46 *
            ((4 * B.r₁ ^ 3) ^ 4 * (81 * (B.P.p + 1) ^ 4) ^ 6) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw4 h6 (by positivity)) (by positivity)
      _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            (81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * (224 * (B.P.p + 1)) ^ 24) := by ring
      _ ≤ (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            (81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * (225 * B.P.p) ^ 24) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h24)
      _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 46) *
            ((81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24) := by ring
  have hp_le : B.P.p ≤ 10 ^ 10 := by
    have h1 : (128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * B.P.p <
        81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24 := by
      refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 24) ?_
      simpa only [show B.P.p * B.P.p ^ 24 = B.P.p ^ 25 by ring, mul_assoc] using hp25
    have hcoef : 81 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 23 * 225 ^ 24 ≤
        (128 ^ 6 * 5329 ^ 25 * 224 ^ 24) * 10 ^ 10 := by norm_num
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
  exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- Shared `|L| ≥ 3` closer from `256 * r₁ * r₂^7 < 27 * (p + 1)^4` and `8 * q^2 * r₁^3 < 27 * r₂^4`
under `SR1 ∨ SR2` (`P.p ≤ 10 ^ 10`). -/
private theorem c2c_len3_close_of_r1_r27_wr2 {n : ℕ} (B : C2CBase n)
    (hSR : (289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4) ∨
      (B.q ^ 7 ≤ 12288 * B.r₁ ^ 10 ∧ B.q ^ 11 ≤ 1769472 * B.r₂ ^ 10))
    (h256 : 256 * B.r₁ * B.r₂ ^ 7 < 27 * (B.P.p + 1) ^ 4)
    (hwr2 : 8 * B.q ^ 2 * B.r₁ ^ 3 < 27 * B.r₂ ^ 4) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  rcases hSR with hSR1 | ⟨hq7_r1, hq11_r2⟩
  · -- `SR1`: `(256 * r₁ * r₂^7 < 27*(p+1)^4)^4` + `(8*q^2*r₁^3 < 27*r₂^4)^7` ⇒ `q^14 * r₁^25 < C * (p+1)^16`!
    have h16 : (256 ^ 4 * 8 ^ 7) * B.q ^ 14 * B.r₁ ^ 25 < (27 ^ 11) * (B.P.p + 1) ^ 16 := by
      have h4 := Nat.pow_lt_pow_left h256 (by decide : 4 ≠ 0)
      have h7 := Nat.pow_lt_pow_left hwr2 (by decide : 7 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 28) ?_
      calc (256 ^ 4 * 8 ^ 7) * B.q ^ 14 * B.r₁ ^ 25 * B.r₂ ^ 28
          = (8 * B.q ^ 2 * B.r₁ ^ 3) ^ 7 * (256 * B.r₁ * B.r₂ ^ 7) ^ 4 := by ring
        _ < (27 * B.r₂ ^ 4) ^ 7 * (27 * (B.P.p + 1) ^ 4) ^ 4 := Nat.mul_lt_mul_of_lt_of_lt h7 h4
        _ = (27 ^ 11) * (B.P.p + 1) ^ 16 * B.r₂ ^ 28 := by ring
    have hp131 : ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * B.P.p ^ 131 <
        (27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128) * B.P.p ^ 128 := by
      have h8 := Nat.pow_lt_pow_left h16 (by decide : 8 ≠ 0)
      have hsr50 := Nat.pow_le_pow_left hSR1 50
      have hq131 := Nat.pow_le_pow_left B.hp_q2 131
      have h128 := Nat.pow_le_pow_left B.hp1_le 128
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 262 * B.r₁ ^ 200) ?_
      calc ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * B.P.p ^ 131 * (B.q ^ 262 * B.r₁ ^ 200)
          = (256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 224 ^ 128 * B.q ^ 262 * B.r₁ ^ 200 * (5329 * B.P.p) ^ 131 := by ring
        _ ≤ (256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 224 ^ 128 * B.q ^ 262 * B.r₁ ^ 200 * (1801 * B.q ^ 2) ^ 131 :=
            Nat.mul_le_mul_left _ hq131
        _ = (256 ^ 4 * 8 ^ 7) ^ 8 * 1801 ^ 131 * 224 ^ 128 * B.q ^ 374 * B.r₁ ^ 200 * (289 ^ 3 * B.q ^ 3) ^ 50 := by ring
        _ ≤ (256 ^ 4 * 8 ^ 7) ^ 8 * 1801 ^ 131 * 224 ^ 128 * B.q ^ 374 * B.r₁ ^ 200 * (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 50 :=
            Nat.mul_le_mul_left _ hsr50
        _ = (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 224 ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) *
              ((256 ^ 4 * 8 ^ 7) * B.q ^ 14 * B.r₁ ^ 25) ^ 8 := by ring
        _ < (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 224 ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) *
              ((27 ^ 11) * (B.P.p + 1) ^ 16) ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = 27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * (224 * (B.P.p + 1)) ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) := by ring
        _ ≤ 27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * (225 * B.P.p) ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h128)
        _ = (27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128) * B.P.p ^ 128 * (B.q ^ 262 * B.r₁ ^ 200) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * B.P.p ^ 3 <
          27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 128) ?_
        simpa only [show B.P.p ^ 3 * B.P.p ^ 128 = B.P.p ^ 131 by ring, mul_assoc] using hp131
      have hcoef : 27 ^ 88 * (27 * 307 ^ 3) ^ 50 * 1801 ^ 131 * 225 ^ 128 ≤
          ((256 ^ 4 * 8 ^ 7) ^ 8 * 289 ^ 150 * 5329 ^ 131 * 224 ^ 128) * (10 ^ 10) ^ 3 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- `SR2`: `(256 * r₁ * r₂^7 < 27*(p+1)^4)^10` + `q^7 ≤ 12288 * r₁^10` + `(q^11 ≤ 1769472 * r₂^10)^7` ⇒ `p^42 < C * p^40`!
    have hp42 : (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * B.P.p ^ 42 <
        (27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40) * B.P.p ^ 40 := by
      have h10 := Nat.pow_lt_pow_left h256 (by decide : 10 ≠ 0)
      have hr2_7 := Nat.pow_le_pow_left hq11_r2 7
      have hq42 := Nat.pow_le_pow_left B.hp_q2 42
      have h40 := Nat.pow_le_pow_left B.hp1_le 40
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 10 * B.r₂ ^ 70) ?_
      calc (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * B.P.p ^ 42 * (B.r₁ ^ 10 * B.r₂ ^ 70)
          = 256 ^ 10 * 224 ^ 40 * (5329 * B.P.p) ^ 42 * (B.r₁ ^ 10 * B.r₂ ^ 70) := by ring
        _ ≤ 256 ^ 10 * 224 ^ 40 * (1801 * B.q ^ 2) ^ 42 * (B.r₁ ^ 10 * B.r₂ ^ 70) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq42)
        _ = 1801 ^ 42 * 224 ^ 40 * (B.q ^ 7 * (B.q ^ 11) ^ 7) * (256 * B.r₁ * B.r₂ ^ 7) ^ 10 := by ring
        _ < 1801 ^ 42 * 224 ^ 40 * ((12288 * B.r₁ ^ 10) * (1769472 * B.r₂ ^ 10) ^ 7) * (27 * (B.P.p + 1) ^ 4) ^ 10 :=
            Nat.mul_lt_mul_of_le_of_lt
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq7_r1 hr2_7)) h10 (by positivity)
        _ = 27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * (224 * (B.P.p + 1)) ^ 40 * (B.r₁ ^ 10 * B.r₂ ^ 70) := by ring
        _ ≤ 27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * (225 * B.P.p) ^ 40 * (B.r₁ ^ 10 * B.r₂ ^ 70) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h40)
        _ = (27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40) * B.P.p ^ 40 * (B.r₁ ^ 10 * B.r₂ ^ 70) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * B.P.p ^ 2 <
          27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 40) ?_
        simpa only [show B.P.p ^ 2 * B.P.p ^ 40 = B.P.p ^ 42 by ring, mul_assoc] using hp42
      have hcoef : 27 ^ 10 * 12288 * 1769472 ^ 7 * 1801 ^ 42 * 225 ^ 40 ≤
          (256 ^ 10 * 5329 ^ 42 * 224 ^ 40) * (10 ^ 10) ^ 2 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- **`w^2 ∣ P.index` Chase for `|L| ≥ 3 + Tw2 + S3(SR1/SR2) + S5` (`43/72`)**:
Extracts `w ∈ D.w_rem.primeFactors` (`r₁ ∣ w^2+w+1`), chases `w^2 ∣ P.index`, and closes
every single subcase unconditionally below `43/72`. -/
private theorem c2c_len3_S3_S5_w_chase {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest))
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hSR : (289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4) ∨
      (B.q ^ 7 ≤ 12288 * B.r₁ ^ 10 ∧ B.q ^ 11 ≤ 1769472 * B.r₂ ^ 10))
    (hS3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)
    (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2))
    (hPL4 : 32 * B.r₂ ^ 7 < 9 * (B.r₂ :: y₁ :: y₂ :: rest).prod ^ 4)
    (h512_sv : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 < 9 * (B.P.p + 1) ^ 4)
    (h512 : 512 * B.r₂ ^ 7 < 9 * (B.P.p + 1) ^ 4)
    (hn4 : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8 < 144 * n ^ 4) :
    (radical n) ^ 72 < n ^ 43 := by
  let L : List ℕ := B.r₂ :: y₁ :: y₂ :: rest
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x :=
      (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_ne3 : w ≠ 3 := fun h3 ↦ by
    have h13 : B.r₁ ∣ 13 := by simpa [h3] using hr1_w
    have := Nat.le_of_dvd (by decide) h13; have := B.hr1_17; omega
  have hw_notin : w ∉ L := fun h ↦ hw_pf.2.2.2.2 (hM.hval w h).2.2.2.1
  have hw_le_wrem : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  set w' := D.w_rem / w
  have hw_mul : w * w' = D.w_rem := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hw_mem)
  have hw'_pos : 0 < w' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hw_mul; omega
  have hcop_ww' : Nat.Coprime w w' := hw_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
    have hw2 : w ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw_mul, hz]; ring⟩
    exact hw_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf w (by rwa [sq] at hw2)))
  have hσw_sp : σ 1 (D.w_rem ^ 2) = σ 1 (w ^ 2) * σ 1 (w' ^ 2) := by
    rw [← hw_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ww'.pow 2 2)
  have hσw'_lt : σ 1 (w' ^ 2) < 2 * w' ^ 2 := by
    have hw2_le : w ^ 2 ≤ σ 1 (w ^ 2) := by rw [sigma_one_prime_sq_c2c hw_p]; omega
    have hmul : w ^ 2 * σ 1 (w' ^ 2) < w ^ 2 * (2 * w' ^ 2) := by
      calc w ^ 2 * σ 1 (w' ^ 2) ≤ σ 1 (w ^ 2) * σ 1 (w' ^ 2) := Nat.mul_le_mul_right _ hw2_le
        _ = σ 1 (D.w_rem ^ 2) := hσw_sp.symm
        _ < 2 * D.w_rem ^ 2 := D.hσw_lt
        _ = w ^ 2 * (2 * w' ^ 2) := by rw [← hw_mul]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- `w ^ 2 ∣ P.index` after stripping coprime `σ 1 (w ^ 2)`
  have hw2_idx : w ^ 2 ∣ B.P.index := by
    have hm2_eq := (alpha_one_basic_eqs_oc B.P B.hα1).2.2.1
    exact ((hw_p.coprime_iff_not_dvd.mpr hw_pf.2.2.2.2).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hw_pf.1) 2)
  set Tail := ((y₁ :: y₂ :: rest).map (fun x ↦ σ 1 (x ^ 2))).prod
  have hw2_rest : w ^ 2 ∣ (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
      (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) := by
    have hL_prod : (L.map (fun x ↦ σ 1 (x ^ 2))).prod = σ 1 (B.r₂ ^ 2) * Tail := by
      dsimp only [L, Tail]; rw [List.map_cons, List.prod_cons]
    have hid : B.P.index = σ 1 (w ^ 2) *
        ((B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
         (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2))) := by
      rw [D.hidx_eq, hσw_sp, hL_prod]; ring
    exact ((coprime_prime_sigma_one_prime_pow hw_p 2).pow_left 2).dvd_of_dvd_mul_left (hid ▸ hw2_idx)
  -- Dispatch single-factor `w` on the 5 quick buckets first
  by_cases hwk : w ∣ B.k
  · -- `w ∣ k`: `3 * w ≤ k` ⇒ `5329 * w * p < 7204 * r₂^2` ⇒ `P.p ≤ 10 ^ 10`!
    have h3w_k : 3 * w ≤ B.k := by
      have hq73 := B.hq73; have hp224 := B.hp224
      have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
      have h3k : 3 ∣ B.k := ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right
        (B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3)
      exact Nat.le_of_dvd (by have := B.hk3; omega)
        (((Nat.coprime_primes Nat.prime_three hw_p).mpr hw_ne3.symm).mul_dvd_of_dvd_of_dvd h3k hwk)
    have hwp_r22 : 5329 * w * B.P.p < 7204 * B.r₂ ^ 2 := by
      have h1 : 3 * w * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3w_k
      have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
      have h3 : 5329 * w * B.P.p ≤ 1801 * B.q ^ 2 := by
        have : 3 * (5329 * w * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
          calc 3 * (5329 * w * B.P.p) = 5329 * (3 * w * B.P.p) := by ring
            _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
            _ ≤ 5403 * B.q ^ 2 := h2
            _ = 3 * (1801 * B.q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left this (by decide)
      have hq2 : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
        calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
          _ = 4 * B.r₂ ^ 2 := by ring
      calc 5329 * w * B.P.p ≤ 1801 * B.q ^ 2 := h3
        _ < 1801 * (4 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
        _ = 7204 * B.r₂ ^ 2 := by ring
    have hr1p2 : 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 < 3 * 7204 ^ 2 * B.r₂ ^ 4 := by
      have hsq := Nat.pow_lt_pow_left hwp_r22 (by decide : 2 ≠ 0)
      calc 2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2 = 5329 ^ 2 * B.P.p ^ 2 * (2 * B.r₁) := by ring
        _ < 5329 ^ 2 * B.P.p ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ = 3 * (5329 * w * B.P.p) ^ 2 := by ring
        _ < 3 * (7204 * B.r₂ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 3 * 7204 ^ 2 * B.r₂ ^ 4 := by ring
    have hp13 : 4 * 5329 ^ 13 * B.P.p ^ 13 < 1801 * 27 ^ 2 * 7204 ^ 12 * B.r₂ ^ 22 := by
      have h3 := Nat.pow_lt_pow_left hr1p2 (by decide : 3 ≠ 0)
      have hq_r211 : 2 * 5329 ^ 6 * B.q * B.P.p ^ 6 < 27 * 7204 ^ 6 * B.r₂ ^ 11 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂) ?_
        calc 2 * 5329 ^ 6 * B.q * B.P.p ^ 6 * B.r₂ = 2 * 5329 ^ 6 * B.P.p ^ 6 * (B.q * B.r₂) := by ring
          _ ≤ 2 * 5329 ^ 6 * B.P.p ^ 6 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
          _ = (2 * 5329 ^ 2 * B.r₁ * B.P.p ^ 2) ^ 3 := by ring
          _ < (3 * 7204 ^ 2 * B.r₂ ^ 4) ^ 3 := h3
          _ = 27 * 7204 ^ 6 * B.r₂ ^ 11 * B.r₂ := by ring
      have hsq := Nat.pow_lt_pow_left hq_r211 (by decide : 2 ≠ 0)
      calc 4 * 5329 ^ 13 * B.P.p ^ 13 = 4 * 5329 ^ 12 * B.P.p ^ 12 * (5329 * B.P.p) := by ring
        _ ≤ 4 * 5329 ^ 12 * B.P.p ^ 12 * (1801 * B.q ^ 2) := Nat.mul_le_mul_left _ B.hp_q2
        _ = 1801 * (2 * 5329 ^ 6 * B.q * B.P.p ^ 6) ^ 2 := by ring
        _ < 1801 * (27 * 7204 ^ 6 * B.r₂ ^ 11) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 1801 * 27 ^ 2 * 7204 ^ 12 * B.r₂ ^ 22 := by ring
    have hp91 : (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * B.P.p ^ 91 <
        (1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88) * B.P.p ^ 88 := by
      have h7 := Nat.pow_lt_pow_left hp13 (by decide : 7 ≠ 0)
      have h22 := Nat.pow_lt_pow_left h512 (by decide : 22 ≠ 0)
      have h88 := Nat.pow_le_pow_left B.hp1_le 88
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 154) ?_
      calc (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * B.P.p ^ 91 * B.r₂ ^ 154
          = 224 ^ 88 * ((4 * 5329 ^ 13 * B.P.p ^ 13) ^ 7 * (512 * B.r₂ ^ 7) ^ 22) := by ring
        _ < 224 ^ 88 * ((1801 * 27 ^ 2 * 7204 ^ 12 * B.r₂ ^ 22) ^ 7 * (9 * (B.P.p + 1) ^ 4) ^ 22) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 h22) (by decide)
        _ = 1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * (224 * (B.P.p + 1)) ^ 88 * B.r₂ ^ 154 := by ring
        _ ≤ 1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * (225 * B.P.p) ^ 88 * B.r₂ ^ 154 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h88)
        _ = (1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88) * B.P.p ^ 88 * B.r₂ ^ 154 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * B.P.p ^ 3 <
          1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 88) ?_
        simpa only [show B.P.p ^ 3 * B.P.p ^ 88 = B.P.p ^ 91 by ring, mul_assoc] using hp91
      have hcoef : 1801 ^ 7 * 27 ^ 14 * 7204 ^ 84 * 9 ^ 22 * 225 ^ 88 ≤
          (4 ^ 7 * 5329 ^ 91 * 512 ^ 22 * 224 ^ 88) * (10 ^ 10) ^ 3 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  by_cases hwm2 : w ∣ σ 1 (D.m₂ ^ 2)
  · -- `w ∣ σ(m₂^2)`: `1944 * r₁ < K^8` ⇒ `(a = 42, b = 8, k = 80)`!
    have hK4_w : 54 * w < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D hw_p hwm2
    have hK8_r1 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_w (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
          _ < 54 ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by decide)
          _ = 3 * (54 * w) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have h12 : (32 * 16) * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7 < (144 * 81) * n ^ 4 := by
      have h4 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 4 ≠ 0)
      have hw8 : w ^ 8 ≤ D.w_rem ^ 8 := Nat.pow_le_pow_left hw_le_wrem 8
      calc (32 * 16) * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7
          = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * B.r₁) ^ 4 := by ring
        _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 4 :=
            Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (3 ^ 4 * D.w_rem ^ 8) :=
            Nat.mul_le_mul_left _ (by rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_left _ hw8)
        _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * (3 ^ 4 * D.w_rem ^ 8)) * D.s_rem ^ 4 :=
            Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
        _ = 81 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
        _ < 81 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
        _ = (144 * 81) * n ^ 4 := by ring
    have hfinal : ((32 * 16) ^ 2 * 1944 ^ 10 * 17 * 5329 ^ 26) * B.P.p ^ 42 <
        ((144 * 81) ^ 2 * 4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * n ^ 8 * (B.P.m / radical B.P.m) ^ 80 := by
      have h2 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
      have hK10 := Nat.pow_lt_pow_left hK8_r1 (by decide : 10 ≠ 0)
      have htw11 := Nat.pow_le_pow_left htw2 11
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 25 ≠ 0)
      have hq26 := Nat.pow_le_pow_left B.hp_q2 26
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) ?_
      calc ((32 * 16) ^ 2 * 1944 ^ 10 * 17 * 5329 ^ 26) * B.P.p ^ 42 * (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25)
          = (32 * 16) ^ 2 * 1944 ^ 10 * 17 * B.P.p ^ 16 * B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25 *
              (5329 * B.P.p) ^ 26 := by ring
        _ ≤ (32 * 16) ^ 2 * 1944 ^ 10 * 17 * B.P.p ^ 16 * B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25 *
              (1801 * B.q ^ 2) ^ 26 := Nat.mul_le_mul_left _ hq26
        _ = (32 * 16) ^ 2 * 1944 ^ 10 * 1801 ^ 26 * B.P.p ^ 16 * B.q ^ 68 * B.r₁ ^ 34 * B.r₂ ^ 14 *
              (17 * (B.q * B.r₂) ^ 11) * B.q ^ 25 := by ring
        _ ≤ (32 * 16) ^ 2 * 1944 ^ 10 * 1801 ^ 26 * B.P.p ^ 16 * B.q ^ 68 * B.r₁ ^ 34 * B.r₂ ^ 14 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 11) * B.q ^ 25 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw11))
        _ < (32 * 16) ^ 2 * 1944 ^ 10 * 1801 ^ 26 * B.P.p ^ 16 * B.q ^ 68 * B.r₁ ^ 34 * B.r₂ ^ 14 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 11) * (2 * B.r₂) ^ 25 := Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
        _ = (4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) *
              (((32 * 16) * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7) ^ 2 * (1944 * B.r₁) ^ 10) := by ring
        _ < (4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) *
              (((144 * 81) * n ^ 4) ^ 2 * ((B.P.m / radical B.P.m) ^ 8) ^ 10) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK10) (by positivity)
        _ = ((144 * 81) ^ 2 * 4 ^ 11 * 2 ^ 25 * 1801 ^ 26) * n ^ 8 * (B.P.m / radical B.P.m) ^ 80 *
              (B.q ^ 52 * B.r₁ ^ 34 * B.r₂ ^ 25) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 42) (b := 8) (k := 80)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hwv1 : w ∣ σ 1 (D.v₁ ^ 2)
  · -- `w ∣ σ(v₁^2)`: `L.prod * w < P.p` ⇒ `128 * r₁^2 * r₂^7 < 81 * (P.p + 1)^4`!
    have hLw_lt : L.prod * w < B.P.p := by
      have hle : w ≤ σ 1 (D.v₁ ^ 2) := Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hwv1
      have h1 : L.prod * w ≤ L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by
        calc L.prod * w ≤ L.prod * σ 1 (D.v₁ ^ 2) := Nat.mul_le_mul_left _ hle
          _ ≤ (L.prod * σ 1 (D.v₁ ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
          _ = L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by ring
      exact lt_of_le_of_lt h1 D.hv_sigma_lt
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have h4 := Nat.pow_lt_pow_left hLw_lt (by decide : 4 ≠ 0)
      calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 = (2 * B.r₁) ^ 2 * (32 * B.r₂ ^ 7) := by ring
        _ < (3 * w ^ 2) ^ 2 * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h2 hPL4
        _ = 81 * (L.prod * w) ^ 4 := by ring
        _ < 81 * B.P.p ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
        _ ≤ 81 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (Nat.le_succ _) 4)
    exact c2c_len3_close_of_r12_r27 B htw2 h128
  by_cases hww' : w ∣ σ 1 (w' ^ 2)
  · -- Core 4a: `w ∣ σ(w'^2)`: `2 * r₁^3 < 27 * w_rem^4` ⇒ `128 * p^8 * q^8 * r₁^14 * r₂^7 < (144 * 729) * n^4`
    have hwpos := hw_p.pos
    have hw_lt : w < 2 * w' ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2)) hww') hσw'_lt
    have hw_rem4 : 2 * B.r₁ ^ 3 < 27 * D.w_rem ^ 4 := by
      have h3 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 3 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have hmul : 4 * (2 * B.r₁ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
        calc 4 * (2 * B.r₁ ^ 3) = (2 * B.r₁) ^ 3 := by ring
          _ < (3 * w ^ 2) ^ 3 := h3
          _ = 27 * w ^ 4 * w ^ 2 := by ring
          _ < 27 * w ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 4 * (27 * (w * w') ^ 4) := by ring
          _ = 4 * (27 * D.w_rem ^ 4) := by rw [hw_mul]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h128_n4 : 128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7 < (144 * 729) * n ^ 4 := by
      have hsq := Nat.pow_lt_pow_left hw_rem4 (by decide : 2 ≠ 0)
      calc 128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7
          = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * B.r₁ ^ 3) ^ 2 := by ring
        _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (27 * D.w_rem ^ 4) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hsq (by positivity)
        _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * (27 * D.w_rem ^ 4) ^ 2) * D.s_rem ^ 4 :=
            Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
        _ = 729 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
        _ < 729 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
        _ = (144 * 729) * n ^ 4 := by ring
    rcases hSR with hSR1 | ⟨hq7_r1, hq11_r2⟩
    · -- `SR1`: `(a = 83, b = 16)`
      have hfinal : (128 ^ 4 * 289 ^ 42 * 5329 ^ 51) * B.P.p ^ 83 <
          ((144 * 729) ^ 4 * (27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * n ^ 16 := by
        have h4 := Nat.pow_lt_pow_left h128_n4 (by decide : 4 ≠ 0)
        have hsr14 := Nat.pow_le_pow_left hSR1 14
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 28 ≠ 0)
        have hq51 := Nat.pow_le_pow_left B.hp_q2 51
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) ?_
        calc (128 ^ 4 * 289 ^ 42 * 5329 ^ 51) * B.P.p ^ 83 * (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28)
            = 128 ^ 4 * 289 ^ 42 * B.P.p ^ 32 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28 * (5329 * B.P.p) ^ 51 := by ring
          _ ≤ 128 ^ 4 * 289 ^ 42 * B.P.p ^ 32 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28 * (1801 * B.q ^ 2) ^ 51 :=
              Nat.mul_le_mul_left _ hq51
          _ = 128 ^ 4 * 1801 ^ 51 * B.P.p ^ 32 * B.q ^ 134 * B.r₁ ^ 56 * B.r₂ ^ 28 *
                ((289 ^ 3 * B.q ^ 3) ^ 14 * B.q ^ 28) := by ring
          _ < 128 ^ 4 * 1801 ^ 51 * B.P.p ^ 32 * B.q ^ 134 * B.r₁ ^ 56 * B.r₂ ^ 28 *
                ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 14 * (2 * B.r₂) ^ 28) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr14 h2r2 (by positivity)) (by positivity)
          _ = ((27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) *
                (128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7) ^ 4 := by ring
          _ < ((27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) *
                ((144 * 729) * n ^ 4) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = ((144 * 729) ^ 4 * (27 * 307 ^ 3) ^ 14 * 2 ^ 28 * 1801 ^ 51) * n ^ 16 *
                (B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 28) := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 83) (b := 16) (by decide) (by norm_num) hfinal
    · -- `SR2`: `(a = 207, b = 40)`
      have hfinal : (128 ^ 10 * 73 * 5329 ^ 127) * B.P.p ^ 207 <
          ((144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * n ^ 40 := by
        have h10 := Nat.pow_lt_pow_left h128_n4 (by decide : 10 ≠ 0)
        have hr1_14 := Nat.pow_le_pow_left hq7_r1 14
        have hr2_7 := Nat.pow_le_pow_left hq11_r2 7
        have hq127 := Nat.pow_le_pow_left B.hp_q2 127
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) ?_
        calc (128 ^ 10 * 73 * 5329 ^ 127) * B.P.p ^ 207 * (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70)
            = 128 ^ 10 * B.P.p ^ 80 * B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70 * (73 * (5329 * B.P.p) ^ 127) := by ring
          _ ≤ 128 ^ 10 * B.P.p ^ 80 * B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70 * (B.q * (1801 * B.q ^ 2) ^ 127) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq127)
          _ = 128 ^ 10 * 1801 ^ 127 * B.P.p ^ 80 * B.q ^ 335 * B.r₁ ^ 140 * B.r₂ ^ 70 *
                ((B.q ^ 7) ^ 14 * (B.q ^ 11) ^ 7) := by ring
          _ ≤ 128 ^ 10 * 1801 ^ 127 * B.P.p ^ 80 * B.q ^ 335 * B.r₁ ^ 140 * B.r₂ ^ 70 *
                ((12288 * B.r₁ ^ 10) ^ 14 * (1769472 * B.r₂ ^ 10) ^ 7) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_14 hr2_7)
          _ = (12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) *
                (128 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 14 * B.r₂ ^ 7) ^ 10 := by ring
          _ < (12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) *
                ((144 * 729) * n ^ 4) ^ 10 := Nat.mul_lt_mul_of_pos_left h10 (by positivity)
          _ = ((144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127) * n ^ 40 *
                (B.q ^ 255 * B.r₁ ^ 140 * B.r₂ ^ 70) := by ring
      have hconst : (144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127 ≤
          (128 ^ 10 * 73 * 5329 ^ 127) * 15 ^ (2 * 207) :=
        le_trans (by norm_num : (144 * 729) ^ 10 * 12288 ^ 14 * 1769472 ^ 7 * 1801 ^ 127 ≤
            (128 ^ 10 * 73 * 5329 ^ 127) * 15 ^ 100)
          (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (a := 15) (by decide) (by decide : 100 ≤ 2 * 207)))
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 207) (b := 40) (by decide) hconst hfinal
  by_cases hwr1 : w ∣ σ 1 (B.r₁ ^ 2)
  · -- Core 4b: `w ∣ r₁^2 + r₁ + 1`: `r₁^2 < 2 * w^3` AND `4 * q^3 < 27 * r₁^4`!
    have hwr1_q := hwr1
    rw [sigma_one_prime_sq_c2c B.hr₁_p] at hwr1_q
    have hw_mod3 : w % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hw_p hw_ne3 hwr1_q
    have hw7 : 7 ≤ w := by have := hw_p.two_le; have := Nat.odd_iff.mp hw_odd; omega
    obtain ⟨j, hj_raw⟩ := hr1_w
    have hj : w ^ 2 + w + 1 = j * B.r₁ := by rw [hj_raw, mul_comm]
    have hj3 : 3 ≤ j := by
      have h3j : 3 ∣ j * B.r₁ := hj ▸ three_dvd_quad_of_mod3_eq_one_c2c hw_mod3
      have h3 : 3 ∣ j := ((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).dvd_of_dvd_mul_right h3j
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj; omega) h3
    have hrecip : B.r₁ ^ 2 < 2 * w ^ 3 := c2c_phi3_mutual_reciprocity_lt2 hw7 hj3 hj hwr1_q
    have hcop_qw : Nat.Coprime B.q w := (Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm
    have hq_r1 : B.q ∣ B.r₁ ^ 2 + B.r₁ + 1 := ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
    have h2qw_3r12 : 2 * B.q * w < 3 * B.r₁ ^ 2 := by
      have hd : B.q * w ∣ B.r₁ ^ 2 + B.r₁ + 1 := hcop_qw.mul_dvd_of_dvd_of_dvd hq_r1 hwr1_q
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      linarith
    have h4q3_27r14 : 4 * B.q ^ 3 < 27 * B.r₁ ^ 4 := by
      have h3 := Nat.pow_lt_pow_left h2qw_3r12 (by decide : 3 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 2) ?_
      calc 4 * B.q ^ 3 * B.r₁ ^ 2 < 4 * B.q ^ 3 * (2 * w ^ 3) := Nat.mul_lt_mul_of_pos_left hrecip (by positivity)
        _ = (2 * B.q * w) ^ 3 := by ring
        _ < (3 * B.r₁ ^ 2) ^ 3 := h3
        _ = 27 * B.r₁ ^ 4 * B.r₁ ^ 2 := by ring
    rcases hSR with hSR1 | ⟨_, hq11_r2⟩
    · -- `SR1`: dispatch the 2nd factor of `w` from `w ^ 2 ∣ σ(r₁^2) * σ(r₂^2) * Tail * σ(s_rem^2)`!
      have hw2_4 : w ^ 2 ∣ σ 1 (B.r₁ ^ 2) * (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) := by
        have hcop4 : Nat.Coprime w (B.k * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) :=
          (((hw_p.coprime_iff_not_dvd.mpr hwk).mul_right (hw_p.coprime_iff_not_dvd.mpr hww')).mul_right
            (hw_p.coprime_iff_not_dvd.mpr hwv1)).mul_right (hw_p.coprime_iff_not_dvd.mpr hwm2)
        have hre : (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
            (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2)) =
            (B.k * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) *
            (σ 1 (B.r₁ ^ 2) * (σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2))) := by ring
        exact (hcop4.pow_left 2).dvd_of_dvd_mul_left (hre ▸ hw2_rest)
      by_cases hw2_r1 : w ^ 2 ∣ σ 1 (B.r₁ ^ 2)
      · -- `w^2 ∣ r₁^2 + r₁ + 1` ⇒ `4 * q < 9 * r₁` ⇒ `(a = 21, b = 4)`!
        rw [sigma_one_prime_sq_c2c B.hr₁_p] at hw2_r1
        have h2qw2 : 2 * B.q * w ^ 2 < 3 * B.r₁ ^ 2 := by
          have hd : B.q * w ^ 2 ∣ B.r₁ ^ 2 + B.r₁ + 1 := (hcop_qw.pow_right 2).mul_dvd_of_dvd_of_dvd hq_r1 hw2_r1
          have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
            (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
          linarith
        have h4q_9r1 : 4 * B.q < 9 * B.r₁ := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.r₁) ?_
          calc 4 * B.q * B.r₁ = 2 * B.q * (2 * B.r₁) := by ring
            _ < 2 * B.q * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
            _ = 3 * (2 * B.q * w ^ 2) := by ring
            _ < 3 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qw2 (by decide)
            _ = 9 * B.r₁ * B.r₁ := by ring
        have h512_n4 : 512 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7 < (144 * 81) * n ^ 4 := by
          have h4 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 4 ≠ 0)
          calc 512 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7
              = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * B.r₁) ^ 4 := by ring
            _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 4 :=
                Nat.mul_lt_mul_of_pos_left h4 (by positivity)
            _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (81 * D.w_rem ^ 8) :=
                Nat.mul_le_mul_left _ (by
                  calc (3 * w ^ 2) ^ 4 = 81 * w ^ 8 := by ring
                    _ ≤ 81 * D.w_rem ^ 8 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left hw_le_wrem 8))
            _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * (81 * D.w_rem ^ 8)) * D.s_rem ^ 4 :=
                Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
            _ = 81 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
            _ < 81 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
            _ = (144 * 81) * n ^ 4 := by ring
        have hfinal : (512 * 4 ^ 12 * 73 * 5329 ^ 13) * B.P.p ^ 21 <
            (144 * 81 * 9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * n ^ 4 := by
          have h12 := Nat.pow_lt_pow_left h4q_9r1 (by decide : 12 ≠ 0)
          have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 7 ≠ 0)
          have hq13 := Nat.pow_le_pow_left B.hp_q2 13
          refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) ?_
          calc (512 * 4 ^ 12 * 73 * 5329 ^ 13) * B.P.p ^ 21 * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7)
              = 512 * 4 ^ 12 * B.P.p ^ 8 * B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7 * (73 * (5329 * B.P.p) ^ 13) := by ring
            _ ≤ 512 * 4 ^ 12 * B.P.p ^ 8 * B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7 * (B.q * (1801 * B.q ^ 2) ^ 13) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq13)
            _ = 512 * 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * B.r₁ ^ 12 * B.r₂ ^ 7 * ((4 * B.q) ^ 12 * B.q ^ 7) := by ring
            _ < 512 * 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * B.r₁ ^ 12 * B.r₂ ^ 7 * ((9 * B.r₁) ^ 12 * (2 * B.r₂) ^ 7) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h12 h2r2) (by positivity)
            _ = (9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) *
                  (512 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 7) := by ring
            _ < (9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) * ((144 * 81) * n ^ 4) :=
                Nat.mul_lt_mul_of_pos_left h512_n4 (by positivity)
            _ = (144 * 81 * 9 ^ 12 * 2 ^ 7 * 1801 ^ 13) * n ^ 4 * (B.q ^ 27 * B.r₁ ^ 12 * B.r₂ ^ 7) := by ring
        exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
      · have hw_rem3 : w ∣ σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2) :=
          prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_4 hw2_r1
        rcases hw_p.dvd_mul.mp (by rwa [mul_assoc] at hw_rem3) with hw_r2 | hw_Ts
        · -- `w ∣ σ(r₂^2)` ⇒ `2 * q * r₁ * w < 3 * r₂^2` ⇒ `w^69` ⇒ `(a = 124, b = 24)`
          rw [sigma_one_prime_sq_c2c B.hr₂_p] at hw_r2
          have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
          have hcop_r1w : Nat.Coprime B.r₁ w := (Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm
          have hd : B.q * B.r₁ * w ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
            (hcop_qw.mul_left hcop_r1w).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hw_r2
          have h2qrw : 2 * B.q * B.r₁ * w < 3 * B.r₂ ^ 2 := by
            have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
              (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
            linarith
          have h69 : (32 ^ 6 * 2 ^ 21) * B.P.p ^ 48 * B.q ^ 69 * B.r₁ ^ 115 < (144 ^ 6 * 3 ^ 21 * 2 ^ 23) * n ^ 24 := by
            have hn24 := Nat.pow_lt_pow_left hn4 (by decide : 6 ≠ 0)
            have h21 := Nat.pow_lt_pow_left h2qrw (by decide : 21 ≠ 0)
            have hr23 := Nat.pow_lt_pow_left hrecip (by decide : 23 ≠ 0)
            refine Nat.lt_of_mul_lt_mul_right (a := w ^ 69) ?_
            calc (32 ^ 6 * 2 ^ 21) * B.P.p ^ 48 * B.q ^ 69 * B.r₁ ^ 115 * w ^ 69
                = (32 ^ 6 * B.P.p ^ 48 * B.q ^ 48 * B.r₁ ^ 48 * w ^ 48) * ((2 * B.q * B.r₁ * w) ^ 21 * (B.r₁ ^ 2) ^ 23) := by ring
              _ < (32 ^ 6 * B.P.p ^ 48 * B.q ^ 48 * B.r₁ ^ 48 * w ^ 48) * ((3 * B.r₂ ^ 2) ^ 21 * (2 * w ^ 3) ^ 23) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h21 hr23) (by positivity)
              _ = (3 ^ 21 * 2 ^ 23) * w ^ 69 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 8) ^ 6 := by ring
              _ ≤ (3 ^ 21 * 2 ^ 23) * w ^ 69 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.w_rem ^ 8) ^ 6 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le_wrem 8)) 6)
              _ ≤ ((3 ^ 21 * 2 ^ 23) * w ^ 69 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.w_rem ^ 8) ^ 6) *
                    D.s_rem ^ 24 := Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 24)
              _ = (3 ^ 21 * 2 ^ 23) * w ^ 69 *
                    (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) ^ 6 := by ring
              _ < (3 ^ 21 * 2 ^ 23) * w ^ 69 * (144 * n ^ 4) ^ 6 := Nat.mul_lt_mul_of_pos_left hn24 (by positivity)
              _ = (144 ^ 6 * 3 ^ 21 * 2 ^ 23) * n ^ 24 * w ^ 69 := by ring
          have hfinal : ((32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * 73 * 5329 ^ 76) * B.P.p ^ 124 <
              ((144 ^ 6 * 3 ^ 21 * 2 ^ 23) * (27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * n ^ 24 := by
            have hsr28 := Nat.pow_le_pow_left hSR1 28
            have hr1_3 : 17 ^ 3 ≤ B.r₁ ^ 3 := Nat.pow_le_pow_left B.hr1_17 3
            have hq76 := Nat.pow_le_pow_left B.hp_q2 76
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 153 * B.r₁ ^ 115) ?_
            calc ((32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * 73 * 5329 ^ 76) * B.P.p ^ 124 * (B.q ^ 153 * B.r₁ ^ 115)
                = (32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * B.P.p ^ 48 * B.q ^ 153 * B.r₁ ^ 115 *
                    (73 * (5329 * B.P.p) ^ 76) := by ring
              _ ≤ (32 ^ 6 * 2 ^ 21) * 17 ^ 3 * 289 ^ 84 * B.P.p ^ 48 * B.q ^ 153 * B.r₁ ^ 115 *
                    (B.q * (1801 * B.q ^ 2) ^ 76) := Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq76)
              _ = (32 ^ 6 * 2 ^ 21) * 1801 ^ 76 * B.P.p ^ 48 * B.q ^ 222 * B.r₁ ^ 115 *
                    (17 ^ 3 * (289 ^ 3 * B.q ^ 3) ^ 28) := by ring
              _ ≤ (32 ^ 6 * 2 ^ 21) * 1801 ^ 76 * B.P.p ^ 48 * B.q ^ 222 * B.r₁ ^ 115 *
                    (B.r₁ ^ 3 * (27 * 307 ^ 3 * B.r₁ ^ 4) ^ 28) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_3 hsr28)
              _ = ((27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * (B.q ^ 153 * B.r₁ ^ 115) *
                    ((32 ^ 6 * 2 ^ 21) * B.P.p ^ 48 * B.q ^ 69 * B.r₁ ^ 115) := by ring
              _ < ((27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * (B.q ^ 153 * B.r₁ ^ 115) *
                    ((144 ^ 6 * 3 ^ 21 * 2 ^ 23) * n ^ 24) := Nat.mul_lt_mul_of_pos_left h69 (by positivity)
              _ = ((144 ^ 6 * 3 ^ 21 * 2 ^ 23) * (27 * 307 ^ 3) ^ 28 * 1801 ^ 76) * n ^ 24 *
                    (B.q ^ 153 * B.r₁ ^ 115) := by ring
          exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 124) (b := 24) (by decide) (by norm_num) hfinal
        · -- `w ∣ Tail ∨ w ∣ σ(s_rem^2)` ⇒ unified `w^10` bound ⇒ `(a = 63, b = 12)`!
          have hw10 : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10 < 576 * n ^ 4 := by
            rcases hw_p.dvd_mul.mp hw_Ts with hw_T | hw_s
            · have hex : ∃ x ∈ y₁ :: y₂ :: rest, w ∣ x ^ 2 + x + 1 := by
                by_contra hnone; push Not at hnone
                have hcop : Nat.Coprime w Tail := coprime_prime_list_prod_c2c hw_p fun x hx ↦ by
                  rw [sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors (hM.hval x (by simp [hx])).1)]
                  exact hnone x hx
                exact hw_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hw_T))
              obtain ⟨x, hx_mem, hw_x⟩ := hex
              have hPL4_w := c2c_len3_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hx_mem hw_x
              have hn4' := Nat.pow_lt_pow_left D.hn_main (by decide : 4 ≠ 0)
              calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10
                  = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * w ^ 8) * (32 * w ^ 2 * B.r₂ ^ 7) := by ring
                _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * w ^ 8) * (9 * L.prod ^ 4) :=
                    Nat.mul_lt_mul_of_pos_left hPL4_w (by positivity)
                _ ≤ (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.w_rem ^ 8) * (9 * L.prod ^ 4) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le_wrem 8))
                _ ≤ (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.w_rem ^ 8 * (9 * L.prod ^ 4)) * D.s_rem ^ 4 :=
                    Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
                _ = 9 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 4 := by ring
                _ < 9 * (2 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left hn4' (by decide)
                _ = 144 * n ^ 4 := by ring
                _ ≤ 576 * n ^ 4 := Nat.mul_le_mul_right _ (by decide)
            · have hw_lt : w < 2 * D.s_rem ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw_s) D.hσs_lt
              have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
              calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10
                  = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 8) * w ^ 2 := by ring
                _ < (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 8) * (2 * D.s_rem ^ 2) ^ 2 :=
                    Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ ≤ (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.w_rem ^ 8) * (4 * D.s_rem ^ 4) := by
                    have h4 : (2 * D.s_rem ^ 2) ^ 2 = 4 * D.s_rem ^ 4 := by ring
                    rw [h4]
                    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le_wrem 8))
                _ = 4 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) := by ring
                _ < 4 * (144 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hn4 (by decide)
                _ = 576 * n ^ 4 := by ring
          have h12_44 : 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 44 * B.r₂ ^ 21 < (576 ^ 3 * 2 ^ 10) * n ^ 12 := by
            have h3 := Nat.pow_lt_pow_left hw10 (by decide : 3 ≠ 0)
            have hr10 := Nat.pow_lt_pow_left hrecip (by decide : 10 ≠ 0)
            calc 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 44 * B.r₂ ^ 21
                = (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (B.r₁ ^ 2) ^ 10 := by ring
              _ < (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (2 * w ^ 3) ^ 10 :=
                  Nat.mul_lt_mul_of_pos_left hr10 (by positivity)
              _ = 2 ^ 10 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * w ^ 10) ^ 3 := by ring
              _ < 2 ^ 10 * (576 * n ^ 4) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
              _ = (576 ^ 3 * 2 ^ 10) * n ^ 12 := by ring
          have hfinal : (32 ^ 3 * 289 ^ 33 * 5329 ^ 39) * B.P.p ^ 63 <
              ((576 ^ 3 * 2 ^ 10) * (27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * n ^ 12 := by
            have hsr11 := Nat.pow_le_pow_left hSR1 11
            have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 21 ≠ 0)
            have hq39 := Nat.pow_le_pow_left B.hp_q2 39
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) ?_
            calc (32 ^ 3 * 289 ^ 33 * 5329 ^ 39) * B.P.p ^ 63 * (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21)
                = 32 ^ 3 * 289 ^ 33 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21 * (5329 * B.P.p) ^ 39 := by ring
              _ ≤ 32 ^ 3 * 289 ^ 33 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21 * (1801 * B.q ^ 2) ^ 39 :=
                  Nat.mul_le_mul_left _ hq39
              _ = 32 ^ 3 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 44 * B.r₂ ^ 21 *
                    ((289 ^ 3 * B.q ^ 3) ^ 11 * B.q ^ 21) := by ring
              _ < 32 ^ 3 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 44 * B.r₂ ^ 21 *
                    ((27 * 307 ^ 3 * B.r₁ ^ 4) ^ 11 * (2 * B.r₂) ^ 21) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hsr11 h2r2 (by positivity)) (by positivity)
              _ = ((27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) *
                    (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 44 * B.r₂ ^ 21) := by ring
              _ < ((27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) *
                    ((576 ^ 3 * 2 ^ 10) * n ^ 12) := Nat.mul_lt_mul_of_pos_left h12_44 (by positivity)
              _ = ((576 ^ 3 * 2 ^ 10) * (27 * 307 ^ 3) ^ 11 * 2 ^ 21 * 1801 ^ 39) * n ^ 12 *
                    (B.q ^ 78 * B.r₁ ^ 44 * B.r₂ ^ 21) := by ring
          exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 63) (b := 12) (by decide) (by norm_num) hfinal
    · -- `SR2`: closes DIRECTLY via `4 * q^3 < 27 * r₁^4` (`a = 62, b = 12`)!
      have h12 : 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 40 * B.r₂ ^ 21 < (144 ^ 3 * 256) * n ^ 12 := by
        have hn12 := Nat.pow_lt_pow_left hn4 (by decide : 3 ≠ 0)
        have h8 := Nat.pow_lt_pow_left hrecip (by decide : 8 ≠ 0)
        calc 32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 40 * B.r₂ ^ 21
            = (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (B.r₁ ^ 2) ^ 8 := by ring
          _ < (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (2 * w ^ 3) ^ 8 :=
              Nat.mul_lt_mul_of_pos_left h8 (by positivity)
          _ ≤ (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21) * (256 * D.w_rem ^ 24) :=
              Nat.mul_le_mul_left _ (by
                calc (2 * w ^ 3) ^ 8 = 256 * w ^ 24 := by ring
                  _ ≤ 256 * D.w_rem ^ 24 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hw_le_wrem 24))
          _ ≤ (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 21 * (256 * D.w_rem ^ 24)) * D.s_rem ^ 12 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 12)
          _ = 256 * (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8) ^ 3 := by ring
          _ < 256 * (144 * n ^ 4) ^ 3 := Nat.mul_lt_mul_of_pos_left hn12 (by decide)
          _ = (144 ^ 3 * 256) * n ^ 12 := by ring
      have hfinal : (32 ^ 3 * 4 ^ 10 * 73 * 5329 ^ 38) * B.P.p ^ 62 <
          ((144 ^ 3 * 256) * 27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * n ^ 12 := by
        have h10 := Nat.pow_lt_pow_left h4q3_27r14 (by decide : 10 ≠ 0)
        have hr2_2 := Nat.pow_le_pow_left hq11_r2 2
        have hq38 := Nat.pow_le_pow_left B.hp_q2 38
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) ?_
        calc (32 ^ 3 * 4 ^ 10 * 73 * 5329 ^ 38) * B.P.p ^ 62 * (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21)
            = 32 ^ 3 * 4 ^ 10 * B.P.p ^ 24 * B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21 * (73 * (5329 * B.P.p) ^ 38) := by ring
          _ ≤ 32 ^ 3 * 4 ^ 10 * B.P.p ^ 24 * B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21 * (B.q * (1801 * B.q ^ 2) ^ 38) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq38)
          _ = 32 ^ 3 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 101 * B.r₁ ^ 40 * B.r₂ ^ 21 *
                ((4 * B.q ^ 3) ^ 10 * ((B.q ^ 11) ^ 2 * B.q)) := by ring
          _ < 32 ^ 3 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 101 * B.r₁ ^ 40 * B.r₂ ^ 21 *
                ((27 * B.r₁ ^ 4) ^ 10 * ((1769472 * B.r₂ ^ 10) ^ 2 * (2 * B.r₂))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt h10 (Nat.mul_lt_mul_of_le_of_lt hr2_2 B.hq_2r2 (by positivity)))
                (by positivity)
          _ = (27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) *
                (32 ^ 3 * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 40 * B.r₂ ^ 21) := by ring
          _ < (27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) *
                ((144 ^ 3 * 256) * n ^ 12) := Nat.mul_lt_mul_of_pos_left h12 (by positivity)
          _ = ((144 ^ 3 * 256) * 27 ^ 10 * 1769472 ^ 2 * 2 * 1801 ^ 38) * n ^ 12 *
                (B.q ^ 77 * B.r₁ ^ 40 * B.r₂ ^ 21) := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 62) (b := 12) (by decide) (by norm_num) hfinal
  -- Now `w ^ 2 ∣ σ(r₂^2) * Tail * σ(s_rem^2)`!
  have hw2_3 : w ^ 2 ∣ σ 1 (B.r₂ ^ 2) * Tail * σ 1 (D.s_rem ^ 2) := by
    have hcop5 : Nat.Coprime w (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (D.m₂ ^ 2)) :=
      ((((hw_p.coprime_iff_not_dvd.mpr hwk).mul_right (hw_p.coprime_iff_not_dvd.mpr hwr1)).mul_right
        (hw_p.coprime_iff_not_dvd.mpr hww')).mul_right (hw_p.coprime_iff_not_dvd.mpr hwv1)).mul_right
        (hw_p.coprime_iff_not_dvd.mpr hwm2)
    exact (hcop5.pow_left 2).dvd_of_dvd_mul_left hw2_rest
  have h512_s : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 < 9 * (B.P.p + 1) ^ 4 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 8)) h512_sv
  have h2PL : 2 * L.prod ≤ B.P.p + 1 := by
    have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
    exact le_trans (by
      calc 2 * L.prod = (2 * L.prod) * 1 := by ring
        _ ≤ (2 * L.prod) * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 2 * L.prod * D.s_rem * D.v₁ ^ 2 := by ring) D.hh_le
  -- Subcase 1: `w ^ 2 ∣ σ(r₂^2)` ⇒ `q^5 < 2187 * r₂^4` ⇒ `c2c_tw1_len_ge3_close_49_82`
  by_cases hw2_r2 : w ^ 2 ∣ σ 1 (B.r₂ ^ 2)
  · rw [sigma_one_prime_sq_c2c B.hr₂_p] at hw2_r2
    have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
    have hcop_qw2 : Nat.Coprime B.q (w ^ 2) := ((Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm).pow_right 2
    have hcop_r1w2 : Nat.Coprime B.r₁ (w ^ 2) := ((Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm).pow_right 2
    have hd : B.q * B.r₁ * w ^ 2 ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
      (hcop_qw2.mul_left hcop_r1w2).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hw2_r2
    have h4qr12 : 4 * B.q * B.r₁ ^ 2 < 9 * B.r₂ ^ 2 := by
      have h1 : 2 * (B.q * B.r₁ * w ^ 2) < 3 * B.r₂ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
      calc 4 * B.q * B.r₁ ^ 2 = 2 * B.q * B.r₁ * (2 * B.r₁) := by ring
        _ < 2 * B.q * B.r₁ * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
        _ = 3 * (2 * (B.q * B.r₁ * w ^ 2)) := by ring
        _ < 3 * (3 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 9 * B.r₂ ^ 2 := by ring
    have htw1' : B.q ^ 5 < 2187 * B.r₂ ^ 4 := by
      have h3 := Nat.pow_lt_pow_left h4qr12 (by decide : 3 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw2 2
      refine Nat.lt_of_mul_lt_mul_left (a := 4 * B.r₂ ^ 2) ?_
      calc (4 * B.r₂ ^ 2) * B.q ^ 5 = 4 * B.q ^ 3 * (B.q * B.r₂) ^ 2 := by ring
        _ ≤ 4 * B.q ^ 3 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
        _ = (4 * B.q * B.r₁ ^ 2) ^ 3 := by ring
        _ < (9 * B.r₂ ^ 2) ^ 3 := h3
        _ = 729 * B.r₂ ^ 6 := by ring
        _ ≤ (4 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by
            calc 729 * B.r₂ ^ 6 ≤ (4 * 2187) * B.r₂ ^ 6 := Nat.mul_le_mul_right _ (by decide)
              _ = (4 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by ring
    exact c2c_tw1_len_ge3_close_43_72 B hM D htw1'
  -- Subcase 2: `w ^ 2 ∣ σ(s_rem^2)` ⇒ `128 * r₁^2 * r₂^7 < 81 * (p+1)^4`
  by_cases hw2_s : w ^ 2 ∣ σ 1 (D.s_rem ^ 2)
  · have hw2_lt : w ^ 2 < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw2_s) D.hσs_lt
    have hr12_9s4 : B.r₁ ^ 2 < 9 * D.s_rem ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw2_lt (by decide : 2 ≠ 0)
      have hmul : 4 * B.r₁ ^ 2 < 4 * (9 * D.s_rem ^ 4) := by
        calc 4 * B.r₁ ^ 2 = (2 * B.r₁) ^ 2 := by ring
          _ < (3 * w ^ 2) ^ 2 := h2
          _ = 9 * (w ^ 2) ^ 2 := by ring
          _ < 9 * (2 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 4 * (9 * D.s_rem ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 ≤ 512 * B.r₁ ^ 2 * B.r₂ ^ 7 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = (512 * B.r₂ ^ 7) * B.r₁ ^ 2 := by ring
        _ < (512 * B.r₂ ^ 7) * (9 * D.s_rem ^ 4) := Nat.mul_lt_mul_of_pos_left hr12_9s4 (by positivity)
        _ = 9 * (512 * B.r₂ ^ 7 * D.s_rem ^ 4) := by ring
        _ < 9 * (9 * (B.P.p + 1) ^ 4) := Nat.mul_lt_mul_of_pos_left h512_s (by decide)
        _ = 81 * (B.P.p + 1) ^ 4 := by ring
    exact c2c_len3_close_of_r12_r27 B htw2 h128
  -- Subcase 3: `w ^ 2 ∣ Tail` ⇒ `c2c_len3_sq_dvd_Ltail_PL4_gt` ⇒ `128 * r₁^2 * r₂^7 < 81 * (p+1)^4`
  by_cases hw2_T : w ^ 2 ∣ Tail
  · have hT := c2c_len3_sq_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hw2_T
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hmul : 9 * (128 * B.r₁ ^ 2 * B.r₂ ^ 7) < 9 * (81 * (B.P.p + 1) ^ 4) := by
        calc 9 * (128 * B.r₁ ^ 2 * B.r₂ ^ 7) = 1152 * (B.r₁ ^ 2 * B.r₂ ^ 7) := by ring
          _ ≤ 16384 * (B.r₁ ^ 2 * B.r₂ ^ 7) := Nat.mul_le_mul_right _ (by decide)
          _ = 16 * (256 * B.r₂ ^ 7) * (2 * B.r₁) ^ 2 := by ring
          _ < 16 * (256 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = 9 * 16 * (256 * w ^ 4 * B.r₂ ^ 7) := by ring
          _ < 9 * 16 * (81 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hT (by decide)
          _ = 9 * (81 * (2 * L.prod) ^ 4) := by ring
          _ ≤ 9 * (81 * (B.P.p + 1) ^ 4) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left h2PL 4))
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_len3_close_of_r12_r27 B htw2 h128
  -- Remaining 3 pairs among `{σ(r₂^2), Tail, σ(s_rem^2)}`:
  have hmem_T : w ∣ Tail → ∃ x ∈ y₁ :: y₂ :: rest, w ∣ x ^ 2 + x + 1 := fun hwT ↦ by
    by_contra hnone; push Not at hnone
    have hcop : Nat.Coprime w Tail := coprime_prime_list_prod_c2c hw_p fun x hx ↦ by
      rw [sigma_one_prime_sq_c2c (Nat.prime_of_mem_primeFactors (hM.hval x (by simp [hx])).1)]
      exact hnone x hx
    exact hw_p.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa only [mul_one] using hwT))
  have mk_wr2 : w ∣ σ 1 (B.r₂ ^ 2) → 8 * B.q ^ 2 * B.r₁ ^ 3 < 27 * B.r₂ ^ 4 := fun hwr2 ↦ by
    rw [sigma_one_prime_sq_c2c B.hr₂_p] at hwr2
    have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
    have hcop_qw : Nat.Coprime B.q w := (Nat.coprime_primes B.hq_p hw_p).mpr hw_pf.2.1.symm
    have hcop_r1w : Nat.Coprime B.r₁ w := (Nat.coprime_primes B.hr₁_p hw_p).mpr hw_pf.2.2.1.symm
    have hd : B.q * B.r₁ * w ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
      (hcop_qw.mul_left hcop_r1w).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) hwr2
    have h1 : 2 * (B.q * B.r₁ * w) < 3 * B.r₂ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
    have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
    calc 8 * B.q ^ 2 * B.r₁ ^ 3 = 4 * B.q ^ 2 * B.r₁ ^ 2 * (2 * B.r₁) := by ring
      _ < 4 * B.q ^ 2 * B.r₁ ^ 2 * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
      _ = 3 * (2 * (B.q * B.r₁ * w)) ^ 2 := by ring
      _ < 3 * (3 * B.r₂ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 27 * B.r₂ ^ 4 := by ring
  by_cases hw_r2 : w ∣ σ 1 (B.r₂ ^ 2)
  · have hw_Ts : w ∣ Tail * σ 1 (D.s_rem ^ 2) :=
      prime_dvd_of_sq_dvd_mul_c2c hw_p (by rwa [mul_assoc] at hw2_3) hw2_r2
    rcases hw_p.dvd_mul.mp hw_Ts with hw_T | hw_s
    · -- Pair `w ∣ σ(r₂^2) ∧ w ∣ Tail`
      obtain ⟨x, hx_mem, hw_x⟩ := hmem_T hw_T
      have hPL4_w := c2c_len3_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hx_mem hw_x
      have h256 : 256 * B.r₁ * B.r₂ ^ 7 < 27 * (B.P.p + 1) ^ 4 := by
        calc 256 * B.r₁ * B.r₂ ^ 7 ≤ 1024 * B.r₁ * B.r₂ ^ 7 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 16 * (32 * B.r₂ ^ 7) * (2 * B.r₁) := by ring
          _ < 16 * (32 * B.r₂ ^ 7) * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
          _ = 3 * 16 * (32 * w ^ 2 * B.r₂ ^ 7) := by ring
          _ < 3 * 16 * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4_w (by decide)
          _ = 27 * (2 * L.prod) ^ 4 := by ring
          _ ≤ 27 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h2PL 4)
      exact c2c_len3_close_of_r1_r27_wr2 B hSR h256 (mk_wr2 hw_r2)
    · -- Pair `w ∣ σ(r₂^2) ∧ w ∣ σ(s_rem^2)`
      have hw_lt : w < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw_s) D.hσs_lt
      have h256 : 256 * B.r₁ * B.r₂ ^ 7 < 27 * (B.P.p + 1) ^ 4 := by
        have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
        calc 256 * B.r₁ * B.r₂ ^ 7 = (128 * B.r₂ ^ 7) * (2 * B.r₁) := by ring
          _ < (128 * B.r₂ ^ 7) * (3 * w ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3w2 (by positivity)
          _ < (128 * B.r₂ ^ 7) * (3 * (2 * D.s_rem ^ 2) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (by positivity)
          _ = 3 * (512 * B.r₂ ^ 7 * D.s_rem ^ 4) := by ring
          _ < 3 * (9 * (B.P.p + 1) ^ 4) := Nat.mul_lt_mul_of_pos_left h512_s (by decide)
          _ = 27 * (B.P.p + 1) ^ 4 := by ring
      exact c2c_len3_close_of_r1_r27_wr2 B hSR h256 (mk_wr2 hw_r2)
  · -- Remaining pair: `w ∣ Tail ∧ w ∣ σ(s_rem^2)`!
    have hw2_Ts : w ^ 2 ∣ Tail * σ 1 (D.s_rem ^ 2) :=
      ((hw_p.coprime_iff_not_dvd.mpr hw_r2).pow_left 2).dvd_of_dvd_mul_left (by rwa [mul_assoc] at hw2_3)
    have hw_T : w ∣ Tail := prime_dvd_of_sq_dvd_mul_c2c hw_p (by rwa [mul_comm]) hw2_s
    have hw_s : w ∣ σ 1 (D.s_rem ^ 2) := prime_dvd_of_sq_dvd_mul_c2c hw_p hw2_Ts hw2_T
    obtain ⟨x, hx_mem, hw_x⟩ := hmem_T hw_T
    have hPL4_w := c2c_len3_dvd_Ltail_PL4_gt B hM hw_p hw_ne3 hw_notin hx_mem hw_x
    have hw_lt : w < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hw_s) D.hσs_lt
    have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hsq := Nat.pow_lt_pow_left hw_lt (by decide : 2 ≠ 0)
      have h2PLs : 2 * L.prod * D.s_rem ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) D.hh_le
      calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 = (32 * B.r₂ ^ 7) * (2 * B.r₁) ^ 2 := by ring
        _ < (32 * B.r₂ ^ 7) * (3 * w ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 9 * (32 * w ^ 2 * B.r₂ ^ 7) * w ^ 2 := by ring
        _ < 9 * (9 * L.prod ^ 4) * (2 * D.s_rem ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left hPL4_w (by decide)) hsq
        _ = 81 * 4 * (L.prod ^ 4 * D.s_rem ^ 4) := by ring
        _ ≤ 81 * 16 * (L.prod ^ 4 * D.s_rem ^ 4) := Nat.mul_le_mul_right _ (by decide)
        _ = 81 * (2 * L.prod * D.s_rem) ^ 4 := by ring
        _ ≤ 81 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left h2PLs 4)
    exact c2c_len3_close_of_r12_r27 B htw2 h128

/-- **[Unconditional Complete Closure of ALL `|L| ≥ 3` (Across Every Exit) — `43/72`]**:
Kills `|L| ≥ 3` before even dispatching on the exit prime `u`! -/
theorem c2c_close_len_ge3_43_72 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest)) :
    (radical n) ^ 72 < n ^ 43 := by
  set L := B.r₂ :: y₁ :: y₂ :: rest
  rcases B.htwin with htw1 | htw2 | htw3
  · exact c2c_tw1_len_ge3_close_43_72 B hM D htw1
  · have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
    have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
    have hPL4 : 32 * B.r₂ ^ 7 < 9 * L.prod ^ 4 := c2c_len3_PL4_gt B hM
    have h512_sv : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 < 9 * (B.P.p + 1) ^ 4 := by
      have hspos := D.hs_pos; have hvpos := D.hv_pos
      calc 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 = (16 * D.s_rem ^ 4 * D.v₁ ^ 8) * (32 * B.r₂ ^ 7) := by ring
        _ < (16 * D.s_rem ^ 4 * D.v₁ ^ 8) * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4 (by positivity)
        _ = 9 * (2 * L.prod * D.s_rem * D.v₁ ^ 2) ^ 4 := by ring
        _ ≤ 9 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left D.hh_le 4)
    have h512 : 512 * B.r₂ ^ 7 < 9 * (B.P.p + 1) ^ 4 := by
      have h1 : 1 ≤ D.s_rem ^ 4 * D.v₁ ^ 8 := Nat.mul_pos (pow_pos D.hs_pos 4) (pow_pos D.hv_pos 8)
      refine lt_of_le_of_lt ?_ h512_sv
      calc 512 * B.r₂ ^ 7 = (512 * B.r₂ ^ 7) * 1 := by ring
        _ ≤ (512 * B.r₂ ^ 7) * (D.s_rem ^ 4 * D.v₁ ^ 8) := Nat.mul_le_mul_left _ h1
        _ = 512 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.v₁ ^ 8 := by ring
    have hn4 : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8 < 144 * n ^ 4 := by
      have hn4' := Nat.pow_lt_pow_left D.hn_main (by decide : 4 ≠ 0)
      have hspos := D.hs_pos; have hwpos := D.hw_pos
      calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8
          = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.s_rem ^ 4 * D.w_rem ^ 8) * (32 * B.r₂ ^ 7) := by ring
        _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * D.s_rem ^ 4 * D.w_rem ^ 8) * (9 * L.prod ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hPL4 (by positivity)
        _ = 9 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * L.prod * D.s_rem * D.w_rem ^ 2) ^ 4 := by ring
        _ < 9 * (2 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left hn4' (by decide)
        _ = 144 * n ^ 4 := by ring
    have close_S4 : B.r₁ ∣ (L.tail.map (fun x ↦ σ 1 (x ^ 2))).prod → (radical n) ^ 72 < n ^ 43 := fun hS4 ↦ by
      obtain ⟨x, hx_mem, hr₁_x⟩ := B.r1_dvd_sigma_Ltail_mem hM hS4
      exact absurd (c2c_len3_S4_exfalso B hM D htw2 hx_mem hr₁_x) False.elim
    have close_S6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS6 ↦ by
      obtain ⟨_, _, _, _, hr3a, _, _⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have h512_s : 512 * B.r₂ ^ 7 * D.s_rem ^ 4 < 9 * (B.P.p + 1) ^ 4 := by
        refine lt_of_le_of_lt ?_ h512_sv
        exact Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 8)
      have hspos := D.hs_pos
      have hp57 : (512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * B.P.p ^ 57 <
          (9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56) * B.P.p ^ 56 := by
        have h14 := Nat.pow_lt_pow_left h512_s (by decide : 14 ≠ 0)
        have hr8 := Nat.pow_le_pow_left hr3a 8
        have hr49 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 49 ≠ 0)
        have h56 := Nat.pow_le_pow_left B.hp1_le 56
        refine Nat.lt_of_mul_lt_mul_left (a := B.r₂ ^ 98 * D.s_rem ^ 56) ?_
        calc (B.r₂ ^ 98 * D.s_rem ^ 56) * ((512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * B.P.p ^ 57)
            = 512 ^ 14 * 224 ^ 56 * B.r₂ ^ 98 * D.s_rem ^ 56 * (B.P.p ^ 8 * (5329 * B.P.p) ^ 49) := by ring
          _ < 512 ^ 14 * 224 ^ 56 * B.r₂ ^ 98 * D.s_rem ^ 56 * ((17 * D.s_rem ^ 7) ^ 8 * (7204 * B.r₂ ^ 2) ^ 49) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hr8 hr49 (by positivity)) (by positivity)
          _ = 17 ^ 8 * 7204 ^ 49 * 224 ^ 56 * (B.r₂ ^ 98 * D.s_rem ^ 56) * (512 * B.r₂ ^ 7 * D.s_rem ^ 4) ^ 14 := by ring
          _ < 17 ^ 8 * 7204 ^ 49 * 224 ^ 56 * (B.r₂ ^ 98 * D.s_rem ^ 56) * (9 * (B.P.p + 1) ^ 4) ^ 14 :=
              Nat.mul_lt_mul_of_pos_left h14 (by positivity)
          _ = (B.r₂ ^ 98 * D.s_rem ^ 56) * (9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * (224 * (B.P.p + 1)) ^ 56) := by ring
          _ ≤ (B.r₂ ^ 98 * D.s_rem ^ 56) * (9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * (225 * B.P.p) ^ 56) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h56)
          _ = (B.r₂ ^ 98 * D.s_rem ^ 56) * ((9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56) * B.P.p ^ 56) := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * B.P.p < 9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 56) ?_
          simpa only [show B.P.p * B.P.p ^ 56 = B.P.p ^ 57 by ring, mul_assoc] using hp57
        have hcoef : 9 ^ 14 * 17 ^ 8 * 7204 ^ 49 * 225 ^ 56 ≤ (512 ^ 14 * 5329 ^ 49 * 224 ^ 56) * 10 ^ 10 := by
          norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS7 ↦ by
      have hr1_lt : L.prod * B.r₁ < B.P.p := by
        have hle1 : B.r₁ ≤ σ 1 (D.v₁ ^ 2) := Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7
        have h1 : L.prod * B.r₁ ≤ L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by
          calc L.prod * B.r₁ ≤ L.prod * σ 1 (D.v₁ ^ 2) := Nat.mul_le_mul_left _ hle1
            _ ≤ (L.prod * σ 1 (D.v₁ ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = L.prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by ring
        exact lt_of_le_of_lt h1 D.hv_sigma_lt
      have h32 : 32 * B.r₁ ^ 4 * B.r₂ ^ 7 < 9 * B.P.p ^ 4 := by
        calc 32 * B.r₁ ^ 4 * B.r₂ ^ 7 = B.r₁ ^ 4 * (32 * B.r₂ ^ 7) := by ring
          _ < B.r₁ ^ 4 * (9 * L.prod ^ 4) := Nat.mul_lt_mul_of_pos_left hPL4 (by positivity)
          _ = 9 * (L.prod * B.r₁) ^ 4 := by ring
          _ < 9 * B.P.p ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hr1_lt (by decide)) (by decide)
      have h128 : 128 * B.r₁ ^ 2 * B.r₂ ^ 7 < 81 * (B.P.p + 1) ^ 4 := by
        have h4 : 4 * B.r₁ ^ 2 ≤ B.r₁ ^ 4 := by
          have : 4 ≤ B.r₁ ^ 2 := by have := B.hr1_17; nlinarith
          calc 4 * B.r₁ ^ 2 ≤ B.r₁ ^ 2 * B.r₁ ^ 2 := Nat.mul_le_mul_right _ this
            _ = B.r₁ ^ 4 := by ring
        calc 128 * B.r₁ ^ 2 * B.r₂ ^ 7 = 32 * (4 * B.r₁ ^ 2) * B.r₂ ^ 7 := by ring
          _ ≤ 32 * B.r₁ ^ 4 * B.r₂ ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 h4)
          _ < 9 * B.P.p ^ 4 := h32
          _ ≤ 81 * (B.P.p + 1) ^ 4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_succ _) 4)
      exact c2c_len3_close_of_r12_r27 B htw2 h128
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨_, hS4⟩ | ⟨hS3, hS5⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ |
      ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · -- `S1`: `r₁ ∣ k` ⇒ `5329 * r₁ * p < 7204 * r₂^2` ⇒ `(r₂^7 < p^4)^6` + `Tw2` ⇒ `p^25 < C * p^24`!
      have h3r1_k : 3 * B.r₁ ≤ B.k := by
        have hq73 := B.hq73; have hp224 := B.hp224
        have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
        have h3k : 3 ∣ B.k := ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right
          (B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3)
        exact Nat.le_of_dvd (by have := B.hk3; omega)
          (((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).mul_dvd_of_dvd_of_dvd h3k hS1)
      have hr1p_r22 : 5329 * B.r₁ * B.P.p < 7204 * B.r₂ ^ 2 := by
        have h1 : 3 * B.r₁ * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3r1_k
        have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
        have h3 : 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := by
          have : 3 * (5329 * B.r₁ * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
            calc 3 * (5329 * B.r₁ * B.P.p) = 5329 * (3 * B.r₁ * B.P.p) := by ring
              _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
              _ ≤ 5403 * B.q ^ 2 := h2
              _ = 3 * (1801 * B.q ^ 2) := by ring
          exact Nat.le_of_mul_le_mul_left this (by decide)
        have hq2 : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
          calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
            _ = 4 * B.r₂ ^ 2 := by ring
        calc 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := h3
          _ < 1801 * (4 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
          _ = 7204 * B.r₂ ^ 2 := by ring
      -- `5329 * r₁ * p < 7204 * r₂^2` + `r₁^3 ≥ q*r₂/4` ⇒ `r₂^7` gives `p^{28/3} > p^8`!
      -- Even simpler: `5329 * r₁ * p < 7204 * r₂^2` ⇒ `128 * r₁^2 * r₂^7`? No, cube `hr1p_r22`:
      -- `5329^3 * r₁^3 * p^3 < 7204^3 * r₂^6`, use `q*r₂ ≤ 4*r₁^3` ⇒ `5329^3 * q * p^3 < 4 * 7204^3 * r₂^5`!
      -- Square: `5329^6 * q^2 * p^6 < 16 * 7204^6 * r₂^10` ⇒ `5329^7 * p^7 < 16 * 1801 * 7204^6 * r₂^10`!
      -- Combine with `(512 * r₂^7 < 9 * (p+1)^4)^10` and `(...)^7`:
      -- `512^10 * 5329^49 * p^49 < 9^10 * (16*1801*7204^6)^7 * (p+1)^40` ⇒ `p^9 < C` (`p < 10^5`)!
      have hp7_r210 : 5329 ^ 7 * B.P.p ^ 7 < 16 * 1801 * 7204 ^ 6 * B.r₂ ^ 10 := by
        have h3 := Nat.pow_lt_pow_left hr1p_r22 (by decide : 3 ≠ 0)
        have hq_r25 : 5329 ^ 3 * B.q * B.P.p ^ 3 < 4 * 7204 ^ 3 * B.r₂ ^ 5 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.r₂) ?_
          calc 5329 ^ 3 * B.q * B.P.p ^ 3 * B.r₂ = 5329 ^ 3 * B.P.p ^ 3 * (B.q * B.r₂) := by ring
            _ ≤ 5329 ^ 3 * B.P.p ^ 3 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
            _ = 4 * (5329 * B.r₁ * B.P.p) ^ 3 := by ring
            _ < 4 * (7204 * B.r₂ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
            _ = 4 * 7204 ^ 3 * B.r₂ ^ 5 * B.r₂ := by ring
        have hsq := Nat.pow_lt_pow_left hq_r25 (by decide : 2 ≠ 0)
        calc 5329 ^ 7 * B.P.p ^ 7 = 5329 ^ 6 * B.P.p ^ 6 * (5329 * B.P.p) := by ring
          _ ≤ 5329 ^ 6 * B.P.p ^ 6 * (1801 * B.q ^ 2) := Nat.mul_le_mul_left _ B.hp_q2
          _ = 1801 * (5329 ^ 3 * B.q * B.P.p ^ 3) ^ 2 := by ring
          _ < 1801 * (4 * 7204 ^ 3 * B.r₂ ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 16 * 1801 * 7204 ^ 6 * B.r₂ ^ 10 := by ring
      have hp49 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 <
          (9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40) * B.P.p ^ 40 := by
        have h10 := Nat.pow_lt_pow_left h512 (by decide : 10 ≠ 0)
        have h7 := Nat.pow_lt_pow_left hp7_r210 (by decide : 7 ≠ 0)
        have h40 := Nat.pow_le_pow_left B.hp1_le 40
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 70) ?_
        calc (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 * B.r₂ ^ 70
            = 224 ^ 40 * ((5329 ^ 7 * B.P.p ^ 7) ^ 7 * (512 * B.r₂ ^ 7) ^ 10) := by ring
          _ < 224 ^ 40 * ((16 * 1801 * 7204 ^ 6 * B.r₂ ^ 10) ^ 7 * (9 * (B.P.p + 1) ^ 4) ^ 10) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 h10) (by decide)
          _ = 9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * (224 * (B.P.p + 1)) ^ 40 * B.r₂ ^ 70 := by ring
          _ ≤ 9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * (225 * B.P.p) ^ 40 * B.r₂ ^ 70 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h40)
          _ = (9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40) * B.P.p ^ 40 * B.r₂ ^ 70 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 9 <
            9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 40) ?_
          simpa only [show B.P.p ^ 9 * B.P.p ^ 40 = B.P.p ^ 49 by ring, mul_assoc] using hp49
        have hcoef : 9 ^ 10 * (16 * 1801 * 7204 ^ 6) ^ 7 * 225 ^ 40 ≤
            (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * (10 ^ 10) ^ 9 := by norm_num
        exact le_of_lt (lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _)
          (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `S2`: `54 * r₁ < K^4`, combine with `hn4` (`a=43, b=8, k=84`)!
      have hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
      have hn4_d : 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 < 144 * n ^ 4 := by
        have hsw : 1 ≤ D.s_rem ^ 4 * D.w_rem ^ 8 := Nat.mul_pos (pow_pos D.hs_pos 4) (pow_pos D.hw_pos 8)
        refine lt_of_le_of_lt ?_ hn4
        calc 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7
            = (32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * 1 := by ring
          _ ≤ _ * (D.s_rem ^ 4 * D.w_rem ^ 8) := Nat.mul_le_mul_left _ hsw
          _ = _ := by ring
      have hfinal : (32 ^ 2 * 54 ^ 21 * 17 * 5329 ^ 27) * B.P.p ^ 43 <
          (144 ^ 2 * 4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * n ^ 8 * (B.P.m / radical B.P.m) ^ 84 := by
        have h2 := Nat.pow_lt_pow_left hn4_d (by decide : 2 ≠ 0)
        have hK21 := Nat.pow_lt_pow_left hK4_r1 (by decide : 21 ≠ 0)
        have htw12 := Nat.pow_le_pow_left htw2 12
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 26 ≠ 0)
        have hq27 := Nat.pow_le_pow_left B.hp_q2 27
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) ?_
        calc (32 ^ 2 * 54 ^ 21 * 17 * 5329 ^ 27) * B.P.p ^ 43 * (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26)
            = 32 ^ 2 * 54 ^ 21 * 17 * B.P.p ^ 16 * B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26 * (5329 * B.P.p) ^ 27 := by ring
          _ ≤ 32 ^ 2 * 54 ^ 21 * 17 * B.P.p ^ 16 * B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26 * (1801 * B.q ^ 2) ^ 27 :=
              Nat.mul_le_mul_left _ hq27
          _ = 32 ^ 2 * 54 ^ 21 * 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 70 * B.r₁ ^ 37 * B.r₂ ^ 14 *
                (17 * (B.q * B.r₂) ^ 12) * B.q ^ 26 := by ring
          _ ≤ 32 ^ 2 * 54 ^ 21 * 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 70 * B.r₁ ^ 37 * B.r₂ ^ 14 *
                (B.r₁ * (4 * B.r₁ ^ 3) ^ 12) * B.q ^ 26 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw12))
          _ < 32 ^ 2 * 54 ^ 21 * 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 70 * B.r₁ ^ 37 * B.r₂ ^ 14 *
                (B.r₁ * (4 * B.r₁ ^ 3) ^ 12) * (2 * B.r₂) ^ 26 :=
              Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
          _ = (4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) *
                ((32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) ^ 2 * (54 * B.r₁) ^ 21) := by ring
          _ < (4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) *
                ((144 * n ^ 4) ^ 2 * ((B.P.m / radical B.P.m) ^ 4) ^ 21) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK21) (by positivity)
          _ = (144 ^ 2 * 4 ^ 12 * 2 ^ 26 * 1801 ^ 27) * n ^ 8 * (B.P.m / radical B.P.m) ^ 84 *
                (B.q ^ 54 * B.r₁ ^ 37 * B.r₂ ^ 26) := by ring
      exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 43) (b := 8) (k := 84)
        (by decide) (by decide) (by norm_num) hfinal
    · -- `S3_sq`: `q^5 < 2187 * r₂^4` ⇒ `c2c_tw1_len_ge3_close_43_72`!
      have hcop : Nat.Coprime B.q (B.r₁ ^ 2) := ((Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm).pow_right 2
      have hqr12 : 2 * B.q * B.r₁ ^ 2 < 3 * B.r₂ ^ 2 := by
        have hd := hcop.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3sq
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
        linarith
      have htw1' : B.q ^ 5 < 2187 * B.r₂ ^ 4 := by
        have h3 := Nat.pow_lt_pow_left hqr12 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw2 2
        refine Nat.lt_of_mul_lt_mul_left (a := 8 * B.r₂ ^ 2) ?_
        calc (8 * B.r₂ ^ 2) * B.q ^ 5 = 8 * B.q ^ 3 * (B.q * B.r₂) ^ 2 := by ring
          _ ≤ 8 * B.q ^ 3 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 16 * (2 * B.q * B.r₁ ^ 2) ^ 3 := by ring
          _ < 16 * (3 * B.r₂ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
          _ = 432 * B.r₂ ^ 6 := by ring
          _ ≤ (8 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by
              calc 432 * B.r₂ ^ 6 ≤ (8 * 2187) * B.r₂ ^ 6 := Nat.mul_le_mul_right _ (by decide)
                _ = (8 * B.r₂ ^ 2) * (2187 * B.r₂ ^ 4) := by ring
      exact c2c_tw1_len_ge3_close_43_72 B hM D htw1'
    · exact close_S4 (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS4sq)
    · -- Core 5: `S5_sq`: `r₁^2 < 2 * w_rem^2` ⇒ `p^8 * q^8 * r₁^16 * r₂^7 < 72 * n^4` ⇒ `h72^6` (`a = 125, b = 24`)!
      have hw2 : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
      have h72 : B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 16 * B.r₂ ^ 7 < 72 * n ^ 4 := by
        have h4 := Nat.pow_lt_pow_left hw2 (by decide : 4 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
        calc 2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 16 * B.r₂ ^ 7)
            = 2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (B.r₁ ^ 2) ^ 4 := by ring
          _ < 2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * D.w_rem ^ 2) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ ≤ (2 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7) * (2 * D.w_rem ^ 2) ^ 4) * D.s_rem ^ 4 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 4)
          _ = 32 * B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 7 * D.s_rem ^ 4 * D.w_rem ^ 8 := by ring
          _ < 144 * n ^ 4 := hn4
          _ = 2 * (72 * n ^ 4) := by ring
      have hfinal : 5329 ^ 77 * B.P.p ^ 125 < (72 ^ 6 * 4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * n ^ 24 := by
        have h6 := Nat.pow_lt_pow_left h72 (by decide : 6 ≠ 0)
        have htw32 := Nat.pow_le_pow_left htw2 32
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 74 ≠ 0)
        have hq77 := Nat.pow_le_pow_left B.hp_q2 77
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) ?_
        calc 5329 ^ 77 * B.P.p ^ 125 * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74)
            = B.P.p ^ 48 * B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74 * (5329 * B.P.p) ^ 77 := by ring
          _ ≤ B.P.p ^ 48 * B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74 * (1801 * B.q ^ 2) ^ 77 :=
              Nat.mul_le_mul_left _ hq77
          _ = 1801 ^ 77 * B.P.p ^ 48 * B.q ^ 202 * B.r₁ ^ 96 * B.r₂ ^ 42 * ((B.q * B.r₂) ^ 32 * B.q ^ 74) := by ring
          _ < 1801 ^ 77 * B.P.p ^ 48 * B.q ^ 202 * B.r₁ ^ 96 * B.r₂ ^ 42 * ((4 * B.r₁ ^ 3) ^ 32 * (2 * B.r₂) ^ 74) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw32 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) *
                (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 16 * B.r₂ ^ 7) ^ 6 := by ring
          _ < (4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) * (72 * n ^ 4) ^ 6 :=
              Nat.mul_lt_mul_of_pos_left h6 (by positivity)
          _ = (72 ^ 6 * 4 ^ 32 * 2 ^ 74 * 1801 ^ 77) * n ^ 24 * (B.q ^ 154 * B.r₁ ^ 96 * B.r₂ ^ 74) := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 125) (b := 24) (by decide) (by norm_num) hfinal
    · exact close_S6 (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS6sq)
    · exact close_S4 hS4
    · -- **`S3 + S5` (`r₁ ∣ r₂^2+r₂+1 ∧ r₁ ∣ σ(w_rem^2)`)**: split `SR1 / SR2 / QR2`, then chase `w^2 ∣ P.index`!
      have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
      have hqr1 : B.q * B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 := hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3
      have hsr := c2_reciprocal_super_rigidity B.hq_p.pos B.hc1 B.hr₁_p.pos B.hr₁_lt_r₂
        B.ha1_eq B.hsign hqr1
      have hr1_quad : 289 * (B.r₁ ^ 2 + B.r₁ + 1) ≤ 307 * B.r₁ ^ 2 := by nlinarith only [B.hr1_17]
      rcases hsr with hSR1 | ⟨hSR2, _⟩ | hQR2
      · have hSR1' : 289 ^ 3 * B.q ^ 3 ≤ 27 * 307 ^ 3 * B.r₁ ^ 4 := by
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₁ ^ 2 ≤ _ * B.r₁ ^ 2) (pow_pos hr1pos 2)
          calc 289 ^ 3 * B.q ^ 3 * B.r₁ ^ 2 = 289 ^ 3 * (B.q ^ 3 * B.r₁ ^ 2) := by ring
            _ ≤ 289 ^ 3 * (27 * (B.r₁ ^ 2 + B.r₁ + 1) ^ 3) := Nat.mul_le_mul_left _ hSR1
            _ = 27 * (289 * (B.r₁ ^ 2 + B.r₁ + 1)) ^ 3 := by ring
            _ ≤ 27 * (307 * B.r₁ ^ 2) ^ 3 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hr1_quad 3)
            _ = 27 * 307 ^ 3 * B.r₁ ^ 4 * B.r₁ ^ 2 := by ring
        exact c2c_len3_S3_S5_w_chase B hM D htw2 (Or.inl hSR1') hS3 hS5 hPL4 h512_sv h512 hn4
      · have hSR2' : B.r₁ ^ 2 * B.q ^ 3 ≤ 48 * B.r₂ ^ 4 :=
          le_trans (Nat.mul_le_mul_right _ (by omega : B.r₁ ^ 2 ≤ B.r₁ ^ 2 + B.r₁ + 1)) hSR2
        have hq7_r1 : B.q ^ 7 ≤ 12288 * B.r₁ ^ 10 := by
          have h4 := Nat.pow_le_pow_left htw2 4
          refine Nat.le_of_mul_le_mul_right (?_ : _ * (B.r₁ ^ 2 * B.r₂ ^ 4) ≤ _ * (B.r₁ ^ 2 * B.r₂ ^ 4))
            (by positivity)
          calc B.q ^ 7 * (B.r₁ ^ 2 * B.r₂ ^ 4) = (B.r₁ ^ 2 * B.q ^ 3) * (B.q * B.r₂) ^ 4 := by ring
            _ ≤ (48 * B.r₂ ^ 4) * (4 * B.r₁ ^ 3) ^ 4 := Nat.mul_le_mul hSR2' h4
            _ = 12288 * B.r₁ ^ 10 * (B.r₁ ^ 2 * B.r₂ ^ 4) := by ring
        have hq11_r2 : B.q ^ 11 ≤ 1769472 * B.r₂ ^ 10 := by
          have h2 := Nat.pow_le_pow_left htw2 2
          have h3 := Nat.pow_le_pow_left hSR2' 3
          refine Nat.le_of_mul_le_mul_right (?_ : _ * (B.r₁ ^ 6 * B.r₂ ^ 2) ≤ _ * (B.r₁ ^ 6 * B.r₂ ^ 2))
            (by positivity)
          calc B.q ^ 11 * (B.r₁ ^ 6 * B.r₂ ^ 2) = (B.q * B.r₂) ^ 2 * (B.r₁ ^ 2 * B.q ^ 3) ^ 3 := by ring
            _ ≤ (4 * B.r₁ ^ 3) ^ 2 * (48 * B.r₂ ^ 4) ^ 3 := Nat.mul_le_mul h2 h3
            _ = 1769472 * B.r₂ ^ 10 * (B.r₁ ^ 6 * B.r₂ ^ 2) := by ring
        exact c2c_len3_S3_S5_w_chase B hM D htw2 (Or.inr ⟨hq7_r1, hq11_r2⟩) hS3 hS5 hPL4 h512_sv h512 hn4
      · -- `QR2`: `q^2 * r₁ ≤ 4 * r₂^2` + `Tw2` ⇒ `q^7 ≤ 256 * r₂^5` ⇒ `P.p ≤ 10 ^ 10`!
        have hq7 : B.q ^ 7 ≤ 256 * B.r₂ ^ 5 := by
          have h3 := Nat.pow_le_pow_left hQR2 3
          refine Nat.le_of_mul_le_mul_right (?_ : _ * B.r₂ ≤ _ * B.r₂) hr2pos
          calc B.q ^ 7 * B.r₂ = B.q ^ 6 * (B.q * B.r₂) := by ring
            _ ≤ B.q ^ 6 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
            _ = 4 * (B.q ^ 2 * B.r₁) ^ 3 := by ring
            _ ≤ 4 * (4 * B.r₂ ^ 2) ^ 3 := Nat.mul_le_mul_left 4 h3
            _ = 256 * B.r₂ ^ 5 * B.r₂ := by ring
        have hp49 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 <
            (9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40) * B.P.p ^ 40 := by
          have h10 := Nat.pow_lt_pow_left h512 (by decide : 10 ≠ 0)
          have h14 := Nat.pow_le_pow_left hq7 14
          have h49 := Nat.pow_le_pow_left B.hp_q2 49
          have h40 := Nat.pow_le_pow_left B.hp1_le 40
          refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 70) ?_
          calc (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 49 * B.r₂ ^ 70
              = 512 ^ 10 * 224 ^ 40 * (5329 * B.P.p) ^ 49 * B.r₂ ^ 70 := by ring
            _ ≤ 512 ^ 10 * 224 ^ 40 * (1801 * B.q ^ 2) ^ 49 * B.r₂ ^ 70 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h49)
            _ = 1801 ^ 49 * 224 ^ 40 * ((B.q ^ 7) ^ 14 * (512 * B.r₂ ^ 7) ^ 10) := by ring
            _ < 1801 ^ 49 * 224 ^ 40 * ((256 * B.r₂ ^ 5) ^ 14 * (9 * (B.P.p + 1) ^ 4) ^ 10) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt h14 h10 (by positivity)) (by decide)
            _ = 9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * (224 * (B.P.p + 1)) ^ 40 * B.r₂ ^ 70 := by ring
            _ ≤ 9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * (225 * B.P.p) ^ 40 * B.r₂ ^ 70 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h40)
            _ = (9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40) * B.P.p ^ 40 * B.r₂ ^ 70 := by ring
        have hp_le : B.P.p ≤ 10 ^ 10 := by
          have h1 : (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * B.P.p ^ 9 <
              9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40 := by
            refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 40) ?_
            simpa only [show B.P.p ^ 9 * B.P.p ^ 40 = B.P.p ^ 49 by ring, mul_assoc] using hp49
          have hcoef : 9 ^ 10 * 256 ^ 14 * 1801 ^ 49 * 225 ^ 40 ≤
              (512 ^ 10 * 5329 ^ 49 * 224 ^ 40) * (10 ^ 10) ^ 9 := by norm_num
          exact le_of_lt (lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _)
            (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
        exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · exact close_S6 hS6
    · exact close_S7 hS7
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S6 hS6
    · exact close_S7 hS7
    · exact close_S7 hS7
  · exact c2c_tw3_len_ge2_close_43_72 B hM (by simp [L]) htw3

/-- Legacy `49/82` wrapper for `|L| ≥ 3` closure. -/
theorem c2c_close_len_ge3_49_82 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_len_ge3_43_72 B hM D)

/-! #### Exit 7b (`|L| = 2`, `L = [r₂, t]`) Complete Closure -/

/-- Exact `d_B` formula for any squarefree prime set `S₀` with `∀ x ∈ S₀, ¬ (x^2 ∣ h)`:
`(∏ S₀)^2 / gcd(h, (∏ S₀)^2) = (∏ S₀.filter (· ∣ h)) * (∏ S₀.filter (¬ · ∣ h))^2`. -/
theorem dB_eq_of_S0_split {h : ℕ} (S₀ : Finset ℕ)
    (hS₀ : ∀ x ∈ S₀, x.Prime ∧ ¬ (x ^ 2 ∣ h)) :
    let B₀ := ∏ x ∈ S₀, x
    let S_h := S₀.filter (· ∣ h)
    let S_nh := S₀.filter (fun x ↦ ¬ (x ∣ h))
    B₀ ^ 2 / Nat.gcd h (B₀ ^ 2) = (∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) ^ 2 := by
  classical
  intro B₀ S_h S_nh
  have hB₀_sp : B₀ = (∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) :=
    (Finset.prod_filter_mul_prod_filter_not S₀ (· ∣ h) id).symm
  have hSh_pos : 0 < ∏ x ∈ S_h, x := Finset.prod_pos fun x hx ↦ (hS₀ x (Finset.mem_filter.mp hx).1).1.pos
  have hSh_dvd_h : (∏ x ∈ S_h, x) ∣ h :=
    finset_prod_dvd_of_primes_c2c fun x hx ↦ ⟨(hS₀ x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hSh_dvd_B2 : (∏ x ∈ S_h, x) ∣ B₀ ^ 2 := by
    rw [hB₀_sp, mul_pow, sq]; exact ⟨(∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) ^ 2, by ring⟩
  have hgcd_eq : Nat.gcd h (B₀ ^ 2) = ∏ x ∈ S_h, x := by
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hSh_dvd_h hSh_dvd_B2)
    set g := Nat.gcd h (B₀ ^ 2)
    have hg_dvd_h : g ∣ h := Nat.gcd_dvd_left h (B₀ ^ 2)
    have hg_dvd_B2 : g ∣ (∏ x ∈ S_nh, x) ^ 2 * ((∏ x ∈ S_h, x) ^ 2) := by
      have : (∏ x ∈ S_nh, x) ^ 2 * (∏ x ∈ S_h, x) ^ 2 = B₀ ^ 2 := by rw [hB₀_sp]; ring
      rw [this]; exact Nat.gcd_dvd_right h (B₀ ^ 2)
    have hcop_g_Snh : Nat.Coprime g ((∏ x ∈ S_nh, x) ^ 2) :=
      (Nat.Coprime.prod_right fun x hx ↦
        have hx' : x ∈ S₀ ∧ ¬ (x ∣ h) := Finset.mem_filter.mp (show x ∈ S₀.filter (fun y ↦ ¬ (y ∣ h)) from hx)
        (((hS₀ x hx'.1).1.coprime_iff_not_dvd.mpr
          (fun hxg ↦ hx'.2 (dvd_trans hxg hg_dvd_h))).symm)).pow_right 2
    have hg_dvd_Sh2 : g ∣ (∏ x ∈ S_h, x) ^ 2 * 1 := by
      simpa only [mul_one] using hcop_g_Snh.dvd_of_dvd_mul_left hg_dvd_B2
    have hstrip := strip_finset_c2c (h := g) (S := S_h) 1
      (fun x hx ↦ ⟨(hS₀ x (Finset.mem_filter.mp hx).1).1,
        fun hsq ↦ (hS₀ x (Finset.mem_filter.mp hx).1).2 (dvd_trans hsq hg_dvd_h)⟩) hg_dvd_Sh2
    simpa only [mul_one] using hstrip
  rw [hgcd_eq, hB₀_sp, mul_pow, show (∏ x ∈ S_h, x) ^ 2 * (∏ x ∈ S_nh, x) ^ 2 =
      (∏ x ∈ S_h, x) * ((∏ x ∈ S_h, x) * (∏ x ∈ S_nh, x) ^ 2) by ring,
    Nat.mul_div_cancel_left _ hSh_pos]

private theorem c2c_exit7b_len2_tw2_S4S5 {n t j₀ : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_val : t ∈ B.P.m.primeFactors ∧ t ≠ 3 ∧ B.P.m.factorization t = 1 ∧
      t ∣ B.P.s * B.P.v ^ 2 ∧ ¬ (t ^ 2 ∣ B.P.s * B.P.v ^ 2))
    (ht_p : t.Prime) (ht_odd : Odd t) (ht_mod3 : t % 3 = 1) (ht7 : 7 ≤ t)
    (hj₀_eq : t ^ 2 + t + 1 = j₀ * B.r₂) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1)
    (hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n)
    (h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1)
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hS4 : B.r₁ ∣ t ^ 2 + t + 1) (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  have h2r1r2_3t2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
    have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
    linarith
  have hRes : B.P.p ^ 2 * B.r₁ ^ 4 < 108 * t ^ 7 := by
    obtain ⟨j₁, hj₁_raw⟩ := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
    have hj₁_eq : t ^ 2 + t + 1 = j₁ * (B.r₁ * B.r₂) := by rw [hj₁_raw, mul_comm]
    have hj₁1 : 1 ≤ j₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj₁_eq; omega
    have ht_p1 : t ∣ B.P.p + 1 := by
      rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right ht_val.2.2.2.1 2
    exact c2c_7b2_S4_resultant B.hq_p B.hq_odd B.hr₁_odd B.hr₂_odd B.hq73 ht7 B.hr₁_lt_r₂ B.hk3 hj₁1
      B.hk_eq ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ B.hq_r2 (by rw [hj₁_eq]; ring) ht_r2 ht_p1
  have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_le_wrem : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  let S₀ : Finset ℕ := {B.q, B.r₁, B.r₂, t, w}
  have ht_ne_r2 : t ≠ B.r₂ := by have hnd := hM.hnodup; simp only [List.nodup_cons, List.mem_singleton] at hnd; exact Ne.symm hnd.1
  have hS₀_ok : ∀ x ∈ S₀, x ∈ B.P.m.primeFactors ∧ B.P.m.factorization x = 1 ∧ ¬ (x ^ 2 ∣ B.P.s * B.P.v ^ 2) := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨B.hq_mem, B.he1, fun h ↦ B.hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₁_mem, B.hf₁1, fun h ↦ B.hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₂_mem, B.hf₂1, B.hr₂_sq_nh⟩
    · exact ⟨ht_val.1, ht_val.2.2.1, ht_val.2.2.2.2⟩
    · exact ⟨hw_pf.1, hw_pf.2.2.2.1, fun h ↦ hw_pf.2.2.2.2 (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hSh_eq : S₀.filter (· ∣ B.P.s * B.P.v ^ 2) = {B.r₂, t} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact absurd hxh B.hq_nh
      · exact absurd hxh B.hr₁_nh
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hxh hw_pf.2.2.2.2
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), B.hr₂_h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ht_val.2.2.2.1⟩
  have hSnh_eq : S₀.filter (fun x ↦ ¬ (x ∣ B.P.s * B.P.v ^ 2)) = {B.q, B.r₁, w} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd B.hr₂_h hxh
      · exact absurd ht_val.2.2.2.1 hxh
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, B.hq_nh⟩
      · exact ⟨Or.inr (Or.inl rfl), B.hr₁_nh⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hw_pf.2.2.2.2⟩
  have hSh_prod : ∏ y ∈ S₀.filter (· ∣ B.P.s * B.P.v ^ 2), y = B.r₂ * t := by
    rw [hSh_eq, Finset.prod_pair ht_ne_r2.symm]
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (B.P.s * B.P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * w ^ 2 := by
    have hd := dB_eq_of_S0_split (h := B.P.s * B.P.v ^ 2) S₀
      (fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hS₀_ok x hx).1, (hS₀_ok x hx).2.2⟩)
    dsimp only at hd
    rw [hd, hSh_prod, hSnh_eq,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨B.hr₁_neq.symm, hw_pf.2.1.symm⟩),
      Finset.prod_pair hw_pf.2.2.1.symm]
    ring
  have hx_r1_or_w : ∀ x ∈ insert B.P.p S₀, x = w ∨ B.r₁ ≤ x := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx]
    · right
      have : B.r₁ < B.r₂ := B.hr₁_lt_r₂
      have h2r2 : 2 * B.r₂ ≤ B.P.p + 1 := le_trans (Nat.le_mul_of_pos_right _ htpos) h2r2t_le
      omega
    · right
      by_contra hlt
      have hqr1 : B.q < B.r₁ := by omega
      have hqr2 : B.q < B.r₂ := lt_trans hqr1 B.hr₁_lt_r₂
      have h2q2 : 2 * B.q ^ 2 < 3 * t ^ 2 := by
        have : B.q ^ 2 < B.r₁ * B.r₂ := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.r₁ * B.r₂ := Nat.mul_lt_mul_of_lt_of_lt hqr1 hqr2
        linarith
      have hsq := Nat.pow_le_pow_left h2r2t_le 2
      have hcontra : (8 * 5329 ^ 2 * 224 ^ 2) * B.P.p ^ 2 < (3 * 1801 ^ 2 * 225 ^ 2) * B.P.p ^ 2 := by
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have h2 := Nat.pow_le_pow_left B.hp1_le 2
        calc (8 * 5329 ^ 2 * 224 ^ 2) * B.P.p ^ 2 = 8 * 224 ^ 2 * (5329 * B.P.p) ^ 2 := by ring
          _ ≤ 8 * 224 ^ 2 * (1801 * B.q ^ 2) ^ 2 := Nat.mul_le_mul_left _ hq2
          _ = 1801 ^ 2 * 224 ^ 2 * (4 * B.q ^ 2 * (2 * B.q ^ 2)) := by ring
          _ < 1801 ^ 2 * 224 ^ 2 * (4 * B.r₂ ^ 2 * (3 * t ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqr2 (by decide)) (by decide)) h2q2) (by decide)
          _ = 3 * 1801 ^ 2 * 224 ^ 2 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 3 * 1801 ^ 2 * 224 ^ 2 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = 3 * 1801 ^ 2 * (224 * (B.P.p + 1)) ^ 2 := by ring
          _ ≤ 3 * 1801 ^ 2 * (225 * B.P.p) ^ 2 := Nat.mul_le_mul_left _ h2
          _ = (3 * 1801 ^ 2 * 225 ^ 2) * B.P.p ^ 2 := by ring
      have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
    · exact Or.inr le_rfl
    · exact Or.inr (le_of_lt B.hr₁_lt_r₂)
    · right
      have hcop3_r1 : Nat.Coprime 3 B.r₁ := (Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)
      have hcop3_r2 : Nat.Coprime 3 B.r₂ := (Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)
      have h2r1r2_t2 : 2 * (B.r₁ * B.r₂) < t ^ 2 :=
        two_mul_lt_sq_of_mod3_c2c ht_p ht_odd ht_mod3
          (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩) (hcop3_r1.mul_right hcop3_r2)
      have hr12_lt : B.r₁ ^ 2 < t ^ 2 := by
        have : B.r₁ ^ 2 < B.r₁ * B.r₂ := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left B.hr₁_lt_r₂ hr1pos
        omega
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le t) hr12_lt)
    · exact Or.inl rfl
  obtain ⟨x, hx_mem, z, hz_mem, _, h3way⟩ :=
    master_unitary_v1_escape_3way B.hodd B.hperf B.P B.hα1 S₀ hS₀_ok
  have h2r1_3x2 : 2 * B.r₁ < 3 * x ^ 2 := by
    rcases hx_r1_or_w x hx_mem with rfl | hle
    · exact h2r1_3w2
    · have hx_pos : 0 < x := lt_of_lt_of_le hr1pos hle
      have h1 : B.r₁ ≤ x ^ 2 := le_trans hle (by rw [sq]; exact Nat.le_mul_of_pos_left x hx_pos)
      omega
  rcases h3way with ⟨_, hK4_x⟩ | ⟨_, _, _, hxz, h2S0hz, _⟩ | ⟨_, _, hxz, hbound⟩
  · -- **Escape 1 (`54 * x < K^4`)**: `1944 * r₁ < K^8` ⇒ `(a = 63, b = 12, k = 112)`!
    have hK8_r1 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_x (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
          _ < 54 ^ 2 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
          _ = 3 * (54 * x) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have h2_73 : 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3 < 108 * n ^ 2 := by
      have h2 := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
      have hw2 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
      have hw4 : w ^ 4 ≤ D.w_rem ^ 4 := Nat.pow_le_pow_left hw_le_wrem 4
      calc 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3
          = (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2) * (2 * B.r₁ * B.r₂) * (2 * B.r₁) ^ 2 := by ring
        _ < (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2) * (3 * t ^ 2) * (3 * w ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h2r1r2_3t2 (by positivity)) hw2
        _ = 27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2) * w ^ 4 := by ring
        _ ≤ 27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2) * D.w_rem ^ 4 :=
            Nat.mul_le_mul_left _ hw4
        _ ≤ (27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2) * D.w_rem ^ 4) * D.s_rem ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 2)
        _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
        _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by decide)
        _ = 108 * n ^ 2 := by ring
    have hfinal : (8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * 5329 ^ 39) * B.P.p ^ 63 <
        (108 ^ 6 * 4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * n ^ 12 * (B.P.m / radical B.P.m) ^ 112 := by
      have h6 := Nat.pow_lt_pow_left h2_73 (by decide : 6 ≠ 0)
      have hK14 := Nat.pow_lt_pow_left hK8_r1 (by decide : 14 ≠ 0)
      have htw18 := Nat.pow_le_pow_left htw2 18
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 36 ≠ 0)
      have hq39 := Nat.pow_le_pow_left B.hp_q2 39
      have hr1_2 : 17 ^ 2 ≤ B.r₁ ^ 2 := Nat.pow_le_pow_left B.hr1_17 2
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) ?_
      calc (8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * 5329 ^ 39) * B.P.p ^ 63 * (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36)
          = 8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36 * (5329 * B.P.p) ^ 39 := by ring
        _ ≤ 8 ^ 6 * 1944 ^ 14 * 17 ^ 2 * B.P.p ^ 24 * B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36 * (1801 * B.q ^ 2) ^ 39 :=
            Nat.mul_le_mul_left _ hq39
        _ = 8 ^ 6 * 1944 ^ 14 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 18 *
              (17 ^ 2 * (B.q * B.r₂) ^ 18) * B.q ^ 36 := by ring
        _ ≤ 8 ^ 6 * 1944 ^ 14 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 18 *
              (B.r₁ ^ 2 * (4 * B.r₁ ^ 3) ^ 18) * B.q ^ 36 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr1_2 htw18))
        _ < 8 ^ 6 * 1944 ^ 14 * 1801 ^ 39 * B.P.p ^ 24 * B.q ^ 102 * B.r₁ ^ 56 * B.r₂ ^ 18 *
              (B.r₁ ^ 2 * (4 * B.r₁ ^ 3) ^ 18) * (2 * B.r₂) ^ 36 :=
            Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
        _ = (4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) *
              ((8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3) ^ 6 * (1944 * B.r₁) ^ 14) := by ring
        _ < (4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) *
              ((108 * n ^ 2) ^ 6 * ((B.P.m / radical B.P.m) ^ 8) ^ 14) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK14) (by positivity)
        _ = (108 ^ 6 * 4 ^ 18 * 2 ^ 36 * 1801 ^ 39) * n ^ 12 * (B.P.m / radical B.P.m) ^ 112 *
              (B.q ^ 78 * B.r₁ ^ 56 * B.r₂ ^ 36) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 63) (b := 12) (k := 112)
      (by decide) (by decide) (by norm_num) hfinal
  · -- **Escape 2 (`z ∣ h`, `2 * r₂ * t * z ≤ p + 1`)**: `8 * r₁ < 27 * z^4` + `hRes` ⇒ `P.p ≤ 10 ^ 10`!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    have h8r1_27z4 : 8 * B.r₁ < 27 * z ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
      calc 8 * B.r₁ = 4 * (2 * B.r₁) := by ring
        _ < 4 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
        _ = 3 * (2 * x) ^ 2 := by ring
        _ < 3 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * z ^ 4 := by ring
    rw [hSh_prod] at h2S0hz
    have h28 : (2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28 <
        (108 ^ 4 * 27 ^ 7) * (B.P.p + 1) ^ 28 := by
      have hm28 := Nat.pow_le_pow_left h2S0hz 28
      have hR4 := Nat.pow_lt_pow_left hRes (by decide : 4 ≠ 0)
      have hz7 := Nat.pow_lt_pow_left h8r1_27z4 (by decide : 7 ≠ 0)
      calc (2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28
          = 2 ^ 28 * B.r₂ ^ 28 * ((B.P.p ^ 2 * B.r₁ ^ 4) ^ 4 * (8 * B.r₁) ^ 7) := by ring
        _ < 2 ^ 28 * B.r₂ ^ 28 * ((108 * t ^ 7) ^ 4 * (27 * z ^ 4) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hR4 hz7) (by positivity)
        _ = (108 ^ 4 * 27 ^ 7) * (2 * (B.r₂ * t) * z) ^ 28 := by ring
        _ ≤ (108 ^ 4 * 27 ^ 7) * (B.P.p + 1) ^ 28 := Nat.mul_le_mul_left _ hm28
    have hp58 : ((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * B.P.p ^ 58 <
        ((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56) * B.P.p ^ 56 := by
      have h2 := Nat.pow_lt_pow_left h28 (by decide : 2 ≠ 0)
      have htw15 := Nat.pow_le_pow_left htw2 15
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      have hr35 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 35 ≠ 0)
      have h56 := Nat.pow_le_pow_left B.hp1_le 56
      have h1le : 1 ≤ B.q * B.r₁ * B.r₂ := Nat.mul_pos (Nat.mul_pos hqpos hr1pos) hr2pos
      refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) ?_
      calc (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              (((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * B.P.p ^ 58)
          = (2 ^ 28 * 8 ^ 7) ^ 2 * 224 ^ 56 * B.P.p ^ 16 * B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71 *
              ((5329 * B.P.p) ^ 7 * (5329 * B.P.p) ^ 35) := by ring
        _ < (2 ^ 28 * 8 ^ 7) ^ 2 * 224 ^ 56 * B.P.p ^ 16 * B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71 *
              ((1801 * B.q ^ 2) ^ 7 * (7204 * B.r₂ ^ 2) ^ 35) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq7 hr35 (by positivity)) (by positivity)
        _ = 1801 ^ 7 * 7204 ^ 35 * 224 ^ 56 * B.q ^ 14 * B.r₂ ^ 70 *
              (1 * (B.q * B.r₂) ^ 15) * ((2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28) ^ 2 := by ring
        _ ≤ 1801 ^ 7 * 7204 ^ 35 * 224 ^ 56 * B.q ^ 14 * B.r₂ ^ 70 *
              ((B.q * B.r₁ * B.r₂) * (4 * B.r₁ ^ 3) ^ 15) *
              ((2 ^ 28 * 8 ^ 7) * B.P.p ^ 8 * B.r₁ ^ 23 * B.r₂ ^ 28) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1le htw15))
        _ < 1801 ^ 7 * 7204 ^ 35 * 224 ^ 56 * B.q ^ 14 * B.r₂ ^ 70 *
              ((B.q * B.r₁ * B.r₂) * (4 * B.r₁ ^ 3) ^ 15) *
              ((108 ^ 4 * 27 ^ 7) * (B.P.p + 1) ^ 28) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              ((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * (224 * (B.P.p + 1)) ^ 56) := by ring
        _ ≤ (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              ((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * (225 * B.P.p) ^ 56) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h56)
        _ = (B.q ^ 15 * B.r₁ ^ 46 * B.r₂ ^ 71) *
              (((108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56) * B.P.p ^ 56) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * B.P.p ^ 2 <
          (108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 56) ?_
        simpa only [show B.P.p ^ 2 * B.P.p ^ 56 = B.P.p ^ 58 by ring, mul_assoc] using hp58
      have hcoef : (108 ^ 4 * 27 ^ 7) ^ 2 * 4 ^ 15 * 1801 ^ 7 * 7204 ^ 35 * 225 ^ 56 ≤
          ((2 ^ 28 * 8 ^ 7) ^ 2 * 5329 ^ 42 * 224 ^ 56) * (10 ^ 10) ^ 2 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- **Escape 3 (`z ∤ h`)**: `P.p ^ 2 * d_B * z ^ 2 < 2 * n`, unified `(w^2 * z^2)^2 > (32/243) * r₁^3` ⇒ `(a = 72, b = 14)`!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    have hw2z2_sq : 32 * B.r₁ ^ 3 < 243 * (w ^ 2 * z ^ 2) ^ 2 := by
      rcases hx_r1_or_w x hx_mem with hx_eq | hle
      · rw [hx_eq] at h2x_3z2
        have hwpos := hw_p.pos
        have h3 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 3 ≠ 0)
        have h2 := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
        calc 32 * B.r₁ ^ 3 = 4 * (2 * B.r₁) ^ 3 := by ring
          _ < 4 * (3 * w ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
          _ = 27 * w ^ 4 * (2 * w) ^ 2 := by ring
          _ < 27 * w ^ 4 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = 243 * (w ^ 2 * z ^ 2) ^ 2 := by ring
      · have h2r1_3z2 : 2 * B.r₁ < 3 * z ^ 2 := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) h2x_3z2
        have h2a := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 2 ≠ 0)
        have h2b := Nat.pow_lt_pow_left h2r1_3z2 (by decide : 2 ≠ 0)
        calc 32 * B.r₁ ^ 3 ≤ 48 * B.r₁ ^ 4 :=
              Nat.mul_le_mul (show 32 ≤ 48 by decide) (Nat.pow_le_pow_right hr1pos (by decide))
          _ = 3 * ((2 * B.r₁) ^ 2 * (2 * B.r₁) ^ 2) := by ring
          _ < 3 * ((3 * w ^ 2) ^ 2 * (3 * z ^ 2) ^ 2) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2a h2b) (by decide)
          _ = 243 * (w ^ 2 * z ^ 2) ^ 2 := by ring
    have hmain_z : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * (w ^ 2 * z ^ 2) < 2 * n := by
      rw [hdB_val] at hbound; simpa only [mul_assoc] using hbound
    have h14 : 32 ^ 7 * B.P.p ^ 32 * B.q ^ 28 * B.r₁ ^ 57 * B.r₂ ^ 14 < (2 ^ 14 * 108 ^ 2 * 243 ^ 7) * n ^ 14 := by
      have hm14 := Nat.pow_lt_pow_left hmain_z (by decide : 14 ≠ 0)
      have hRes2 := Nat.pow_lt_pow_left hRes (by decide : 2 ≠ 0)
      have hwz7 := Nat.pow_lt_pow_left hw2z2_sq (by decide : 7 ≠ 0)
      calc 32 ^ 7 * B.P.p ^ 32 * B.q ^ 28 * B.r₁ ^ 57 * B.r₂ ^ 14
          = B.P.p ^ 28 * B.q ^ 28 * B.r₁ ^ 28 * B.r₂ ^ 14 *
              ((B.P.p ^ 2 * B.r₁ ^ 4) ^ 2 * (32 * B.r₁ ^ 3) ^ 7) := by ring
        _ < B.P.p ^ 28 * B.q ^ 28 * B.r₁ ^ 28 * B.r₂ ^ 14 *
              ((108 * t ^ 7) ^ 2 * (243 * (w ^ 2 * z ^ 2) ^ 2) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hRes2 hwz7) (by positivity)
        _ = (108 ^ 2 * 243 ^ 7) * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * (w ^ 2 * z ^ 2)) ^ 14 := by ring
        _ < (108 ^ 2 * 243 ^ 7) * (2 * n) ^ 14 := Nat.mul_lt_mul_of_pos_left hm14 (by decide)
        _ = (2 ^ 14 * 108 ^ 2 * 243 ^ 7) * n ^ 14 := by ring
    have hfinal : (32 ^ 7 * 5329 ^ 40) * B.P.p ^ 72 <
        (2 ^ 14 * 108 ^ 2 * 243 ^ 7 * 4 ^ 19 * 2 ^ 33 * 1801 ^ 40) * n ^ 14 := by
      have htw19 := Nat.pow_le_pow_left htw2 19
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 33 ≠ 0)
      have hq40 := Nat.pow_le_pow_left B.hp_q2 40
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 80 * B.r₁ ^ 57 * B.r₂ ^ 33) ?_
      calc (32 ^ 7 * 5329 ^ 40) * B.P.p ^ 72 * (B.q ^ 80 * B.r₁ ^ 57 * B.r₂ ^ 33)
          = 32 ^ 7 * B.P.p ^ 32 * B.q ^ 80 * B.r₁ ^ 57 * B.r₂ ^ 33 * (5329 * B.P.p) ^ 40 := by ring
        _ ≤ 32 ^ 7 * B.P.p ^ 32 * B.q ^ 80 * B.r₁ ^ 57 * B.r₂ ^ 33 * (1801 * B.q ^ 2) ^ 40 :=
            Nat.mul_le_mul_left _ hq40
        _ = 32 ^ 7 * 1801 ^ 40 * B.P.p ^ 32 * B.q ^ 108 * B.r₁ ^ 57 * B.r₂ ^ 14 *
              ((B.q * B.r₂) ^ 19 * B.q ^ 33) := by ring
        _ < 32 ^ 7 * 1801 ^ 40 * B.P.p ^ 32 * B.q ^ 108 * B.r₁ ^ 57 * B.r₂ ^ 14 *
              ((4 * B.r₁ ^ 3) ^ 19 * (2 * B.r₂) ^ 33) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw19 h2r2 (by positivity)) (by positivity)
        _ = (4 ^ 19 * 2 ^ 33 * 1801 ^ 40) * (B.q ^ 80 * B.r₁ ^ 57 * B.r₂ ^ 33) *
              (32 ^ 7 * B.P.p ^ 32 * B.q ^ 28 * B.r₁ ^ 57 * B.r₂ ^ 14) := by ring
        _ < (4 ^ 19 * 2 ^ 33 * 1801 ^ 40) * (B.q ^ 80 * B.r₁ ^ 57 * B.r₂ ^ 33) *
              ((2 ^ 14 * 108 ^ 2 * 243 ^ 7) * n ^ 14) := Nat.mul_lt_mul_of_pos_left h14 (by positivity)
        _ = (2 ^ 14 * 108 ^ 2 * 243 ^ 7 * 4 ^ 19 * 2 ^ 33 * 1801 ^ 40) * n ^ 14 *
              (B.q ^ 80 * B.r₁ ^ 57 * B.r₂ ^ 33) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 72) (b := 14) (by decide) (by norm_num) hfinal

private theorem c2c_exit7b_len2_tw2_S5S6 {n t j₀ : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_val : t ∈ B.P.m.primeFactors ∧ t ≠ 3 ∧ B.P.m.factorization t = 1 ∧
      t ∣ B.P.s * B.P.v ^ 2 ∧ ¬ (t ^ 2 ∣ B.P.s * B.P.v ^ 2))
    (ht_p : t.Prime) (ht_odd : Odd t)
    (hj₀_eq : t ^ 2 + t + 1 = j₀ * B.r₂) (hr22_2t3 : B.r₂ ^ 2 < 2 * t ^ 3)
    (hn3 : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6 < 16 * n ^ 3)
    (h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1)
    (htw2 : B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2)) (hS6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  obtain ⟨y₀, hy₀_mem, _, _, _, h2r1_3y02, _⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
    (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
    (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
  have hy₀_pf := D.hs_pf y₀ hy₀_mem
  have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd D.hs_pos (Nat.dvd_of_mem_primeFactors hy₀_mem)
  have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
  have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
    have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
    have hf1 : D.w_rem.factorization x = 1 := by omega
    rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
    exact sigma_one_prime_sq_c2c hxp
  rw [hσw_eq] at hS5
  obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
  have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_mem
  have hw_pos : 0 < w := hw_p.pos
  have hw_pf := D.hw_pf w hw_mem
  have hw_odd : Odd w := odd_of_mem_m_primeFactors_oc B.hodd B.P hw_pf.1
  have hw_le : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
  have h2r1_3w2 : 2 * B.r₁ < 3 * w ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)
  let S₀ : Finset ℕ := {B.q, B.r₁, B.r₂, t, y₀, w}
  have ht_ne_r2 : t ≠ B.r₂ := by have hnd := hM.hnodup; simp only [List.nodup_cons, List.mem_singleton] at hnd; exact Ne.symm hnd.1
  have hy₀_ne_r2 : y₀ ≠ B.r₂ := fun h ↦ hy₀_pf.2.1 (by simp [h])
  have hy₀_ne_t : y₀ ≠ t := fun h ↦ hy₀_pf.2.1 (by simp [h])
  have hS₀_ok : ∀ x ∈ S₀, x ∈ B.P.m.primeFactors ∧ B.P.m.factorization x = 1 ∧ ¬ (x ^ 2 ∣ B.P.s * B.P.v ^ 2) := by
    intro x hx; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨B.hq_mem, B.he1, fun h ↦ B.hq_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₁_mem, B.hf₁1, fun h ↦ B.hr₁_nh (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
    · exact ⟨B.hr₂_mem, B.hf₂1, B.hr₂_sq_nh⟩
    · exact ⟨ht_val.1, ht_val.2.2.1, ht_val.2.2.2.2⟩
    · exact ⟨hy₀_pf.1, hy₀_pf.2.2.1, hy₀_pf.2.2.2.2⟩
    · exact ⟨hw_pf.1, hw_pf.2.2.2.1, fun h ↦ hw_pf.2.2.2.2 (dvd_trans (dvd_pow_self _ (by decide)) h)⟩
  have hSh_eq : S₀.filter (· ∣ B.P.s * B.P.v ^ 2) = {B.r₂, t, y₀} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact absurd hxh B.hq_nh
      · exact absurd hxh B.hr₁_nh
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hxh hw_pf.2.2.2.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), B.hr₂_h⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ht_val.2.2.2.1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hy₀_pf.2.2.2.1⟩
  have hSnh_eq : S₀.filter (fun x ↦ ¬ (x ∣ B.P.s * B.P.v ^ 2)) = {B.q, B.r₁, w} := by
    ext x; simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hxh⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd B.hr₂_h hxh
      · exact absurd ht_val.2.2.2.1 hxh
      · exact absurd hy₀_pf.2.2.2.1 hxh
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, B.hq_nh⟩
      · exact ⟨Or.inr (Or.inl rfl), B.hr₁_nh⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hw_pf.2.2.2.2⟩
  have hSh_prod : ∏ y ∈ S₀.filter (· ∣ B.P.s * B.P.v ^ 2), y = B.r₂ * t * y₀ := by
    rw [hSh_eq,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨ht_ne_r2.symm, hy₀_ne_r2.symm⟩),
      Finset.prod_pair hy₀_ne_t.symm]; ring
  have hdB_val : (∏ x ∈ S₀, x) ^ 2 / Nat.gcd (B.P.s * B.P.v ^ 2) ((∏ x ∈ S₀, x) ^ 2) =
      B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2 := by
    have hd := dB_eq_of_S0_split (h := B.P.s * B.P.v ^ 2) S₀
      (fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hS₀_ok x hx).1, (hS₀_ok x hx).2.2⟩)
    dsimp only at hd
    rw [hd, hSh_prod, hSnh_eq,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨B.hr₁_neq.symm, hw_pf.2.1.symm⟩),
      Finset.prod_pair hw_pf.2.2.1.symm]
    ring
  have hx_2r1 : ∀ x ∈ insert B.P.p S₀, 2 * B.r₁ < 3 * x ^ 2 := by
    intro x hx; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx <;> rw [hx]
    · have h1 : 2 * B.r₂ ≤ B.P.p + 1 := le_trans (Nat.le_mul_of_pos_right _ htpos) h2r2t_le
      have h2 : B.r₁ < B.r₂ := B.hr₁_lt_r₂
      nlinarith only [h1, h2, B.hp224]
    · have h1 : 2 * B.r₂ ≤ B.P.p + 1 := le_trans (Nat.le_mul_of_pos_right _ htpos) h2r2t_le
      have h2 : B.r₁ < B.r₂ := B.hr₁_lt_r₂
      have h3 : 5329 * B.P.p ≤ 1801 * B.q ^ 2 := B.hp_q2
      nlinarith only [h1, h2, h3, B.hp224]
    · nlinarith only [B.hr1_17]
    · have := B.hr₁_lt_r₂; nlinarith only [this, B.hr1_17]
    · have h2r2_3t2 : 2 * B.r₂ < 3 * t ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨j₀, by rw [hj₀_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
      have := B.hr₁_lt_r₂; omega
    · exact h2r1_3y02
    · exact h2r1_3w2
  obtain ⟨x, hx_mem, z, hz_mem, _, h3way⟩ :=
    master_unitary_v1_escape_3way B.hodd B.hperf B.P B.hα1 S₀ hS₀_ok
  have h2r1_3x2 := hx_2r1 x hx_mem
  rcases h3way with ⟨_, hK4_x⟩ | ⟨_, _, _, hxz, h2S0hz, _⟩ | ⟨_, _, hxz, hbound⟩
  · -- **Escape 1**: `1944 * r₁ < K^8` ⇒ `(a = 32, b = 6, k = 56)`!
    have hK8_r1 : 1944 * B.r₁ < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_x (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.r₁) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.r₁) = 54 ^ 2 * (2 * B.r₁) := by ring
          _ < 54 ^ 2 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
          _ = 3 * (54 * x) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have h6 : 2 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 21 * B.r₂ ^ 10 < (256 * 3 ^ 9) * n ^ 6 := by
      have hn6 := Nat.pow_lt_pow_left hn3 (by decide : 2 ≠ 0)
      have hy3 := Nat.pow_lt_pow_left h2r1_3y02 (by decide : 3 ≠ 0)
      have hw6 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 6 ≠ 0)
      calc 2 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 21 * B.r₂ ^ 10
          = (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10) * ((2 * B.r₁) ^ 3 * (2 * B.r₁) ^ 6) := by ring
        _ < (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10) * ((3 * y₀ ^ 2) ^ 3 * (3 * w ^ 2) ^ 6) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hy3 hw6) (by positivity)
        _ = 3 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10 * (y₀ ^ 6 * w ^ 12) := by ring
        _ ≤ 3 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 10 * (D.s_rem ^ 6 * D.w_rem ^ 12) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hy₀_le 6) (Nat.pow_le_pow_left hw_le 12))
        _ = 3 ^ 9 * (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6) ^ 2 := by ring
        _ < 3 ^ 9 * (16 * n ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hn6 (by decide)
        _ = (256 * 3 ^ 9) * n ^ 6 := by ring
    have hfinal : (2 ^ 9 * 1944 ^ 7 * 17 * 5329 ^ 20) * B.P.p ^ 32 <
        (256 * 3 ^ 9 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 56 := by
      have hK7 := Nat.pow_lt_pow_left hK8_r1 (by decide : 7 ≠ 0)
      have htw9 := Nat.pow_le_pow_left htw2 9
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 19 ≠ 0)
      have hq20 := Nat.pow_le_pow_left B.hp_q2 20
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) ?_
      calc (2 ^ 9 * 1944 ^ 7 * 17 * 5329 ^ 20) * B.P.p ^ 32 * (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19)
          = 2 ^ 9 * 1944 ^ 7 * 17 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19 * (5329 * B.P.p) ^ 20 := by ring
        _ ≤ 2 ^ 9 * 1944 ^ 7 * 17 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19 * (1801 * B.q ^ 2) ^ 20 :=
            Nat.mul_le_mul_left _ hq20
        _ = 2 ^ 9 * 1944 ^ 7 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 28 * B.r₂ ^ 10 *
              (17 * (B.q * B.r₂) ^ 9) * B.q ^ 19 := by ring
        _ ≤ 2 ^ 9 * 1944 ^ 7 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 28 * B.r₂ ^ 10 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 9) * B.q ^ 19 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw9))
        _ < 2 ^ 9 * 1944 ^ 7 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 28 * B.r₂ ^ 10 *
              (B.r₁ * (4 * B.r₁ ^ 3) ^ 9) * (2 * B.r₂) ^ 19 := Nat.mul_lt_mul_of_pos_left h2r2 (by positivity)
        _ = (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) *
              ((2 ^ 9 * B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 21 * B.r₂ ^ 10) * (1944 * B.r₁) ^ 7) := by ring
        _ < (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) *
              (((256 * 3 ^ 9) * n ^ 6) * ((B.P.m / radical B.P.m) ^ 8) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK7) (by positivity)
        _ = (256 * 3 ^ 9 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 56 *
              (B.q ^ 40 * B.r₁ ^ 28 * B.r₂ ^ 19) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (k := 56)
      (by decide) (by decide) (by norm_num) hfinal
  · -- **Escape 2 (`2 * r₂ * t * y₀ * z ≤ p + 1`)**: `8 * r₁ < 27 * z^4` ⇒ `P.p ≤ 10 ^ 10`!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    have h8r1_27z4 : 8 * B.r₁ < 27 * z ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
      calc 8 * B.r₁ = 4 * (2 * B.r₁) := by ring
        _ < 4 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
        _ = 3 * (2 * x) ^ 2 := by ring
        _ < 3 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * z ^ 4 := by ring
    rw [hSh_prod] at h2S0hz
    have h12 : (2 ^ 12 * 2 ^ 6 * 8 ^ 3) * B.r₁ ^ 9 * B.r₂ ^ 20 < (16 * 3 ^ 6 * 27 ^ 3) * (B.P.p + 1) ^ 12 := by
      have hm12 := Nat.pow_le_pow_left h2S0hz 12
      have ht4 := Nat.pow_lt_pow_left hr22_2t3 (by decide : 4 ≠ 0)
      have hy6 := Nat.pow_lt_pow_left h2r1_3y02 (by decide : 6 ≠ 0)
      have hz3 := Nat.pow_lt_pow_left h8r1_27z4 (by decide : 3 ≠ 0)
      calc (2 ^ 12 * 2 ^ 6 * 8 ^ 3) * B.r₁ ^ 9 * B.r₂ ^ 20
          = 2 ^ 12 * B.r₂ ^ 12 * ((B.r₂ ^ 2) ^ 4 * ((2 * B.r₁) ^ 6 * (8 * B.r₁) ^ 3)) := by ring
        _ < 2 ^ 12 * B.r₂ ^ 12 * ((2 * t ^ 3) ^ 4 * ((3 * y₀ ^ 2) ^ 6 * (27 * z ^ 4) ^ 3)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt ht4 (Nat.mul_lt_mul_of_lt_of_lt hy6 hz3)) (by positivity)
        _ = (16 * 3 ^ 6 * 27 ^ 3) * (2 * (B.r₂ * t * y₀) * z) ^ 12 := by ring
        _ ≤ (16 * 3 ^ 6 * 27 ^ 3) * (B.P.p + 1) ^ 12 := Nat.mul_le_mul_left _ hm12
    have hp26 : ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * B.P.p ^ 26 <
        ((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24 := by
      have h2 := Nat.pow_lt_pow_left h12 (by decide : 2 ≠ 0)
      have htw6 := Nat.pow_le_pow_left htw2 6
      have hq3 := Nat.pow_le_pow_left B.hp_q2 3
      have hr23 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 23 ≠ 0)
      have h24 := Nat.pow_le_pow_left B.hp1_le 24
      refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) ?_
      calc (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) * (((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * B.P.p ^ 26)
          = (2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 224 ^ 24 * B.r₁ ^ 18 * ((5329 * B.P.p) ^ 3 * (5329 * B.P.p) ^ 23) *
              (B.q ^ 6 * B.r₂ ^ 46) := by ring
        _ < (2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 224 ^ 24 * B.r₁ ^ 18 * ((1801 * B.q ^ 2) ^ 3 * (7204 * B.r₂ ^ 2) ^ 23) *
              (B.q ^ 6 * B.r₂ ^ 46) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq3 hr23 (by positivity)) (by positivity))
              (by positivity)
        _ = 1801 ^ 3 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 6 * B.r₂ ^ 46 *
              ((B.q * B.r₂) ^ 6 * ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) * B.r₁ ^ 9 * B.r₂ ^ 20) ^ 2) := by ring
        _ < 1801 ^ 3 * 7204 ^ 23 * 224 ^ 24 * B.q ^ 6 * B.r₂ ^ 46 *
              ((4 * B.r₁ ^ 3) ^ 6 * ((16 * 3 ^ 6 * 27 ^ 3) * (B.P.p + 1) ^ 12) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw6 h2 (by positivity)) (by positivity)
        _ = (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              ((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * (224 * (B.P.p + 1)) ^ 24) := by ring
        _ ≤ (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              ((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * (225 * B.P.p) ^ 24) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h24)
        _ = (B.q ^ 6 * B.r₁ ^ 18 * B.r₂ ^ 46) *
              (((16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24) * B.P.p ^ 24) := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * B.P.p ^ 2 <
          (16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 24) ?_
        simpa only [show B.P.p ^ 2 * B.P.p ^ 24 = B.P.p ^ 26 by ring, mul_assoc] using hp26
      have hcoef : (16 * 3 ^ 6 * 27 ^ 3) ^ 2 * 4 ^ 6 * 1801 ^ 3 * 7204 ^ 23 * 225 ^ 24 ≤
          ((2 ^ 12 * 2 ^ 6 * 8 ^ 3) ^ 2 * 5329 ^ 26 * 224 ^ 24) * (10 ^ 10) ^ 2 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- **Escape 3 (`z ∤ h`)**: `(a = 62, b = 12)`!
    have hz_p : z.Prime := Nat.prime_of_mem_primeFactors hz_mem
    have hz_odd : Odd z := odd_of_mem_m_primeFactors_oc B.hodd B.P hz_mem
    have h2x_3z2 : 2 * x < 3 * z ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hxz))
        (two_mul_quad_lt_three_sq_c2c hz_p hz_odd)
    have h8r1_27z4 : 8 * B.r₁ < 27 * z ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2x_3z2 (by decide : 2 ≠ 0)
      calc 8 * B.r₁ = 4 * (2 * B.r₁) := by ring
        _ < 4 * (3 * x ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3x2 (by decide)
        _ = 3 * (2 * x) ^ 2 := by ring
        _ < 3 * (3 * z ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * z ^ 4 := by ring
    have hmain_z : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2 * z ^ 2 < 2 * n := by
      rw [hdB_val] at hbound; simpa only [mul_assoc] using hbound
    have h12 : (2 ^ 18 * 8 ^ 6) * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 48 * B.r₂ ^ 20 <
        (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6) * n ^ 12 := by
      have hm12 := Nat.pow_lt_pow_left hmain_z (by decide : 12 ≠ 0)
      have ht4 := Nat.pow_lt_pow_left hr22_2t3 (by decide : 4 ≠ 0)
      have hy6 := Nat.pow_lt_pow_left h2r1_3y02 (by decide : 6 ≠ 0)
      have hw12 := Nat.pow_lt_pow_left h2r1_3w2 (by decide : 12 ≠ 0)
      have hz6 := Nat.pow_lt_pow_left h8r1_27z4 (by decide : 6 ≠ 0)
      calc (2 ^ 18 * 8 ^ 6) * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 48 * B.r₂ ^ 20
          = B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              (((B.r₂ ^ 2) ^ 4 * (2 * B.r₁) ^ 6) * ((2 * B.r₁) ^ 12 * (8 * B.r₁) ^ 6)) := by ring
        _ < B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              (((2 * t ^ 3) ^ 4 * (3 * y₀ ^ 2) ^ 6) * ((3 * w ^ 2) ^ 12 * (27 * z ^ 4) ^ 6)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt ht4 hy6) (Nat.mul_lt_mul_of_lt_of_lt hw12 hz6))
              (by positivity)
        _ = (16 * 3 ^ 18 * 27 ^ 6) * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * y₀ * w ^ 2 * z ^ 2) ^ 12 := by ring
        _ < (16 * 3 ^ 18 * 27 ^ 6) * (2 * n) ^ 12 := Nat.mul_lt_mul_of_pos_left hm12 (by decide)
        _ = (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6) * n ^ 12 := by ring
    have hfinal : (2 ^ 18 * 8 ^ 6 * 5329 ^ 38) * B.P.p ^ 62 <
        (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6 * 4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * n ^ 12 := by
      have htw16 := Nat.pow_le_pow_left htw2 16
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 36 ≠ 0)
      have hq38 := Nat.pow_le_pow_left B.hp_q2 38
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) ?_
      calc (2 ^ 18 * 8 ^ 6 * 5329 ^ 38) * B.P.p ^ 62 * (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36)
          = 2 ^ 18 * 8 ^ 6 * B.P.p ^ 24 * B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36 * (5329 * B.P.p) ^ 38 := by ring
        _ ≤ 2 ^ 18 * 8 ^ 6 * B.P.p ^ 24 * B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36 * (1801 * B.q ^ 2) ^ 38 :=
            Nat.mul_le_mul_left _ hq38
        _ = 2 ^ 18 * 8 ^ 6 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 100 * B.r₁ ^ 48 * B.r₂ ^ 20 *
              ((B.q * B.r₂) ^ 16 * B.q ^ 36) := by ring
        _ < 2 ^ 18 * 8 ^ 6 * 1801 ^ 38 * B.P.p ^ 24 * B.q ^ 100 * B.r₁ ^ 48 * B.r₂ ^ 20 *
              ((4 * B.r₁ ^ 3) ^ 16 * (2 * B.r₂) ^ 36) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw16 h2r2 (by positivity)) (by positivity)
        _ = (4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) *
              ((2 ^ 18 * 8 ^ 6) * B.P.p ^ 24 * B.q ^ 24 * B.r₁ ^ 48 * B.r₂ ^ 20) := by ring
        _ < (4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) *
              ((2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6) * n ^ 12) := Nat.mul_lt_mul_of_pos_left h12 (by positivity)
        _ = (2 ^ 12 * 16 * 3 ^ 18 * 27 ^ 6 * 4 ^ 16 * 2 ^ 36 * 1801 ^ 38) * n ^ 12 *
              (B.q ^ 76 * B.r₁ ^ 48 * B.r₂ ^ 36) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 62) (b := 12) (by decide) (by norm_num) hfinal

/-- **[Complete Closure of Exit 7b on `|L| = 2` (`L = [r₂, t]`, `r₂ ∣ t^2+t+1`, `t ∣ r₂^2+r₂+1`) — `43/72`]**: -/
theorem c2c_close_exit7b_len2_43_72 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have ht_val := hM.hval t (by simp)
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_val.1
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc B.hodd B.P ht_val.1
  have htpos := ht_p.pos
  have ht_mod3 : t % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c ht_p ht_val.2.1 ht_r2
  have ht7 : 7 ≤ t := by have h2 := ht_p.two_le; have hmod := Nat.odd_iff.mp ht_odd; omega
  have hr2_mod3 : B.r₂ % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hr₂_p (by have := B.hr2_19; omega) hr2_t
  obtain ⟨j₀, hj₀_raw⟩ := hr2_t
  have hj₀_eq : t ^ 2 + t + 1 = j₀ * B.r₂ := by rw [hj₀_raw, mul_comm]
  have hj₀3 : 3 ≤ j₀ := by
    have h3 : 3 ∣ j₀ * B.r₂ := hj₀_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c ht_mod3
    have h3j : 3 ∣ j₀ := ((Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)).dvd_of_dvd_mul_right h3
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj₀_eq; omega) h3j
  have hr22_2t3 : B.r₂ ^ 2 < 2 * t ^ 3 := c2c_phi3_mutual_reciprocity_lt2 ht7 hj₀3 hj₀_eq ht_r2
  have hPL_eq : ([B.r₂, t] : List ℕ).prod = B.r₂ * t := by simp
  have hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have h4r25_sv : 4 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.v₁ ^ 6 < (B.P.p + 1) ^ 3 := by
    have h3 := Nat.pow_le_pow_left hh_le 3
    have hspos := D.hs_pos; have hvpos := D.hv_pos
    calc 4 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.v₁ ^ 6 = (4 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.v₁ ^ 6) * B.r₂ ^ 2 := by ring
      _ < (4 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.v₁ ^ 6) * (2 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
      _ = (2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2) ^ 3 := by ring
      _ ≤ (B.P.p + 1) ^ 3 := h3
  have h4r25 : 4 * B.r₂ ^ 5 < (B.P.p + 1) ^ 3 := by
    have h1 : 1 ≤ D.s_rem ^ 3 * D.v₁ ^ 6 := Nat.mul_pos (pow_pos D.hs_pos 3) (pow_pos D.hv_pos 6)
    refine lt_of_le_of_lt ?_ h4r25_sv
    calc 4 * B.r₂ ^ 5 = (4 * B.r₂ ^ 5) * 1 := by ring
      _ ≤ (4 * B.r₂ ^ 5) * (D.s_rem ^ 3 * D.v₁ ^ 6) := Nat.mul_le_mul_left _ h1
      _ = 4 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.v₁ ^ 6 := by ring
  have hn3 : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6 < 16 * n ^ 3 := by
    have h3 := Nat.pow_lt_pow_left hn_main (by decide : 3 ≠ 0)
    have hspos := D.hs_pos; have hwpos := D.hw_pos
    calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6
        = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.w_rem ^ 6) * B.r₂ ^ 2 := by ring
      _ < (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 3 * D.s_rem ^ 3 * D.w_rem ^ 6) * (2 * t ^ 3) :=
          Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
      _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) ^ 3 := by ring
      _ < 2 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      _ = 16 * n ^ 3 := by ring
  rcases B.htwin with htw1 | htw2 | htw3
  · -- **`7b2 + Tw1`**: `p < p_max ≈ 7e16` AND `p^109 < D₁ * n^24` ⇒ `p^123 < D * n^24` (+38 dec margin!)
    have hp_bound : (65536 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25 <
        (2187 ^ 10 * 1801 ^ 25 * 225 ^ 24) * B.P.p ^ 24 := by
      have h8 := Nat.pow_lt_pow_left h4r25 (by decide : 8 ≠ 0)
      have htw10 := Nat.pow_lt_pow_left htw1 (by decide : 10 ≠ 0)
      have hq25 := Nat.pow_le_pow_left B.hp_q2 25
      have h24 := Nat.pow_le_pow_left B.hp1_le 24
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 40) ?_
      calc (65536 * 5329 ^ 25 * 224 ^ 24) * B.P.p ^ 25 * B.r₂ ^ 40
          = 65536 * 224 ^ 24 * (5329 * B.P.p) ^ 25 * B.r₂ ^ 40 := by ring
        _ ≤ 65536 * 224 ^ 24 * (1801 * B.q ^ 2) ^ 25 * B.r₂ ^ 40 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq25)
        _ = 1801 ^ 25 * 224 ^ 24 * ((B.q ^ 5) ^ 10 * (4 * B.r₂ ^ 5) ^ 8) := by ring
        _ < 1801 ^ 25 * 224 ^ 24 * ((2187 * B.r₂ ^ 4) ^ 10 * ((B.P.p + 1) ^ 3) ^ 8) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt htw10 h8) (by decide)
        _ = 2187 ^ 10 * 1801 ^ 25 * (224 * (B.P.p + 1)) ^ 24 * B.r₂ ^ 40 := by ring
        _ ≤ 2187 ^ 10 * 1801 ^ 25 * (225 * B.P.p) ^ 24 * B.r₂ ^ 40 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h24)
        _ = (2187 ^ 10 * 1801 ^ 25 * 225 ^ 24) * B.P.p ^ 24 * B.r₂ ^ 40 := by ring
    have hp_le17 : B.P.p < 10 ^ 17 := by
      have h1 : (65536 * 5329 ^ 25 * 224 ^ 24) * B.P.p < 2187 ^ 10 * 1801 ^ 25 * 225 ^ 24 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 24) ?_
        simpa only [show B.P.p * B.P.p ^ 24 = B.P.p ^ 25 by ring, mul_assoc] using hp_bound
      have hcoef : 2187 ^ 10 * 1801 ^ 25 * 225 ^ 24 ≤ (65536 * 5329 ^ 25 * 224 ^ 24) * 10 ^ 17 := by
        norm_num
      exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)
    have hn3_d : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 < 16 * n ^ 3 := by
      have hsw : 1 ≤ D.s_rem ^ 3 * D.w_rem ^ 6 := Nat.mul_pos (pow_pos D.hs_pos 3) (pow_pos D.hw_pos 6)
      refine lt_of_le_of_lt ?_ hn3
      calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * 1 := by ring
        _ ≤ _ * (D.s_rem ^ 3 * D.w_rem ^ 6) := Nat.mul_le_mul_left _ hsw
        _ = _ := by ring
    have hp109 : (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 109 < (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * n ^ 24 := by
      have h8 := Nat.pow_lt_pow_left hn3_d (by decide : 8 ≠ 0)
      have hr24 := Nat.pow_le_pow_left B.hq_r12 24
      have htw10 := Nat.pow_lt_pow_left htw1 (by decide : 10 ≠ 0)
      have hq61 := Nat.pow_le_pow_left B.hp_q2 61
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) ?_
      calc (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 109 * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40)
          = 289 ^ 24 * B.P.p ^ 48 * B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40 * (5329 * B.P.p) ^ 61 := by ring
        _ ≤ 289 ^ 24 * B.P.p ^ 48 * B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40 * (1801 * B.q ^ 2) ^ 61 :=
            Nat.mul_le_mul_left _ hq61
        _ = 1801 ^ 61 * B.P.p ^ 48 * B.q ^ 170 * B.r₁ ^ 48 * B.r₂ ^ 40 * ((289 * B.q) ^ 24 * (B.q ^ 5) ^ 10) := by ring
        _ < 1801 ^ 61 * B.P.p ^ 48 * B.q ^ 170 * B.r₁ ^ 48 * B.r₂ ^ 40 * ((307 * B.r₁ ^ 2) ^ 24 * (2187 * B.r₂ ^ 4) ^ 10) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hr24 htw10 (by positivity)) (by positivity)
        _ = (307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) *
              (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) ^ 8 := by ring
        _ < (307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) * (16 * n ^ 3) ^ 8 :=
            Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * n ^ 24 * (B.q ^ 122 * B.r₁ ^ 48 * B.r₂ ^ 40) := by ring
    have hp124 : (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 124 <
        ((10 ^ 17) ^ 15 * (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61)) * n ^ 24 := by
      have h15 := Nat.pow_lt_pow_left hp_le17 (by decide : 15 ≠ 0)
      calc (289 ^ 24 * 5329 ^ 61) * B.P.p ^ 124 = B.P.p ^ 15 * ((289 ^ 24 * 5329 ^ 61) * B.P.p ^ 109) := by ring
        _ < (10 ^ 17) ^ 15 * ((16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61) * n ^ 24) := Nat.mul_lt_mul_of_lt_of_lt h15 hp109
        _ = ((10 ^ 17) ^ 15 * (16 ^ 8 * 307 ^ 24 * 2187 ^ 10 * 1801 ^ 61)) * n ^ 24 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 124) (b := 24) (by decide) (by norm_num) hp124
  · -- **`7b2 + Tw2`**: dispatch on `c2c_r1_sq_source_split`!
    have close_S3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1 → (radical n) ^ 72 < n ^ 43 := fun hS3 ↦ by
      have ht_ne_q : t ≠ B.q := fun h ↦ B.hq_nh (h ▸ ht_val.2.2.2.1)
      have ht_ne_r1 : t ≠ B.r₁ := fun h ↦ B.hr₁_nh (h ▸ ht_val.2.2.2.1)
      have hcop_qr1 : Nat.Coprime B.q B.r₁ := (Nat.coprime_primes B.hq_p B.hr₁_p).mpr B.hr₁_neq.symm
      have hcop_qt : Nat.Coprime B.q t := (Nat.coprime_primes B.hq_p ht_p).mpr ht_ne_q.symm
      have hcop_r1t : Nat.Coprime B.r₁ t := (Nat.coprime_primes B.hr₁_p ht_p).mpr ht_ne_r1.symm
      have hd : B.q * B.r₁ * t ∣ B.r₂ ^ 2 + B.r₂ + 1 :=
        (hcop_qt.mul_left hcop_r1t).mul_dvd_of_dvd_of_dvd (hcop_qr1.mul_dvd_of_dvd_of_dvd B.hq_r2 hS3) ht_r2
      have h2qr1t : 2 * B.q * B.r₁ * t < 3 * B.r₂ ^ 2 := by
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c B.hr₂_p B.hr₂_odd)
        linarith
      have hq4_r23 : B.q ^ 4 < 27 * B.r₂ ^ 3 := by
        have h3 := Nat.pow_lt_pow_left h2qr1t (by decide : 3 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 3) ?_
        calc B.q ^ 4 * B.r₂ ^ 3 = B.q ^ 3 * (B.q * B.r₂) * B.r₂ ^ 2 := by ring
          _ ≤ B.q ^ 3 * (4 * B.r₁ ^ 3) * B.r₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw2)
          _ = 4 * B.q ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 := by ring
          _ < 4 * B.q ^ 3 * B.r₁ ^ 3 * (2 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
          _ = (2 * B.q * B.r₁ * t) ^ 3 := by ring
          _ < (3 * B.r₂ ^ 2) ^ 3 := h3
          _ = 27 * B.r₂ ^ 3 * B.r₂ ^ 3 := by ring
      have hp10 : (64 * 5329 ^ 10 * 224 ^ 9) * B.P.p ^ 10 < (27 ^ 5 * 1801 ^ 10 * 225 ^ 9) * B.P.p ^ 9 := by
        have h3 := Nat.pow_lt_pow_left h4r25 (by decide : 3 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hq4_r23 (by decide : 5 ≠ 0)
        have hq10 := Nat.pow_le_pow_left B.hp_q2 10
        have h9 := Nat.pow_le_pow_left B.hp1_le 9
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₂ ^ 15) ?_
        calc (64 * 5329 ^ 10 * 224 ^ 9) * B.P.p ^ 10 * B.r₂ ^ 15
            = 64 * 224 ^ 9 * (5329 * B.P.p) ^ 10 * B.r₂ ^ 15 := by ring
          _ ≤ 64 * 224 ^ 9 * (1801 * B.q ^ 2) ^ 10 * B.r₂ ^ 15 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq10)
          _ = 1801 ^ 10 * 224 ^ 9 * ((B.q ^ 4) ^ 5 * (4 * B.r₂ ^ 5) ^ 3) := by ring
          _ < 1801 ^ 10 * 224 ^ 9 * ((27 * B.r₂ ^ 3) ^ 5 * ((B.P.p + 1) ^ 3) ^ 3) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h5 h3) (by decide)
          _ = 27 ^ 5 * 1801 ^ 10 * (224 * (B.P.p + 1)) ^ 9 * B.r₂ ^ 15 := by ring
          _ ≤ 27 ^ 5 * 1801 ^ 10 * (225 * B.P.p) ^ 9 * B.r₂ ^ 15 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9)
          _ = (27 ^ 5 * 1801 ^ 10 * 225 ^ 9) * B.P.p ^ 9 * B.r₂ ^ 15 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (64 * 5329 ^ 10 * 224 ^ 9) * B.P.p < 27 ^ 5 * 1801 ^ 10 * 225 ^ 9 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 9) ?_
          simpa only [show B.P.p * B.P.p ^ 9 = B.P.p ^ 10 by ring, mul_assoc] using hp10
        have hcoef : 27 ^ 5 * 1801 ^ 10 * 225 ^ 9 ≤ (64 * 5329 ^ 10 * 224 ^ 9) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS7 ↦ by
      have hr1_lt : B.r₂ * t * B.r₁ < B.P.p := by
        have hle : B.r₁ ≤ σ 1 (D.v₁ ^ 2) := Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7
        have h1 : B.r₂ * t * B.r₁ ≤ ([B.r₂, t] : List ℕ).prod * D.s_rem * σ 1 (D.v₁ ^ 2) := by
          rw [hPL_eq]
          calc B.r₂ * t * B.r₁ ≤ B.r₂ * t * σ 1 (D.v₁ ^ 2) := Nat.mul_le_mul_left _ hle
            _ ≤ (B.r₂ * t * σ 1 (D.v₁ ^ 2)) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = B.r₂ * t * D.s_rem * σ 1 (D.v₁ ^ 2) := by ring
        exact lt_of_le_of_lt h1 D.hv_sigma_lt
      have hqr26 : B.q * B.r₂ ^ 6 < 8 * B.P.p ^ 3 := by
        have h3 := Nat.pow_lt_pow_left hr1_lt (by decide : 3 ≠ 0)
        calc B.q * B.r₂ ^ 6 = B.r₂ ^ 5 * (B.q * B.r₂) := by ring
          _ ≤ B.r₂ ^ 5 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left _ htw2
          _ = 4 * B.r₂ ^ 3 * B.r₁ ^ 3 * B.r₂ ^ 2 := by ring
          _ < 4 * B.r₂ ^ 3 * B.r₁ ^ 3 * (2 * t ^ 3) := Nat.mul_lt_mul_of_pos_left hr22_2t3 (by positivity)
          _ = 8 * (B.r₂ * t * B.r₁) ^ 3 := by ring
          _ < 8 * B.P.p ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      have hp7 : 5329 ^ 7 * B.P.p ^ 7 < (64 * 1801 * 7204 ^ 6) * B.P.p ^ 6 := by
        have hsq := Nat.pow_lt_pow_left hqr26 (by decide : 2 ≠ 0)
        have hr6 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 6 ≠ 0)
        calc 5329 ^ 7 * B.P.p ^ 7 = (5329 * B.P.p) * (5329 * B.P.p) ^ 6 := by ring
          _ < (1801 * B.q ^ 2) * (7204 * B.r₂ ^ 2) ^ 6 := Nat.mul_lt_mul_of_le_of_lt B.hp_q2 hr6 (by positivity)
          _ = (1801 * 7204 ^ 6) * (B.q * B.r₂ ^ 6) ^ 2 := by ring
          _ < (1801 * 7204 ^ 6) * (8 * B.P.p ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = (64 * 1801 * 7204 ^ 6) * B.P.p ^ 6 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : 5329 ^ 7 * B.P.p < 64 * 1801 * 7204 ^ 6 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 6) ?_
          simpa only [show B.P.p * B.P.p ^ 6 = B.P.p ^ 7 by ring, mul_assoc] using hp7
        have hcoef : 64 * 1801 * 7204 ^ 6 ≤ 5329 ^ 7 * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_16r12 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 → (radical n) ^ 72 < n ^ 43 := fun h16 ↦ by
      have hp13 : (16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 <
          (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by
        have h6 := Nat.pow_lt_pow_left h16 (by decide : 6 ≠ 0)
        have htw4 := Nat.pow_le_pow_left htw2 4
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have hr11 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 11 ≠ 0)
        have h12 := Nat.pow_le_pow_left B.hp1_le 12
        refine Nat.lt_of_mul_lt_mul_left (a := B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) ?_
        calc (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * ((16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13)
            = 16 ^ 6 * 224 ^ 12 * B.r₁ ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 11) * (B.q ^ 4 * B.r₂ ^ 22) := by ring
          _ < 16 ^ 6 * 224 ^ 12 * B.r₁ ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 11) * (B.q ^ 4 * B.r₂ ^ 22) :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr11 (by positivity)) (by positivity))
                (by positivity)
          _ = 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * B.q ^ 4 * B.r₂ ^ 22 *
                ((B.q * B.r₂) ^ 4 * (16 * B.r₁ ^ 2 * B.r₂ ^ 3) ^ 6) := by ring
          _ < 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * B.q ^ 4 * B.r₂ ^ 22 *
                ((4 * B.r₁ ^ 3) ^ 4 * (9 * (B.P.p + 1) ^ 2) ^ 6) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw4 h6 (by positivity)) (by positivity)
          _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (224 * (B.P.p + 1)) ^ 12) := by ring
          _ ≤ (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * (9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (225 * B.P.p) ^ 12) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h12)
          _ = (B.q ^ 4 * B.r₁ ^ 12 * B.r₂ ^ 22) * ((9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12) := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * B.P.p < 9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
          simpa only [show B.P.p * B.P.p ^ 12 = B.P.p ^ 13 by ring, mul_assoc] using hp13
        have hcoef : 9 ^ 6 * 16 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 ≤
            (16 ^ 6 * 5329 ^ 13 * 224 ^ 12) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1 := by
      have h1 : 1 ≤ D.s_rem * D.v₁ ^ 2 := Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)
      exact le_trans (by
        calc 2 * B.r₂ * t = (2 * B.r₂ * t) * 1 := by ring
          _ ≤ (2 * B.r₂ * t) * (D.s_rem * D.v₁ ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 := by ring) hh_le
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
      ⟨hS4, hS5⟩ | ⟨hS4, hS6⟩ | ⟨_, hS7⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · -- `S1`: `5329 * r₁ * p < 7204 * r₂^2` and `5329 * p < 14408 * r₁^2` ⇒ `p^15 < C * p^12`!
      have h3r1_k : 3 * B.r₁ ≤ B.k := by
        have hq73 := B.hq73; have hp224 := B.hp224
        have hq_mod3 : B.q % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c B.hq_p (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩
        have h3k : 3 ∣ B.k := ((Nat.coprime_primes Nat.prime_three B.P.hp_prime).mpr (by omega)).dvd_of_dvd_mul_right
          (B.hk_eq ▸ three_dvd_quad_of_mod3_eq_one_c2c hq_mod3)
        exact Nat.le_of_dvd (by have := B.hk3; omega)
          (((Nat.coprime_primes Nat.prime_three B.hr₁_p).mpr (by have := B.hr1_17; omega)).mul_dvd_of_dvd_of_dvd h3k hS1)
      have hr1p_q2 : 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := by
        have h1 : 3 * B.r₁ * B.P.p ≤ B.q ^ 2 + B.q + 1 := by rw [B.hk_eq]; exact Nat.mul_le_mul_right B.P.p h3r1_k
        have h2 : 5329 * (B.q ^ 2 + B.q + 1) ≤ 5403 * B.q ^ 2 := by nlinarith only [B.hq73]
        have h3 : 3 * (5329 * B.r₁ * B.P.p) ≤ 3 * (1801 * B.q ^ 2) := by
          calc 3 * (5329 * B.r₁ * B.P.p) = 5329 * (3 * B.r₁ * B.P.p) := by ring
            _ ≤ 5329 * (B.q ^ 2 + B.q + 1) := Nat.mul_le_mul_left 5329 h1
            _ ≤ 5403 * B.q ^ 2 := h2
            _ = 3 * (1801 * B.q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      have hr1p_r22 : 5329 * B.r₁ * B.P.p < 7204 * B.r₂ ^ 2 := by
        have hq2 : B.q ^ 2 < 4 * B.r₂ ^ 2 := by
          calc B.q ^ 2 < (2 * B.r₂) ^ 2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide)
            _ = 4 * B.r₂ ^ 2 := by ring
        calc 5329 * B.r₁ * B.P.p ≤ 1801 * B.q ^ 2 := hr1p_q2
          _ < 1801 * (4 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
          _ = 7204 * B.r₂ ^ 2 := by ring
      have hp_r12 : 5329 * B.P.p < 14408 * B.r₁ ^ 2 := by
        have hq2_8r1 : B.q ^ 2 < 8 * B.r₁ ^ 3 := by
          calc B.q ^ 2 = B.q * B.q := sq B.q
            _ < B.q * (2 * B.r₂) := Nat.mul_lt_mul_of_pos_left B.hq_2r2 hqpos
            _ = 2 * (B.q * B.r₂) := by ring
            _ ≤ 2 * (4 * B.r₁ ^ 3) := Nat.mul_le_mul_left 2 htw2
            _ = 8 * B.r₁ ^ 3 := by ring
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁) ?_
        calc 5329 * B.P.p * B.r₁ = 5329 * B.r₁ * B.P.p := by ring
          _ ≤ 1801 * B.q ^ 2 := hr1p_q2
          _ < 1801 * (8 * B.r₁ ^ 3) := Nat.mul_lt_mul_of_pos_left hq2_8r1 (by decide)
          _ = 14408 * B.r₁ ^ 2 * B.r₁ := by ring
      have hp15 : (256 * 5329 ^ 15 * 224 ^ 12) * B.P.p ^ 15 < (7204 ^ 10 * 14408 ^ 5 * 225 ^ 12) * B.P.p ^ 12 := by
        have h4 := Nat.pow_lt_pow_left h4r25 (by decide : 4 ≠ 0)
        have hr10 := Nat.pow_lt_pow_left hr1p_r22 (by decide : 10 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hp_r12 (by decide : 5 ≠ 0)
        have h12 := Nat.pow_le_pow_left B.hp1_le 12
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 10 * B.r₂ ^ 20) ?_
        calc (256 * 5329 ^ 15 * 224 ^ 12) * B.P.p ^ 15 * (B.r₁ ^ 10 * B.r₂ ^ 20)
            = 256 * 224 ^ 12 * ((5329 * B.r₁ * B.P.p) ^ 10 * (5329 * B.P.p) ^ 5) * B.r₂ ^ 20 := by ring
          _ < 256 * 224 ^ 12 * ((7204 * B.r₂ ^ 2) ^ 10 * (14408 * B.r₁ ^ 2) ^ 5) * B.r₂ ^ 20 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr10 h5) (by decide)) (by positivity)
          _ = 7204 ^ 10 * 14408 ^ 5 * 224 ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) * (4 * B.r₂ ^ 5) ^ 4 := by ring
          _ < 7204 ^ 10 * 14408 ^ 5 * 224 ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) * ((B.P.p + 1) ^ 3) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = 7204 ^ 10 * 14408 ^ 5 * (224 * (B.P.p + 1)) ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) := by ring
          _ ≤ 7204 ^ 10 * 14408 ^ 5 * (225 * B.P.p) ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h12)
          _ = (7204 ^ 10 * 14408 ^ 5 * 225 ^ 12) * B.P.p ^ 12 * (B.r₁ ^ 10 * B.r₂ ^ 20) := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (256 * 5329 ^ 15 * 224 ^ 12) * B.P.p ^ 3 < 7204 ^ 10 * 14408 ^ 5 * 225 ^ 12 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
          simpa only [show B.P.p ^ 3 * B.P.p ^ 12 = B.P.p ^ 15 by ring, mul_assoc] using hp15
        have hcoef : 7204 ^ 10 * 14408 ^ 5 * 225 ^ 12 ≤ (256 * 5329 ^ 15 * 224 ^ 12) * (10 ^ 10) ^ 3 := by norm_num
        exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
          (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `S2`: `54 * r₁ < K^4` ⇒ `(a = 32, b = 6, k = 60)`!
      have hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
      have hn3_d : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 < 16 * n ^ 3 := by
        have hsw : 1 ≤ D.s_rem ^ 3 * D.w_rem ^ 6 := Nat.mul_pos (pow_pos D.hs_pos 3) (pow_pos D.hw_pos 6)
        refine lt_of_le_of_lt ?_ hn3
        calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * 1 := by ring
          _ ≤ _ * (D.s_rem ^ 3 * D.w_rem ^ 6) := Nat.mul_le_mul_left _ hsw
          _ = _ := by ring
      have hfinal : (54 ^ 15 * 5329 ^ 20) * B.P.p ^ 32 <
          (256 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 := by
        have h2 := Nat.pow_lt_pow_left hn3_d (by decide : 2 ≠ 0)
        have hK15 := Nat.pow_lt_pow_left hK4_r1 (by decide : 15 ≠ 0)
        have htw9 := Nat.pow_le_pow_left htw2 9
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 19 ≠ 0)
        have hq20 := Nat.pow_le_pow_left B.hp_q2 20
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) ?_
        calc (54 ^ 15 * 5329 ^ 20) * B.P.p ^ 32 * (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19)
            = 54 ^ 15 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19 * (5329 * B.P.p) ^ 20 := by ring
          _ ≤ 54 ^ 15 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19 * (1801 * B.q ^ 2) ^ 20 :=
              Nat.mul_le_mul_left _ hq20
          _ = 54 ^ 15 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 27 * B.r₂ ^ 10 *
                ((B.q * B.r₂) ^ 9 * B.q ^ 19) := by ring
          _ < 54 ^ 15 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 27 * B.r₂ ^ 10 *
                ((4 * B.r₁ ^ 3) ^ 9 * (2 * B.r₂) ^ 19) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw9 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) *
                ((B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) ^ 2 * (54 * B.r₁) ^ 15) := by ring
          _ < (4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) *
                ((16 * n ^ 3) ^ 2 * ((B.P.m / radical B.P.m) ^ 4) ^ 15) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK15) (by positivity)
          _ = (256 * 4 ^ 9 * 2 ^ 19 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 60 *
                (B.q ^ 40 * B.r₁ ^ 27 * B.r₂ ^ 19) := by ring
      exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (k := 60)
        (by decide) (by decide) (by norm_num) hfinal
    · exact close_S3 (dvd_trans (dvd_pow_self B.r₁ (by decide)) hS3sq)
    · -- `S4_sq`: `r₁^2 * r₂ ∣ t^2+t+1` ⇒ `16 * r₁^2 * r₂^3 < 9 * (p+1)^2`
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4sq
      have hcop : Nat.Coprime (B.r₁ ^ 2) B.r₂ :=
        ((Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)).pow_left 2
      have h2r12r2 : 2 * B.r₁ ^ 2 * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop.mul_dvd_of_dvd_of_dvd hS4sq ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2t_le 2
        calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 ≤ 24 * B.r₁ ^ 2 * B.r₂ ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ = 12 * B.r₂ ^ 2 * (2 * B.r₁ ^ 2 * B.r₂) := by ring
          _ < 12 * B.r₂ ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12r2 (by positivity)
          _ = 9 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
      exact close_16r12 h16
    · -- `S5_sq`: `r₁^2 < 2 * w_rem^2` ⇒ `(a = 31, b = 6)`!
      have hw2 : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
      have h128 : B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 12 * B.r₂ ^ 5 < 128 * n ^ 3 := by
        have h3 := Nat.pow_lt_pow_left hw2 (by decide : 3 ≠ 0)
        calc B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 12 * B.r₂ ^ 5 = (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * (B.r₁ ^ 2) ^ 3 := by ring
          _ < (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5) * (2 * D.w_rem ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ ≤ (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * (2 * D.w_rem ^ 2) ^ 3) * D.s_rem ^ 3 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 3)
          _ = 8 * (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 6 * B.r₂ ^ 5 * D.s_rem ^ 3 * D.w_rem ^ 6) := by ring
          _ < 8 * (16 * n ^ 3) := Nat.mul_lt_mul_of_pos_left hn3 (by decide)
          _ = 128 * n ^ 3 := by ring
      have hfinal : 5329 ^ 19 * B.P.p ^ 31 < (128 ^ 2 * 4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * n ^ 6 := by
        have h2 := Nat.pow_lt_pow_left h128 (by decide : 2 ≠ 0)
        have htw8 := Nat.pow_le_pow_left htw2 8
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 18 ≠ 0)
        have hq19 := Nat.pow_le_pow_left B.hp_q2 19
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) ?_
        calc 5329 ^ 19 * B.P.p ^ 31 * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18)
            = B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18 * (5329 * B.P.p) ^ 19 := by ring
          _ ≤ B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
          _ = 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 24 * B.r₂ ^ 10 * ((B.q * B.r₂) ^ 8 * B.q ^ 18) := by ring
          _ < 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 24 * B.r₂ ^ 10 * ((4 * B.r₁ ^ 3) ^ 8 * (2 * B.r₂) ^ 18) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw8 h2r2 (by positivity)) (by positivity)
          _ = (4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) *
                (B.P.p ^ 6 * B.q ^ 6 * B.r₁ ^ 12 * B.r₂ ^ 5) ^ 2 := by ring
          _ < (4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) * (128 * n ^ 3) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (128 ^ 2 * 4 ^ 8 * 2 ^ 18 * 1801 ^ 19) * n ^ 6 * (B.q ^ 38 * B.r₁ ^ 24 * B.r₂ ^ 18) := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (by decide) (by norm_num) hfinal
    · -- `S6_sq`: `r₁^2 < 2 * s_rem^2` ⇒ `q^2 * r₂^12 < 8 * (p+1)^6` ⇒ `P.p ≤ 10 ^ 10`!
      have hs2 : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
      have h4r25_s : 4 * B.r₂ ^ 5 * D.s_rem ^ 3 < (B.P.p + 1) ^ 3 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 6)) h4r25_sv
      have hq2_r212 : B.q ^ 2 * B.r₂ ^ 12 < 8 * (B.P.p + 1) ^ 6 := by
        have hsq := Nat.pow_lt_pow_left h4r25_s (by decide : 2 ≠ 0)
        have hs3 := Nat.pow_lt_pow_left hs2 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw2 2
        refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
        calc 2 * (B.q ^ 2 * B.r₂ ^ 12) = 2 * B.r₂ ^ 10 * (B.q * B.r₂) ^ 2 := by ring
          _ ≤ 2 * B.r₂ ^ 10 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 32 * B.r₂ ^ 10 * (B.r₁ ^ 2) ^ 3 := by ring
          _ < 32 * B.r₂ ^ 10 * (2 * D.s_rem ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hs3 (by positivity)
          _ = 16 * (4 * B.r₂ ^ 5 * D.s_rem ^ 3) ^ 2 := by ring
          _ < 16 * ((B.P.p + 1) ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2 * (8 * (B.P.p + 1) ^ 6) := by ring
      have hp7 : (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 < (8 * 1801 * 7204 ^ 6 * 225 ^ 6) * B.P.p ^ 6 := by
        have hr6 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 6 ≠ 0)
        have h6 := Nat.pow_le_pow_left B.hp1_le 6
        calc (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 = 224 ^ 6 * ((5329 * B.P.p) * (5329 * B.P.p) ^ 6) := by ring
          _ < 224 ^ 6 * ((1801 * B.q ^ 2) * (7204 * B.r₂ ^ 2) ^ 6) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt B.hp_q2 hr6 (by positivity)) (by decide)
          _ = 1801 * 7204 ^ 6 * 224 ^ 6 * (B.q ^ 2 * B.r₂ ^ 12) := by ring
          _ < 1801 * 7204 ^ 6 * 224 ^ 6 * (8 * (B.P.p + 1) ^ 6) := Nat.mul_lt_mul_of_pos_left hq2_r212 (by decide)
          _ = 8 * 1801 * 7204 ^ 6 * (224 * (B.P.p + 1)) ^ 6 := by ring
          _ ≤ 8 * 1801 * 7204 ^ 6 * (225 * B.P.p) ^ 6 := Nat.mul_le_mul_left _ h6
          _ = (8 * 1801 * 7204 ^ 6 * 225 ^ 6) * B.P.p ^ 6 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 7 * 224 ^ 6) * B.P.p < 8 * 1801 * 7204 ^ 6 * 225 ^ 6 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 6) ?_
          simpa only [show B.P.p * B.P.p ^ 6 = B.P.p ^ 7 by ring, mul_assoc] using hp7
        have hcoef : 8 * 1801 * 7204 ^ 6 * 225 ^ 6 ≤ (5329 ^ 7 * 224 ^ 6) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · exact close_S3 hS3
    · exact close_S3 hS3
    · exact close_S3 hS3
    · exact close_S3 hS3
    · simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      exact c2c_exit7b_len2_tw2_S4S5 B hM D ht_val ht_p ht_odd ht_mod3 ht7 hj₀_eq ht_r2 hn_main h2r2t_le htw2 hS4 hS5
    · -- `S4 + S6`: `16 * r₁^2 * r₂^3 < 9 * (p+1)^2`
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨j₀, by rw [hj₀_eq, mul_comm]⟩
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      obtain ⟨y₀, hy₀_mem, _, _, _, h2r1_3y02, _⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd D.hs_pos (Nat.dvd_of_mem_primeFactors hy₀_mem)
      have hs1 : 2 * B.r₁ < 3 * D.s_rem ^ 2 :=
        lt_of_lt_of_le h2r1_3y02 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hy₀_le 2))
      have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
      have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2ts 2
        calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 = 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁)) := by ring
          _ < 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.s_rem ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 hs1) (by positivity)
          _ = 9 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
          _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
      exact close_16r12 h16
    · exact close_S7 hS7
    · exact c2c_exit7b_len2_tw2_S5S6 B hM D ht_val ht_p ht_odd hj₀_eq hr22_2t3 hn3 h2r2t_le htw2 hS5 hS6
    · exact close_S7 hS7
    · exact close_S7 hS7
  · exact c2c_tw3_len_ge2_close_43_72 B hM (by simp) htw3

/-- Legacy `49/82` wrapper for Exit 7b on `|L| = 2`. -/
theorem c2c_close_exit7b_len2_49_82 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_exit7b_len2_43_72 B hM D hr2_t ht_r2)

/-! ### Block 4 — Exits 4 & 5 (Non-`S3` Sources on `|L| ∈ {1, 2}`) and Master Reduction Theorem -/

/-- **[Complete Closure of Exit 4 (`r₂ ∣ r₁^2 + r₁ + 1`) on `|L| = 1`, Non-`S3` — `43/72`]**:
Uses `c2_no_twin_reciprocity` (`p^2 < 38 * r₂^3`) — zero `Tw` split needed! -/
theorem c2c_close_len1_exit4_nonS3_43_72 {n : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hr2_r1 : B.r₂ ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hr2_p1 : B.r₂ ∣ B.P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right B.hr₂_h 2
  have hNTR : B.P.p ^ 2 < 38 * B.r₂ ^ 3 :=
    c2_no_twin_reciprocity B.hq_p (by have := B.hq73; omega) (by have := B.hr1_17; omega)
      B.hr₁_lt_r₂ B.hk3 B.hk_eq ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ B.hq_r2 hr2_r1 hr2_p1
  have hcop_qr2 : Nat.Coprime B.q B.r₂ :=
    (Nat.coprime_primes B.hq_p B.hr₂_p).mpr fun h ↦ B.hq_nh (h ▸ B.hr₂_h)
  have h2qr2 : 2 * B.q * B.r₂ < 3 * B.r₁ ^ 2 := by
    have hd := hcop_qr2.mul_dvd_of_dvd_of_dvd ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ hr2_r1
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    linarith
  have h2q_3r1 : 2 * B.q < 3 * B.r₁ := by
    have h1 : 2 * B.q * B.r₁ < 3 * B.r₁ * B.r₁ := by
      calc 2 * B.q * B.r₁ < 2 * B.q * B.r₂ := Nat.mul_lt_mul_of_pos_left B.hr₁_lt_r₂ (by positivity)
        _ < 3 * B.r₁ ^ 2 := h2qr2
        _ = 3 * B.r₁ * B.r₁ := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hPL_eq : ([B.r₂] : List ℕ).prod = B.r₂ := by simp
  have hh_le : 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hn_base : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ < 2 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hw_pos 2)))
      (by simpa only [mul_assoc] using hn_main)
  -- `EXFALSO` closer for `S7` (`r₁ ∣ σ(v₁^2)`)
  have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS7 ↦ by
    have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
    have h2r2v : 2 * B.r₂ * D.v₁ ^ 2 ≤ B.P.p + 1 := by
      have : 2 * B.r₂ * 1 * D.v₁ ^ 2 ≤ 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ D.hs_pos)
      linarith
    have hr1r2 : B.r₁ * B.r₂ < B.P.p + 1 := by
      have : B.r₁ * B.r₂ < 2 * B.r₂ * D.v₁ ^ 2 := by
        calc B.r₁ * B.r₂ < (2 * D.v₁ ^ 2) * B.r₂ := Nat.mul_lt_mul_of_pos_right hr1_lt hr2pos
          _ = 2 * B.r₂ * D.v₁ ^ 2 := by ring
      omega
    have hcontra : (2 * 73 * 224 ^ 2) * B.P.p ^ 2 < (114 * 225 ^ 2) * B.P.p ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hr1r2 (by decide : 2 ≠ 0)
      have hp12 := Nat.pow_le_pow_left B.hp1_le 2
      calc (2 * 73 * 224 ^ 2) * B.P.p ^ 2 ≤ (2 * B.q * 224 ^ 2) * B.P.p ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 B.hq73))
        _ < (2 * B.q * 224 ^ 2) * (38 * B.r₂ ^ 3) := Nat.mul_lt_mul_of_pos_left hNTR (by positivity)
        _ = 38 * 224 ^ 2 * B.r₂ ^ 2 * (2 * B.q * B.r₂) := by ring
        _ < 38 * 224 ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qr2 (by positivity)
        _ = 114 * 224 ^ 2 * (B.r₁ * B.r₂) ^ 2 := by ring
        _ < 114 * 224 ^ 2 * (B.P.p + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 114 * (224 * (B.P.p + 1)) ^ 2 := by ring
        _ ≤ 114 * (225 * B.P.p) ^ 2 := Nat.mul_le_mul_left 114 hp12
        _ = (114 * 225 ^ 2) * B.P.p ^ 2 := by ring
    exfalso; have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
  have hnot_tail : ¬ (B.r₁ ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) := by
    simp only [List.tail_cons, List.map_nil, List.prod_nil]; exact fun h ↦ by have := Nat.le_of_dvd (by decide) h; have := B.hr1_17; omega
  have hnot_tail2 : ¬ (B.r₁ ^ 2 ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
    fun h ↦ hnot_tail (dvd_trans (dvd_pow_self _ (by decide)) h)
  rcases c2c_r1_sq_source_split B hM D with
    hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
    ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
  · -- `S1`: `10658 * p < 16209 * q` ⇒ `(a = 20, b = 3)`
    have hr1_le_k : B.r₁ ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hS1
    have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by
      rw [← B.hk_eq]; nlinarith only [B.hq73]
    have hp_q : 10658 * B.P.p < 16209 * B.q := by
      have hmul : 10658 * B.P.p * B.q < 16209 * B.q * B.q := by
        calc 10658 * B.P.p * B.q = 5329 * B.P.p * (2 * B.q) := by ring
          _ < 5329 * B.P.p * (3 * B.r₁) := Nat.mul_lt_mul_of_pos_left h2q_3r1 (by positivity)
          _ = 3 * (5329 * (B.r₁ * B.P.p)) := by ring
          _ ≤ 3 * (5329 * (B.k * B.P.p)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hr1_le_k))
          _ ≤ 3 * (5403 * B.q ^ 2) := Nat.mul_le_mul_left 3 hq_kp
          _ = 16209 * B.q * B.q := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hfinal : (2 ^ 6 * 10658 ^ 12) * B.P.p ^ 20 < (8 * 38 * 3 ^ 6 * 16209 ^ 12) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hn_base (by decide : 3 ≠ 0)
      have hq6 := Nat.pow_lt_pow_left h2q_3r1 (by decide : 6 ≠ 0)
      have hp12 := Nat.pow_lt_pow_left hp_q (by decide : 12 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := 16209 ^ 12) ?_
      calc (2 ^ 6 * 10658 ^ 12) * B.P.p ^ 20 * 16209 ^ 12
          = 2 ^ 6 * 16209 ^ 12 * B.P.p ^ 6 * (B.P.p ^ 2 * (10658 * B.P.p) ^ 12) := by ring
        _ < 2 ^ 6 * 16209 ^ 12 * B.P.p ^ 6 * ((38 * B.r₂ ^ 3) * (16209 * B.q) ^ 12) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hNTR hp12) (by positivity)
        _ = 38 * 16209 ^ 12 * 16209 ^ 12 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (2 * B.q) ^ 6 := by ring
        _ < 38 * 16209 ^ 12 * 16209 ^ 12 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (3 * B.r₁) ^ 6 :=
            Nat.mul_lt_mul_of_pos_left hq6 (by positivity)
        _ = 38 * 3 ^ 6 * 16209 ^ 12 * 16209 ^ 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) ^ 3 := by ring
        _ < 38 * 3 ^ 6 * 16209 ^ 12 * 16209 ^ 12 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (8 * 38 * 3 ^ 6 * 16209 ^ 12) * n ^ 3 * 16209 ^ 12 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 20) (b := 3) (by decide) (by norm_num) hfinal
  · -- `S2`: `36 * q < K^4` + `p^10 * q^9 < 27 * 38^2 * n^3` ⇒ `(a = 16, b = 3, k = 12)`
    have hK4_r1 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
    have hK4_q : 36 * B.q < (B.P.m / radical B.P.m) ^ 4 := by
      have h1 : 3 * (36 * B.q) < 3 * (B.P.m / radical B.P.m) ^ 4 := by
        calc 3 * (36 * B.q) = 54 * (2 * B.q) := by ring
          _ < 54 * (3 * B.r₁) := Nat.mul_lt_mul_of_pos_left h2q_3r1 (by decide)
          _ = 3 * (54 * B.r₁) := by ring
          _ < 3 * (B.P.m / radical B.P.m) ^ 4 := Nat.mul_lt_mul_of_pos_left hK4_r1 (by decide)
      exact Nat.lt_of_mul_lt_mul_left h1
    have hp10q9 : B.P.p ^ 10 * B.q ^ 9 < (27 * 38 ^ 2) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hn_base (by decide : 3 ≠ 0)
      have hqr3 := Nat.pow_lt_pow_left h2qr2 (by decide : 3 ≠ 0)
      have hN2 := Nat.pow_lt_pow_left hNTR (by decide : 2 ≠ 0)
      have hmul : 8 * (B.P.p ^ 10 * B.q ^ 9) < 8 * ((27 * 38 ^ 2) * n ^ 3) := by
        calc 8 * (B.P.p ^ 10 * B.q ^ 9) = B.P.p ^ 6 * B.q ^ 6 * (2 * B.q) ^ 3 * (B.P.p ^ 2) ^ 2 := by ring
          _ < B.P.p ^ 6 * B.q ^ 6 * (2 * B.q) ^ 3 * (38 * B.r₂ ^ 3) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left hN2 (by positivity)
          _ = 38 ^ 2 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (2 * B.q * B.r₂) ^ 3 := by ring
          _ < 38 ^ 2 * B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3 * (3 * B.r₁ ^ 2) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left hqr3 (by positivity)
          _ = 27 * 38 ^ 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) ^ 3 := by ring
          _ < 27 * 38 ^ 2 * (2 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
          _ = 8 * ((27 * 38 ^ 2) * n ^ 3) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : (36 ^ 3 * 5329 ^ 6) * B.P.p ^ 16 < (27 * 38 ^ 2 * 1801 ^ 6) * n ^ 3 * (B.P.m / radical B.P.m) ^ 12 := by
      have hK3 := Nat.pow_lt_pow_left hK4_q (by decide : 3 ≠ 0)
      have hq6 := Nat.pow_le_pow_left B.hp_q2 6
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 12) ?_
      calc (36 ^ 3 * 5329 ^ 6) * B.P.p ^ 16 * B.q ^ 12
          = 36 ^ 3 * B.P.p ^ 10 * B.q ^ 12 * (5329 * B.P.p) ^ 6 := by ring
        _ ≤ 36 ^ 3 * B.P.p ^ 10 * B.q ^ 12 * (1801 * B.q ^ 2) ^ 6 := Nat.mul_le_mul_left _ hq6
        _ = 1801 ^ 6 * B.q ^ 12 * ((B.P.p ^ 10 * B.q ^ 9) * (36 * B.q) ^ 3) := by ring
        _ < 1801 ^ 6 * B.q ^ 12 * (((27 * 38 ^ 2) * n ^ 3) * ((B.P.m / radical B.P.m) ^ 4) ^ 3) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hp10q9 hK3) (by positivity)
        _ = (27 * 38 ^ 2 * 1801 ^ 6) * n ^ 3 * (B.P.m / radical B.P.m) ^ 12 * B.q ^ 12 := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 16) (b := 3) (k := 12)
      (by decide) (by decide) (by norm_num) hfinal
  · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
  · exact absurd hS4sq hnot_tail2
  · -- `S5_sq`: `p^2 * q^2 * r₁^4 * r₂ < 4 * n` ⇒ `(a = 18, b = 3)`
    have hr1sq_w : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
    have hn_s5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ < 4 * n := by
      calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * B.r₁ ^ 2 := by ring
        _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr1sq_w (by positivity)
        _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) * D.s_rem :=
            Nat.le_mul_of_pos_right _ D.hs_pos
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 4 * n := by ring
    have hfinal : 5329 ^ 6 * B.P.p ^ 18 < (729 * 38 ^ 3 * 1801 ^ 6) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hn_s5 (by decide : 3 ≠ 0)
      have hqr6 := Nat.pow_lt_pow_left h2qr2 (by decide : 6 ≠ 0)
      have hN3 := Nat.pow_lt_pow_left hNTR (by decide : 3 ≠ 0)
      have hq6 := Nat.pow_le_pow_left B.hp_q2 6
      refine Nat.lt_of_mul_lt_mul_right (a := 64 * B.q ^ 12) ?_
      calc 5329 ^ 6 * B.P.p ^ 18 * (64 * B.q ^ 12)
          = 64 * B.P.p ^ 12 * B.q ^ 12 * (5329 * B.P.p) ^ 6 := by ring
        _ ≤ 64 * B.P.p ^ 12 * B.q ^ 12 * (1801 * B.q ^ 2) ^ 6 := Nat.mul_le_mul_left _ hq6
        _ = 1801 ^ 6 * B.P.p ^ 6 * B.q ^ 18 * (2 * B.q) ^ 6 * (B.P.p ^ 2) ^ 3 := by ring
        _ < 1801 ^ 6 * B.P.p ^ 6 * B.q ^ 18 * (2 * B.q) ^ 6 * (38 * B.r₂ ^ 3) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left hN3 (by positivity)
        _ = 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3) * (2 * B.q * B.r₂) ^ 6 := by ring
        _ < 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (B.P.p ^ 6 * B.q ^ 6 * B.r₂ ^ 3) * (3 * B.r₁ ^ 2) ^ 6 :=
            Nat.mul_lt_mul_of_pos_left hqr6 (by positivity)
        _ = 729 * 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂) ^ 3 := by ring
        _ < 729 * 38 ^ 3 * 1801 ^ 6 * B.q ^ 12 * (4 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (729 * 38 ^ 3 * 1801 ^ 6) * n ^ 3 * (64 * B.q ^ 12) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 18) (b := 3) (by decide) (by norm_num) hfinal
  · -- `S6_sq`: `EXFALSO` (`4 * 73 * 224^2 ≥ 114 * 225^2`)
    have hr1sq_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
    have h2r2s : 2 * B.r₂ * D.s_rem ≤ B.P.p + 1 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
    have hcontra : (4 * 73 * 224 ^ 2) * B.P.p ^ 2 < (114 * 225 ^ 2) * B.P.p ^ 2 := by
      have hsq := Nat.pow_le_pow_left h2r2s 2
      have hp12 := Nat.pow_le_pow_left B.hp1_le 2
      calc (4 * 73 * 224 ^ 2) * B.P.p ^ 2 ≤ (4 * B.q * 224 ^ 2) * B.P.p ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 B.hq73))
        _ < (4 * B.q * 224 ^ 2) * (38 * B.r₂ ^ 3) := Nat.mul_lt_mul_of_pos_left hNTR (by positivity)
        _ = 76 * 224 ^ 2 * B.r₂ ^ 2 * (2 * B.q * B.r₂) := by ring
        _ < 76 * 224 ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qr2 (by positivity)
        _ = 228 * 224 ^ 2 * B.r₂ ^ 2 * B.r₁ ^ 2 := by ring
        _ < 228 * 224 ^ 2 * B.r₂ ^ 2 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1sq_s (by positivity)
        _ = 114 * 224 ^ 2 * (2 * B.r₂ * D.s_rem) ^ 2 := by ring
        _ ≤ 114 * 224 ^ 2 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
        _ = 114 * (224 * (B.P.p + 1)) ^ 2 := by ring
        _ ≤ 114 * (225 * B.P.p) ^ 2 := Nat.mul_le_mul_left 114 hp12
        _ = (114 * 225 ^ 2) * B.P.p ^ 2 := by ring
    exfalso; have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · -- `S5 + S6`: `8 * p^4 * q^4 * r₁^7 * r₂^2 < 108 * n^2` ⇒ `(a = 33, b = 6)`
    have h2r1_3s : 2 * B.r₁ < 3 * D.s_rem ^ 2 := by
      obtain ⟨_, _, _, _, _, _, h⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      exact h
    have h2r1_3w : 2 * B.r₁ < 3 * D.w_rem ^ 2 := by
      have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
      have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
        rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
        have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
        have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
        have hf1 : D.w_rem.factorization x = 1 := by omega
        rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
        exact sigma_one_prime_sq_c2c hxp
      rw [hσw_eq] at hS5
      obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
      have hw_p := Nat.prime_of_mem_primeFactors hw_mem
      have hw_odd := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hw_pf w hw_mem).1
      have hw_le : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
        (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw_le 2))
    have hn2 : 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2 < 108 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
      have hw2 := Nat.pow_lt_pow_left h2r1_3w (by decide : 2 ≠ 0)
      calc 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2
          = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((2 * B.r₁) * (2 * B.r₁) ^ 2) := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((3 * D.s_rem ^ 2) * (3 * D.w_rem ^ 2) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1_3s hw2) (by positivity)
        _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
        _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 108 * n ^ 2 := by ring
    have hfinal : (512 * 17 * 17 * 2 ^ 10 * 5329 ^ 11) * B.P.p ^ 33 <
        (108 ^ 3 * 3 ^ 10 * 38 ^ 5 * 1801 ^ 11) * n ^ 6 := by
      have h3 := Nat.pow_lt_pow_left hn2 (by decide : 3 ≠ 0)
      have hqr10 := Nat.pow_lt_pow_left h2qr2 (by decide : 10 ≠ 0)
      have hN5 := Nat.pow_lt_pow_left hNTR (by decide : 5 ≠ 0)
      have hq11 := Nat.pow_le_pow_left B.hp_q2 11
      have hr2_17 : 17 ≤ B.r₂ := le_trans B.hr1_17 (le_of_lt B.hr₁_lt_r₂)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 22) ?_
      calc (512 * 17 * 17 * 2 ^ 10 * 5329 ^ 11) * B.P.p ^ 33 * B.q ^ 22
          = 512 * 2 ^ 10 * B.P.p ^ 22 * B.q ^ 22 * (17 * 17) * (5329 * B.P.p) ^ 11 := by ring
        _ ≤ 512 * 2 ^ 10 * B.P.p ^ 22 * B.q ^ 22 * (B.r₁ * B.r₂) * (1801 * B.q ^ 2) ^ 11 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 hr2_17)) hq11
        _ = 512 * 1801 ^ 11 * B.P.p ^ 12 * B.q ^ 34 * B.r₁ * B.r₂ * (2 * B.q) ^ 10 * (B.P.p ^ 2) ^ 5 := by ring
        _ < 512 * 1801 ^ 11 * B.P.p ^ 12 * B.q ^ 34 * B.r₁ * B.r₂ * (2 * B.q) ^ 10 * (38 * B.r₂ ^ 3) ^ 5 :=
            Nat.mul_lt_mul_of_pos_left hN5 (by positivity)
        _ = 512 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (B.P.p ^ 12 * B.q ^ 12 * B.r₁ * B.r₂ ^ 6) * (2 * B.q * B.r₂) ^ 10 := by ring
        _ < 512 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (B.P.p ^ 12 * B.q ^ 12 * B.r₁ * B.r₂ ^ 6) * (3 * B.r₁ ^ 2) ^ 10 :=
            Nat.mul_lt_mul_of_pos_left hqr10 (by positivity)
        _ = 3 ^ 10 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2) ^ 3 := by ring
        _ < 3 ^ 10 * 38 ^ 5 * 1801 ^ 11 * B.q ^ 22 * (108 * n ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (108 ^ 3 * 3 ^ 10 * 38 ^ 5 * 1801 ^ 11) * n ^ 6 * B.q ^ 22 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 33) (b := 6) (by decide) (by norm_num) hfinal
  · exact close_S7 hS7
  · exact close_S7 hS7

/-- Legacy `49/82` wrapper for Exit 4 on `|L| = 1`, Non-`S3`. -/
theorem c2c_close_len1_exit4_nonS3_49_82 {n : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hr2_r1 : B.r₂ ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_len1_exit4_nonS3_43_72 B hM D hr2_r1 hnotS3)

private theorem c2c_len2_exit4_S4S6 {n t c₀ : ℕ} (B : C2CBase n)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_p : t.Prime) (ht_odd : Odd t)
    (hc₀_eq : t ^ 2 + t + 1 = c₀ * B.r₂) (hRes6 : B.P.p ^ 2 < 286 * t ^ 7)
    (h2qt : 2 * B.q * t < 3 * B.r₁ ^ 2) (hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1)
    (hS4 : B.r₁ ∣ t ^ 2 + t + 1) (hS6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
    have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨c₀, by rw [hc₀_eq, mul_comm]⟩
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
    linarith
  obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
    (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
    (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
  have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
  have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left h2r2ts 2
    calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 = 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁)) := by ring
      _ < 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.s_rem ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 h2r1_3s) (by positivity)
      _ = 9 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
      _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
  have h1024 : 1024 * B.q ^ 2 * t ^ 2 * B.r₂ ^ 6 < 729 * (B.P.p + 1) ^ 4 := by
    have hsq := Nat.pow_lt_pow_left h16 (by decide : 2 ≠ 0)
    have h2 := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
    calc 1024 * B.q ^ 2 * t ^ 2 * B.r₂ ^ 6 = 256 * B.r₂ ^ 6 * (2 * B.q * t) ^ 2 := by ring
      _ < 256 * B.r₂ ^ 6 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 9 * (16 * B.r₁ ^ 2 * B.r₂ ^ 3) ^ 2 := by ring
      _ < 9 * (9 * (B.P.p + 1) ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 729 * (B.P.p + 1) ^ 4 := by ring
  have hp32 : ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * B.P.p ^ 32 <
      ((729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28) * B.P.p ^ 28 := by
    have h7 := Nat.pow_lt_pow_left h1024 (by decide : 7 ≠ 0)
    have hR2 := Nat.pow_lt_pow_left hRes6 (by decide : 2 ≠ 0)
    have hq7 := Nat.pow_le_pow_left B.hp_q2 7
    have hr21 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 21 ≠ 0)
    have h28 := Nat.pow_le_pow_left B.hp1_le 28
    calc ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * B.P.p ^ 32
        = (1024 ^ 7 * 224 ^ 28) * (((5329 * B.P.p) ^ 7 * (5329 * B.P.p) ^ 21) * (B.P.p ^ 2) ^ 2) := by ring
      _ < (1024 ^ 7 * 224 ^ 28) * (((1801 * B.q ^ 2) ^ 7 * (7204 * B.r₂ ^ 2) ^ 21) * (286 * t ^ 7) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_le_of_lt hq7 hr21 (by positivity)) hR2) (by decide)
      _ = (1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 224 ^ 28 * (1024 * B.q ^ 2 * t ^ 2 * B.r₂ ^ 6) ^ 7 := by ring
      _ < (1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 224 ^ 28 * (729 * (B.P.p + 1) ^ 4) ^ 7 :=
          Nat.mul_lt_mul_of_pos_left h7 (by positivity)
      _ = (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * (224 * (B.P.p + 1)) ^ 28 := by ring
      _ ≤ (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * (225 * B.P.p) ^ 28 := Nat.mul_le_mul_left _ h28
      _ = ((729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28) * B.P.p ^ 28 := by ring
  have hp_le : B.P.p ≤ 10 ^ 10 := by
    have h1 : ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * B.P.p ^ 4 < (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28 := by
      refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 28) ?_
      simpa only [show B.P.p ^ 4 * B.P.p ^ 28 = B.P.p ^ 32 by ring, mul_assoc] using hp32
    have hcoef : (729 * 1801 * 7204 ^ 3) ^ 7 * 286 ^ 2 * 225 ^ 28 ≤ ((1024 * 5329 ^ 4) ^ 7 * 224 ^ 28) * (10 ^ 10) ^ 4 := by norm_num
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _)
      (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
  exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

private theorem c2c_len2_exit4_S5S6 {n t : ℕ} (B : C2CBase n)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (ht_p : t.Prime) (_ht5 : 5 ≤ t) (hRes6 : B.P.p ^ 2 < 286 * t ^ 7)
    (h2qt : 2 * B.q * t < 3 * B.r₁ ^ 2)
    (hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n)
    (hS5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2)) (hS6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos; have htpos := ht_p.pos
  obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
    (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
    (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
  have h2r1_3w : 2 * B.r₁ < 3 * D.w_rem ^ 2 := by
    have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
    have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
      have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
      have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
      have hf1 : D.w_rem.factorization x = 1 := by omega
      rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
      exact sigma_one_prime_sq_c2c hxp
    rw [hσw_eq] at hS5
    obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
    have hw_p := Nat.prime_of_mem_primeFactors hw_mem
    have hw_odd := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hw_pf w hw_mem).1
    have hw_le : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
      (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw_le 2))
  have h8_72 : 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2 * t ^ 2 < 108 * n ^ 2 := by
    have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
    have hw2 := Nat.pow_lt_pow_left h2r1_3w (by decide : 2 ≠ 0)
    calc 8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2 * t ^ 2
        = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * ((2 * B.r₁) * (2 * B.r₁) ^ 2) := by ring
      _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * t ^ 2 * ((3 * D.s_rem ^ 2) * (3 * D.w_rem ^ 2) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1_3s hw2) (by positivity)
      _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
      _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 108 * n ^ 2 := by ring
  -- Core 7: raise `h8_72` to 28 (`a = 289, b = 56`, exact `t^154 = (t^7)^22`!)
  have hfinal : (8 ^ 28 * 2 ^ 98 * 5329 ^ 133) * B.P.p ^ 289 <
      (108 ^ 28 * 3 ^ 98 * 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28) * n ^ 56 := by
    have h28 := Nat.pow_lt_pow_left h8_72 (by decide : 28 ≠ 0)
    have hqt98 := Nat.pow_lt_pow_left h2qt (by decide : 98 ≠ 0)
    have hR22 := Nat.pow_lt_pow_left hRes6 (by decide : 22 ≠ 0)
    have hq105 := Nat.pow_le_pow_left B.hp_q2 105
    have hr28 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 28 ≠ 0)
    refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 112) ?_
    calc (8 ^ 28 * 2 ^ 98 * 5329 ^ 133) * B.P.p ^ 289 * B.q ^ 112
        = (8 ^ 28 * 2 ^ 98 * B.P.p ^ 112 * B.q ^ 112) *
            ((B.P.p ^ 2) ^ 22 * ((5329 * B.P.p) ^ 105 * (5329 * B.P.p) ^ 28)) := by ring
      _ < (8 ^ 28 * 2 ^ 98 * B.P.p ^ 112 * B.q ^ 112) *
            ((286 * t ^ 7) ^ 22 * ((1801 * B.q ^ 2) ^ 105 * (7204 * B.r₂ ^ 2) ^ 28)) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_lt_of_lt hR22 (Nat.mul_lt_mul_of_le_of_lt hq105 hr28 (by positivity))) (by positivity)
      _ = 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28 * B.q ^ 112 *
            (8 ^ 28 * B.P.p ^ 112 * B.q ^ 112 * B.r₂ ^ 56 * t ^ 56) * (2 * B.q * t) ^ 98 := by ring
      _ < 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28 * B.q ^ 112 *
            (8 ^ 28 * B.P.p ^ 112 * B.q ^ 112 * B.r₂ ^ 56 * t ^ 56) * (3 * B.r₁ ^ 2) ^ 98 :=
          Nat.mul_lt_mul_of_pos_left hqt98 (by positivity)
      _ = 3 ^ 98 * 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28 * B.q ^ 112 *
            (8 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 2 * t ^ 2) ^ 28 := by ring
      _ < 3 ^ 98 * 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28 * B.q ^ 112 * (108 * n ^ 2) ^ 28 :=
          Nat.mul_lt_mul_of_pos_left h28 (by positivity)
      _ = (108 ^ 28 * 3 ^ 98 * 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28) * n ^ 56 * B.q ^ 112 := by ring
  have hconst : 108 ^ 28 * 3 ^ 98 * 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28 ≤
      (8 ^ 28 * 2 ^ 98 * 5329 ^ 133) * 15 ^ (2 * 289) :=
    le_trans (by norm_num : 108 ^ 28 * 3 ^ 98 * 286 ^ 22 * 1801 ^ 105 * 7204 ^ 28 ≤
        (8 ^ 28 * 2 ^ 98 * 5329 ^ 133) * 15 ^ 100)
      (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (a := 15) (by decide) (by decide : 100 ≤ 2 * 289)))
  exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 289) (b := 56) (by decide) hconst hfinal

/-- **[Complete Closure of Exit 4 (`t ∣ r₁^2 + r₁ + 1`) on `|L| = 2`, Non-`S3` — `43/72`]**:
Uses `c2_resultant_Res6` (`p^2 < 286 * t^7`) — zero `Tw` split needed! -/
theorem c2c_close_len2_exit4_nonS3_43_72 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have ht_val := hM.hval t (by simp)
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_val.1
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc B.hodd B.P ht_val.1
  have htpos := ht_p.pos
  have ht5 : 5 ≤ t := by have h2 := ht_p.two_le; have hmod := Nat.odd_iff.mp ht_odd; have := ht_val.2.1; omega
  obtain ⟨c₀, hc₀_raw⟩ := hr2_t
  have hc₀_eq : t ^ 2 + t + 1 = c₀ * B.r₂ := by rw [hc₀_raw, mul_comm]
  have hc₀1 : 1 ≤ c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hc₀_eq; omega
  have ht_p1 : t ∣ B.P.p + 1 := by
    rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right ht_val.2.2.2.1 2
  have hRes6 : B.P.p ^ 2 < 286 * t ^ 7 :=
    c2_resultant_Res6 B.hq_p (by have := B.hq73; omega) ht5 B.hr₁_lt_r₂ B.hk3 hc₀1
      B.hk_eq ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ B.hq_r2 ht_r1 hc₀_eq ht_p1
  have hcop_qt : Nat.Coprime B.q t :=
    (Nat.coprime_primes B.hq_p ht_p).mpr fun h ↦ B.hq_nh (h ▸ ht_val.2.2.2.1)
  have h2qt : 2 * B.q * t < 3 * B.r₁ ^ 2 := by
    have hd := hcop_qt.mul_dvd_of_dvd_of_dvd ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ ht_r1
    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    linarith
  have h2qt_r2 : 2 * B.q * t < 3 * B.r₂ ^ 2 :=
    lt_of_lt_of_le h2qt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (le_of_lt B.hr₁_lt_r₂) 2))
  have hPL_eq : ([B.r₂, t] : List ℕ).prod = B.r₂ * t := by simp
  have hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have h2r2t_le : 2 * B.r₂ * t ≤ B.P.p + 1 :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)))
      (by simpa only [mul_assoc] using hh_le)
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hn_base : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t < 2 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hw_pos 2)))
      (by simpa only [mul_assoc] using hn_main)
  have h8qt : 8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5 < 108 * n ^ 2 := by
    have hsq := Nat.pow_lt_pow_left hn_base (by decide : 2 ≠ 0)
    have h1 := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
    calc 8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5 = B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((2 * B.q * t) ^ 2 * (2 * B.q * t)) := by ring
      _ < B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((3 * B.r₁ ^ 2) ^ 2 * (3 * B.r₂ ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2qt_r2) (by positivity)
      _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) ^ 2 := by ring
      _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 108 * n ^ 2 := by ring
  -- `S7` closer: `p^15 < C * p^14` ⇒ `p ≤ 10^11`
  have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS7 ↦ by
    have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
    have h2r2tv : 2 * B.r₂ * t * D.v₁ ^ 2 ≤ B.P.p + 1 := by
      have : 2 * B.r₂ * t * 1 * D.v₁ ^ 2 ≤ 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ D.hs_pos)
      linarith
    have hr1r2t : B.r₁ * B.r₂ * t < B.P.p + 1 := by
      have : B.r₁ * B.r₂ * t < 2 * B.r₂ * t * D.v₁ ^ 2 := by
        calc B.r₁ * B.r₂ * t < (2 * D.v₁ ^ 2) * (B.r₂ * t) := by
              rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hr1_lt (by positivity)
          _ = 2 * B.r₂ * t * D.v₁ ^ 2 := by ring
      omega
    have h4q2 : 4 * B.q ^ 2 * t ^ 4 < 9 * (B.P.p + 1) ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hr1r2t (by decide : 2 ≠ 0)
      calc 4 * B.q ^ 2 * t ^ 4 = t ^ 2 * ((2 * B.q * t) * (2 * B.q * t)) := by ring
        _ < t ^ 2 * ((3 * B.r₁ ^ 2) * (3 * B.r₂ ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2qt h2qt_r2) (by positivity)
        _ = 9 * (B.r₁ * B.r₂ * t) ^ 2 := by ring
        _ < 9 * (B.P.p + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
    have hp15 : ((4 * 5329) ^ 7 * 224 ^ 14) * B.P.p ^ 15 < ((9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14) * B.P.p ^ 14 := by
      have h7 := Nat.pow_lt_pow_left h4q2 (by decide : 7 ≠ 0)
      have hR4 := Nat.pow_lt_pow_left hRes6 (by decide : 4 ≠ 0)
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      have h14 := Nat.pow_le_pow_left B.hp1_le 14
      calc ((4 * 5329) ^ 7 * 224 ^ 14) * B.P.p ^ 15
          = (4 ^ 7 * 224 ^ 14) * ((5329 * B.P.p) ^ 7 * (B.P.p ^ 2) ^ 4) := by ring
        _ < (4 ^ 7 * 224 ^ 14) * ((1801 * B.q ^ 2) ^ 7 * (286 * t ^ 7) ^ 4) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq7 hR4 (by positivity)) (by decide)
        _ = 1801 ^ 7 * 286 ^ 4 * 224 ^ 14 * (4 * B.q ^ 2 * t ^ 4) ^ 7 := by ring
        _ < 1801 ^ 7 * 286 ^ 4 * 224 ^ 14 * (9 * (B.P.p + 1) ^ 2) ^ 7 := Nat.mul_lt_mul_of_pos_left h7 (by positivity)
        _ = (9 * 1801) ^ 7 * 286 ^ 4 * (224 * (B.P.p + 1)) ^ 14 := by ring
        _ ≤ (9 * 1801) ^ 7 * 286 ^ 4 * (225 * B.P.p) ^ 14 := Nat.mul_le_mul_left _ h14
        _ = ((9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14) * B.P.p ^ 14 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((4 * 5329) ^ 7 * 224 ^ 14) * B.P.p < (9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 14) ?_
        simpa only [show B.P.p * B.P.p ^ 14 = B.P.p ^ 15 by ring, mul_assoc] using hp15
      have hcoef : (9 * 1801) ^ 7 * 286 ^ 4 * 225 ^ 14 ≤ ((4 * 5329) ^ 7 * 224 ^ 14) * 10 ^ 10 := by norm_num
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  rcases c2c_r1_sq_source_split B hM D with
    hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
    ⟨hS4, hS5⟩ | ⟨hS4, hS6⟩ | ⟨_, hS7⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
  · -- `S1`: `2 * 5329^2 * p^2 * t < 3 * 5403^2 * q^3` ⇒ `(a = 32, b = 6)`
    have hr1_le_k : B.r₁ ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hS1
    have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by rw [← B.hk_eq]; nlinarith only [B.hq73]
    have hp2t_q3 : (2 * 5329 ^ 2) * B.P.p ^ 2 * t < (3 * 5403 ^ 2) * B.q ^ 3 := by
      have hmul : ((2 * 5329 ^ 2) * B.P.p ^ 2 * t) * (B.q * B.r₁ ^ 2) < ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by
        have hr1p : (5329 * (B.r₁ * B.P.p)) ^ 2 ≤ (5403 * B.q ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hr1_le_k)) hq_kp) 2
        calc ((2 * 5329 ^ 2) * B.P.p ^ 2 * t) * (B.q * B.r₁ ^ 2)
            = (5329 * (B.r₁ * B.P.p)) ^ 2 * (2 * B.q * t) := by ring
          _ < (5403 * B.q ^ 2) ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_le_of_lt hr1p h2qt (by positivity)
          _ = ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hfinal : (512 * 5 * (2 * 5329 ^ 2) ^ 7) * B.P.p ^ 32 <
        (108 ^ 3 * (3 * 5403 ^ 2) ^ 7 * 286 ^ 3) * n ^ 6 := by
      have h3 := Nat.pow_lt_pow_left h8qt (by decide : 3 ≠ 0)
      have h7 := Nat.pow_lt_pow_left hp2t_q3 (by decide : 7 ≠ 0)
      have hR3 := Nat.pow_lt_pow_left hRes6 (by decide : 3 ≠ 0)
      calc (512 * 5 * (2 * 5329 ^ 2) ^ 7) * B.P.p ^ 32
          = 512 * B.P.p ^ 12 * (5 * (B.P.p ^ 2) ^ 3) * ((2 * 5329 ^ 2) * B.P.p ^ 2) ^ 7 := by ring
        _ < 512 * B.P.p ^ 12 * (t * (286 * t ^ 7) ^ 3) * ((2 * 5329 ^ 2) * B.P.p ^ 2) ^ 7 :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt ht5 hR3 (by positivity)) (by positivity))
              (by positivity)
        _ = 512 * 286 ^ 3 * B.P.p ^ 12 * t ^ 15 * ((2 * 5329 ^ 2) * B.P.p ^ 2 * t) ^ 7 := by ring
        _ < 512 * 286 ^ 3 * B.P.p ^ 12 * t ^ 15 * ((3 * 5403 ^ 2) * B.q ^ 3) ^ 7 :=
            Nat.mul_lt_mul_of_pos_left h7 (by positivity)
        _ = (3 * 5403 ^ 2) ^ 7 * 286 ^ 3 * (8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5) ^ 3 := by ring
        _ < (3 * 5403 ^ 2) ^ 7 * 286 ^ 3 * (108 * n ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (108 ^ 3 * (3 * 5403 ^ 2) ^ 7 * 286 ^ 3) * n ^ 6 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (by decide) (by norm_num) hfinal
  · -- `S2`: `1944 * q * t < K^8` ⇒ `(a = 73, b = 14, k = 112)`
    have hK4_r1 := c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2
    have hK8_qt : 1944 * B.q * t < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_r1 (by decide : 2 ≠ 0)
      have h1 : 3 * (1944 * B.q * t) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (1944 * B.q * t) = 54 ^ 2 * (2 * B.q * t) := by ring
          _ < 54 ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qt (by decide)
          _ = 3 * (54 * B.r₁) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hfinal : (8 ^ 7 * 1944 ^ 14 * 73 * 5329 ^ 31) * B.P.p ^ 73 <
        (108 ^ 7 * 286 ^ 7 * 1801 ^ 31) * n ^ 14 * (B.P.m / radical B.P.m) ^ 112 := by
      have h7 := Nat.pow_lt_pow_left h8qt (by decide : 7 ≠ 0)
      have hK14 := Nat.pow_lt_pow_left hK8_qt (by decide : 14 ≠ 0)
      have hR7 := Nat.pow_lt_pow_left hRes6 (by decide : 7 ≠ 0)
      have hq31 := Nat.pow_le_pow_left B.hp_q2 31
      calc (8 ^ 7 * 1944 ^ 14 * 73 * 5329 ^ 31) * B.P.p ^ 73
          = (8 ^ 7 * 1944 ^ 14 * B.P.p ^ 28) * ((73 * (5329 * B.P.p) ^ 31) * (B.P.p ^ 2) ^ 7) := by ring
        _ < (8 ^ 7 * 1944 ^ 14 * B.P.p ^ 28) * ((B.q * (1801 * B.q ^ 2) ^ 31) * (286 * t ^ 7) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul B.hq73 hq31) hR7 (by positivity)) (by positivity)
        _ = 286 ^ 7 * 1801 ^ 31 * ((8 * B.P.p ^ 4 * B.q ^ 7 * t ^ 5) ^ 7 * (1944 * B.q * t) ^ 14) := by ring
        _ < 286 ^ 7 * 1801 ^ 31 * ((108 * n ^ 2) ^ 7 * ((B.P.m / radical B.P.m) ^ 8) ^ 14) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h7 hK14) (by positivity)
        _ = (108 ^ 7 * 286 ^ 7 * 1801 ^ 31) * n ^ 14 * (B.P.m / radical B.P.m) ^ 112 := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 73) (b := 14) (k := 112)
      (by decide) (by decide) (by norm_num) hfinal
  · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
  · -- `S4_sq`: `EXFALSO` (`8 * 73 * 5329 * 224 ≥ 9 * 7204 * 225`)
    simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      sigma_one_prime_sq_c2c ht_p] at hS4sq
    have h2r12r2 : 2 * B.r₁ ^ 2 * B.r₂ < 3 * t ^ 2 := by
      have hd := (hcop_r1r2.pow_left 2).mul_dvd_of_dvd_of_dvd hS4sq ⟨c₀, by rw [hc₀_eq, mul_comm]⟩
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
      linarith
    have h4qr2_9t : 4 * B.q * B.r₂ < 9 * t := by
      have hmul : (4 * B.q * B.r₂) * t < (9 * t) * t := by
        calc (4 * B.q * B.r₂) * t = 2 * B.r₂ * (2 * B.q * t) := by ring
          _ < 2 * B.r₂ * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qt (by positivity)
          _ = 3 * (2 * B.r₁ ^ 2 * B.r₂) := by ring
          _ < 3 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12r2 (by decide)
          _ = (9 * t) * t := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hcontra : (8 * 73 * 5329 * 224) * B.P.p < (9 * 7204 * 225) * B.P.p := by
      calc (8 * 73 * 5329 * 224) * B.P.p ≤ (8 * B.q * 224) * (5329 * B.P.p) := by
            have := Nat.mul_le_mul_right (5329 * B.P.p) (Nat.mul_le_mul_right 224 (Nat.mul_le_mul_left 8 B.hq73))
            linarith
        _ < (8 * B.q * 224) * (7204 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left B.hp_r22 (by positivity)
        _ = 7204 * 224 * (2 * B.r₂) * (4 * B.q * B.r₂) := by ring
        _ < 7204 * 224 * (2 * B.r₂) * (9 * t) := Nat.mul_lt_mul_of_pos_left h4qr2_9t (by positivity)
        _ = 9 * 7204 * 224 * (2 * B.r₂ * t) := by ring
        _ ≤ 9 * 7204 * 224 * (B.P.p + 1) := Nat.mul_le_mul_left _ h2r2t_le
        _ = 9 * 7204 * (224 * (B.P.p + 1)) := by ring
        _ ≤ 9 * 7204 * (225 * B.P.p) := Nat.mul_le_mul_left _ B.hp1_le
        _ = (9 * 7204 * 225) * B.P.p := by ring
    exfalso; have := Nat.lt_of_mul_lt_mul_right hcontra; norm_num at this
  · -- `S5_sq`: `(a = 21, b = 4)`
    have hr1sq_w : B.r₁ ^ 2 < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) hS5sq) D.hσw_lt
    have hn_s5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * t < 4 * n := by
      calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * t
          = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * B.r₁ ^ 2 := by ring
        _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr1sq_w (by positivity)
        _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem :=
            Nat.le_mul_of_pos_right _ D.hs_pos
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 4 * n := by ring
    have h2_97 : 2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7 < 243 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hn_s5 (by decide : 2 ≠ 0)
      have h4 := Nat.pow_lt_pow_left h2qt (by decide : 4 ≠ 0)
      have hmul : 16 * (2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7) < 16 * (243 * n ^ 2) := by
        calc 16 * (2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7)
            = B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((2 * B.q * t) ^ 4 * (2 * B.q * t)) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * t ^ 2 * ((3 * B.r₁ ^ 2) ^ 4 * (3 * B.r₂ ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h4 h2qt_r2) (by positivity)
          _ = 243 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * t) ^ 2 := by ring
          _ < 243 * (4 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 16 * (243 * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : (4 * 5329 ^ 9) * B.P.p ^ 21 < (243 ^ 2 * 286 ^ 2 * 1801 ^ 9) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2_97 (by decide : 2 ≠ 0)
      have hR2 := Nat.pow_lt_pow_left hRes6 (by decide : 2 ≠ 0)
      have hq9 := Nat.pow_le_pow_left B.hp_q2 9
      calc (4 * 5329 ^ 9) * B.P.p ^ 21 = (4 * B.P.p ^ 8) * ((5329 * B.P.p) ^ 9 * (B.P.p ^ 2) ^ 2) := by ring
        _ < (4 * B.P.p ^ 8) * ((1801 * B.q ^ 2) ^ 9 * (286 * t ^ 7) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq9 hR2 (by positivity)) (by positivity)
        _ = 286 ^ 2 * 1801 ^ 9 * (2 * B.P.p ^ 4 * B.q ^ 9 * t ^ 7) ^ 2 := by ring
        _ < 286 ^ 2 * 1801 ^ 9 * (243 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (243 ^ 2 * 286 ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `S6_sq`: `p^33 < C * p^28` ⇒ `p ≤ 10^11`
    have hr1sq_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
    have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
    have h4qr2 : 4 * B.q * B.r₂ ^ 2 * t ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
      have hsq := Nat.pow_le_pow_left h2r2ts 2
      have hmul : 2 * (4 * B.q * B.r₂ ^ 2 * t ^ 3) < 2 * (3 * (B.P.p + 1) ^ 2) := by
        calc 2 * (4 * B.q * B.r₂ ^ 2 * t ^ 3) = 4 * B.r₂ ^ 2 * t ^ 2 * (2 * B.q * t) := by ring
          _ < 4 * B.r₂ ^ 2 * t ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2qt (by positivity)
          _ = 12 * B.r₂ ^ 2 * t ^ 2 * B.r₁ ^ 2 := by ring
          _ < 12 * B.r₂ ^ 2 * t ^ 2 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1sq_s (by positivity)
          _ = 6 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
          _ ≤ 6 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 6 hsq
          _ = 2 * (3 * (B.P.p + 1) ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp33 : ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * B.P.p ^ 33 <
        ((9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28) * B.P.p ^ 28 := by
      have h14 := Nat.pow_lt_pow_left h4qr2 (by decide : 14 ≠ 0)
      have hR6 := Nat.pow_lt_pow_left hRes6 (by decide : 6 ≠ 0)
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      have hr14 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 14 ≠ 0)
      have h28 := Nat.pow_le_pow_left B.hp1_le 28
      calc ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * B.P.p ^ 33
          = (16 ^ 7 * 224 ^ 28) * (((5329 * B.P.p) ^ 7 * (5329 * B.P.p) ^ 14) * (B.P.p ^ 2) ^ 6) := by ring
        _ < (16 ^ 7 * 224 ^ 28) * (((1801 * B.q ^ 2) ^ 7 * (7204 * B.r₂ ^ 2) ^ 14) * (286 * t ^ 7) ^ 6) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_le_of_lt hq7 hr14 (by positivity)) hR6) (by decide)
        _ = (1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 224 ^ 28 * (4 * B.q * B.r₂ ^ 2 * t ^ 3) ^ 14 := by ring
        _ < (1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 224 ^ 28 * (3 * (B.P.p + 1) ^ 2) ^ 14 :=
            Nat.mul_lt_mul_of_pos_left h14 (by positivity)
        _ = (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * (224 * (B.P.p + 1)) ^ 28 := by ring
        _ ≤ (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * (225 * B.P.p) ^ 28 := Nat.mul_le_mul_left _ h28
        _ = ((9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28) * B.P.p ^ 28 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * B.P.p ^ 5 < (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 28) ?_
        simpa only [show B.P.p ^ 5 * B.P.p ^ 28 = B.P.p ^ 33 by ring, mul_assoc] using hp33
      have hcoef : (9 * 1801 * 7204 ^ 2) ^ 7 * 286 ^ 6 * 225 ^ 28 ≤ ((16 * 5329 ^ 3) ^ 7 * 224 ^ 28) * (10 ^ 10) ^ 5 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · -- `S4 + S5`: `2 * p^4 * q^4 * r₁^7 * r₂^3 < 27 * n^2` ⇒ `(a = 41, b = 8)`
    simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      sigma_one_prime_sq_c2c ht_p] at hS4
    have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
      have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 ⟨c₀, by rw [hc₀_eq, mul_comm]⟩
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
        (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
      linarith
    have h2r1_3w : 2 * B.r₁ < 3 * D.w_rem ^ 2 := by
      have hw0 : D.w_rem ≠ 0 := D.hw_pos.ne'
      have hσw_eq : σ 1 (D.w_rem ^ 2) = ∏ x ∈ D.w_rem.primeFactors, (x ^ 2 + x + 1) := by
        rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hw0), Nat.primeFactors_pow D.w_rem (by decide)]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
        have hle1 : D.w_rem.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hw0).mp D.hw_sf x
        have hge1 : 1 ≤ D.w_rem.factorization x := (hxp.dvd_iff_one_le_factorization hw0).mp (Nat.dvd_of_mem_primeFactors hx)
        have hf1 : D.w_rem.factorization x = 1 := by omega
        rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
        exact sigma_one_prime_sq_c2c hxp
      rw [hσw_eq] at hS5
      obtain ⟨w, hw_mem, hr1_w⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p hS5
      have hw_p := Nat.prime_of_mem_primeFactors hw_mem
      have hw_odd := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hw_pf w hw_mem).1
      have hw_le : w ≤ D.w_rem := Nat.le_of_dvd D.hw_pos (Nat.dvd_of_mem_primeFactors hw_mem)
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr1_w))
        (two_mul_quad_lt_three_sq_c2c hw_p hw_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw_le 2))
    have h2_73 : 2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3 < 27 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
      have hw2 := Nat.pow_lt_pow_left h2r1_3w (by decide : 2 ≠ 0)
      have hmul : 4 * (2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3) < 4 * (27 * n ^ 2) := by
        calc 4 * (2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3)
            = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁) ^ 2) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.w_rem ^ 2) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 hw2) (by positivity)
          _ ≤ B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.w_rem ^ 2) ^ 2) * D.s_rem ^ 2 :=
              Nat.le_mul_of_pos_right _ (pow_pos D.hs_pos 2)
          _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
          _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 4 * (27 * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Core 8: `2 * r₁^2 < 3 * t^2` (from `2*r₁*r₂ < 3*t^2` & `r₁ < r₂`) + `2*q*t < 3*r₁^2` ⇒ `8 * q^2 < 27 * r₁^2` (`a = 22, b = 4`)!
    have h8q2_27r12 : 8 * B.q ^ 2 < 27 * B.r₁ ^ 2 := by
      have h2r12 : 2 * B.r₁ ^ 2 < 3 * t ^ 2 := by
        calc 2 * B.r₁ ^ 2 = 2 * B.r₁ * B.r₁ := by ring
          _ < 2 * B.r₁ * B.r₂ := Nat.mul_lt_mul_of_pos_left B.hr₁_lt_r₂ (by positivity)
          _ < 3 * t ^ 2 := h2r1r2
      have hsq := Nat.pow_lt_pow_left h2qt (by decide : 2 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 2) ?_
      calc 8 * B.q ^ 2 * B.r₁ ^ 2 = 4 * B.q ^ 2 * (2 * B.r₁ ^ 2) := by ring
        _ < 4 * B.q ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12 (by positivity)
        _ = 3 * (2 * B.q * t) ^ 2 := by ring
        _ < 3 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * B.r₁ ^ 2 * B.r₁ ^ 2 := by ring
    have hfinal : (4 * 8 ^ 7 * 5329 ^ 14) * B.P.p ^ 22 < (729 * 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h2_73 (by decide : 2 ≠ 0)
      have h7 := Nat.pow_lt_pow_left h8q2_27r12 (by decide : 7 ≠ 0)
      have hq11 := Nat.pow_le_pow_left B.hp_q2 11
      have hr3 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 3 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 14) ?_
      calc (4 * 8 ^ 7 * 5329 ^ 14) * B.P.p ^ 22 * B.q ^ 14
          = (4 * 8 ^ 7 * B.P.p ^ 8 * B.q ^ 14) * ((5329 * B.P.p) ^ 11 * (5329 * B.P.p) ^ 3) := by ring
        _ < (4 * 8 ^ 7 * B.P.p ^ 8 * B.q ^ 14) * ((1801 * B.q ^ 2) ^ 11 * (7204 * B.r₂ ^ 2) ^ 3) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq11 hr3 (by positivity)) (by positivity)
        _ = 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (4 * B.P.p ^ 8 * B.q ^ 8 * B.r₂ ^ 6) * (8 * B.q ^ 2) ^ 7 := by ring
        _ < 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (4 * B.P.p ^ 8 * B.q ^ 8 * B.r₂ ^ 6) * (27 * B.r₁ ^ 2) ^ 7 :=
            Nat.mul_lt_mul_of_pos_left h7 (by positivity)
        _ = 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (2 * B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 3) ^ 2 := by ring
        _ < 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3 * B.q ^ 14 * (27 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (729 * 27 ^ 7 * 1801 ^ 11 * 7204 ^ 3) * n ^ 4 * B.q ^ 14 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 22) (b := 4) (by decide) (by norm_num) hfinal
  · simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      sigma_one_prime_sq_c2c ht_p] at hS4
    exact c2c_len2_exit4_S4S6 B D ht_p ht_odd hc₀_eq hRes6 h2qt hh_le hS4 hS6
  · exact close_S7 hS7
  · exact c2c_len2_exit4_S5S6 B D ht_p ht5 hRes6 h2qt hn_main hS5 hS6
  · exact close_S7 hS7
  · exact close_S7 hS7

/-- Legacy `49/82` wrapper for Exit 4 on `|L| = 2`, Non-`S3`. -/
theorem c2c_close_len2_exit4_nonS3_49_82 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2 (c2c_close_len2_exit4_nonS3_43_72 B hM D hr2_t ht_r1 hnotS3)

/-! #### Shared Exit-5 Helpers (Reusable across both `|L| = 1` and `|L| = 2`) -/

private theorem dvd_w_rem_of_exit5 {n u : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2)) :
    u ∣ D.w_rem := by
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_m : u ∣ B.P.m := Nat.dvd_of_mem_primeFactors hu_mem
  rw [D.hm_eq] at hu_m
  have hcop_q : Nat.Coprime u B.q := (Nat.coprime_primes hu_p B.hq_p).mpr hu_neq
  have hcop_r1 : Nat.Coprime u B.r₁ := (Nat.coprime_primes hu_p B.hr₁_p).mpr hu_ner1
  have hcop_L : Nat.Coprime u L.prod := by
    have : ∀ M : List ℕ, (∀ x ∈ M, x.Prime ∧ x ∣ B.P.s * B.P.v ^ 2) → Nat.Coprime u M.prod := by
      intro M hMp; induction M with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons]
        have ha := hMp a (List.mem_cons_self ..)
        exact ((Nat.coprime_primes hu_p ha.1).mpr (fun h ↦ hu_nh (h ▸ ha.2))).mul_right
          (ih fun x hx ↦ hMp x (List.mem_cons_of_mem _ hx))
    exact this L fun x hx ↦ ⟨Nat.prime_of_mem_primeFactors (hM.hval x hx).1, (hM.hval x hx).2.2.2.1⟩
  have hcop_s : Nat.Coprime u D.s_rem := hu_p.coprime_iff_not_dvd.mpr fun h ↦ by
    have hmem : u ∈ D.s_rem.primeFactors := Nat.mem_primeFactors.mpr ⟨hu_p, h, D.hs_pos.ne'⟩
    exact hu_nh (D.hs_pf u hmem).2.2.2.1
  have hcop_v : Nat.Coprime u D.v₁ := hu_p.coprime_iff_not_dvd.mpr fun h ↦ by
    have hmem : u ∈ D.v₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hu_p, h, D.hv_pos.ne'⟩
    exact hu_nh (dvd_trans (dvd_pow_self u (by decide)) (D.hv_pf u hmem).2.2)
  have hcop_m2 : Nat.Coprime u D.m₂ := hu_p.coprime_iff_not_dvd.mpr fun h ↦ by
    have hmem : u ∈ D.m₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hu_p, h, D.hm₂_pos.ne'⟩
    have := (D.hm₂_pf u hmem).2.1; omega
  have h1 : u ∣ (B.q * B.r₁ * L.prod * D.s_rem * D.v₁ * D.m₂) * D.w_rem := by
    simpa only [show (B.q * B.r₁ * L.prod * D.s_rem * D.v₁ * D.m₂) * D.w_rem =
      B.q * B.r₁ * L.prod * D.s_rem * D.v₁ * D.w_rem * D.m₂ by ring] using hu_m
  exact (((((hcop_q.mul_right hcop_r1).mul_right hcop_L).mul_right hcop_s).mul_right hcop_v).mul_right hcop_m2).dvd_of_dvd_mul_left h1

private theorem c2c_e5_close_S1 {n : ℕ} (B : C2CBase n)
    (hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n) (hS1 : B.r₁ ∣ B.k) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have hr1_le_k : B.r₁ ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) hS1
  have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by rw [← B.hk_eq]; nlinarith only [B.hq73]
  have hp2_q3 : (2 * 5329 ^ 2) * B.P.p ^ 2 < (3 * 5403 ^ 2) * B.q ^ 3 := by
    have hmul : ((2 * 5329 ^ 2) * B.P.p ^ 2) * (B.q * B.r₁ ^ 2) < ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by
      have hr1p : (5329 * (B.r₁ * B.P.p)) ^ 2 ≤ (5403 * B.q ^ 2) ^ 2 :=
        Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hr1_le_k)) hq_kp) 2
      calc ((2 * 5329 ^ 2) * B.P.p ^ 2) * (B.q * B.r₁ ^ 2) = (5329 * (B.r₁ * B.P.p)) ^ 2 * (2 * B.q) := by ring
        _ < (5403 * B.q ^ 2) ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_le_of_lt hr1p h2q_3r12 (by positivity)
        _ = ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * B.r₁ ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hp2q5 : B.P.p ^ 2 * B.q ^ 5 < 27 * n := by
    have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 2 ≠ 0)
    have hmul : 4 * (B.P.p ^ 2 * B.q ^ 5) < 4 * (27 * n) := by
      calc 4 * (B.P.p ^ 2 * B.q ^ 5) = 2 * B.P.p ^ 2 * B.q ^ 2 * ((2 * B.q) * B.q ^ 2) := by ring
        _ < 2 * B.P.p ^ 2 * B.q ^ 2 * ((3 * B.r₁ ^ 2) * (2 * B.r₂) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2q_3r12 h2r2) (by positivity)
        _ = 12 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
        _ < 12 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE5 (by decide)
        _ = 4 * (27 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hfinal : (2 * 5329 ^ 2) ^ 5 * B.P.p ^ 16 < (27 ^ 3 * (3 * 5403 ^ 2) ^ 5) * n ^ 3 := by
    have h3 := Nat.pow_lt_pow_left hp2q5 (by decide : 3 ≠ 0)
    have h5 := Nat.pow_lt_pow_left hp2_q3 (by decide : 5 ≠ 0)
    calc (2 * 5329 ^ 2) ^ 5 * B.P.p ^ 16 = B.P.p ^ 6 * ((2 * 5329 ^ 2) * B.P.p ^ 2) ^ 5 := by ring
      _ < B.P.p ^ 6 * ((3 * 5403 ^ 2) * B.q ^ 3) ^ 5 := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
      _ = (3 * 5403 ^ 2) ^ 5 * (B.P.p ^ 2 * B.q ^ 5) ^ 3 := by ring
      _ < (3 * 5403 ^ 2) ^ 5 * (27 * n) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      _ = (27 ^ 3 * (3 * 5403 ^ 2) ^ 5) * n ^ 3 := by ring
  exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 16) (b := 3) (by decide) (by norm_num) hfinal

private theorem c2c_e5_close_S2 {n : ℕ} (B : C2CBase n)
    (hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n)
    (hK4_r1 : 54 * B.r₁ < (B.P.m / radical B.P.m) ^ 4) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have hK8_q : 1944 * B.q < (B.P.m / radical B.P.m) ^ 8 := by
    have hsq := Nat.pow_lt_pow_left hK4_r1 (by decide : 2 ≠ 0)
    have h1 : 3 * (1944 * B.q) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
      calc 3 * (1944 * B.q) = 54 ^ 2 * (2 * B.q) := by ring
        _ < 54 ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by decide)
        _ = 3 * (54 * B.r₁) ^ 2 := by ring
        _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have h4q3r2 : 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 < 27 * n := by
    calc 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 = 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (2 * B.q) := by ring
      _ < 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
      _ = 3 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
      _ < 3 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE5 (by decide)
      _ = 27 * n := by ring
  rcases B.htwin with htw1 | htw2 | htw3
  · -- `Tw1`: `(a = 31, b = 6, k = 40)`
    have h16 : 16 * B.P.p ^ 4 * B.q ^ 11 < (729 * 2187) * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left h4q3r2 (by decide : 2 ≠ 0)
      calc 16 * B.P.p ^ 4 * B.q ^ 11 = 16 * B.P.p ^ 4 * B.q ^ 6 * B.q ^ 5 := by ring
        _ < 16 * B.P.p ^ 4 * B.q ^ 6 * (2187 * B.r₂ ^ 4) := Nat.mul_lt_mul_of_pos_left htw1 (by positivity)
        _ = 2187 * (4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2) ^ 2 := by ring
        _ < 2187 * (27 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = (729 * 2187) * n ^ 2 := by ring
    have hfinal : (16 ^ 3 * 1944 ^ 5 * 5329 ^ 19) * B.P.p ^ 31 <
        ((729 * 2187) ^ 3 * 1801 ^ 19) * n ^ 6 * (B.P.m / radical B.P.m) ^ 40 := by
      have h3 := Nat.pow_lt_pow_left h16 (by decide : 3 ≠ 0)
      have hK5 := Nat.pow_lt_pow_left hK8_q (by decide : 5 ≠ 0)
      have hq19 := Nat.pow_le_pow_left B.hp_q2 19
      calc (16 ^ 3 * 1944 ^ 5 * 5329 ^ 19) * B.P.p ^ 31
          = 16 ^ 3 * 1944 ^ 5 * B.P.p ^ 12 * (5329 * B.P.p) ^ 19 := by ring
        _ ≤ 16 ^ 3 * 1944 ^ 5 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
        _ = 1801 ^ 19 * ((16 * B.P.p ^ 4 * B.q ^ 11) ^ 3 * (1944 * B.q) ^ 5) := by ring
        _ < 1801 ^ 19 * (((729 * 2187) * n ^ 2) ^ 3 * ((B.P.m / radical B.P.m) ^ 8) ^ 5) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h3 hK5) (by positivity)
        _ = ((729 * 2187) ^ 3 * 1801 ^ 19) * n ^ 6 * (B.P.m / radical B.P.m) ^ 40 := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (k := 40)
      (by decide) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 32, b = 6, k = 48)`
    have hfinal : (64 * 54 ^ 12 * 5329 ^ 20) * B.P.p ^ 32 <
        (9 ^ 6 * 4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 48 := by
      have h6 := Nat.pow_lt_pow_left hE5 (by decide : 6 ≠ 0)
      have hK12 := Nat.pow_lt_pow_left hK4_r1 (by decide : 12 ≠ 0)
      have htw8 := Nat.pow_le_pow_left htw2 8
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 20 ≠ 0)
      have hq20 := Nat.pow_le_pow_left B.hp_q2 20
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) ?_
      calc (64 * 54 ^ 12 * 5329 ^ 20) * B.P.p ^ 32 * (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20)
          = 64 * 54 ^ 12 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20 * (5329 * B.P.p) ^ 20 := by ring
        _ ≤ 64 * 54 ^ 12 * B.P.p ^ 12 * B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20 * (1801 * B.q ^ 2) ^ 20 :=
            Nat.mul_le_mul_left _ hq20
        _ = 64 * 54 ^ 12 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              ((B.q * B.r₂) ^ 8 * B.q ^ 20) := by ring
        _ < 64 * 54 ^ 12 * 1801 ^ 20 * B.P.p ^ 12 * B.q ^ 52 * B.r₁ ^ 24 * B.r₂ ^ 12 *
              ((4 * B.r₁ ^ 3) ^ 8 * (2 * B.r₂) ^ 20) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw8 h2r2 (by positivity)) (by positivity)
        _ = (4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) *
              ((2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) ^ 6 * (54 * B.r₁) ^ 12) := by ring
        _ < (4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) *
              ((9 * n) ^ 6 * ((B.P.m / radical B.P.m) ^ 4) ^ 12) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 hK12) (by positivity)
        _ = (9 ^ 6 * 4 ^ 8 * 2 ^ 20 * 1801 ^ 20) * n ^ 6 * (B.P.m / radical B.P.m) ^ 48 *
              (B.q ^ 40 * B.r₁ ^ 24 * B.r₂ ^ 20) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 32) (b := 6) (k := 48)
      (by decide) (by decide) (by norm_num) hfinal
  · -- `Tw3`: `(a = 11, b = 2, k = 16)`
    have h4p3q4 : 4 * B.P.p ^ 3 * B.q ^ 4 < (27 * 34) * n := by
      calc 4 * B.P.p ^ 3 * B.q ^ 4 = 4 * B.P.p ^ 2 * B.q ^ 3 * (B.P.p * B.q) := by ring
        _ ≤ 4 * B.P.p ^ 2 * B.q ^ 3 * (34 * B.r₂ ^ 2) := Nat.mul_le_mul_left _ htw3
        _ = 34 * (4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2) := by ring
        _ < 34 * (27 * n) := Nat.mul_lt_mul_of_pos_left h4q3r2 (by decide)
        _ = (27 * 34) * n := by ring
    have hfinal : (16 * 1944 ^ 2 * 5329 ^ 5) * B.P.p ^ 11 <
        ((27 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16 := by
      have h2 := Nat.pow_lt_pow_left h4p3q4 (by decide : 2 ≠ 0)
      have hK2 := Nat.pow_lt_pow_left hK8_q (by decide : 2 ≠ 0)
      have hq5 := Nat.pow_le_pow_left B.hp_q2 5
      calc (16 * 1944 ^ 2 * 5329 ^ 5) * B.P.p ^ 11 = 16 * 1944 ^ 2 * B.P.p ^ 6 * (5329 * B.P.p) ^ 5 := by ring
        _ ≤ 16 * 1944 ^ 2 * B.P.p ^ 6 * (1801 * B.q ^ 2) ^ 5 := Nat.mul_le_mul_left _ hq5
        _ = 1801 ^ 5 * ((4 * B.P.p ^ 3 * B.q ^ 4) ^ 2 * (1944 * B.q) ^ 2) := by ring
        _ < 1801 ^ 5 * (((27 * 34) * n) ^ 2 * ((B.P.m / radical B.P.m) ^ 8) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2 hK2) (by positivity)
        _ = ((27 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16 := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 11) (b := 2) (k := 16)
      (by decide) (by decide) (by norm_num) hfinal

private theorem c2c_e5_close_S5sq {n : ℕ} (B : C2CBase n)
    (hS5sq : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have h4q4r2 : 4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2 < 54 * n := by
    have hsq := Nat.pow_lt_pow_left h2q_3r12 (by decide : 2 ≠ 0)
    calc 4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2 = B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (2 * B.q) ^ 2 := by ring
      _ < B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
      _ = 9 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) := by ring
      _ < 9 * (6 * n) := Nat.mul_lt_mul_of_pos_left hS5sq (by decide)
      _ = 54 * n := by ring
  rcases B.htwin with htw1 | htw2 | htw3
  · -- `Tw1`: `(a = 21, b = 4)`
    have hfinal : (256 * 5329 ^ 13) * B.P.p ^ 21 < ((54 ^ 2 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by
      have h4 := Nat.pow_lt_pow_left h4q4r2 (by decide : 4 ≠ 0)
      have htw2' := Nat.pow_lt_pow_left htw1 (by decide : 2 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      calc (256 * 5329 ^ 13) * B.P.p ^ 21 = 256 * B.P.p ^ 8 * (5329 * B.P.p) ^ 13 := by ring
        _ ≤ 256 * B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 13 := Nat.mul_le_mul_left _ hq13
        _ = 1801 ^ 13 * (256 * B.P.p ^ 8 * B.q ^ 16) * (B.q ^ 5) ^ 2 := by ring
        _ < 1801 ^ 13 * (256 * B.P.p ^ 8 * B.q ^ 16) * (2187 * B.r₂ ^ 4) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left htw2' (by positivity)
        _ = 2187 ^ 2 * 1801 ^ 13 * (4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2) ^ 4 := by ring
        _ < 2187 ^ 2 * 1801 ^ 13 * (54 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ = ((54 ^ 2 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 16, b = 3)`
    have hfinal : 5329 ^ 10 * B.P.p ^ 16 < (216 * 256 * 1024 * 1801 ^ 10) * n ^ 3 := by
      have h3 := Nat.pow_lt_pow_left hS5sq (by decide : 3 ≠ 0)
      have htw4 := Nat.pow_le_pow_left htw2 4
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 10 ≠ 0)
      have hq10 := Nat.pow_le_pow_left B.hp_q2 10
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) ?_
      calc 5329 ^ 10 * B.P.p ^ 16 * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10)
          = B.P.p ^ 6 * B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10 * (5329 * B.P.p) ^ 10 := by ring
        _ ≤ B.P.p ^ 6 * B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10 * (1801 * B.q ^ 2) ^ 10 := Nat.mul_le_mul_left _ hq10
        _ = 1801 ^ 10 * B.P.p ^ 6 * B.q ^ 26 * B.r₁ ^ 12 * B.r₂ ^ 6 * ((B.q * B.r₂) ^ 4 * B.q ^ 10) := by ring
        _ < 1801 ^ 10 * B.P.p ^ 6 * B.q ^ 26 * B.r₁ ^ 12 * B.r₂ ^ 6 * ((4 * B.r₁ ^ 3) ^ 4 * (2 * B.r₂) ^ 10) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw4 h2r2 (by positivity)) (by positivity)
        _ = (256 * 1024 * 1801 ^ 10) * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) *
              (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) ^ 3 := by ring
        _ < (256 * 1024 * 1801 ^ 10) * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) * (6 * n) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (216 * 256 * 1024 * 1801 ^ 10) * n ^ 3 * (B.q ^ 20 * B.r₁ ^ 12 * B.r₂ ^ 10) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 16) (b := 3) (by decide) (by norm_num) hfinal
  · -- `Tw3`: `(a = 11, b = 2)`
    have hfinal : (16 * 5329 ^ 5) * B.P.p ^ 11 < ((54 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 := by
      have h2 := Nat.pow_lt_pow_left h4q4r2 (by decide : 2 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw3 2
      have hq5 := Nat.pow_le_pow_left B.hp_q2 5
      calc (16 * 5329 ^ 5) * B.P.p ^ 11 = 16 * B.P.p ^ 6 * (5329 * B.P.p) ^ 5 := by ring
        _ ≤ 16 * B.P.p ^ 6 * (1801 * B.q ^ 2) ^ 5 := Nat.mul_le_mul_left _ hq5
        _ = 1801 ^ 5 * (16 * B.P.p ^ 4 * B.q ^ 8) * (B.P.p * B.q) ^ 2 := by ring
        _ ≤ 1801 ^ 5 * (16 * B.P.p ^ 4 * B.q ^ 8) * (34 * B.r₂ ^ 2) ^ 2 := Nat.mul_le_mul_left _ htw2'
        _ = 34 ^ 2 * 1801 ^ 5 * (4 * B.P.p ^ 2 * B.q ^ 4 * B.r₂ ^ 2) ^ 2 := by ring
        _ < 34 ^ 2 * 1801 ^ 5 * (54 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((54 * 34) ^ 2 * 1801 ^ 5) * n ^ 2 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 11) (b := 2) (by decide) (by norm_num) hfinal

private theorem c2c_e5_close_r17 {n : ℕ} (B : C2CBase n)
    (hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  rcases B.htwin_sharp with ⟨_, htw1a⟩ | htw2 | htw3
  · -- Core 9: `Tw1` via sharp `Tw1A` (`q^2 ≤ 24 * r₁ * r₂`) ⇒ `(a = 21, b = 4)`!
    have hfinal : (8 * 73 * 5329 ^ 13) * B.P.p ^ 21 < (54 ^ 2 * 24 ^ 8 * 27 * 1801 ^ 13) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left hr17 (by decide : 2 ≠ 0)
      have hta8 := Nat.pow_le_pow_left htw1a 8
      have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 27) ?_
      calc (8 * 73 * 5329 ^ 13) * B.P.p ^ 21 * B.q ^ 27
          = 8 * B.P.p ^ 8 * B.q ^ 27 * (73 * (5329 * B.P.p) ^ 13) := by ring
        _ ≤ 8 * B.P.p ^ 8 * B.q ^ 27 * (B.q * (1801 * B.q ^ 2) ^ 13) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq13)
        _ = 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * ((B.q ^ 2) ^ 8 * (2 * B.q) ^ 3) := by ring
        _ < 1801 ^ 13 * B.P.p ^ 8 * B.q ^ 35 * ((24 * B.r₁ * B.r₂) ^ 8 * (3 * B.r₁ ^ 2) ^ 3) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hta8 hq3 (by positivity)) (by positivity)
        _ = (24 ^ 8 * 27 * 1801 ^ 13) * B.q ^ 27 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) ^ 2 := by ring
        _ < (24 ^ 8 * 27 * 1801 ^ 13) * B.q ^ 27 * (54 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (54 ^ 2 * 24 ^ 8 * 27 * 1801 ^ 13) * n ^ 4 * B.q ^ 27 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 31, b = 6)`
    have hfinal : 5329 ^ 19 * B.P.p ^ 31 < (54 ^ 3 * 4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * n ^ 6 := by
      have h3 := Nat.pow_lt_pow_left hr17 (by decide : 3 ≠ 0)
      have htw7 := Nat.pow_le_pow_left htw2 7
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 19 ≠ 0)
      have hq19 := Nat.pow_le_pow_left B.hp_q2 19
      refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) ?_
      calc 5329 ^ 19 * B.P.p ^ 31 * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19)
          = B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19 * (5329 * B.P.p) ^ 19 := by ring
        _ ≤ B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
        _ = 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 21 * B.r₂ ^ 12 * ((B.q * B.r₂) ^ 7 * B.q ^ 19) := by ring
        _ < 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 21 * B.r₂ ^ 12 * ((4 * B.r₁ ^ 3) ^ 7 * (2 * B.r₂) ^ 19) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw7 h2r2 (by positivity)) (by positivity)
        _ = (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) *
              (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) ^ 3 := by ring
        _ < (4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) * (54 * n ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (54 ^ 3 * 4 ^ 7 * 2 ^ 19 * 1801 ^ 19) * n ^ 6 * (B.q ^ 38 * B.r₁ ^ 21 * B.r₂ ^ 19) := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (by decide) (by norm_num) hfinal
  · -- `Tw3`: `(a = 21, b = 4)`
    have h8_17 : (8 * 17) * B.P.p ^ 6 * B.q ^ 9 < (27 * 54 * 34 ^ 2) * n ^ 2 := by
      have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw3 2
      calc (8 * 17) * B.P.p ^ 6 * B.q ^ 9 = B.P.p ^ 4 * B.q ^ 4 * (17 * (B.P.p * B.q) ^ 2) * (2 * B.q) ^ 3 := by ring
        _ ≤ B.P.p ^ 4 * B.q ^ 4 * (B.r₁ * (34 * B.r₂ ^ 2) ^ 2) * (2 * B.q) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hr1_17 htw2'))
        _ < B.P.p ^ 4 * B.q ^ 4 * (B.r₁ * (34 * B.r₂ ^ 2) ^ 2) * (3 * B.r₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left hq3 (by positivity)
        _ = 27 * 34 ^ 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) := by ring
        _ < 27 * 34 ^ 2 * (54 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hr17 (by decide)
        _ = (27 * 54 * 34 ^ 2) * n ^ 2 := by ring
    have hfinal : ((8 * 17) ^ 2 * 5329 ^ 9) * B.P.p ^ 21 < ((27 * 54 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h8_17 (by decide : 2 ≠ 0)
      have hq9 := Nat.pow_le_pow_left B.hp_q2 9
      calc ((8 * 17) ^ 2 * 5329 ^ 9) * B.P.p ^ 21 = (8 * 17) ^ 2 * B.P.p ^ 12 * (5329 * B.P.p) ^ 9 := by ring
        _ ≤ (8 * 17) ^ 2 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
        _ = 1801 ^ 9 * ((8 * 17) * B.P.p ^ 6 * B.q ^ 9) ^ 2 := by ring
        _ < 1801 ^ 9 * ((27 * 54 * 34 ^ 2) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((27 * 54 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal

/-- **[Complete Closure of Exit 5 (`t ∣ u^2 + u + 1`, `u ∤ h`) on `|L| = 2`, Non-`S3` — `43/72`]**: -/
theorem c2c_close_len2_exit5_nonS3_43_72 {n t u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (ht_u : t ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have ht_val := hM.hval t (by simp)
  have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_val.1
  have ht_odd : Odd t := odd_of_mem_m_primeFactors_oc B.hodd B.P ht_val.1
  have htpos := ht_p.pos
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc B.hodd B.P hu_mem
  have hu_w : u ∣ D.w_rem := dvd_w_rem_of_exit5 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh
  have hu_le_w : u ≤ D.w_rem := Nat.le_of_dvd D.hw_pos hu_w
  have h2r2_3t2 : 2 * B.r₂ < 3 * t ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr2_t))
      (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
  have h2t_3w2 : 2 * t < 3 * D.w_rem ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ht_u))
      (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu_le_w 2))
  have ht_σw : t ∣ σ 1 (D.w_rem ^ 2) := by
    have hσu : σ 1 (u ^ 2) ∣ σ 1 (D.w_rem ^ 2) := by
      have hw' : u * (D.w_rem / u) = D.w_rem := Nat.mul_div_cancel' hu_w
      have hcop : Nat.Coprime u (D.w_rem / u) := hu_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
        have hsq : u ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw', hz]; ring⟩
        exact hu_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf u (by rwa [sq] at hsq)))
      rw [← hw', mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)]
      exact dvd_mul_right _ _
    rw [sigma_one_prime_sq_c2c hu_p] at hσu
    exact dvd_trans ht_u hσu
  have hPL_eq : ([B.r₂, t] : List ℕ).prod = B.r₂ * t := by simp
  have hh_le : 2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  -- Base Exit-5 inequality: `2 * p^2 * q^2 * r₁^2 * r₂^2 * s_rem < 9 * n`
  have hspos := D.hs_pos
  have hE5_s : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem < 9 * n := by
    have h1 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t ^ 2 * D.s_rem < 6 * n := by
      calc 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t ^ 2 * D.s_rem
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * (2 * t) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * (3 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2t_3w2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 6 * n := by ring
    have hmul : 2 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) < 2 * (9 * n) := by
      calc 2 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem)
          = 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (3 * t ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
        _ = 3 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t ^ 2 * D.s_rem) := by ring
        _ < 3 * (6 * n) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 2 * (9 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ D.hs_pos) hE5_s
  have h8r23_sv : 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 < 3 * (B.P.p + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left hh_le 2
    have hspos := D.hs_pos; have hvpos := D.hv_pos
    calc 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 = 4 * B.r₂ ^ 2 * D.s_rem ^ 2 * D.v₁ ^ 4 * (2 * B.r₂) := by ring
      _ < 4 * B.r₂ ^ 2 * D.s_rem ^ 2 * D.v₁ ^ 4 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
      _ = 3 * (2 * B.r₂ * t * D.s_rem * D.v₁ ^ 2) ^ 2 := by ring
      _ ≤ 3 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 3 hsq
  have hcop_r1t : Nat.Coprime B.r₁ t := (Nat.coprime_primes B.hr₁_p ht_p).mpr fun h ↦ B.hr₁_nh (h ▸ ht_val.2.2.2.1)
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  -- Helper: `r₁ ∣ σ(w_rem^2)` ⇒ `p^2 * q^2 * r₁^3 * r₂^2 * s_rem < 6 * n`
  have mk_S5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2) → B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 6 * n := fun hS5 ↦ by
    have hr1t_w : B.r₁ * t < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2)) (hcop_r1t.mul_dvd_of_dvd_of_dvd hS5 ht_σw)) D.hσw_lt
    have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) < 2 * (6 * n) := by
      calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem)
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * D.s_rem * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem) * (B.r₁ * t) := by ring
        _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem) * (2 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr1t_w (by positivity)
        _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 2 * (6 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- First kill `Tw3` immediately by `c2c_tw3_len_ge2_close_49_82`!
  rcases B.htwin with htw1 | htw2 | htw3
  · -- **`Tw1` (`q^5 < 5037 * r₂^4`)**: unified `16 * r₁ * r₂^3 < 9 * (p+1)^2` ⇒ `p ≤ 10^14` + `hE5` ⇒ `(a = 21, b = 4)`!
    have close_16r1r23 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 → (radical n) ^ 72 < n ^ 43 := fun h16 ↦ by
      have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      have h512 : 512 * B.q * B.r₂ ^ 6 < 243 * (B.P.p + 1) ^ 4 := by
        have hsq := Nat.pow_lt_pow_left h16 (by decide : 2 ≠ 0)
        calc 512 * B.q * B.r₂ ^ 6 = 256 * B.r₂ ^ 6 * (2 * B.q) := by ring
          _ < 256 * B.r₂ ^ 6 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
          _ = 3 * (16 * B.r₁ * B.r₂ ^ 3) ^ 2 := by ring
          _ < 3 * (9 * (B.P.p + 1) ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 243 * (B.P.p + 1) ^ 4 := by ring
      have hp17 : (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * B.P.p ^ 17 <
          ((243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16) * B.P.p ^ 16 := by
        have h4 := Nat.pow_lt_pow_left h512 (by decide : 4 ≠ 0)
        have htw6 := Nat.pow_lt_pow_left htw1 (by decide : 6 ≠ 0)
        have hq17 := Nat.pow_le_pow_left B.hp_q2 17
        have h16p := Nat.pow_le_pow_left B.hp1_le 16
        calc (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * B.P.p ^ 17 = 512 ^ 4 * 224 ^ 16 * (5329 * B.P.p) ^ 17 := by ring
          _ ≤ 512 ^ 4 * 224 ^ 16 * (1801 * B.q ^ 2) ^ 17 := Nat.mul_le_mul_left _ hq17
          _ = 1801 ^ 17 * 224 ^ 16 * (512 ^ 4 * B.q ^ 4) * (B.q ^ 5) ^ 6 := by ring
          _ < 1801 ^ 17 * 224 ^ 16 * (512 ^ 4 * B.q ^ 4) * (2187 * B.r₂ ^ 4) ^ 6 :=
              Nat.mul_lt_mul_of_pos_left htw6 (by positivity)
          _ = 2187 ^ 6 * 1801 ^ 17 * 224 ^ 16 * (512 * B.q * B.r₂ ^ 6) ^ 4 := by ring
          _ < 2187 ^ 6 * 1801 ^ 17 * 224 ^ 16 * (243 * (B.P.p + 1) ^ 4) ^ 4 :=
              Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * (224 * (B.P.p + 1)) ^ 16 := by ring
          _ ≤ (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * (225 * B.P.p) ^ 16 := Nat.mul_le_mul_left _ h16p
          _ = ((243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16) * B.P.p ^ 16 := by ring
      have hp_le14 : B.P.p ≤ 10 ^ 14 := by
        have h1 : (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * B.P.p < (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 16) ?_
          simpa only [show B.P.p * B.P.p ^ 16 = B.P.p ^ 17 by ring, mul_assoc] using hp17
        have hcoef : (243 ^ 2 * 2187 ^ 3) ^ 2 * 1801 ^ 17 * 225 ^ 16 ≤ (512 ^ 4 * 5329 ^ 17 * 224 ^ 16) * 10 ^ 14 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      have h4q3r2 : 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 < 27 * n := by
        calc 4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2 = 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (2 * B.q) := by ring
          _ < 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₂ ^ 2 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
          _ = 3 * (2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
          _ < 3 * (9 * n) := Nat.mul_lt_mul_of_pos_left hE5 (by decide)
          _ = 27 * n := by ring
      have hfinal : (256 * 5329 ^ 11) * B.P.p ^ 21 < ((729 * 2187) ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2) * n ^ 4 := by
        have h4 := Nat.pow_lt_pow_left h4q3r2 (by decide : 4 ≠ 0)
        have htw2' := Nat.pow_lt_pow_left htw1 (by decide : 2 ≠ 0)
        have hq11 := Nat.pow_le_pow_left B.hp_q2 11
        have hp2 := Nat.pow_le_pow_left hp_le14 2
        calc (256 * 5329 ^ 11) * B.P.p ^ 21 = B.P.p ^ 2 * (256 * B.P.p ^ 8 * (5329 * B.P.p) ^ 11) := by ring
          _ ≤ (10 ^ 14) ^ 2 * (256 * B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 11) :=
              Nat.mul_le_mul hp2 (Nat.mul_le_mul_left _ hq11)
          _ = (10 ^ 14) ^ 2 * 1801 ^ 11 * (256 * B.P.p ^ 8 * B.q ^ 12) * (B.q ^ 5) ^ 2 := by ring
          _ < (10 ^ 14) ^ 2 * 1801 ^ 11 * (256 * B.P.p ^ 8 * B.q ^ 12) * (2187 * B.r₂ ^ 4) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left htw2' (by positivity)
          _ = 2187 ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2 * (4 * B.P.p ^ 2 * B.q ^ 3 * B.r₂ ^ 2) ^ 4 := by ring
          _ < 2187 ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2 * (27 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = ((729 * 2187) ^ 2 * 1801 ^ 11 * (10 ^ 14) ^ 2) * n ^ 4 := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
    have close_S4 : B.r₁ ∣ ([B.r₂, t].tail.map (fun x ↦ σ 1 (x ^ 2))).prod → (radical n) ^ 72 < n ^ 43 := fun hS4 ↦ by
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have h2r2t : 2 * B.r₂ * t ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)))
          (by simpa only [mul_assoc] using hh_le)
      have h16 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2t 2
        calc 16 * B.r₁ * B.r₂ ^ 3 = 8 * B.r₂ ^ 2 * (2 * B.r₁ * B.r₂) := by ring
          _ < 8 * B.r₂ ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1r2 (by positivity)
          _ = 6 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 6 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 6 hsq
          _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      exact close_16r1r23 h16
    have close_S6 : B.r₁ ∣ σ 1 (D.s_rem ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS6 ↦ by
      obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have h8s : 8 * B.r₂ ^ 3 * D.s_rem ^ 2 < 3 * (B.P.p + 1) ^ 2 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 4)) h8r23_sv
      have h16 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        calc 16 * B.r₁ * B.r₂ ^ 3 = 8 * B.r₂ ^ 3 * (2 * B.r₁) := by ring
          _ < 8 * B.r₂ ^ 3 * (3 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3s (by positivity)
          _ = 3 * (8 * B.r₂ ^ 3 * D.s_rem ^ 2) := by ring
          _ < 3 * (3 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left h8s (by decide)
          _ = 9 * (B.P.p + 1) ^ 2 := by ring
      exact close_16r1r23 h16
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS7 ↦ by
      have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
      have h8v : 8 * B.r₂ ^ 3 * D.v₁ ^ 4 < 3 * (B.P.p + 1) ^ 2 := by
        have h1 : 8 * B.r₂ ^ 3 * 1 * D.v₁ ^ 4 ≤ 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_pos D.hs_pos 2))
        linarith
      have h16 : 16 * B.r₁ * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hr1_lt (by decide : 2 ≠ 0)
        calc 16 * B.r₁ * B.r₂ ^ 3 = 16 * (B.r₁ * B.r₂ ^ 3) := by ring
          _ ≤ 102 * (B.r₁ * B.r₂ ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 6 * (17 * (B.r₁ * B.r₂ ^ 3)) := by ring
          _ ≤ 6 * (B.r₁ * (B.r₁ * B.r₂ ^ 3)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ B.hr1_17)
          _ = 6 * B.r₂ ^ 3 * B.r₁ ^ 2 := by ring
          _ < 6 * B.r₂ ^ 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 3 * (8 * B.r₂ ^ 3 * D.v₁ ^ 4) := by ring
          _ < 3 * (3 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left h8v (by decide)
          _ = 9 * (B.P.p + 1) ^ 2 := by ring
      exact close_16r1r23 h16
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
      ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨_, hS6⟩ | ⟨_, hS7⟩ | ⟨hS6, _⟩
    · exact c2c_e5_close_S1 B hE5 hS1
    · exact c2c_e5_close_S2 B hE5 (c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2)
    · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
    · exact close_S4 (dvd_trans (dvd_pow_self _ (by decide)) hS4sq)
    · have hr12t : B.r₁ ^ 2 * t < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2))
          ((hcop_r1t.pow_left 2).mul_dvd_of_dvd_of_dvd hS5sq ht_σw)) D.hσw_lt
      have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
        have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) < 2 * (6 * n) := by
          calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2)
              = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (2 * B.r₂) := by ring
            _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (B.r₁ ^ 2 * t) := by ring
            _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12t (by positivity)
            _ ≤ 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
            _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
            _ = 2 * (6 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_S5sq B h5
    · exact close_S6 (dvd_trans (dvd_pow_self _ (by decide)) hS6sq)
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S4 hS4
    · exact close_S6 hS6
    · exact close_S7 hS7
    · exact close_S6 hS6
  · -- **`Tw2` (`q * r₂ ≤ 4 * r₁^3`)**: unified `2 * r₁^2 * r₂^3 < 3 * (p+1)^2` ⇒ `p ≤ 10^11`, plus `S4+S5` → `c2c_e5_close_S5sq`!
    have close_2r12r23 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 → (radical n) ^ 72 < n ^ 43 := fun h2 ↦ by
      have hqr : B.q ^ 2 * B.r₂ ^ 11 < 54 * (B.P.p + 1) ^ 6 := by
        have h3 := Nat.pow_lt_pow_left h2 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw2 2
        refine Nat.lt_of_mul_lt_mul_left (a := 8 * B.r₁ ^ 6) ?_
        calc (8 * B.r₁ ^ 6) * (B.q ^ 2 * B.r₂ ^ 11) = 8 * B.r₁ ^ 6 * B.r₂ ^ 9 * (B.q * B.r₂) ^ 2 := by ring
          _ ≤ 8 * B.r₁ ^ 6 * B.r₂ ^ 9 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 16 * B.r₁ ^ 6 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) ^ 3 := by ring
          _ < 16 * B.r₁ ^ 6 * (3 * (B.P.p + 1) ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (8 * B.r₁ ^ 6) * (54 * (B.P.p + 1) ^ 6) := by ring
      have hp13 : (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 < (54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by
        have hsq := Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have hr11 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 11 ≠ 0)
        have h12 := Nat.pow_le_pow_left B.hp1_le 12
        calc (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 = 224 ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 11) := by ring
          _ < 224 ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 11) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr11 (by positivity)) (by decide)
          _ = 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * (B.q ^ 2 * B.r₂ ^ 11) ^ 2 := by ring
          _ < 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * (54 * (B.P.p + 1) ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (224 * (B.P.p + 1)) ^ 12 := by ring
          _ ≤ 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (225 * B.P.p) ^ 12 := Nat.mul_le_mul_left _ h12
          _ = (54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 13 * 224 ^ 12) * B.P.p < 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
          simpa only [show B.P.p * B.P.p ^ 12 = B.P.p ^ 13 by ring, mul_assoc] using hp13
        have hcoef : 54 ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 ≤ (5329 ^ 13 * 224 ^ 12) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    have close_S7 : B.r₁ ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun hS7 ↦ by
      have hr1_lt : B.r₁ < 2 * D.v₁ ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hv_pos 2)) hS7) (B.sigma_v1_lt hM D)
      have h8v : 8 * B.r₂ ^ 3 * D.v₁ ^ 4 < 3 * (B.P.p + 1) ^ 2 := by
        have h1 : 8 * B.r₂ ^ 3 * 1 * D.v₁ ^ 4 ≤ 8 * B.r₂ ^ 3 * D.s_rem ^ 2 * D.v₁ ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_pos D.hs_pos 2))
        linarith
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hr1_lt (by decide : 2 ≠ 0)
        calc 2 * B.r₁ ^ 2 * B.r₂ ^ 3 = 2 * B.r₂ ^ 3 * B.r₁ ^ 2 := by ring
          _ < 2 * B.r₂ ^ 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 8 * B.r₂ ^ 3 * D.v₁ ^ 4 := by ring
          _ < 3 * (B.P.p + 1) ^ 2 := h8v
      exact close_2r12r23 h2
    rcases c2c_r1_sq_source_split B hM D with
      hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
      ⟨hS4, hS5⟩ | ⟨hS4, hS6⟩ | ⟨_, hS7⟩ | ⟨hS5, hS6⟩ | ⟨_, hS7⟩ | ⟨_, hS7⟩
    · exact c2c_e5_close_S1 B hE5 hS1
    · exact c2c_e5_close_S2 B hE5 (c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2)
    · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
    · simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4sq
      have h2r12r2 : 2 * B.r₁ ^ 2 * B.r₂ < 3 * t ^ 2 := by
        have hd := (hcop_r1r2.pow_left 2).mul_dvd_of_dvd_of_dvd hS4sq hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have h2r2t : 2 * B.r₂ * t ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos D.hs_pos (pow_pos D.hv_pos 2)))
          (by simpa only [mul_assoc] using hh_le)
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2t 2
        calc 2 * B.r₁ ^ 2 * B.r₂ ^ 3 = 2 * (B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
          _ ≤ 8 * (B.r₁ ^ 2 * B.r₂ ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * B.r₂ ^ 2 * (2 * B.r₁ ^ 2 * B.r₂) := by ring
          _ < 4 * B.r₂ ^ 2 * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12r2 (by positivity)
          _ = 3 * (2 * B.r₂ * t) ^ 2 := by ring
          _ ≤ 3 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 3 hsq
      exact close_2r12r23 h2
    · have hr12t : B.r₁ ^ 2 * t < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2))
          ((hcop_r1t.pow_left 2).mul_dvd_of_dvd_of_dvd hS5sq ht_σw)) D.hσw_lt
      have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
        have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) < 2 * (6 * n) := by
          calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2)
              = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (2 * B.r₂) := by ring
            _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3t2 (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (B.r₁ ^ 2 * t) := by ring
            _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12t (by positivity)
            _ ≤ 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ D.hs_pos
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
            _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
            _ = 2 * (6 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_S5sq B h5
    · have hr1sq_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hs_pos 2)) hS6sq) D.hσs_lt
      have h8s : 8 * B.r₂ ^ 3 * D.s_rem ^ 2 < 3 * (B.P.p + 1) ^ 2 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 4)) h8r23_sv
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        calc 2 * B.r₁ ^ 2 * B.r₂ ^ 3 = 2 * (B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
          _ ≤ 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * B.r₂ ^ 3 * B.r₁ ^ 2 := by ring
          _ < 4 * B.r₂ ^ 3 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1sq_s (by positivity)
          _ = 8 * B.r₂ ^ 3 * D.s_rem ^ 2 := by ring
          _ < 3 * (B.P.p + 1) ^ 2 := h8s
      exact close_2r12r23 h2
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · exact absurd hS3 hnotS3
    · -- `S4 + S5`: `p^2 * q^2 * r₁^4 * r₂^2 < 6 * n` ⇒ `c2c_e5_close_S5sq`!
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      have hr1t_w : B.r₁ * t < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos D.hw_pos 2))
          (hcop_r1t.mul_dvd_of_dvd_of_dvd hS5 ht_σw)) D.hσw_lt
      have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
        have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2) < 2 * (6 * n) := by
          calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2)
              = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * (2 * B.r₁ * B.r₂) := by ring
            _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ * (3 * t ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1r2 (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (B.r₁ * t) := by ring
            _ < 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hr1t_w (by positivity)
            _ ≤ 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t) * (2 * D.w_rem ^ 2) * D.s_rem :=
                Nat.le_mul_of_pos_right _ D.hs_pos
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * t * D.s_rem * D.w_rem ^ 2) := by ring
            _ < 6 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
            _ = 2 * (6 * n) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_S5sq B h5
    · -- `S4 + S6`: `16 * r₁^2 * r₂^3 < 9 * (p+1)^2` ⇒ `2 * r₁^2 * r₂^3 < 3 * (p+1)^2`
      simp only [List.tail_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        sigma_one_prime_sq_c2c ht_p] at hS4
      have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * t ^ 2 := by
        have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hS4 hr2_t
        have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
          (two_mul_quad_lt_three_sq_c2c ht_p ht_odd)
        linarith
      obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have h2r2ts : 2 * B.r₂ * t * D.s_rem ≤ B.P.p + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos D.hv_pos 2)) hh_le
      have h2 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 3 * (B.P.p + 1) ^ 2 := by
        have hsq := Nat.pow_le_pow_left h2r2ts 2
        have h16 : 16 * B.r₁ ^ 2 * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
          calc 16 * B.r₁ ^ 2 * B.r₂ ^ 3 = 4 * B.r₂ ^ 2 * ((2 * B.r₁ * B.r₂) * (2 * B.r₁)) := by ring
            _ < 4 * B.r₂ ^ 2 * ((3 * t ^ 2) * (3 * D.s_rem ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1r2 h2r1_3s) (by positivity)
            _ = 9 * (2 * B.r₂ * t * D.s_rem) ^ 2 := by ring
            _ ≤ 9 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 9 hsq
        refine Nat.lt_of_mul_lt_mul_left (a := 8) ?_
        calc 8 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) = 16 * B.r₁ ^ 2 * B.r₂ ^ 3 := by ring
          _ < 9 * (B.P.p + 1) ^ 2 := h16
          _ ≤ 24 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ = 8 * (3 * (B.P.p + 1) ^ 2) := by ring
      exact close_2r12r23 h2
    · exact close_S7 hS7
    · -- `S5 + S6`: `p^4 * q^4 * r₁^7 * r₂^4 < 54 * n^2` ⇒ `c2c_e5_close_r17`!
      obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
        (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
        (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
      have hS5' := mk_S5 hS5
      have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hS5' (by decide : 2 ≠ 0)
        have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
          calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
              = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (2 * B.r₁) := by ring
            _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (3 * D.s_rem ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h2r1_3s (by positivity)
            _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
            _ < 3 * (6 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 2 * (54 * n ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact c2c_e5_close_r17 B hr17
    · exact close_S7 hS7
    · exact close_S7 hS7
  · exact c2c_tw3_len_ge2_close_43_72 B hM (by simp) htw3

/-- Legacy `49/82` wrapper for Exit 5 on `|L| = 2`, Non-`S3`. -/
theorem c2c_close_len2_exit5_nonS3_49_82 {n t u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (ht_u : t ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2
    (c2c_close_len2_exit5_nonS3_43_72 B hM D hr2_t hu_mem hu_e1 hu_neq hu_ner1 hu_nh ht_u hnotS3)

/-! #### Exit 5 on `|L| = 1` (Non-`S3`): Unified `u`-Chase & Complete Closure -/

private theorem c2c_len1_e5_close_r25 {n : ℕ} (B : C2CBase n)
    (htw12 : B.q ^ 5 < 2187 * B.r₂ ^ 4 ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hr25 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 < 108 * n ^ 2) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  rcases htw12 with htw1 | htw2
  · -- `Tw1`: `(a = 21, b = 4)`
    have h4 : 4 * B.P.p ^ 4 * B.q ^ 13 < (108 * 27 * 2187) * n ^ 2 := by
      have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      have hmul : 2 * (4 * B.P.p ^ 4 * B.q ^ 13) < 2 * ((108 * 27 * 2187) * n ^ 2) := by
        calc 2 * (4 * B.P.p ^ 4 * B.q ^ 13) = B.P.p ^ 4 * B.q ^ 4 * ((2 * B.q) ^ 3 * (B.q ^ 5 * B.q)) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * ((3 * B.r₁ ^ 2) ^ 3 * ((2187 * B.r₂ ^ 4) * (2 * B.r₂))) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt hq3 (Nat.mul_lt_mul_of_lt_of_lt htw1 B.hq_2r2)) (by positivity)
          _ = 2 * (27 * 2187) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) := by ring
          _ < 2 * (27 * 2187) * (108 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hr25 (by decide)
          _ = 2 * ((108 * 27 * 2187) * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hfinal : (16 * 5329 ^ 13) * B.P.p ^ 21 < ((108 * 27 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h4 (by decide : 2 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      calc (16 * 5329 ^ 13) * B.P.p ^ 21 = 16 * B.P.p ^ 8 * (5329 * B.P.p) ^ 13 := by ring
        _ ≤ 16 * B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 13 := Nat.mul_le_mul_left _ hq13
        _ = 1801 ^ 13 * (4 * B.P.p ^ 4 * B.q ^ 13) ^ 2 := by ring
        _ < 1801 ^ 13 * ((108 * 27 * 2187) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((108 * 27 * 2187) ^ 2 * 1801 ^ 13) * n ^ 4 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `Tw2`: `(a = 21, b = 4)`
    have h1 : B.P.p ^ 4 * B.q ^ 13 < (108 * 16 * 128) * n ^ 2 := by
      have htw2' := Nat.pow_le_pow_left htw2 2
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 7 ≠ 0)
      refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 6 * B.r₂ ^ 7) ?_
      calc B.P.p ^ 4 * B.q ^ 13 * (B.r₁ ^ 6 * B.r₂ ^ 7)
          = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 * ((B.q * B.r₂) ^ 2 * B.q ^ 7) := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 * ((4 * B.r₁ ^ 3) ^ 2 * (2 * B.r₂) ^ 7) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw2' h2r2 (by positivity)) (by positivity)
        _ = (16 * 128) * (B.r₁ ^ 6 * B.r₂ ^ 7) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) := by ring
        _ < (16 * 128) * (B.r₁ ^ 6 * B.r₂ ^ 7) * (108 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hr25 (by positivity)
        _ = (108 * 16 * 128) * n ^ 2 * (B.r₁ ^ 6 * B.r₂ ^ 7) := by ring
    have hfinal : 5329 ^ 13 * B.P.p ^ 21 < ((108 * 16 * 128) ^ 2 * 1801 ^ 13) * n ^ 4 := by
      have h2 := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      have hq13 := Nat.pow_le_pow_left B.hp_q2 13
      calc 5329 ^ 13 * B.P.p ^ 21 = B.P.p ^ 8 * (5329 * B.P.p) ^ 13 := by ring
        _ ≤ B.P.p ^ 8 * (1801 * B.q ^ 2) ^ 13 := Nat.mul_le_mul_left _ hq13
        _ = 1801 ^ 13 * (B.P.p ^ 4 * B.q ^ 13) ^ 2 := by ring
        _ < 1801 ^ 13 * ((108 * 16 * 128) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ((108 * 16 * 128) ^ 2 * 1801 ^ 13) * n ^ 4 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal

/-- Core 10a: `hr29` under sharp `Tw1A` (`q^2 ≤ 24 * r₁ * r₂`) closes at `(a = 43, b = 8)`. -/
private theorem c2c_len1_e5_close_r29_tw1a {n : ℕ} (B : C2CBase n)
    (htw1a : B.q ^ 2 ≤ 24 * B.r₁ * B.r₂)
    (hr29 : B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9 < 7776 * n ^ 4) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
      (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
  have hfinal : (8 * 73 * 5329 ^ 27) * B.P.p ^ 43 < (7776 ^ 2 * 24 ^ 18 * 27 * 1801 ^ 27) * n ^ 8 := by
    have h2 := Nat.pow_lt_pow_left hr29 (by decide : 2 ≠ 0)
    have hta18 := Nat.pow_le_pow_left htw1a 18
    have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
    have hq27 := Nat.pow_le_pow_left B.hp_q2 27
    refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 55) ?_
    calc (8 * 73 * 5329 ^ 27) * B.P.p ^ 43 * B.q ^ 55
        = 8 * B.P.p ^ 16 * B.q ^ 55 * (73 * (5329 * B.P.p) ^ 27) := by ring
      _ ≤ 8 * B.P.p ^ 16 * B.q ^ 55 * (B.q * (1801 * B.q ^ 2) ^ 27) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul B.hq73 hq27)
      _ = 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 71 * ((B.q ^ 2) ^ 18 * (2 * B.q) ^ 3) := by ring
      _ < 1801 ^ 27 * B.P.p ^ 16 * B.q ^ 71 * ((24 * B.r₁ * B.r₂) ^ 18 * (3 * B.r₁ ^ 2) ^ 3) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hta18 hq3 (by positivity)) (by positivity)
      _ = (24 ^ 18 * 27 * 1801 ^ 27) * B.q ^ 55 * (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9) ^ 2 := by ring
      _ < (24 ^ 18 * 27 * 1801 ^ 27) * B.q ^ 55 * (7776 * n ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = (7776 ^ 2 * 24 ^ 18 * 27 * 1801 ^ 27) * n ^ 8 * B.q ^ 55 := by ring
  exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 43) (b := 8) (by decide) (by norm_num) hfinal

private theorem c2c_len1_e5_close_r12r23 {n : ℕ} (B : C2CBase n)
    (htw12 : B.q ^ 5 < 2187 * B.r₂ ^ 4 ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hr12 : B.r₁ ^ 2 * B.r₂ ^ 3 < 6 * (B.P.p + 1) ^ 2) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  rcases htw12 with htw1 | htw2
  · -- `Tw1`: `p^19 < C * p^16` ⇒ `p ≤ 10^11`
    have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    have hqr2 : B.q * B.r₂ ^ 3 < 9 * (B.P.p + 1) ^ 2 := by
      have hmul : 2 * (B.q * B.r₂ ^ 3) < 2 * (9 * (B.P.p + 1) ^ 2) := by
        calc 2 * (B.q * B.r₂ ^ 3) = B.r₂ ^ 3 * (2 * B.q) := by ring
          _ < B.r₂ ^ 3 * (3 * B.r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h2q_3r12 (by positivity)
          _ = 3 * (B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
          _ < 3 * (6 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hr12 (by decide)
          _ = 2 * (9 * (B.P.p + 1) ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp19 : (5329 ^ 19 * 224 ^ 16) * B.P.p ^ 19 < ((9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16) * B.P.p ^ 16 := by
      have h8 := Nat.pow_lt_pow_left hqr2 (by decide : 8 ≠ 0)
      have htw6 := Nat.pow_lt_pow_left htw1 (by decide : 6 ≠ 0)
      have hq19 := Nat.pow_le_pow_left B.hp_q2 19
      have h16 := Nat.pow_le_pow_left B.hp1_le 16
      calc (5329 ^ 19 * 224 ^ 16) * B.P.p ^ 19 = 224 ^ 16 * (5329 * B.P.p) ^ 19 := by ring
        _ ≤ 224 ^ 16 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
        _ = 1801 ^ 19 * 224 ^ 16 * B.q ^ 8 * (B.q ^ 5) ^ 6 := by ring
        _ < 1801 ^ 19 * 224 ^ 16 * B.q ^ 8 * (2187 * B.r₂ ^ 4) ^ 6 := Nat.mul_lt_mul_of_pos_left htw6 (by positivity)
        _ = 2187 ^ 6 * 1801 ^ 19 * 224 ^ 16 * (B.q * B.r₂ ^ 3) ^ 8 := by ring
        _ < 2187 ^ 6 * 1801 ^ 19 * 224 ^ 16 * (9 * (B.P.p + 1) ^ 2) ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (by positivity)
        _ = (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * (224 * (B.P.p + 1)) ^ 16 := by ring
        _ ≤ (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * (225 * B.P.p) ^ 16 := Nat.mul_le_mul_left _ h16
        _ = ((9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16) * B.P.p ^ 16 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (5329 ^ 19 * 224 ^ 16) * B.P.p ^ 3 < (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 16) ?_
        simpa only [show B.P.p ^ 3 * B.P.p ^ 16 = B.P.p ^ 19 by ring, mul_assoc] using hp19
      have hcoef : (9 ^ 4 * 2187 ^ 3) ^ 2 * 1801 ^ 19 * 225 ^ 16 ≤ (5329 ^ 19 * 224 ^ 16) * (10 ^ 10) ^ 3 := by norm_num
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
        (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef)))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
  · -- `Tw2`: `p^13 < C * p^12` ⇒ `p ≤ 10^11`
    have hqr : B.q ^ 2 * B.r₂ ^ 11 < (216 * 16) * (B.P.p + 1) ^ 6 := by
      have h3 := Nat.pow_lt_pow_left hr12 (by decide : 3 ≠ 0)
      have htw2' := Nat.pow_le_pow_left htw2 2
      refine Nat.lt_of_mul_lt_mul_left (a := B.r₁ ^ 6) ?_
      calc B.r₁ ^ 6 * (B.q ^ 2 * B.r₂ ^ 11) = B.r₁ ^ 6 * B.r₂ ^ 9 * (B.q * B.r₂) ^ 2 := by ring
        _ ≤ B.r₁ ^ 6 * B.r₂ ^ 9 * (4 * B.r₁ ^ 3) ^ 2 := Nat.mul_le_mul_left _ htw2'
        _ = 16 * B.r₁ ^ 6 * (B.r₁ ^ 2 * B.r₂ ^ 3) ^ 3 := by ring
        _ < 16 * B.r₁ ^ 6 * (6 * (B.P.p + 1) ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = B.r₁ ^ 6 * ((216 * 16) * (B.P.p + 1) ^ 6) := by ring
    have hp13 : (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 < ((216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by
      have h2 := Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)
      have hq2 := Nat.pow_le_pow_left B.hp_q2 2
      have hr11 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 11 ≠ 0)
      have h12 := Nat.pow_le_pow_left B.hp1_le 12
      calc (5329 ^ 13 * 224 ^ 12) * B.P.p ^ 13 = 224 ^ 12 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 11) := by ring
        _ < 224 ^ 12 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 11) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr11 (by positivity)) (by decide)
        _ = 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * (B.q ^ 2 * B.r₂ ^ 11) ^ 2 := by ring
        _ < 1801 ^ 2 * 7204 ^ 11 * 224 ^ 12 * ((216 * 16) * (B.P.p + 1) ^ 6) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (224 * (B.P.p + 1)) ^ 12 := by ring
        _ ≤ (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * (225 * B.P.p) ^ 12 := Nat.mul_le_mul_left _ h12
        _ = ((216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12) * B.P.p ^ 12 := by ring
    have hp_le : B.P.p ≤ 10 ^ 10 := by
      have h1 : (5329 ^ 13 * 224 ^ 12) * B.P.p < (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 12) ?_
        simpa only [show B.P.p * B.P.p ^ 12 = B.P.p ^ 13 by ring, mul_assoc] using hp13
      have hcoef : (216 * 16) ^ 2 * 1801 ^ 2 * 7204 ^ 11 * 225 ^ 12 ≤ (5329 ^ 13 * 224 ^ 12) * 10 ^ 10 := by norm_num
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
    exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- **[Unified 6-Case `u ^ 2 ∣ P.index` Chase for `L1 + E5` (`S6_sq_1p` and `S5 + S7`) — `43/72`]**: -/
private theorem c2c_len1_exit5_u_chase {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (htw12 : (B.q ^ 5 < 2187 * B.r₂ ^ 4 ∧ B.q ^ 2 ≤ 24 * B.r₁ * B.r₂) ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3)
    (hcase : (∃ y₀ ∈ D.s_rem.primeFactors, B.r₁ ^ 2 ∣ y₀ ^ 2 + y₀ + 1 ∧ B.r₁ ^ 2 < 2 * y₀ ^ 2) ∨
             (B.r₁ ∣ σ 1 (D.w_rem ^ 2) ∧ B.r₁ ∣ σ 1 (D.v₁ ^ 2))) :
    (radical n) ^ 72 < n ^ 43 := by
  have htw12_old : B.q ^ 5 < 2187 * B.r₂ ^ 4 ∨ B.q * B.r₂ ≤ 4 * B.r₁ ^ 3 := htw12.imp And.left id
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc B.hodd B.P hu_mem
  have hupos := hu_p.pos
  have hu_w : u ∣ D.w_rem := dvd_w_rem_of_exit5 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh
  have hu_le_w : u ≤ D.w_rem := Nat.le_of_dvd hwpos hu_w
  set w' := D.w_rem / u
  have hu_mul : u * w' = D.w_rem := Nat.mul_div_cancel' hu_w
  have hw'_pos : 0 < w' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hu_mul; omega
  have hcop_uw' : Nat.Coprime u w' := hu_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
    have hsq : u ^ 2 ∣ D.w_rem := ⟨z, by rw [← hu_mul, hz]; ring⟩
    exact hu_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf u (by rwa [sq] at hsq)))
  have hσw_sp : σ 1 (D.w_rem ^ 2) = σ 1 (u ^ 2) * σ 1 (w' ^ 2) := by
    rw [← hu_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_uw'.pow 2 2)
  have hσw'_lt : σ 1 (w' ^ 2) < 2 * w' ^ 2 := by
    have hu2_le : u ^ 2 ≤ σ 1 (u ^ 2) := by rw [sigma_one_prime_sq_c2c hu_p]; omega
    have hmul : u ^ 2 * σ 1 (w' ^ 2) < u ^ 2 * (2 * w' ^ 2) := by
      calc u ^ 2 * σ 1 (w' ^ 2) ≤ σ 1 (u ^ 2) * σ 1 (w' ^ 2) := Nat.mul_le_mul_right _ hu2_le
        _ = σ 1 (D.w_rem ^ 2) := hσw_sp.symm
        _ < 2 * D.w_rem ^ 2 := D.hσw_lt
        _ = u ^ 2 * (2 * w' ^ 2) := by rw [← hu_mul]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2r2_3u2 : 2 * B.r₂ < 3 * u ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr2_u))
      (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)
  have h2r2_3w2 : 2 * B.r₂ < 3 * D.w_rem ^ 2 :=
    lt_of_lt_of_le h2r2_3u2 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu_le_w 2))
  have hr2_σw : B.r₂ ∣ σ 1 (D.w_rem ^ 2) := by
    rw [hσw_sp, sigma_one_prime_sq_c2c hu_p]; exact dvd_mul_of_dvd_left hr2_u _
  have hPL_eq : ([B.r₂] : List ℕ).prod = B.r₂ := by simp
  have hh_le : 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hn_base_s : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem < 3 * n := by
    have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) < 2 * (3 * n) := by
      calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem)
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (3 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2r2_3w2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 2 * (3 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Shared mid-bound `p^4 * q^4 * r₁^6 * r₂^4 < 36 * n^2` AND `8 * p^4 * q^12 < 972 * 2187 * n^2`
  have hmid : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 < 36 * n ^ 2 := by
    rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨hS5, _⟩
    · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
      have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
      have hsq := Nat.pow_lt_pow_left hn_base_s (by decide : 2 ≠ 0)
      calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * B.r₁ ^ 2 := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12_s (by positivity)
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
        _ < 2 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 18 * n ^ 2 := by ring
        _ ≤ 36 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
    · have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
      have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
          (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
      have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 < 4 * n := by
        calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (B.r₁ * B.r₂) := by ring
          _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
          _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ hspos
          _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
          _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
          _ = 4 * n := by ring
      have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 2 := by ring
        _ < (4 * n) ^ 2 := hsq
        _ = 16 * n ^ 2 := by ring
        _ ≤ 36 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
  have h8p4q12 : 8 * B.P.p ^ 4 * B.q ^ 12 < (972 * 2187) * n ^ 2 := by
    have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    rcases htw12_old with htw1 | htw2
    · have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
      calc 8 * B.P.p ^ 4 * B.q ^ 12 = B.P.p ^ 4 * B.q ^ 4 * ((2 * B.q) ^ 3 * B.q ^ 5) := by ring
        _ < B.P.p ^ 4 * B.q ^ 4 * ((3 * B.r₁ ^ 2) ^ 3 * (2187 * B.r₂ ^ 4)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hq3 htw1) (by positivity)
        _ = (27 * 2187) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
        _ < (27 * 2187) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by decide)
        _ = (972 * 2187) * n ^ 2 := by ring
    · have htw2' := Nat.pow_le_pow_left htw2 2
      have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 6 ≠ 0)
      have h1 : B.P.p ^ 4 * B.q ^ 12 < (36 * 16 * 64) * n ^ 2 := by
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 6 * B.r₂ ^ 6) ?_
        calc B.P.p ^ 4 * B.q ^ 12 * (B.r₁ ^ 6 * B.r₂ ^ 6)
            = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * ((B.q * B.r₂) ^ 2 * B.q ^ 6) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * ((4 * B.r₁ ^ 3) ^ 2 * (2 * B.r₂) ^ 6) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw2' h2r2 (by positivity)) (by positivity)
          _ = (16 * 64) * (B.r₁ ^ 6 * B.r₂ ^ 6) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
          _ < (16 * 64) * (B.r₁ ^ 6 * B.r₂ ^ 6) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by positivity)
          _ = (36 * 16 * 64) * n ^ 2 * (B.r₁ ^ 6 * B.r₂ ^ 6) := by ring
      calc 8 * B.P.p ^ 4 * B.q ^ 12 = 8 * (B.P.p ^ 4 * B.q ^ 12) := by ring
        _ < 8 * ((36 * 16 * 64) * n ^ 2) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = (8 * 36 * 16 * 64) * n ^ 2 := by ring
        _ ≤ (972 * 2187) * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
  -- Extract single factor `u ∣ k * σ(r₁^2) * σ(s_rem^2) * σ(v₁^2) * σ(w'^2) * σ(m₂^2)`
  have hu2_idx : u ^ 2 ∣ B.P.index := by
    have hm2_eq := (alpha_one_basic_eqs_oc B.P B.hα1).2.2.1
    exact ((hu_p.coprime_iff_not_dvd.mpr hu_nh).pow_left 2).dvd_of_dvd_mul_left
      (hm2_eq ▸ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hu_mem) 2)
  have hu2_split : u ^ 2 ∣ σ 1 (B.r₂ ^ 2) *
      (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) := by
    have hidx := D.hidx_eq
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hidx
    rw [hσw_sp] at hidx
    have h1 : u ^ 2 ∣ σ 1 (u ^ 2) * (σ 1 (B.r₂ ^ 2) *
        (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2))) := by
      have hid : σ 1 (u ^ 2) * (σ 1 (B.r₂ ^ 2) *
          (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2))) =
          B.P.index := by rw [hidx]; ring
      rw [hid]; exact hu2_idx
    exact ((coprime_prime_sigma_one_prime_pow hu_p 2).pow_left 2).dvd_of_dvd_mul_left h1
  have hnot_u2_r2 : ¬ (u ^ 2 ∣ σ 1 (B.r₂ ^ 2)) := by
    rw [sigma_one_prime_sq_c2c B.hr₂_p]
    exact fun h ↦ phi3_sq_mutual_reciprocity_exfalso hu_p hu_odd B.hr₂_p B.hr₂_odd hr2_u h
  have hu_rest : u ∣ B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2) :=
    prime_dvd_of_sq_dvd_mul_c2c hu_p hu2_split hnot_u2_r2
  -- Dispatch the 6 single-factor `u` subcases!
  by_cases huk : u ∣ B.k
  · -- Subcase (1): `u ∣ k` ⇒ `(a = 12, b = 2)`
    have hu_le_k : u ≤ B.k := Nat.le_of_dvd (by have := B.hk3; omega) huk
    have hq_kp : 5329 * (B.k * B.P.p) ≤ 5403 * B.q ^ 2 := by rw [← B.hk_eq]; nlinarith only [B.hq73]
    have hp2_q3 : 5329 ^ 2 * B.P.p ^ 2 < (3 * 5403 ^ 2) * B.q ^ 3 := by
      have hmul : (5329 ^ 2 * B.P.p ^ 2) * (B.q * u ^ 2) < ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * u ^ 2) := by
        have hup : (5329 * (u * B.P.p)) ^ 2 ≤ (5403 * B.q ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left 5329 (Nat.mul_le_mul_right B.P.p hu_le_k)) hq_kp) 2
        have hq_3u2 : B.q < 3 * u ^ 2 := lt_trans B.hq_2r2 h2r2_3u2
        calc (5329 ^ 2 * B.P.p ^ 2) * (B.q * u ^ 2) = (5329 * (u * B.P.p)) ^ 2 * B.q := by ring
          _ < (5403 * B.q ^ 2) ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_le_of_lt hup hq_3u2 (by positivity)
          _ = ((3 * 5403 ^ 2) * B.q ^ 3) * (B.q * u ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hfinal : (8 * 5329 ^ 8) * B.P.p ^ 12 < (972 * 2187 * (3 * 5403 ^ 2) ^ 4) * n ^ 2 := by
      have h4 := Nat.pow_lt_pow_left hp2_q3 (by decide : 4 ≠ 0)
      calc (8 * 5329 ^ 8) * B.P.p ^ 12 = 8 * B.P.p ^ 4 * (5329 ^ 2 * B.P.p ^ 2) ^ 4 := by ring
        _ < 8 * B.P.p ^ 4 * ((3 * 5403 ^ 2) * B.q ^ 3) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ = (3 * 5403 ^ 2) ^ 4 * (8 * B.P.p ^ 4 * B.q ^ 12) := by ring
        _ < (3 * 5403 ^ 2) ^ 4 * ((972 * 2187) * n ^ 2) := Nat.mul_lt_mul_of_pos_left h8p4q12 (by decide)
        _ = (972 * 2187 * (3 * 5403 ^ 2) ^ 4) * n ^ 2 := by ring
    exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 12) (b := 2) (by decide) (by norm_num) hfinal
  by_cases hum2 : u ∣ σ 1 (D.m₂ ^ 2)
  · -- Subcase (2): `u ∣ σ(m₂^2)` ⇒ `972 * q < K^8` ⇒ `(a = 11, b = 2, k = 16)`
    have hK4_u := c2c_K4_of_dvd_sigma_m2 B D hu_p hum2
    have hK8_q : 972 * B.q < (B.P.m / radical B.P.m) ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hK4_u (by decide : 2 ≠ 0)
      have hq_3u2 : B.q < 3 * u ^ 2 := lt_trans B.hq_2r2 h2r2_3u2
      have h1 : 3 * (972 * B.q) < 3 * (B.P.m / radical B.P.m) ^ 8 := by
        calc 3 * (972 * B.q) = 54 ^ 2 * B.q := by ring
          _ < 54 ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left hq_3u2 (by decide)
          _ = 3 * (54 * u) ^ 2 := by ring
          _ < 3 * ((B.P.m / radical B.P.m) ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 3 * (B.P.m / radical B.P.m) ^ 8 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hfinal : (8 * 972 * 5329 ^ 7) * B.P.p ^ 11 < (2187 * 1801 ^ 7) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16 := by
      have hK2 := Nat.pow_lt_pow_left hK8_q (by decide : 2 ≠ 0)
      have hq7 := Nat.pow_le_pow_left B.hp_q2 7
      refine Nat.lt_of_mul_lt_mul_left (a := 972) ?_
      calc 972 * ((8 * 972 * 5329 ^ 7) * B.P.p ^ 11) = 8 * 972 ^ 2 * B.P.p ^ 4 * (5329 * B.P.p) ^ 7 := by ring
        _ ≤ 8 * 972 ^ 2 * B.P.p ^ 4 * (1801 * B.q ^ 2) ^ 7 := Nat.mul_le_mul_left _ hq7
        _ = 1801 ^ 7 * ((8 * B.P.p ^ 4 * B.q ^ 12) * (972 * B.q) ^ 2) := by ring
        _ < 1801 ^ 7 * (((972 * 2187) * n ^ 2) * ((B.P.m / radical B.P.m) ^ 8) ^ 2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h8p4q12 hK2) (by decide)
        _ = 972 * ((2187 * 1801 ^ 7) * n ^ 2 * (B.P.m / radical B.P.m) ^ 16) := by ring
    exact rad72_of_p_n_K_ineq B.hodd B.hperf B.P B.hα1 (a := 11) (b := 2) (k := 16)
      (by decide) (by decide) (by norm_num) hfinal
  by_cases hur1 : u ∣ σ 1 (B.r₁ ^ 2)
  · -- Core 11: Subcase (3): `u ∣ r₁^2 + r₁ + 1` ⇒ `c2_resultant_Res5` (`Res5A: 85:16`, `Res5B: 149:28`)!
    rw [sigma_one_prime_sq_c2c B.hr₁_p] at hur1
    have hcop_qu : Nat.Coprime B.q u := (Nat.coprime_primes B.hq_p hu_p).mpr hu_neq.symm
    have hd_qu : B.q * u ∣ B.r₁ ^ 2 + B.r₁ + 1 :=
      hcop_qu.mul_dvd_of_dvd_of_dvd ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩ hur1
    have h2qu : 2 * B.q * u < 3 * B.r₁ ^ 2 := by
      have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd_qu))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      linarith
    have h8q2r2 : 8 * B.q ^ 2 * B.r₂ < 27 * B.r₁ ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h2qu (by decide : 2 ≠ 0)
      calc 8 * B.q ^ 2 * B.r₂ = 4 * B.q ^ 2 * (2 * B.r₂) := by ring
        _ < 4 * B.q ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
        _ = 3 * (2 * B.q * u) ^ 2 := by ring
        _ < 3 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 27 * B.r₁ ^ 4 := by ring
    obtain ⟨b₁, hb1_raw⟩ := hd_qu
    have hb1 : B.r₁ ^ 2 + B.r₁ + 1 = b₁ * B.q * u := by rw [hb1_raw]; ring
    have hb1_pos : 1 ≤ b₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hb1; omega
    have hk_odd : Odd B.k := by
      have hq_odd : Odd (B.q ^ 2 + B.q + 1) := by obtain ⟨t, ht⟩ := B.hq_odd; exact ⟨2 * t ^ 2 + 3 * t + 1, by rw [ht]; ring⟩
      rw [B.hk_eq] at hq_odd
      exact odd_of_dvd_odd_oc hq_odd ⟨B.P.p, rfl⟩
    have hr2_p1 : B.r₂ ∣ B.P.p + 1 := by
      rw [(alpha_one_basic_eqs_oc B.P B.hα1).2.1]; exact dvd_mul_of_dvd_right B.hr₂_h 2
    rcases c2_resultant_Res5 B.hq_p B.hr₁_odd B.hr₂_odd hu_odd (by have := B.hq73; omega)
      B.hr₁_lt_r₂ B.hk3 hk_odd hb1_pos B.hk_eq B.hq_r2 hb1 hr2_u hr2_p1 with hRes5A | hRes5B
    · -- `Res5A`: `p^2 * u^4 * r₂ ≤ 113 * r₁^8` ⇒ `4 * p^2 * r₂^3 < 1017 * r₁^8` ⇒ `(a = 85, b = 16)`
      have h4p2r23 : 4 * B.P.p ^ 2 * B.r₂ ^ 3 < 1017 * B.r₁ ^ 8 := by
        have hsq := Nat.pow_lt_pow_left h2r2_3u2 (by decide : 2 ≠ 0)
        calc 4 * B.P.p ^ 2 * B.r₂ ^ 3 = B.P.p ^ 2 * B.r₂ * (2 * B.r₂) ^ 2 := by ring
          _ < B.P.p ^ 2 * B.r₂ * (3 * u ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 9 * (B.P.p ^ 2 * u ^ 4 * B.r₂) := by ring
          _ ≤ 9 * (113 * B.r₁ ^ 8) := Nat.mul_le_mul_left 9 hRes5A
          _ = 1017 * B.r₁ ^ 8 := by ring
      have hfinal : (4 ^ 6 * 5329 ^ 41) * B.P.p ^ 85 < (36 ^ 8 * 1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * n ^ 16 := by
        have h8 := Nat.pow_lt_pow_left hmid (by decide : 8 ≠ 0)
        have h6 := Nat.pow_lt_pow_left h4p2r23 (by decide : 6 ≠ 0)
        have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 50 ≠ 0)
        have hq41 := Nat.pow_le_pow_left B.hp_q2 41
        refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) ?_
        calc (4 ^ 6 * 5329 ^ 41) * B.P.p ^ 85 * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50)
            = 4 ^ 6 * B.P.p ^ 44 * B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50 * (5329 * B.P.p) ^ 41 := by ring
          _ ≤ 4 ^ 6 * B.P.p ^ 44 * B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50 * (1801 * B.q ^ 2) ^ 41 :=
              Nat.mul_le_mul_left _ hq41
          _ = 1801 ^ 41 * B.P.p ^ 32 * B.q ^ 114 * B.r₁ ^ 48 * B.r₂ ^ 32 *
                ((4 * B.P.p ^ 2 * B.r₂ ^ 3) ^ 6 * B.q ^ 50) := by ring
          _ < 1801 ^ 41 * B.P.p ^ 32 * B.q ^ 114 * B.r₁ ^ 48 * B.r₂ ^ 32 *
                ((1017 * B.r₁ ^ 8) ^ 6 * (2 * B.r₂) ^ 50) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h6 h2r2) (by positivity)
          _ = (1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) *
                (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) ^ 8 := by ring
          _ < (1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) * (36 * n ^ 2) ^ 8 :=
              Nat.mul_lt_mul_of_pos_left h8 (by positivity)
          _ = (36 ^ 8 * 1017 ^ 6 * 2 ^ 50 * 1801 ^ 41) * n ^ 16 * (B.q ^ 82 * B.r₁ ^ 48 * B.r₂ ^ 50) := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 85) (b := 16) (by decide) (by norm_num) hfinal
    · -- `Res5B`: `p^4 ≤ 24093 * r₂^7` ⇒ `(a = 149, b = 28)`
      have h512_r211 : 512 * B.P.p ^ 8 * B.q ^ 14 * B.r₂ ^ 11 < (36 ^ 2 * 27 ^ 3) * n ^ 4 := by
        have h2 := Nat.pow_lt_pow_left hmid (by decide : 2 ≠ 0)
        have h3 := Nat.pow_lt_pow_left h8q2r2 (by decide : 3 ≠ 0)
        refine Nat.lt_of_mul_lt_mul_right (a := B.r₁ ^ 12) ?_
        calc 512 * B.P.p ^ 8 * B.q ^ 14 * B.r₂ ^ 11 * B.r₁ ^ 12
            = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * (8 * B.q ^ 2 * B.r₂) ^ 3 := by ring
          _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * (27 * B.r₁ ^ 4) ^ 3 :=
              Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = 27 ^ 3 * B.r₁ ^ 12 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) ^ 2 := by ring
          _ < 27 ^ 3 * B.r₁ ^ 12 * (36 * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (36 ^ 2 * 27 ^ 3) * n ^ 4 * B.r₁ ^ 12 := by ring
      have hfinal : (512 ^ 7 * 5329 ^ 49) * B.P.p ^ 149 <
          ((36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49) * n ^ 28 := by
        have h7 := Nat.pow_lt_pow_left h512_r211 (by decide : 7 ≠ 0)
        have hR11 := Nat.pow_le_pow_left hRes5B 11
        have hq49 := Nat.pow_le_pow_left B.hp_q2 49
        calc (512 ^ 7 * 5329 ^ 49) * B.P.p ^ 149
            = 512 ^ 7 * B.P.p ^ 56 * ((B.P.p ^ 4) ^ 11 * (5329 * B.P.p) ^ 49) := by ring
          _ ≤ 512 ^ 7 * B.P.p ^ 56 * ((24093 * B.r₂ ^ 7) ^ 11 * (1801 * B.q ^ 2) ^ 49) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hR11 hq49)
          _ = (24093 ^ 11 * 1801 ^ 49) * (512 * B.P.p ^ 8 * B.q ^ 14 * B.r₂ ^ 11) ^ 7 := by ring
          _ < (24093 ^ 11 * 1801 ^ 49) * ((36 ^ 2 * 27 ^ 3) * n ^ 4) ^ 7 := Nat.mul_lt_mul_of_pos_left h7 (by decide)
          _ = ((36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49) * n ^ 28 := by ring
      have hconst : (36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49 ≤
          (512 ^ 7 * 5329 ^ 49) * 15 ^ (2 * 149) :=
        le_trans (by norm_num : (36 ^ 2 * 27 ^ 3) ^ 7 * 24093 ^ 11 * 1801 ^ 49 ≤
            (512 ^ 7 * 5329 ^ 49) * 15 ^ 100)
          (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (a := 15) (by decide) (by decide : 100 ≤ 2 * 149)))
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 149) (b := 28) (by decide) hconst hfinal
  by_cases huw' : u ∣ σ 1 (w' ^ 2)
  · -- Subcase (4): `u ∣ σ(w'^2)` ⇒ `p^4 * q^4 * r₁^6 * r₂^5 < 108 * n^2` ⇒ `c2c_len1_e5_close_r25`
    have hu_lt : u < 2 * w' ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2)) huw') hσw'_lt
    have hr25 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 < 108 * n ^ 2 := by
      rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨hS5, _⟩
      · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
        have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
          lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
        have h2r23 : 2 * B.r₂ ^ 3 < 27 * D.w_rem ^ 4 := by
          have h3 := Nat.pow_lt_pow_left h2r2_3u2 (by decide : 3 ≠ 0)
          have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
          have hmul : 4 * (2 * B.r₂ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
            calc 4 * (2 * B.r₂ ^ 3) = (2 * B.r₂) ^ 3 := by ring
              _ < (3 * u ^ 2) ^ 3 := h3
              _ = 27 * u ^ 4 * u ^ 2 := by ring
              _ < 27 * u ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
              _ = 4 * (27 * (u * w') ^ 4) := by ring
              _ = 4 * (27 * D.w_rem ^ 4) := by rw [hu_mul]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
        have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) < 2 * (108 * n ^ 2) := by
          calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5)
              = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (B.r₁ ^ 2 * (2 * B.r₂ ^ 3)) := by ring
            _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * ((2 * D.s_rem ^ 2) * (27 * D.w_rem ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr12_s h2r23) (by positivity)
            _ = 54 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
            _ < 54 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 2 * (108 * n ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have h2r12r23 : 2 * B.r₁ ^ 2 * B.r₂ ^ 3 < 27 * D.w_rem ^ 4 := by
          rw [hσw_sp, sigma_one_prime_sq_c2c hu_p] at hS5
          rcases B.hr₁_p.dvd_mul.mp hS5 with hr1_u | hr1_w'
          · have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
            have h2r1r2 : 2 * B.r₁ * B.r₂ < 3 * u ^ 2 := by
              have hd := hcop_r1r2.mul_dvd_of_dvd_of_dvd hr1_u hr2_u
              have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)
              linarith
            have h3 := Nat.pow_lt_pow_left h2r1r2 (by decide : 3 ≠ 0)
            have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
            have hmul : 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
              calc 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) ≤ 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) * B.r₁ := Nat.le_mul_of_pos_right _ hr1pos
                _ = (2 * B.r₁ * B.r₂) ^ 3 := by ring
                _ < (3 * u ^ 2) ^ 3 := h3
                _ = 27 * u ^ 4 * u ^ 2 := by ring
                _ < 27 * u ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ = 4 * (27 * (u * w') ^ 4) := by ring
                _ = 4 * (27 * D.w_rem ^ 4) := by rw [hu_mul]
            exact Nat.lt_of_mul_lt_mul_left hmul
          · have hcop_r1u : Nat.Coprime B.r₁ u := (Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm
            have hr1u_lt : B.r₁ * u < 2 * w' ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hw'_pos 2))
                (hcop_r1u.mul_dvd_of_dvd_of_dvd hr1_w' huw')) hσw'_lt
            have h3 := Nat.pow_lt_pow_left h2r2_3u2 (by decide : 3 ≠ 0)
            have hsq := Nat.pow_lt_pow_left hr1u_lt (by decide : 2 ≠ 0)
            have hmul : 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (27 * D.w_rem ^ 4) := by
              calc 4 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) = B.r₁ ^ 2 * (2 * B.r₂) ^ 3 := by ring
                _ < B.r₁ ^ 2 * (3 * u ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
                _ = 27 * u ^ 4 * (B.r₁ * u) ^ 2 := by ring
                _ < 27 * u ^ 4 * (2 * w' ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
                _ = 4 * (27 * (u * w') ^ 4) := by ring
                _ = 4 * (27 * D.w_rem ^ 4) := by rw [hu_mul]
            exact Nat.lt_of_mul_lt_mul_left hmul
        have hsq := Nat.pow_lt_pow_left hn_main (by decide : 2 ≠ 0)
        have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5) < 2 * (108 * n ^ 2) := by
          calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5)
              = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (2 * B.r₁ ^ 2 * B.r₂ ^ 3) := by ring
            _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (27 * D.w_rem ^ 4) :=
                Nat.mul_lt_mul_of_pos_left h2r12r23 (by positivity)
            _ ≤ B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 2 * (27 * D.w_rem ^ 4) * D.s_rem ^ 2 :=
                Nat.le_mul_of_pos_right _ (pow_pos hspos 2)
            _ = 27 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 2 := by ring
            _ < 27 * (2 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
            _ = 108 * n ^ 2 := by ring
            _ ≤ 2 * (108 * n ^ 2) := Nat.le_mul_of_pos_left _ (by decide)
        exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_len1_e5_close_r25 B htw12_old hr25
  -- Shared closer for `u ∣ σ(v₁^2)` (used by both Subcase (5)(Tw2) and Subcase (6))
  have close_sub6 : u ∣ σ 1 (D.v₁ ^ 2) → (radical n) ^ 72 < n ^ 43 := fun huv1 ↦ by
    have hr12r23 : B.r₁ ^ 2 * B.r₂ ^ 3 < 6 * (B.P.p + 1) ^ 2 := by
      rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨_, hS7⟩
      · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
        have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
          lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
        have hu_lt : u < 2 * D.v₁ ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hvpos 2)) huv1) (B.sigma_v1_lt hM D)
        have hr2_6v4 : B.r₂ < 6 * D.v₁ ^ 4 := by
          have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
          have hmul : 2 * B.r₂ < 2 * (6 * D.v₁ ^ 4) := by
            calc 2 * B.r₂ < 3 * u ^ 2 := h2r2_3u2
              _ < 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (6 * D.v₁ ^ 4) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hsq := Nat.pow_le_pow_left hh_le 2
        have hmul : 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (6 * (B.P.p + 1) ^ 2) := by
          calc 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) = 4 * B.r₂ ^ 2 * (B.r₁ ^ 2 * B.r₂) := by ring
            _ < 4 * B.r₂ ^ 2 * ((2 * D.s_rem ^ 2) * (6 * D.v₁ ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr12_s hr2_6v4) (by positivity)
            _ = 12 * (2 * B.r₂ * D.s_rem * D.v₁ ^ 2) ^ 2 := by ring
            _ ≤ 12 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 12 hsq
            _ ≤ 24 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
            _ = 4 * (6 * (B.P.p + 1) ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have hcop_r1u : Nat.Coprime B.r₁ u := (Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm
        have hr1u_lt : B.r₁ * u < 2 * D.v₁ ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hvpos 2))
            (hcop_r1u.mul_dvd_of_dvd_of_dvd hS7 huv1)) (B.sigma_v1_lt hM D)
        have hr12r2_6v4 : B.r₁ ^ 2 * B.r₂ < 6 * D.v₁ ^ 4 := by
          have hsq := Nat.pow_lt_pow_left hr1u_lt (by decide : 2 ≠ 0)
          have hmul : 2 * (B.r₁ ^ 2 * B.r₂) < 2 * (6 * D.v₁ ^ 4) := by
            calc 2 * (B.r₁ ^ 2 * B.r₂) = B.r₁ ^ 2 * (2 * B.r₂) := by ring
              _ < B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
              _ = 3 * (B.r₁ * u) ^ 2 := by ring
              _ < 3 * (2 * D.v₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (6 * D.v₁ ^ 4) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h2r2v : 2 * B.r₂ * D.v₁ ^ 2 ≤ B.P.p + 1 := by
          have : 2 * B.r₂ * 1 * D.v₁ ^ 2 ≤ 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hspos)
          linarith
        have hsq := Nat.pow_le_pow_left h2r2v 2
        have hmul : 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) < 4 * (6 * (B.P.p + 1) ^ 2) := by
          calc 4 * (B.r₁ ^ 2 * B.r₂ ^ 3) = 4 * B.r₂ ^ 2 * (B.r₁ ^ 2 * B.r₂) := by ring
            _ < 4 * B.r₂ ^ 2 * (6 * D.v₁ ^ 4) := Nat.mul_lt_mul_of_pos_left hr12r2_6v4 (by positivity)
            _ = 6 * (2 * B.r₂ * D.v₁ ^ 2) ^ 2 := by ring
            _ ≤ 6 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 6 hsq
            _ ≤ 24 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
            _ = 4 * (6 * (B.P.p + 1) ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_len1_e5_close_r12r23 B htw12_old hr12r23
  by_cases hus : u ∣ σ 1 (D.s_rem ^ 2)
  · -- Core 10a + 10b: Subcase (5): `u ∣ σ(s_rem^2)`!
    rcases htw12 with ⟨_, htw1a⟩ | htw2
    · -- Core 10a (`Tw1` via sharp `Tw1A` + `hr29` ⇒ `43:8`)
      have hr29 : B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9 < 7776 * n ^ 4 := by
        rcases hcase with ⟨y₀, hy₀_mem, hr12_y0_dvd, hr12_y0⟩ | ⟨hS5, _⟩
        · have hy₀_p : y₀.Prime := Nat.prime_of_mem_primeFactors hy₀_mem
          have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hs_pf y₀ hy₀_mem).1
          have hy₀_dvd : y₀ ∣ D.s_rem := Nat.dvd_of_mem_primeFactors hy₀_mem
          have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos hy₀_dvd
          set s' := D.s_rem / y₀
          have hy₀_mul : y₀ * s' = D.s_rem := Nat.mul_div_cancel' hy₀_dvd
          have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy₀_mul; omega
          have hcop_ys' : Nat.Coprime y₀ s' := hy₀_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
            have hsq : y₀ ^ 2 ∣ D.s_rem := ⟨z, by rw [← hy₀_mul, hz]; ring⟩
            exact hy₀_p.ne_one (Nat.isUnit_iff.mp (D.hs_sf y₀ (by rwa [sq] at hsq)))
          have hσs_sp : σ 1 (D.s_rem ^ 2) = σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := by
            rw [← hy₀_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ys'.pow 2 2)
          have hσs'_lt : σ 1 (s' ^ 2) < 2 * s' ^ 2 := by
            have hy2_le : y₀ ^ 2 ≤ σ 1 (y₀ ^ 2) := by rw [sigma_one_prime_sq_c2c hy₀_p]; omega
            have hmul : y₀ ^ 2 * σ 1 (s' ^ 2) < y₀ ^ 2 * (2 * s' ^ 2) := by
              calc y₀ ^ 2 * σ 1 (s' ^ 2) ≤ σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := Nat.mul_le_mul_right _ hy2_le
                _ = σ 1 (D.s_rem ^ 2) := hσs_sp.symm
                _ < 2 * D.s_rem ^ 2 := D.hσs_lt
                _ = y₀ ^ 2 * (2 * s' ^ 2) := by rw [← hy₀_mul]; ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hr14r2 : B.r₁ ^ 4 * B.r₂ < 24 * D.s_rem ^ 4 := by
            rw [hσs_sp, sigma_one_prime_sq_c2c hy₀_p] at hus
            rcases hu_p.dvd_mul.mp hus with hu_y0 | hu_s'
            · have hcop_r12u : Nat.Coprime (B.r₁ ^ 2) u := ((Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm).pow_left 2
              have h2r12u : 2 * B.r₁ ^ 2 * u < 3 * D.s_rem ^ 2 := by
                have hd := hcop_r12u.mul_dvd_of_dvd_of_dvd hr12_y0_dvd hu_y0
                have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                  (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
                exact lt_of_lt_of_le (by linarith) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hy₀_le 2))
              have hsq := Nat.pow_lt_pow_left h2r12u (by decide : 2 ≠ 0)
              have hmul : 8 * (B.r₁ ^ 4 * B.r₂) < 8 * (24 * D.s_rem ^ 4) := by
                calc 8 * (B.r₁ ^ 4 * B.r₂) = 4 * B.r₁ ^ 4 * (2 * B.r₂) := by ring
                  _ < 4 * B.r₁ ^ 4 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                  _ = 3 * (2 * B.r₁ ^ 2 * u) ^ 2 := by ring
                  _ < 3 * (3 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                  _ = 27 * D.s_rem ^ 4 := by ring
                  _ ≤ 192 * D.s_rem ^ 4 := Nat.mul_le_mul_right _ (by decide)
                  _ = 8 * (24 * D.s_rem ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            · have hu_lt : u < 2 * s' ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hs'_pos 2)) hu_s') hσs'_lt
              have hr12u : B.r₁ ^ 2 * u < 4 * D.s_rem ^ 2 := by
                calc B.r₁ ^ 2 * u < (2 * y₀ ^ 2) * (2 * s' ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hr12_y0 hu_lt
                  _ = 4 * (y₀ * s') ^ 2 := by ring
                  _ = 4 * D.s_rem ^ 2 := by rw [hy₀_mul]
              have hsq := Nat.pow_lt_pow_left hr12u (by decide : 2 ≠ 0)
              have hmul : 2 * (B.r₁ ^ 4 * B.r₂) < 2 * (24 * D.s_rem ^ 4) := by
                calc 2 * (B.r₁ ^ 4 * B.r₂) = B.r₁ ^ 4 * (2 * B.r₂) := by ring
                  _ < B.r₁ ^ 4 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                  _ = 3 * (B.r₁ ^ 2 * u) ^ 2 := by ring
                  _ < 3 * (4 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                  _ = 2 * (24 * D.s_rem ^ 4) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
          have h4 := Nat.pow_lt_pow_left hn_base_s (by decide : 4 ≠ 0)
          calc B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9
              = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 8) * (B.r₁ ^ 4 * B.r₂) := by ring
            _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 8 * B.r₂ ^ 8) * (24 * D.s_rem ^ 4) := Nat.mul_lt_mul_of_pos_left hr14r2 (by positivity)
            _ = 24 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 4 := by ring
            _ < 24 * (3 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
            _ = 1944 * n ^ 4 := by ring
            _ ≤ 7776 * n ^ 4 := Nat.mul_le_mul_right _ (by decide)
        · have hu_lt : u < 2 * D.s_rem ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hus) D.hσs_lt
          have hr2_6s4 : B.r₂ < 6 * D.s_rem ^ 4 := by
            have hsq := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
            have hmul : 2 * B.r₂ < 2 * (6 * D.s_rem ^ 4) := by
              calc 2 * B.r₂ < 3 * u ^ 2 := h2r2_3u2
                _ < 3 * (2 * D.s_rem ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
                _ = 2 * (6 * D.s_rem ^ 4) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
          have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
            lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
              (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
          have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 6 * n := by
            calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
                = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
              _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
              _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
              _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
              _ = 4 * n := by ring
              _ ≤ 6 * n := Nat.mul_le_mul_right _ (by decide)
          have h4 := Nat.pow_lt_pow_left h1 (by decide : 4 ≠ 0)
          calc B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 9
              = (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * B.r₂ := by ring
            _ < (B.P.p ^ 8 * B.q ^ 8 * B.r₁ ^ 12 * B.r₂ ^ 8) * (6 * D.s_rem ^ 4) := Nat.mul_lt_mul_of_pos_left hr2_6s4 (by positivity)
            _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 4 := by ring
            _ < 6 * (6 * n) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by decide)
            _ = 7776 * n ^ 4 := by ring
      exact c2c_len1_e5_close_r29_tw1a B htw1a hr29
    · -- Core 10b (`Tw2`): chase 2nd factor of `u ^ 2 ∣ σ(r₂^2) * σ(s_rem^2) * σ(v₁^2)`!
      have hu2_3 : u ^ 2 ∣ σ 1 (D.s_rem ^ 2) * (σ 1 (B.r₂ ^ 2) * σ 1 (D.v₁ ^ 2)) := by
        have hcop4 : Nat.Coprime u (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) :=
          (((hu_p.coprime_iff_not_dvd.mpr huk).mul_right (hu_p.coprime_iff_not_dvd.mpr hur1)).mul_right
            (hu_p.coprime_iff_not_dvd.mpr huw')).mul_right (hu_p.coprime_iff_not_dvd.mpr hum2)
        have hre : σ 1 (B.r₂ ^ 2) *
            (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) =
            (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) *
            (σ 1 (D.s_rem ^ 2) * (σ 1 (B.r₂ ^ 2) * σ 1 (D.v₁ ^ 2))) := by ring
        exact (hcop4.pow_left 2).dvd_of_dvd_mul_left (hre ▸ hu2_split)
      by_cases hu2_s : u ^ 2 ∣ σ 1 (D.s_rem ^ 2)
      · -- `u ^ 2 ∣ σ(s_rem^2)` ⇒ `p^4 * q^4 * r₁^6 * r₂^5 < 108 * n^2` ⇒ `c2c_len1_e5_close_r25` (`21:4`)!
        have hr25 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5 < 108 * n ^ 2 := by
          rcases hcase with ⟨y₀, hy₀_mem, hr12_y0_dvd, hr12_y0⟩ | ⟨hS5, _⟩
          · have hy₀_p : y₀.Prime := Nat.prime_of_mem_primeFactors hy₀_mem
            have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc B.hodd B.P (D.hs_pf y₀ hy₀_mem).1
            have hy₀_dvd : y₀ ∣ D.s_rem := Nat.dvd_of_mem_primeFactors hy₀_mem
            have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos hy₀_dvd
            set s' := D.s_rem / y₀
            have hy₀_mul : y₀ * s' = D.s_rem := Nat.mul_div_cancel' hy₀_dvd
            have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy₀_mul; omega
            have hcop_ys' : Nat.Coprime y₀ s' := hy₀_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
              have hsq : y₀ ^ 2 ∣ D.s_rem := ⟨z, by rw [← hy₀_mul, hz]; ring⟩
              exact hy₀_p.ne_one (Nat.isUnit_iff.mp (D.hs_sf y₀ (by rwa [sq] at hsq)))
            have hσs_sp : σ 1 (D.s_rem ^ 2) = σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := by
              rw [← hy₀_mul, mul_pow]; exact isMultiplicative_sigma.map_mul_of_coprime (hcop_ys'.pow 2 2)
            have hσs'_lt : σ 1 (s' ^ 2) < 2 * s' ^ 2 := by
              have hy2_le : y₀ ^ 2 ≤ σ 1 (y₀ ^ 2) := by rw [sigma_one_prime_sq_c2c hy₀_p]; omega
              have hmul : y₀ ^ 2 * σ 1 (s' ^ 2) < y₀ ^ 2 * (2 * s' ^ 2) := by
                calc y₀ ^ 2 * σ 1 (s' ^ 2) ≤ σ 1 (y₀ ^ 2) * σ 1 (s' ^ 2) := Nat.mul_le_mul_right _ hy2_le
                  _ = σ 1 (D.s_rem ^ 2) := hσs_sp.symm
                  _ < 2 * D.s_rem ^ 2 := D.hσs_lt
                  _ = y₀ ^ 2 * (2 * s' ^ 2) := by rw [← hy₀_mul]; ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hr12r2_6s2 : B.r₁ ^ 2 * B.r₂ < 6 * D.s_rem ^ 2 := by
              rw [hσs_sp, sigma_one_prime_sq_c2c hy₀_p] at hu2_s
              have hcop_r12u : Nat.Coprime (B.r₁ ^ 2) u := ((Nat.coprime_primes B.hr₁_p hu_p).mpr hu_ner1.symm).pow_left 2
              by_cases hu2_y0 : u ^ 2 ∣ y₀ ^ 2 + y₀ + 1
              · have h2r12u2 : 2 * B.r₁ ^ 2 * u ^ 2 < 3 * D.s_rem ^ 2 := by
                  have hd := (hcop_r12u.pow_right 2).mul_dvd_of_dvd_of_dvd hr12_y0_dvd hu2_y0
                  have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                    (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
                  exact lt_of_lt_of_le (by linarith) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hy₀_le 2))
                have hmul : 4 * (B.r₁ ^ 2 * B.r₂) < 4 * (6 * D.s_rem ^ 2) := by
                  calc 4 * (B.r₁ ^ 2 * B.r₂) = 2 * B.r₁ ^ 2 * (2 * B.r₂) := by ring
                    _ < 2 * B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                    _ = 3 * (2 * B.r₁ ^ 2 * u ^ 2) := by ring
                    _ < 3 * (3 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r12u2 (by decide)
                    _ = 9 * D.s_rem ^ 2 := by ring
                    _ ≤ 24 * D.s_rem ^ 2 := Nat.mul_le_mul_right _ (by decide)
                    _ = 4 * (6 * D.s_rem ^ 2) := by ring
                exact Nat.lt_of_mul_lt_mul_left hmul
              · by_cases hu_y0 : u ∣ y₀ ^ 2 + y₀ + 1
                · have hu_s' : u ∣ σ 1 (s' ^ 2) := prime_dvd_of_sq_dvd_mul_c2c hu_p hu2_s hu2_y0
                  have h2r12u : 2 * B.r₁ ^ 2 * u < 3 * y₀ ^ 2 := by
                    have hd := hcop_r12u.mul_dvd_of_dvd_of_dvd hr12_y0_dvd hu_y0
                    have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hd))
                      (two_mul_quad_lt_three_sq_c2c hy₀_p hy₀_odd)
                    linarith
                  have hu_lt : u < 2 * s' ^ 2 :=
                    lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hs'_pos 2)) hu_s') hσs'_lt
                  have hmul : 4 * (B.r₁ ^ 2 * B.r₂) < 4 * (6 * D.s_rem ^ 2) := by
                    calc 4 * (B.r₁ ^ 2 * B.r₂) = 2 * B.r₁ ^ 2 * (2 * B.r₂) := by ring
                      _ < 2 * B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                      _ = 3 * ((2 * B.r₁ ^ 2 * u) * u) := by ring
                      _ < 3 * ((3 * y₀ ^ 2) * (2 * s' ^ 2)) :=
                          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r12u hu_lt) (by decide)
                      _ = 18 * (y₀ * s') ^ 2 := by ring
                      _ = 18 * D.s_rem ^ 2 := by rw [hy₀_mul]
                      _ ≤ 24 * D.s_rem ^ 2 := Nat.mul_le_mul_right _ (by decide)
                      _ = 4 * (6 * D.s_rem ^ 2) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                · have hu2_s' : u ^ 2 ∣ σ 1 (s' ^ 2) :=
                    ((hu_p.coprime_iff_not_dvd.mpr hu_y0).pow_left 2).dvd_of_dvd_mul_left hu2_s
                  have hu2_lt : u ^ 2 < 2 * s' ^ 2 :=
                    lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hs'_pos 2)) hu2_s') hσs'_lt
                  have hmul : 2 * (B.r₁ ^ 2 * B.r₂) < 2 * (6 * D.s_rem ^ 2) := by
                    calc 2 * (B.r₁ ^ 2 * B.r₂) = B.r₁ ^ 2 * (2 * B.r₂) := by ring
                      _ < B.r₁ ^ 2 * (3 * u ^ 2) := Nat.mul_lt_mul_of_pos_left h2r2_3u2 (by positivity)
                      _ = 3 * (B.r₁ ^ 2 * u ^ 2) := by ring
                      _ < 3 * ((2 * y₀ ^ 2) * (2 * s' ^ 2)) :=
                          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr12_y0 hu2_lt) (by decide)
                      _ = 12 * (y₀ * s') ^ 2 := by ring
                      _ = 2 * (6 * D.s_rem ^ 2) := by rw [hy₀_mul]; ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
            have hsq := Nat.pow_lt_pow_left hn_base_s (by decide : 2 ≠ 0)
            calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5
                = (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4) * (B.r₁ ^ 2 * B.r₂) := by ring
              _ < (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4) * (6 * D.s_rem ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hr12r2_6s2 (by positivity)
              _ = 6 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 6 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 54 * n ^ 2 := by ring
              _ ≤ 108 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
          · have hu2_lt : u ^ 2 < 2 * D.s_rem ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hu2_s) D.hσs_lt
            have hr2_3s2 : B.r₂ < 3 * D.s_rem ^ 2 := by
              have hmul : 2 * B.r₂ < 2 * (3 * D.s_rem ^ 2) := by
                calc 2 * B.r₂ < 3 * u ^ 2 := h2r2_3u2
                  _ < 3 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hu2_lt (by decide)
                  _ = 2 * (3 * D.s_rem ^ 2) := by ring
              exact Nat.lt_of_mul_lt_mul_left hmul
            have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
            have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
              lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
                (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
            have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 4 * n := by
              calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
                  = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
                _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
                _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
                _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
                _ = 4 * n := by ring
            have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
            calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 5
                = (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) * B.r₂ := by ring
              _ < (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) * (3 * D.s_rem ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hr2_3s2 (by positivity)
              _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 3 * (4 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 48 * n ^ 2 := by ring
              _ ≤ 108 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
        exact c2c_len1_e5_close_r25 B htw12_old hr25
      · have hu_r2v1 : u ∣ σ 1 (B.r₂ ^ 2) * σ 1 (D.v₁ ^ 2) := prime_dvd_of_sq_dvd_mul_c2c hu_p hu2_3 hu2_s
        rcases hu_p.dvd_mul.mp hu_r2v1 with hur2 | huv1
        · -- `u ∣ r₂^2 + r₂ + 1` ⇒ mutual reciprocity `r₂^2 < 2 * u^3` ⇒ `p^12*q^12*r₁^18*r₂^14 < 65536*n^6` ⇒ `(a = 31, b = 6)`!
          rw [sigma_one_prime_sq_c2c B.hr₂_p] at hur2
          have hu_ne3 : u ≠ 3 := fun h3 ↦ by
            have h13 : B.r₂ ∣ 13 := by simpa [h3] using hr2_u
            have := Nat.le_of_dvd (by decide) h13; have := B.hr2_19; omega
          have hu_mod3 : u % 3 = 1 := prime_mod3_eq_one_of_dvd_quad_c2c hu_p hu_ne3 hur2
          have hu7 : 7 ≤ u := by have := hu_p.two_le; have := Nat.odd_iff.mp hu_odd; omega
          obtain ⟨j, hj_raw⟩ := hr2_u
          have hj : u ^ 2 + u + 1 = j * B.r₂ := by rw [hj_raw, mul_comm]
          have hj3 : 3 ≤ j := by
            have h3j : 3 ∣ j * B.r₂ := hj ▸ three_dvd_quad_of_mod3_eq_one_c2c hu_mod3
            have h3 : 3 ∣ j := ((Nat.coprime_primes Nat.prime_three B.hr₂_p).mpr (by have := B.hr2_19; omega)).dvd_of_dvd_mul_right h3j
            exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hj; omega) h3
          have hrecip : B.r₂ ^ 2 < 2 * u ^ 3 := c2c_phi3_mutual_reciprocity_lt2 hu7 hj3 hj hur2
          have h6 : B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14 < 65536 * n ^ 6 := by
            rcases hcase with ⟨y₀, hy₀_mem, _, hr12_y0⟩ | ⟨hS5, _⟩
            · have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
              have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
                lt_of_lt_of_le hr12_y0 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hy₀_le 2))
              have hn6 := Nat.pow_lt_pow_left hn_main (by decide : 6 ≠ 0)
              have hs3 := Nat.pow_lt_pow_left hr12_s (by decide : 3 ≠ 0)
              have hr4 := Nat.pow_lt_pow_left hrecip (by decide : 4 ≠ 0)
              calc B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14
                  = (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 6) * ((B.r₁ ^ 2) ^ 3 * (B.r₂ ^ 2) ^ 4) := by ring
                _ < (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 6) * ((2 * D.s_rem ^ 2) ^ 3 * (2 * u ^ 3) ^ 4) :=
                    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hs3 hr4) (by positivity)
                _ ≤ (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 12 * B.r₂ ^ 6) * ((8 * D.s_rem ^ 6) * (16 * D.w_rem ^ 12)) := by
                    have hA : (2 * D.s_rem ^ 2) ^ 3 = 8 * D.s_rem ^ 6 := by ring
                    have hB : (2 * u ^ 3) ^ 4 ≤ 16 * D.w_rem ^ 12 := by
                      calc (2 * u ^ 3) ^ 4 = 16 * u ^ 12 := by ring
                        _ ≤ 16 * D.w_rem ^ 12 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hu_le_w 12)
                    rw [hA]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB)
                _ = 128 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) ^ 6 := by ring
                _ < 128 * (2 * n) ^ 6 := Nat.mul_lt_mul_of_pos_left hn6 (by decide)
                _ = 8192 * n ^ 6 := by ring
                _ ≤ 65536 * n ^ 6 := Nat.mul_le_mul_right _ (by decide)
            · have hu_lt : u < 2 * D.s_rem ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hus) D.hσs_lt
              have hr22_16s6 : B.r₂ ^ 2 < 16 * D.s_rem ^ 6 := by
                have hu3 := Nat.pow_lt_pow_left hu_lt (by decide : 3 ≠ 0)
                calc B.r₂ ^ 2 < 2 * u ^ 3 := hrecip
                  _ < 2 * (2 * D.s_rem ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hu3 (by decide)
                  _ = 16 * D.s_rem ^ 6 := by ring
              have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
              have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
                  (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
              have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 4 * n := by
                calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
                    = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
                  _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
                  _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
                  _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
                  _ = 4 * n := by ring
              have h1_6 := Nat.pow_lt_pow_left h1 (by decide : 6 ≠ 0)
              calc B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14
                  = (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 12) * B.r₂ ^ 2 := by ring
                _ < (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 12) * (16 * D.s_rem ^ 6) :=
                    Nat.mul_lt_mul_of_pos_left hr22_16s6 (by positivity)
                _ = 16 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 6 := by ring
                _ < 16 * (4 * n) ^ 6 := Nat.mul_lt_mul_of_pos_left h1_6 (by decide)
                _ = 65536 * n ^ 6 := by ring
          have hfinal : 5329 ^ 19 * B.P.p ^ 31 < (65536 * 4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * n ^ 6 := by
            have htw6 := Nat.pow_le_pow_left htw2 6
            have h2r2 := Nat.pow_lt_pow_left B.hq_2r2 (by decide : 20 ≠ 0)
            have hq19 := Nat.pow_le_pow_left B.hp_q2 19
            refine Nat.lt_of_mul_lt_mul_right (a := B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) ?_
            calc 5329 ^ 19 * B.P.p ^ 31 * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20)
                = B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20 * (5329 * B.P.p) ^ 19 := by ring
              _ ≤ B.P.p ^ 12 * B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20 * (1801 * B.q ^ 2) ^ 19 := Nat.mul_le_mul_left _ hq19
              _ = 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 14 * ((B.q * B.r₂) ^ 6 * B.q ^ 20) := by ring
              _ < 1801 ^ 19 * B.P.p ^ 12 * B.q ^ 50 * B.r₁ ^ 18 * B.r₂ ^ 14 * ((4 * B.r₁ ^ 3) ^ 6 * (2 * B.r₂) ^ 20) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt htw6 h2r2 (by positivity)) (by positivity)
              _ = (4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) *
                    (B.P.p ^ 12 * B.q ^ 12 * B.r₁ ^ 18 * B.r₂ ^ 14) := by ring
              _ < (4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) * (65536 * n ^ 6) :=
                  Nat.mul_lt_mul_of_pos_left h6 (by positivity)
              _ = (65536 * 4 ^ 6 * 2 ^ 20 * 1801 ^ 19) * n ^ 6 * (B.q ^ 38 * B.r₁ ^ 18 * B.r₂ ^ 20) := by ring
          exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 31) (b := 6) (by decide) (by norm_num) hfinal
        · exact close_sub6 huv1
  · -- Subcase (6): `u ∣ σ(v₁^2)` ⇒ `close_sub6`
    have huv1 : u ∣ σ 1 (D.v₁ ^ 2) := by
      have hcop5 : Nat.Coprime u (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) :=
        ((((hu_p.coprime_iff_not_dvd.mpr huk).mul_right (hu_p.coprime_iff_not_dvd.mpr hur1)).mul_right
          (hu_p.coprime_iff_not_dvd.mpr hus)).mul_right (hu_p.coprime_iff_not_dvd.mpr huw')).mul_right
          (hu_p.coprime_iff_not_dvd.mpr hum2)
      have h1 : u ∣ (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) * σ 1 (D.v₁ ^ 2) := by
        simpa only [show (B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2)) * σ 1 (D.v₁ ^ 2) =
          B.k * σ 1 (B.r₁ ^ 2) * σ 1 (D.s_rem ^ 2) * σ 1 (D.v₁ ^ 2) * σ 1 (w' ^ 2) * σ 1 (D.m₂ ^ 2) by ring] using hu_rest
      exact hcop5.dvd_of_dvd_mul_left h1
    exact close_sub6 huv1

/-- **[Complete Closure of Exit 5 (`r₂ ∣ u^2 + u + 1`, `u ∤ h`) on `|L| = 1`, Non-`S3` — `43/72`]**: -/
theorem c2c_close_len1_exit5_nonS3_43_72 {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 72 < n ^ 43 := by
  have hPpos := B.P.hp_prime.pos; have hqpos := B.hq_p.pos
  have hr1pos := B.hr₁_p.pos; have hr2pos := B.hr₂_p.pos
  have hspos := D.hs_pos; have hvpos := D.hv_pos; have hwpos := D.hw_pos
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_odd : Odd u := odd_of_mem_m_primeFactors_oc B.hodd B.P hu_mem
  have hu_w : u ∣ D.w_rem := dvd_w_rem_of_exit5 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh
  have hu_le_w : u ≤ D.w_rem := Nat.le_of_dvd hwpos hu_w
  have h2r2_3w2 : 2 * B.r₂ < 3 * D.w_rem ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) hr2_u))
      (two_mul_quad_lt_three_sq_c2c hu_p hu_odd)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu_le_w 2))
  have hr2_σw : B.r₂ ∣ σ 1 (D.w_rem ^ 2) := by
    have hw' : u * (D.w_rem / u) = D.w_rem := Nat.mul_div_cancel' hu_w
    have hcop : Nat.Coprime u (D.w_rem / u) := hu_p.coprime_iff_not_dvd.mpr fun ⟨z, hz⟩ ↦ by
      have hsq : u ^ 2 ∣ D.w_rem := ⟨z, by rw [← hw', hz]; ring⟩
      exact hu_p.ne_one (Nat.isUnit_iff.mp (D.hw_sf u (by rwa [sq] at hsq)))
    rw [← hw', mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2), sigma_one_prime_sq_c2c hu_p]
    exact dvd_mul_of_dvd_left hr2_u _
  have hPL_eq : ([B.r₂] : List ℕ).prod = B.r₂ := by simp
  have hh_le : 2 * B.r₂ * D.s_rem * D.v₁ ^ 2 ≤ B.P.p + 1 := by
    have := D.hh_le; rw [hPL_eq] at this; linarith
  have hn_main : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2 < 2 * n := by
    have := D.hn_main; rw [hPL_eq] at this; simpa only [mul_assoc] using this
  have hE5_s : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem < 3 * n := by
    have hmul : 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) < 2 * (3 * n) := by
      calc 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem)
          = B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (2 * B.r₂) := by ring
        _ < B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * (3 * D.w_rem ^ 2) :=
            Nat.mul_lt_mul_of_pos_left h2r2_3w2 (by positivity)
        _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 2 * (3 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hE5 : 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 9 * n := by
    have h1 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 < 3 * n :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hspos) hE5_s
    calc 2 * B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2) := by ring
      _ < 2 * (3 * n) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = 6 * n := by ring
      _ ≤ 9 * n := Nat.mul_le_mul_right n (by decide)
  have hcop_r1r2 : Nat.Coprime B.r₁ B.r₂ := (Nat.coprime_primes B.hr₁_p B.hr₂_p).mpr (ne_of_lt B.hr₁_lt_r₂)
  have mk_S5 : B.r₁ ∣ σ 1 (D.w_rem ^ 2) → B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem < 6 * n := fun hS5 ↦ by
    have hr1r2_w : B.r₁ * B.r₂ < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
        (hcop_r1r2.mul_dvd_of_dvd_of_dvd hS5 hr2_σw)) D.hσw_lt
    calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem
        = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (B.r₁ * B.r₂) := by ring
      _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem) * (2 * D.w_rem ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hr1r2_w (by positivity)
      _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
      _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
      _ = 4 * n := by ring
      _ ≤ 6 * n := Nat.mul_le_mul_right n (by decide)
  have hnot_tail : ¬ (B.r₁ ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) := by
    simp only [List.tail_cons, List.map_nil, List.prod_nil]
    exact fun h ↦ by have := Nat.le_of_dvd (by decide) h; have := B.hr1_17; omega
  have hnot_tail2 : ¬ (B.r₁ ^ 2 ∣ ([B.r₂].tail.map (fun x ↦ σ 1 (x ^ 2))).prod) :=
    fun h ↦ hnot_tail (dvd_trans (dvd_pow_self _ (by decide)) h)
  -- Dispatch `r₁ ^ 2` sources: shared helpers handle `S1`, `S2`, `S5_sq`, `S5+S6`!
  rcases c2c_r1_sq_source_split B hM D with
    hS1 | hS2 | hS3sq | hS4sq | hS5sq | hS6sq | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ | ⟨hS3, _⟩ |
    ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS4, _⟩ | ⟨hS5, hS6⟩ | ⟨hS5, hS7⟩ | ⟨hS6, hS7⟩
  · exact c2c_e5_close_S1 B hE5 hS1
  · exact c2c_e5_close_S2 B hE5 (c2c_K4_of_dvd_sigma_m2 B D B.hr₁_p hS2)
  · exact absurd (dvd_trans (dvd_pow_self _ (by decide)) hS3sq) hnotS3
  · exact absurd hS4sq hnot_tail2
  · have hr12r2_w : B.r₁ ^ 2 * B.r₂ < 2 * D.w_rem ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hwpos 2))
        ((hcop_r1r2.pow_left 2).mul_dvd_of_dvd_of_dvd hS5sq hr2_σw)) D.hσw_lt
    have h5 : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2 < 6 * n := by
      calc B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 4 * B.r₂ ^ 2
          = (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (B.r₁ ^ 2 * B.r₂) := by ring
        _ < (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12r2_w (by positivity)
        _ ≤ (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂) * (2 * D.w_rem ^ 2) * D.s_rem := Nat.le_mul_of_pos_right _ hspos
        _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ * D.s_rem * D.w_rem ^ 2) := by ring
        _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left hn_main (by decide)
        _ = 4 * n := by ring
        _ ≤ 6 * n := Nat.mul_le_mul_right n (by decide)
    exact c2c_e5_close_S5sq B h5
  · -- `S6_sq`: `Tw3` → `(a = 21, b = 4)`; `Tw1/Tw2`: split `1p` (u-chase) vs `2p` (`c2c_e5_close_r17`)!
    rcases B.htwin_sharp with ⟨htw1, htw1a⟩ | htw2 | htw3
    · obtain ⟨_, hsp⟩ := c2c_s6_sq_split B.hodd B.P B.hα1 (by have := B.hq73; omega) B.hr1_17 B.hk3
        B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6sq
      rcases hsp with ⟨y₀, hy₀_mem, hr12_y0_dvd, _, h2r12_y0⟩ | ⟨_, _, _, _, _, _, _, _, h2r13⟩
      · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inl ⟨htw1, htw1a⟩)
          (Or.inl ⟨y₀, hy₀_mem, hr12_y0_dvd, by omega⟩)
      · have hsq := Nat.pow_lt_pow_left hE5_s (by decide : 2 ≠ 0)
        have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
          have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
            calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
                = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * B.r₁ ^ 3) := by ring
              _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (12 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r13 (by positivity)
              _ = 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 12 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (54 * n ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact c2c_e5_close_r17 B hr17
    · obtain ⟨_, hsp⟩ := c2c_s6_sq_split B.hodd B.P B.hα1 (by have := B.hq73; omega) B.hr1_17 B.hk3
        B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6sq
      rcases hsp with ⟨y₀, hy₀_mem, hr12_y0_dvd, _, h2r12_y0⟩ | ⟨_, _, _, _, _, _, _, _, h2r13⟩
      · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inr htw2)
          (Or.inl ⟨y₀, hy₀_mem, hr12_y0_dvd, by omega⟩)
      · have hsq := Nat.pow_lt_pow_left hE5_s (by decide : 2 ≠ 0)
        have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
          have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
            calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
                = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * B.r₁ ^ 3) := by ring
              _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (12 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r13 (by positivity)
              _ = 12 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
              _ < 12 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 2 * (54 * n ^ 2) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        exact c2c_e5_close_r17 B hr17
    · -- `Tw3` + `S6_sq`: `p^4 * q^4 * r₁^6 * r₂^4 < 36 * n^2` ⇒ `(a = 21, b = 4)`
      have hr12_s : B.r₁ ^ 2 < 2 * D.s_rem ^ 2 :=
        lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hspos 2)) hS6sq) D.hσs_lt
      have hmid : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 < 36 * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hE5_s (by decide : 2 ≠ 0)
        calc B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * B.r₁ ^ 2 := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 4 * B.r₂ ^ 4 * (2 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left hr12_s (by positivity)
          _ = 2 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 2 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
          _ < 2 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 18 * n ^ 2 := by ring
          _ ≤ 36 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
      have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      have h8 : 8 * B.P.p ^ 6 * B.q ^ 9 < (36 * 27 * 34 ^ 2) * n ^ 2 := by
        have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw3 2
        calc 8 * B.P.p ^ 6 * B.q ^ 9 = B.P.p ^ 4 * B.q ^ 4 * (B.P.p * B.q) ^ 2 * (2 * B.q) ^ 3 := by ring
          _ ≤ B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (2 * B.q) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw2')
          _ < B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (3 * B.r₁ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hq3 (by positivity)
          _ = (27 * 34 ^ 2) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
          _ < (27 * 34 ^ 2) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by decide)
          _ = (36 * 27 * 34 ^ 2) * n ^ 2 := by ring
      have hfinal : (64 * 5329 ^ 9) * B.P.p ^ 21 < ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by
        have h2 := Nat.pow_lt_pow_left h8 (by decide : 2 ≠ 0)
        have hq9 := Nat.pow_le_pow_left B.hp_q2 9
        calc (64 * 5329 ^ 9) * B.P.p ^ 21 = 64 * B.P.p ^ 12 * (5329 * B.P.p) ^ 9 := by ring
          _ ≤ 64 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
          _ = 1801 ^ 9 * (8 * B.P.p ^ 6 * B.q ^ 9) ^ 2 := by ring
          _ < 1801 ^ 9 * ((36 * 27 * 34 ^ 2) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS3 hnotS3
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · exact absurd hS4 hnot_tail
  · -- `S5 + S6`: `c2c_e5_close_r17`
    obtain ⟨_, _, _, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
      (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
      (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
    have hS5' := mk_S5 hS5
    have hr17 : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4 < 54 * n ^ 2 := by
      have hsq := Nat.pow_lt_pow_left hS5' (by decide : 2 ≠ 0)
      have hmul : 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4) < 2 * (54 * n ^ 2) := by
        calc 2 * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 7 * B.r₂ ^ 4)
            = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (2 * B.r₁) := by ring
          _ < B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 * (3 * D.s_rem ^ 2) := Nat.mul_lt_mul_of_pos_left h2r1_3s (by positivity)
          _ = 3 * (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 * D.s_rem) ^ 2 := by ring
          _ < 3 * (6 * n) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2 * (54 * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact c2c_e5_close_r17 B hr17
  · -- `S5 + S7`: `Tw1/Tw2` → `c2c_len1_exit5_u_chase`; `Tw3` → `(a = 21, b = 4)`
    rcases B.htwin_sharp with ⟨htw1, htw1a⟩ | htw2 | htw3
    · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inl ⟨htw1, htw1a⟩) (Or.inr ⟨hS5, hS7⟩)
    · exact c2c_len1_exit5_u_chase B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u (Or.inr htw2) (Or.inr ⟨hS5, hS7⟩)
    · have hS5' : B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2 < 6 * n :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hspos) (mk_S5 hS5)
      have hmid : B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 < 36 * n ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hS5' (by decide : 2 ≠ 0)
        simpa only [show (B.P.p ^ 2 * B.q ^ 2 * B.r₁ ^ 3 * B.r₂ ^ 2) ^ 2 = B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4 by ring,
          show (6 * n) ^ 2 = 36 * n ^ 2 by ring] using hsq
      have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
          (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
      have h8 : 8 * B.P.p ^ 6 * B.q ^ 9 < (36 * 27 * 34 ^ 2) * n ^ 2 := by
        have hq3 := Nat.pow_lt_pow_left h2q_3r12 (by decide : 3 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw3 2
        calc 8 * B.P.p ^ 6 * B.q ^ 9 = B.P.p ^ 4 * B.q ^ 4 * (B.P.p * B.q) ^ 2 * (2 * B.q) ^ 3 := by ring
          _ ≤ B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (2 * B.q) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htw2')
          _ < B.P.p ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 * (3 * B.r₁ ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left hq3 (by positivity)
          _ = (27 * 34 ^ 2) * (B.P.p ^ 4 * B.q ^ 4 * B.r₁ ^ 6 * B.r₂ ^ 4) := by ring
          _ < (27 * 34 ^ 2) * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hmid (by decide)
          _ = (36 * 27 * 34 ^ 2) * n ^ 2 := by ring
      have hfinal : (64 * 5329 ^ 9) * B.P.p ^ 21 < ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by
        have h2 := Nat.pow_lt_pow_left h8 (by decide : 2 ≠ 0)
        have hq9 := Nat.pow_le_pow_left B.hp_q2 9
        calc (64 * 5329 ^ 9) * B.P.p ^ 21 = 64 * B.P.p ^ 12 * (5329 * B.P.p) ^ 9 := by ring
          _ ≤ 64 * B.P.p ^ 12 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
          _ = 1801 ^ 9 * (8 * B.P.p ^ 6 * B.q ^ 9) ^ 2 := by ring
          _ < 1801 ^ 9 * ((36 * 27 * 34 ^ 2) * n ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = ((36 * 27 * 34 ^ 2) ^ 2 * 1801 ^ 9) * n ^ 4 := by ring
      exact rad72_of_p_n_ineq B.hodd B.hperf B.P B.hα1 (a := 21) (b := 4) (by decide) (by norm_num) hfinal
  · -- `S6 + S7`: `c2c_twin_root_s6_s7_split` ⇒ `r₁^4 * r₂^2 < 4 * (p+1)^2` (closes `Tw1`, `Tw2`, AND `Tw3`!)
    obtain ⟨y₀, hy₀_mem, hr1_y0, _, _, _, h2r1_3s⟩ := c2c_s6_single_r3a B.hodd B.P B.hα1 rfl
      (by have := B.hq73; omega) B.hr1_17 B.hk3 B.hr₁_p B.hk_eq B.ha1_eq D.hs_sf
      (fun x hx ↦ ⟨(D.hs_pf x hx).1, (D.hs_pf x hx).2.2.2.1⟩) hS6
    have hy₀_pf := D.hs_pf y₀ hy₀_mem
    have hy₀_odd : Odd y₀ := odd_of_mem_m_primeFactors_oc B.hodd B.P hy₀_pf.1
    have hy₀_le : y₀ ≤ D.s_rem := Nat.le_of_dvd hspos (Nat.dvd_of_mem_primeFactors hy₀_mem)
    have hv0 : D.v₁ ≠ 0 := hvpos.ne'
    have hσv_eq : σ 1 (D.v₁ ^ 2) = ∏ x ∈ D.v₁.primeFactors, (x ^ 2 + x + 1) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hv0), Nat.primeFactors_pow D.v₁ (by decide)]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
      have hle1 : D.v₁.factorization x ≤ 1 := (Nat.squarefree_iff_factorization_le_one hv0).mp D.hv_sf x
      have hge1 : 1 ≤ D.v₁.factorization x := (hxp.dvd_iff_one_le_factorization hv0).mp (Nat.dvd_of_mem_primeFactors hx)
      have hf1 : D.v₁.factorization x = 1 := by omega
      rw [Nat.factorization_pow]; simp only [smul_apply, smul_eq_mul, hf1, mul_one]
      exact sigma_one_prime_sq_c2c hxp
    obtain ⟨v, hv_mem, hr1_v⟩ := prime_dvd_finset_prod_c2c _ _ B.hr₁_p (hσv_eq ▸ hS7)
    have hv_pf := D.hv_pf v hv_mem
    have hv_odd : Odd v := odd_of_mem_m_primeFactors_oc B.hodd B.P hv_pf.1
    have hv_le : v ≤ D.v₁ := Nat.le_of_dvd hvpos (Nat.dvd_of_mem_primeFactors hv_mem)
    have hy₀_ne_v : y₀ ≠ v := fun h ↦ hy₀_pf.2.2.2.2 (h ▸ hv_pf.2.2)
    have hr14r22 : B.r₁ ^ 4 * B.r₂ ^ 2 < 4 * (B.P.p + 1) ^ 2 := by
      rcases c2c_twin_root_s6_s7_split B.hr₁_p hy₀_odd hv_odd hy₀_ne_v hr1_y0 hr1_v with hlt_y | hlt_v
      · have hr1_2s : B.r₁ < 2 * D.s_rem := lt_of_lt_of_le hlt_y (Nat.mul_le_mul_left 2 hy₀_le)
        have hr1_2v2 : B.r₁ < 2 * D.v₁ ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd (sigma_one_pos_c2c (pow_pos hvpos 2)) hS7) (B.sigma_v1_lt hM D)
        have hr12r2 : B.r₁ ^ 2 * B.r₂ < 2 * (B.P.p + 1) := by
          calc B.r₁ ^ 2 * B.r₂ = (B.r₁ * B.r₁) * B.r₂ := by ring
            _ < ((2 * D.s_rem) * (2 * D.v₁ ^ 2)) * B.r₂ :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hr1_2s hr1_2v2) hr2pos
            _ = 2 * (2 * B.r₂ * D.s_rem * D.v₁ ^ 2) := by ring
            _ ≤ 2 * (B.P.p + 1) := Nat.mul_le_mul_left 2 hh_le
        have hsq := Nat.pow_lt_pow_left hr12r2 (by decide : 2 ≠ 0)
        simpa only [show (B.r₁ ^ 2 * B.r₂) ^ 2 = B.r₁ ^ 4 * B.r₂ ^ 2 by ring,
          show (2 * (B.P.p + 1)) ^ 2 = 4 * (B.P.p + 1) ^ 2 by ring] using hsq
      · have hr1_2v : B.r₁ < 2 * D.v₁ := lt_of_lt_of_le hlt_v (Nat.mul_le_mul_left 2 hv_le)
        have hr14_v4 : B.r₁ ^ 4 < 16 * D.v₁ ^ 4 := by
          have h4 := Nat.pow_lt_pow_left hr1_2v (by decide : 4 ≠ 0)
          simpa only [show (2 * D.v₁) ^ 4 = 16 * D.v₁ ^ 4 by ring] using h4
        have hsq := Nat.pow_le_pow_left hh_le 2
        have hmul : 34 * (B.r₁ ^ 4 * B.r₂ ^ 2) < 34 * (4 * (B.P.p + 1) ^ 2) := by
          calc 34 * (B.r₁ ^ 4 * B.r₂ ^ 2) = 2 * (17 * (B.r₁ ^ 4 * B.r₂ ^ 2)) := by ring
            _ ≤ 2 * (B.r₁ * (B.r₁ ^ 4 * B.r₂ ^ 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ B.hr1_17)
            _ = B.r₂ ^ 2 * ((2 * B.r₁) * B.r₁ ^ 4) := by ring
            _ < B.r₂ ^ 2 * ((3 * D.s_rem ^ 2) * (16 * D.v₁ ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2r1_3s hr14_v4) (by positivity)
            _ = 12 * (2 * B.r₂ * D.s_rem * D.v₁ ^ 2) ^ 2 := by ring
            _ ≤ 12 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_left 12 hsq
            _ ≤ 136 * (B.P.p + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
            _ = 34 * (4 * (B.P.p + 1) ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    have h2q_3r12 : 2 * B.q < 3 * B.r₁ ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) ⟨B.a₁, by rw [B.ha1_eq, mul_comm]⟩))
        (two_mul_quad_lt_three_sq_c2c B.hr₁_p B.hr₁_odd)
    have hq2r22 : B.q ^ 2 * B.r₂ ^ 2 < 9 * (B.P.p + 1) ^ 2 := by
      have hsq := Nat.pow_lt_pow_left h2q_3r12 (by decide : 2 ≠ 0)
      have hmul : 4 * (B.q ^ 2 * B.r₂ ^ 2) < 4 * (9 * (B.P.p + 1) ^ 2) := by
        calc 4 * (B.q ^ 2 * B.r₂ ^ 2) = B.r₂ ^ 2 * (2 * B.q) ^ 2 := by ring
          _ < B.r₂ ^ 2 * (3 * B.r₁ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
          _ = 9 * (B.r₁ ^ 4 * B.r₂ ^ 2) := by ring
          _ < 9 * (4 * (B.P.p + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hr14r22 (by decide)
          _ = 4 * (9 * (B.P.p + 1) ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    rcases B.htwin with htw1 | htw2 | htw3
    · -- `Tw1`: `p^9 < C * p^8` ⇒ `p ≤ 10^11`
      have hp9 : (5329 ^ 9 * 224 ^ 8) * B.P.p ^ 9 < ((81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8) * B.P.p ^ 8 := by
        have h4 := Nat.pow_lt_pow_left hq2r22 (by decide : 4 ≠ 0)
        have htw2' := Nat.pow_lt_pow_left htw1 (by decide : 2 ≠ 0)
        have hq9 := Nat.pow_le_pow_left B.hp_q2 9
        have h8 := Nat.pow_le_pow_left B.hp1_le 8
        calc (5329 ^ 9 * 224 ^ 8) * B.P.p ^ 9 = 224 ^ 8 * (5329 * B.P.p) ^ 9 := by ring
          _ ≤ 224 ^ 8 * (1801 * B.q ^ 2) ^ 9 := Nat.mul_le_mul_left _ hq9
          _ = 1801 ^ 9 * 224 ^ 8 * B.q ^ 8 * (B.q ^ 5) ^ 2 := by ring
          _ < 1801 ^ 9 * 224 ^ 8 * B.q ^ 8 * (2187 * B.r₂ ^ 4) ^ 2 := Nat.mul_lt_mul_of_pos_left htw2' (by positivity)
          _ = 2187 ^ 2 * 1801 ^ 9 * 224 ^ 8 * (B.q ^ 2 * B.r₂ ^ 2) ^ 4 := by ring
          _ < 2187 ^ 2 * 1801 ^ 9 * 224 ^ 8 * (9 * (B.P.p + 1) ^ 2) ^ 4 := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
          _ = (81 * 2187) ^ 2 * 1801 ^ 9 * (224 * (B.P.p + 1)) ^ 8 := by ring
          _ ≤ (81 * 2187) ^ 2 * 1801 ^ 9 * (225 * B.P.p) ^ 8 := Nat.mul_le_mul_left _ h8
          _ = ((81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8) * B.P.p ^ 8 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 9 * 224 ^ 8) * B.P.p < (81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 8) ?_
          simpa only [show B.P.p * B.P.p ^ 8 = B.P.p ^ 9 by ring, mul_assoc] using hp9
        have hcoef : (81 * 2187) ^ 2 * 1801 ^ 9 * 225 ^ 8 ≤ (5329 ^ 9 * 224 ^ 8) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `Tw2`: `p^7 < C * p^6` ⇒ `p ≤ 10^11`
      have hq4r10 : B.q ^ 4 * B.r₂ ^ 10 < (64 * 256) * (B.P.p + 1) ^ 6 := by
        have h3 := Nat.pow_lt_pow_left hr14r22 (by decide : 3 ≠ 0)
        have htw4 := Nat.pow_le_pow_left htw2 4
        refine Nat.lt_of_mul_lt_mul_left (a := B.r₁ ^ 12) ?_
        calc B.r₁ ^ 12 * (B.q ^ 4 * B.r₂ ^ 10) = B.r₁ ^ 12 * B.r₂ ^ 6 * (B.q * B.r₂) ^ 4 := by ring
          _ ≤ B.r₁ ^ 12 * B.r₂ ^ 6 * (4 * B.r₁ ^ 3) ^ 4 := Nat.mul_le_mul_left _ htw4
          _ = 256 * B.r₁ ^ 12 * (B.r₁ ^ 4 * B.r₂ ^ 2) ^ 3 := by ring
          _ < 256 * B.r₁ ^ 12 * (4 * (B.P.p + 1) ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
          _ = B.r₁ ^ 12 * ((64 * 256) * (B.P.p + 1) ^ 6) := by ring
      have hp7 : (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 < (64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6) * B.P.p ^ 6 := by
        have hq2 := Nat.pow_le_pow_left B.hp_q2 2
        have hr5 := Nat.pow_lt_pow_left B.hp_r22 (by decide : 5 ≠ 0)
        have h6 := Nat.pow_le_pow_left B.hp1_le 6
        calc (5329 ^ 7 * 224 ^ 6) * B.P.p ^ 7 = 224 ^ 6 * ((5329 * B.P.p) ^ 2 * (5329 * B.P.p) ^ 5) := by ring
          _ < 224 ^ 6 * ((1801 * B.q ^ 2) ^ 2 * (7204 * B.r₂ ^ 2) ^ 5) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hq2 hr5 (by positivity)) (by decide)
          _ = 1801 ^ 2 * 7204 ^ 5 * 224 ^ 6 * (B.q ^ 4 * B.r₂ ^ 10) := by ring
          _ < 1801 ^ 2 * 7204 ^ 5 * 224 ^ 6 * ((64 * 256) * (B.P.p + 1) ^ 6) := Nat.mul_lt_mul_of_pos_left hq4r10 (by positivity)
          _ = 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * (224 * (B.P.p + 1)) ^ 6 := by ring
          _ ≤ 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * (225 * B.P.p) ^ 6 := Nat.mul_le_mul_left _ h6
          _ = (64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6) * B.P.p ^ 6 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 7 * 224 ^ 6) * B.P.p < 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 6) ?_
          simpa only [show B.P.p * B.P.p ^ 6 = B.P.p ^ 7 by ring, mul_assoc] using hp7
        have hcoef : 64 * 256 * 1801 ^ 2 * 7204 ^ 5 * 225 ^ 6 ≤ (5329 ^ 7 * 224 ^ 6) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le
    · -- `Tw3`: `p^5 < C * p^4` ⇒ `p ≤ 10^11` (`p*q ≤ 34*r₂^2` + `q^2*r₂^2 < 9*(p+1)^2` ⇒ `p*q^3 < 306*(p+1)^2`)
      have hp5 : (5329 ^ 3 * 224 ^ 4) * B.P.p ^ 5 < ((9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4) * B.P.p ^ 4 := by
        have h2 := Nat.pow_lt_pow_left hq2r22 (by decide : 2 ≠ 0)
        have htw2' := Nat.pow_le_pow_left htw3 2
        have hq3 := Nat.pow_le_pow_left B.hp_q2 3
        have h4 := Nat.pow_le_pow_left B.hp1_le 4
        calc (5329 ^ 3 * 224 ^ 4) * B.P.p ^ 5 = 224 ^ 4 * B.P.p ^ 2 * (5329 * B.P.p) ^ 3 := by ring
          _ ≤ 224 ^ 4 * B.P.p ^ 2 * (1801 * B.q ^ 2) ^ 3 := Nat.mul_le_mul_left _ hq3
          _ = 1801 ^ 3 * 224 ^ 4 * B.q ^ 4 * (B.P.p * B.q) ^ 2 := by ring
          _ ≤ 1801 ^ 3 * 224 ^ 4 * B.q ^ 4 * (34 * B.r₂ ^ 2) ^ 2 := Nat.mul_le_mul_left _ htw2'
          _ = 34 ^ 2 * 1801 ^ 3 * 224 ^ 4 * (B.q ^ 2 * B.r₂ ^ 2) ^ 2 := by ring
          _ < 34 ^ 2 * 1801 ^ 3 * 224 ^ 4 * (9 * (B.P.p + 1) ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (9 * 34) ^ 2 * 1801 ^ 3 * (224 * (B.P.p + 1)) ^ 4 := by ring
          _ ≤ (9 * 34) ^ 2 * 1801 ^ 3 * (225 * B.P.p) ^ 4 := Nat.mul_le_mul_left _ h4
          _ = ((9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4) * B.P.p ^ 4 := by ring
      have hp_le : B.P.p ≤ 10 ^ 10 := by
        have h1 : (5329 ^ 3 * 224 ^ 4) * B.P.p < (9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4 := by
          refine Nat.lt_of_mul_lt_mul_right (a := B.P.p ^ 4) ?_
          simpa only [show B.P.p * B.P.p ^ 4 = B.P.p ^ 5 by ring, mul_assoc] using hp5
        have hcoef : (9 * 34) ^ 2 * 1801 ^ 3 * 225 ^ 4 ≤ (5329 ^ 3 * 224 ^ 4) * 10 ^ 10 := by norm_num
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hcoef))
      exact rad72_of_p_upper_and_p4_lt_n B.hodd B.hperf B.P B.hα1 B.hp4_n hp_le

/-- Legacy `49/82` wrapper for Exit 5 on `|L| = 1`, Non-`S3`. -/
theorem c2c_close_len1_exit5_nonS3_49_82 {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 82 < n ^ 49 :=
  rad82_of_rad72_c2c B.hperf.2
    (c2c_close_len1_exit5_nonS3_43_72 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u hnotS3)

/-! ### Master Core Reduction Theorem (`odd_perfect_case_C2_C_reduce_to_tight_43_72`) -/

/-- **[Tight Residual Case of Inner `C2-C`]**:
The exact remaining case after `odd_perfect_case_C2_C_reduce_to_tight_49_82` unconditionally closes
`P.p ≤ 223`, Exits 1/2/3/6/7a/7b, all chains of length `|L| ≥ 3`, and all non-`S3` sources on
`|L| ∈ {1, 2}` under Exits 4 & 5:
- `224 ≤ P.p`, `17 ≤ r₁`, `73 ≤ q`, `¬ (q ∣ P.s * P.v ^ 2)`, `¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)`,
- **`r₁ ∣ r₂ ^ 2 + r₂ + 1`** (`S3`),
- a maximal `Φ₃`-chain `L` rooted at `r₂` of length `|L| = 1` (`L = [r₂]`) or `|L| = 2`
  (`L = [r₂, t]` with `r₂ ∣ t ^ 2 + t + 1`),
- and an exit prime `u ∈ P.m.primeFactors` (`P.m.factorization u = 1`,
  `L.getLast hM.hne ∣ u ^ 2 + u + 1`) satisfying Exit 4 (`u = r₁`) or Exit 5
  (`u ≠ q ∧ u ≠ r₁ ∧ u ∉ L ∧ ¬ (u ∣ P.s * P.v ^ 2)`). -/
structure C2CTightResidual {n : ℕ} (P : OddPerfectParams n) (q r₁ r₂ : ℕ) : Prop where
  hp224 : 224 ≤ P.p
  hr1_17 : 17 ≤ r₁
  hq73 : 73 ≤ q
  hq_nh : ¬ (q ∣ P.s * P.v ^ 2)
  hr₂_sq_nh : ¬ (r₂ ^ 2 ∣ P.s * P.v ^ 2)
  hr₁_dvd_r₂ : r₁ ∣ r₂ ^ 2 + r₂ + 1
  hexit : ∃ (L : List ℕ) (hM : IsMaximalPhi3Chain P r₂ L),
    (L = [r₂] ∨ ∃ t, L = [r₂, t] ∧ r₂ ∣ t ^ 2 + t + 1) ∧
    ∃ u ∈ P.m.primeFactors, P.m.factorization u = 1 ∧
      L.getLast hM.hne ∣ u ^ 2 + u + 1 ∧
      (u = r₁ ∨ (u ≠ q ∧ u ≠ r₁ ∧ u ∉ L ∧ ¬ (u ∣ P.s * P.v ^ 2)))

/-- **[Master Core Reduction Theorem for Inner Case `C2-C` (`55/92`, Zero `10^17`)]**:
Under the `C2-C` hypotheses (`P.α = 1`, `e_q = e_{r₁} = e_{r₂} = 1`, `P.p ∣ σ 1 (q ^ (2 * e_q))`,
`q ∣ r₁^2 + r₁ + 1`, `q ∣ r₂^2 + r₂ + 1`, `r₁ < r₂`, `r₂ ∣ h`, `¬ (r₁ ∣ h)`), unconditionally proves
that EITHER `(radical n) ^ 82 < n ^ 49` ALREADY holds, OR we lie in `C2CTightResidual P q r₁ r₂`
(`S3` + `|L| ∈ {1, 2}` + Exit 4 or Exit 5). -/
theorem odd_perfect_case_C2_C_reduce_to_tight_43_72
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 72 < n ^ 43 ∨ C2CTightResidual P q r₁ r₂ := by
  by_cases hp_small : P.p ≤ 223
  · exact Or.inl (rad72_of_small_p_223 hodd hperf P hα1 hp_small)
  have hp224 : 224 ≤ P.p := by omega
  obtain ⟨B, hBP, hBq, hBr1, hBr2⟩ := mkC2CBase hodd hperf P hα1 hp224 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h
  have hr2_ne3 : B.r₂ ≠ 3 := by have := B.hr2_19; omega
  obtain ⟨L, hM⟩ := exists_maximal_phi3Chain_c2c B.P B.hr₂_mem hr2_ne3 B.hf₂1 B.hr₂_h B.hr₂_sq_nh
  obtain ⟨D⟩ := exists_c2c_chain_decomp B.hodd B.hperf B.P B.hα1 B.hq_mem B.hr₁_mem B.he1 B.hf₁1
    B.hr₁_neq B.hk_eq B.hq_nh B.hr₁_nh hM
  -- Step 1: Close all `|L| ≥ 3` unconditionally across ALL exits!
  have hsplit : (L = [B.r₂] ∨ ∃ t, L = [B.r₂, t] ∧ B.r₂ ∣ t ^ 2 + t + 1) ∨
      ∃ y₁ y₂ rest, L = B.r₂ :: y₁ :: y₂ :: rest := by
    rcases maximal_chain_length_split hM with hL1 | ⟨t, hL2, hr2_t⟩ | ⟨y₁, y₂, rest, hL3, _, _, _⟩
    · exact Or.inl (Or.inl hL1)
    · exact Or.inl (Or.inr ⟨t, hL2, hr2_t⟩)
    · exact Or.inr ⟨y₁, y₂, rest, hL3⟩
  rcases hsplit with hL12 | ⟨y₁, y₂, rest, hL3⟩
  swap
  · subst hL3
    exact Or.inl (c2c_close_len_ge3_43_72 B hM D)
  -- Now `L = [B.r₂]` or `L = [B.r₂, t]`! Extract exit prime `u` of `y := L.getLast hM.hne`.
  have hy_val := hM.hval _ (List.getLast_mem hM.hne)
  obtain ⟨u, hu_mem, hu_ney, hy_σu⟩ :=
    exists_prime_dvd_sigma_of_dvd_index_c2c B.P B.hα1 hy_val.1 hy_val.2.2.2.1 hy_val.2.2.2.2
  have hu_p : u.Prime := Nat.prime_of_mem_primeFactors hu_mem
  have hu_e_ge1 : 1 ≤ B.P.m.factorization u :=
    (hu_p.dvd_iff_one_le_factorization (m_pos_oc B.P).ne').mp (Nat.dvd_of_mem_primeFactors hu_mem)
  -- Exit 1 (`2 ≤ e_u`)
  by_cases hu_e2 : 2 ≤ B.P.m.factorization u
  · exact Or.inl (c2c_close_exit1_of_K4_43_72 B hM D
      (uniform_fiftyfour_lt_K_pow4_c2c B.hodd B.hperf B.P hu_mem hu_e2 hy_σu))
  have hu_e1 : B.P.m.factorization u = 1 := by omega
  have hy_u : L.getLast hM.hne ∣ u ^ 2 + u + 1 := by
    rwa [hu_e1, mul_one, sigma_one_prime_sq_c2c hu_p] at hy_σu
  -- Exit 2 (`u = q`)
  by_cases hu_q : u = B.q
  · exact Or.inl (c2c_close_exit2_43_72 B hM D (hu_q ▸ hy_u))
  -- Exit 3 (`u = 3`)
  by_cases hu_3 : u = 3
  · exact Or.inl (c2c_close_exit3_43_72 B hM D (hu_3 ▸ hy_u))
  -- Exit 6 (`u ^ 2 ∣ h`): `EXFALSO`
  by_cases hu_sq_h : u ^ 2 ∣ B.P.s * B.P.v ^ 2
  · exfalso
    have h361 : 361 * B.P.p < 508 * B.r₂ ^ 2 := by
      have h1 : 5329 * (361 * B.P.p) < 5329 * (508 * B.r₂ ^ 2) := by
        calc 5329 * (361 * B.P.p) = 361 * (5329 * B.P.p) := by ring
          _ < 361 * (7204 * B.r₂ ^ 2) := Nat.mul_lt_mul_of_pos_left B.hp_r22 (by decide)
          _ = (361 * 7204) * B.r₂ ^ 2 := by ring
          _ ≤ (5329 * 508) * B.r₂ ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ = 5329 * (508 * B.r₂ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    exact c2c_exit6_exfalso B.hodd B.P B.hα1 (by have := B.hp224; omega) h361 hM hu_mem hu_3 hy_u hu_sq_h
  -- Exit 7a / 7b (`u ∣ h` ⇒ `u ∈ L` by maximality)
  by_cases hu_h : u ∣ B.P.s * B.P.v ^ 2
  · have hu_in_L : u ∈ L := hM.hmax u hu_mem hu_3 hu_e1 hu_h hu_sq_h hy_u
    rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
    · simp only [List.mem_singleton] at hu_in_L
      exact absurd hu_in_L hu_ney
    · rcases List.mem_cons.mp hu_in_L with rfl | hu_t
      · exact Or.inl (c2c_close_exit7b_len2_43_72 B hM D hr2_t hy_u)
      · simp only [List.mem_singleton] at hu_t
        exact absurd hu_t hu_ney
  -- Now `¬ (u ∣ h)` (hence `u ∉ L`). Check `S3` (`r₁ ∣ r₂^2 + r₂ + 1`)!
  have hu_notin_L : u ∉ L := fun h ↦ hu_h (hM.hval u h).2.2.2.1
  by_cases hS3 : B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1
  · rw [← hBP, ← hBq, ← hBr1, ← hBr2]
    refine Or.inr ⟨B.hp224, B.hr1_17, B.hq73, B.hq_nh, B.hr₂_sq_nh, hS3, L, hM, hL12, u, hu_mem, hu_e1, hy_u, ?_⟩
    by_cases hu_r1 : u = B.r₁
    · exact Or.inl hu_r1
    · exact Or.inr ⟨hu_q, hu_r1, hu_notin_L, hu_h⟩
  · -- Non-`S3`: dispatch Exit 4 (`u = r₁`) vs Exit 5 (`u ≠ r₁`)!
    by_cases hu_r1 : u = B.r₁
    · rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
      · exact Or.inl (c2c_close_len1_exit4_nonS3_43_72 B hM D (hu_r1 ▸ hy_u) hS3)
      · exact Or.inl (c2c_close_len2_exit4_nonS3_43_72 B hM D hr2_t (hu_r1 ▸ hy_u) hS3)
    · rcases hL12 with rfl | ⟨t, rfl, hr2_t⟩
      · exact Or.inl (c2c_close_len1_exit5_nonS3_43_72 B hM D hu_mem hu_e1 hu_q hu_r1 hu_h hy_u hS3)
      · exact Or.inl (c2c_close_len2_exit5_nonS3_43_72 B hM D hr2_t hu_mem hu_e1 hu_q hu_r1 hu_h hy_u hS3)

/-- Legacy `49/82` wrapper for `odd_perfect_case_C2_C_reduce_to_tight`. -/
theorem odd_perfect_case_C2_C_reduce_to_tight_49_82
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 82 < n ^ 49 ∨ C2CTightResidual P q r₁ r₂ :=
  (odd_perfect_case_C2_C_reduce_to_tight_43_72 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h).imp_left
    (rad82_of_rad72_c2c hperf.2)

/-! ### Backwards-Compatible `55/92` Public Wrappers (Zero Signature Change) -/

theorem c2c_tw3_len_ge2_close {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L) (hlen2 : 2 ≤ L.length)
    (htw3 : B.P.p * B.q ≤ 34 * B.r₂ ^ 2) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_tw3_len_ge2_close_49_82 B hM hlen2 htw3)

theorem c2c_tw1_len_ge3_close {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest))
    (htw1 : B.q ^ 5 < 2187 * B.r₂ ^ 4) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_tw1_len_ge3_close_49_82 B hM D htw1)

theorem c2c_close_exit1_of_K4 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hK4 : 54 * L.getLast hM.hne < (B.P.m / radical B.P.m) ^ 4) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit1_of_K4_49_82 B hM D hK4)

theorem c2c_close_exit3 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_3 : L.getLast hM.hne ∣ 3 ^ 2 + 3 + 1) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit3_49_82 B hM D hlast_3)

theorem c2c_close_exit2 {n : ℕ} (B : C2CBase n) {L : List ℕ}
    (hM : IsMaximalPhi3Chain B.P B.r₂ L)
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P L)
    (hlast_q : L.getLast hM.hne ∣ B.q ^ 2 + B.q + 1) : (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit2_49_82 B hM D hlast_q)

theorem c2c_close_len_ge3 {n y₁ y₂ : ℕ} {rest : List ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ (B.r₂ :: y₁ :: y₂ :: rest))
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P (B.r₂ :: y₁ :: y₂ :: rest)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_len_ge3_49_82 B hM D)

theorem c2c_close_exit7b_len2 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r2 : t ∣ B.r₂ ^ 2 + B.r₂ + 1) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_exit7b_len2_49_82 B hM D hr2_t ht_r2)

theorem c2c_close_len1_exit4_nonS3 {n : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hr2_r1 : B.r₂ ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_len1_exit4_nonS3_49_82 B hM D hr2_r1 hnotS3)

theorem c2c_close_len2_exit4_nonS3 {n t : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1) (ht_r1 : t ∣ B.r₁ ^ 2 + B.r₁ + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2 (c2c_close_len2_exit4_nonS3_49_82 B hM D hr2_t ht_r1 hnotS3)

theorem c2c_close_len2_exit5_nonS3 {n t u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂, t])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂, t])
    (hr2_t : B.r₂ ∣ t ^ 2 + t + 1)
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (ht_u : t ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2
    (c2c_close_len2_exit5_nonS3_49_82 B hM D hr2_t hu_mem hu_e1 hu_neq hu_ner1 hu_nh ht_u hnotS3)

theorem c2c_close_len1_exit5_nonS3 {n u : ℕ} (B : C2CBase n)
    (hM : IsMaximalPhi3Chain B.P B.r₂ [B.r₂])
    (D : C2CChainDecomp (q := B.q) (r₁ := B.r₁) (r₂ := B.r₂) (k := B.k) B.P [B.r₂])
    (hu_mem : u ∈ B.P.m.primeFactors) (hu_e1 : B.P.m.factorization u = 1)
    (hu_neq : u ≠ B.q) (hu_ner1 : u ≠ B.r₁) (hu_nh : ¬ (u ∣ B.P.s * B.P.v ^ 2))
    (hr2_u : B.r₂ ∣ u ^ 2 + u + 1)
    (hnotS3 : ¬ (B.r₁ ∣ B.r₂ ^ 2 + B.r₂ + 1)) :
    (radical n) ^ 92 < n ^ 55 :=
  rad92_of_rad82_c2c B.hperf.2
    (c2c_close_len1_exit5_nonS3_49_82 B hM D hu_mem hu_e1 hu_neq hu_ner1 hu_nh hr2_u hnotS3)

theorem odd_perfect_case_C2_C_reduce_to_tight
    {n q r₁ r₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors) (he1 : P.m.factorization q = 1)
    (hp_dvd_σq : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hr₁_mem : r₁ ∈ P.m.primeFactors) (hr₂_mem : r₂ ∈ P.m.primeFactors)
    (hr₁_neq : r₁ ≠ q) (hr₂_neq : r₂ ≠ q) (hlt : r₁ < r₂)
    (hf₁1 : P.m.factorization r₁ = 1) (hf₂1 : P.m.factorization r₂ = 1)
    (hd1 : q ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q ∣ r₂ ^ 2 + r₂ + 1)
    (hr₂_dvd_h : r₂ ∣ P.s * P.v ^ 2) (hr₁_ndvd_h : ¬ (r₁ ∣ P.s * P.v ^ 2)) :
    (radical n) ^ 92 < n ^ 55 ∨ C2CTightResidual P q r₁ r₂ :=
  (odd_perfect_case_C2_C_reduce_to_tight_49_82 hodd hperf P hα1 hq_mem he1 hp_dvd_σq
    hr₁_mem hr₂_mem hr₁_neq hr₂_neq hlt hf₁1 hf₂1 hd1 hd2 hr₂_dvd_h hr₁_ndvd_h).imp_left
    (rad92_of_rad82_c2c hperf.2)

end Strategy.Proofs
