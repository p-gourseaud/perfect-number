module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Factorization.Basic
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Strategy.Proofs.NagellLjunggren

/-!
# Prime-Power Cyclotomic Conservation, Universal $\ell$-Flux, and Unique-Leaked-Prime Law

Pure `ℕ`/`ℤ`/`ZMod` formalization (zero `sorry`, zero `axiom`, zero `native_decide`,
zero `Polynomial`, zero `ℝ`) of six interconnected arithmetic obstructions for odd perfect numbers:

1. **Block 1 (`phiPrimePow`, `psiPrimePow`)**: exact prime-power cyclotomic factorization
   of geometric sums, exact $\ell$-adic valuation (`v_ℓ(Φ_{ℓ^j}(q)) = 1` iff `q % ℓ = 1`,
   requiring `Odd ℓ`), pure-`ℕ` LTE for geometric sums, and primitive prime divisor congruence
   `r ∣ ψ_{ℓ^j}(q) → r ≠ ℓ ∧ r % ℓ^j = 1`.
2. **Block 2 (Multi-level $\ell$-valuation cap & prime-power mass transfer)**:
   global cap `∑_{q ∈ S, ℓ ∣ a_q+1, q ≡ 1 (ℓ)} v_ℓ(a_q + 1) ≤ v_ℓ(n)` and full-tower divisibility
   `∏_{q ∈ D} ∏_{j = k}^{v_ℓ(a_q+1)} ψ_{ℓ^j}(q) ∣ ∏_{r ∈ M} r^{a_r}`.
3. **Block 3 (Universal $\ell$-flux & Wall 1 `F4` kill)**:
   global flux `∑_{q ∈ D} (v_ℓ(a_q + 1) - k + 1) ≤ ∑_{r ∈ M} a_r`, bounded-exponent
   $\omega(n)$ upper bounds, and unconditional kill of uniform `$Q$-regular` adversaries.
4. **Block 4 (Prime-power-shifted Euler congruence & exact $\ell$-valuation identity)**:
   for `a_q + 1 = ℓ^{k_q}` on `P.m`, `P.p = ℓ ∨ P.p % ℓ = 1`, exact identity
   `v_ℓ(n) = v_ℓ(α + 1) + ∑_{r ∈ B_ℓ} v_ℓ(a_r + 1)`, and unconditional `α ≠ 1` criterion.
5. **Block 5 (Unique-leaked-prime law & coprime 1-spoof $\omega$-lower-bound)**:
   `leakedPrimes m ⊆ c.primeFactors` for coprime 1-spoofs, and `leakedPrimes P.m = {P.p}`
   with the sharp abundancy window `5 * P.m ^ 2 ≤ 3 * σ 1 (P.m ^ 2) < 6 * P.m ^ 2` when `α = 1`.
6. **Block 6 (Anti-spoof & Descartes filter)**:
   concrete certification on `descartesSpoof` (`198585576189`, `m = 3003`, `c = 22021`) and
   small-`ℓ` witnesses (`Q = 26`, `Q = 242`) triggering the uniform `α ≠ 1` corollary.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Pure-`ℕ` Prime-Power Cyclotomic Factors (`phiPrimePow`, `psiPrimePow`) -/

/-- Pure-`ℕ` prime-power cyclotomic factor `Φ_{ℓ^j}(q) = ∑_{i < ℓ} q^{i · ℓ^{j - 1}}`. -/
@[expose] def phiPrimePow (ℓ j q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range ℓ, q ^ (i * ℓ ^ (j - 1))

/-- Intrinsic-stripped prime-power cyclotomic factor `ψ_{ℓ^j}(q)`: divides out the unique
intrinsic factor `ℓ` whenever `q % ℓ = 1`. -/
@[expose] def psiPrimePow (ℓ j q : ℕ) : ℕ :=
  if q % ℓ = 1 then phiPrimePow ℓ j q / ℓ else phiPrimePow ℓ j q

private theorem geom_sum_range_mul_local (a m n : ℕ) :
    ∑ i ∈ Finset.range (m * n), a ^ i =
      (∑ i ∈ Finset.range m, a ^ i) * ∑ j ∈ Finset.range n, (a ^ m) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, mul_add, ih]
    congr 1
    calc
      ∑ x ∈ Finset.range m, a ^ (m * n + x)
          = ∑ x ∈ Finset.range m, (a ^ x * (a ^ m) ^ n) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [pow_add, pow_mul, mul_comm]
      _ = (∑ x ∈ Finset.range m, a ^ x) * (a ^ m) ^ n := (Finset.sum_mul ..).symm

/-- Rewriting `phiPrimePow ℓ j q` as a geometric sum with base `q ^ (ℓ ^ (j - 1))`. -/
theorem phiPrimePow_eq_geom_sum (ℓ j q : ℕ) :
    phiPrimePow ℓ j q = ∑ i ∈ Finset.range ℓ, (q ^ (ℓ ^ (j - 1))) ^ i := by
  unfold phiPrimePow
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm]

/-- For every `ℓ ≥ 1`, `phiPrimePow ℓ j q` is strictly positive (its `i = 0` term is `1`). -/
theorem phiPrimePow_pos {ℓ j q : ℕ} (hℓ : 0 < ℓ) : 0 < phiPrimePow ℓ j q := by
  unfold phiPrimePow
  have h0 : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr hℓ
  have hle : q ^ (0 * ℓ ^ (j - 1)) ≤ ∑ i ∈ Finset.range ℓ, q ^ (i * ℓ ^ (j - 1)) :=
    Finset.single_le_sum (f := fun i ↦ q ^ (i * ℓ ^ (j - 1))) (fun _ _ ↦ Nat.zero_le _) h0
  exact lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)

/-- Exact product identity `∏_{j=1}^m Φ_{ℓ^j}(q) = ∑_{i < ℓ^m} q^i`. -/
theorem prod_phiPrimePow_Icc_one (ℓ q m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, phiPrimePow ℓ j q = ∑ i ∈ Finset.range (ℓ ^ m), q ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, phiPrimePow_eq_geom_sum,
      Nat.add_sub_cancel, ← geom_sum_range_mul_local, pow_succ]

/-- For `1 ≤ k` and `ℓ ^ m ∣ a + 1`, the prime-power cyclotomic product
`∏_{j ∈ Icc k m} Φ_{ℓ^j}(q)` divides `∑_{i < a + 1} q^i`. -/
theorem phiPrimePow_prod_dvd_geom_sum {ℓ k m a q : ℕ} (hk : 1 ≤ k) (hdvd : ℓ ^ m ∣ a + 1) :
    ∏ j ∈ Finset.Icc k m, phiPrimePow ℓ j q ∣ ∑ i ∈ Finset.range (a + 1), q ^ i := by
  rcases hdvd with ⟨t, ht⟩
  have hsub : Finset.Icc k m ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_left hk
  have hdvd1 : ∏ j ∈ Finset.Icc k m, phiPrimePow ℓ j q ∣
      ∏ j ∈ Finset.Icc 1 m, phiPrimePow ℓ j q :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [prod_phiPrimePow_Icc_one] at hdvd1
  rw [ht, geom_sum_range_mul_local]
  exact dvd_trans hdvd1 (dvd_mul_right _ _)

private theorem zmod_pow_prime_pow {ℓ : ℕ} [Fact ℓ.Prime] (x : ZMod ℓ) (e : ℕ) :
    x ^ (ℓ ^ e) = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- For every prime `ℓ`, `ℓ ∣ Φ_{ℓ^j}(q) ↔ q % ℓ = 1` (holds for all `q`, including `q = ℓ`). -/
theorem ell_dvd_phiPrimePow_iff {ℓ j q : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∣ phiPrimePow ℓ j q ↔ q % ℓ = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.natCast_eq_zero_iff, phiPrimePow_eq_geom_sum, Nat.cast_sum]
  have hsum : (∑ i ∈ Finset.range ℓ, (((q ^ (ℓ ^ (j - 1))) ^ i : ℕ) : ZMod ℓ)) =
      ∑ i ∈ Finset.range ℓ, (q : ZMod ℓ) ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_pow, Nat.cast_pow, zmod_pow_prime_pow]
  rw [hsum]
  have hmod_iff : (q : ZMod ℓ) = 1 ↔ q % ℓ = 1 := by
    rw [← Nat.cast_one (R := ZMod ℓ), ZMod.natCast_eq_natCast_iff]
    change q % ℓ = 1 % ℓ ↔ q % ℓ = 1
    rw [Nat.mod_eq_of_lt hℓ.one_lt]
  rw [← hmod_iff]
  by_cases hq1 : (q : ZMod ℓ) = 1
  · simp [hq1]
  · have hsub_ne : (q : ZMod ℓ) - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hgeom : (∑ i ∈ Finset.range ℓ, (q : ZMod ℓ) ^ i) * ((q : ZMod ℓ) - 1) =
        (q : ZMod ℓ) - 1 := by
      rw [geom_sum_mul, ZMod.pow_card]
    have hsum_eq1 : (∑ i ∈ Finset.range ℓ, (q : ZMod ℓ) ^ i) = 1 := by
      apply mul_right_cancel₀ hsub_ne
      rw [hgeom, one_mul]
    rw [hsum_eq1]
    simp [hq1]

/-- For every odd prime `ℓ`, if `q % ℓ = 1`, then `ℓ ^ 2 ∤ Φ_{ℓ^j}(q)`.
(The hypothesis `Odd ℓ` is essential: at `ℓ = 2, j = 1, q = 3`, `4 ∣ Φ_2(3) = 4`.) -/
theorem not_ell_sq_dvd_phiPrimePow {ℓ j q : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hq : q % ℓ = 1) : ¬ (ℓ ^ 2 ∣ phiPrimePow ℓ j q) := by
  set A : ℕ := q ^ (ℓ ^ (j - 1))
  have hA_mod : A % ℓ = 1 := by
    dsimp only [A]
    rw [Nat.pow_mod, hq, one_pow, Nat.mod_eq_of_lt hℓ.one_lt]
  set t : ℕ := A / ℓ
  have hA_eq : A = 1 + t * ℓ := by
    have hdiv := Nat.div_add_mod A ℓ
    have hmul : ℓ * t + 1 = A := by simpa [t, hA_mod] using hdiv
    rw [mul_comm] at hmul
    omega
  have hℓ2_zero : (ℓ : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) = 0 := by
    have : ((ℓ ^ 2 : ℕ) : ZMod (ℓ ^ 2)) = 0 := ZMod.natCast_self (ℓ ^ 2)
    simpa [sq] using this
  have hpow : ∀ i : ℕ, (A : ZMod (ℓ ^ 2)) ^ i =
      1 + (i : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (A : ZMod (ℓ ^ 2)) i, ih]
      have hA_z : (A : ZMod (ℓ ^ 2)) = 1 + (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
        rw [hA_eq]
        push_cast
        rfl
      rw [hA_z]
      calc
        (1 + (i : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))) *
            (1 + (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)))
          = 1 + ((i : ZMod (ℓ ^ 2)) + 1) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) +
              (i : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) ^ 2 *
                ((ℓ : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))) := by ring
        _ = 1 + ((i + 1 : ℕ) : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
              rw [hℓ2_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hsum : (∑ i ∈ Finset.range ℓ, (A : ZMod (ℓ ^ 2)) ^ i) = (ℓ : ZMod (ℓ ^ 2)) := by
    simp_rw [hpow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hmul_sum :
        ∑ x ∈ Finset.range ℓ, (x : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) =
          ((∑ x ∈ Finset.range ℓ, x : ℕ) : ZMod (ℓ ^ 2)) *
            (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hmul_sum, Finset.sum_range_id]
    have heven : Even (ℓ - 1) := by
      have := Nat.odd_iff.mp hℓ_odd
      exact Nat.even_iff.mpr (by omega)
    rcases heven with ⟨k, hk⟩
    have hdiv2 : ℓ * (ℓ - 1) / 2 = ℓ * k := by
      have : ℓ * (ℓ - 1) = 2 * (ℓ * k) := by rw [hk]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv2]
    push_cast
    calc
      (ℓ : ZMod (ℓ ^ 2)) + (ℓ : ZMod (ℓ ^ 2)) * (k : ZMod (ℓ ^ 2)) *
          (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))
        = (ℓ : ZMod (ℓ ^ 2)) + (k : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) *
            ((ℓ : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))) := by ring
      _ = (ℓ : ZMod (ℓ ^ 2)) := by rw [hℓ2_zero, mul_zero, add_zero]
  intro hdvd
  have h0 : ((phiPrimePow ℓ j q : ℕ) : ZMod (ℓ ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [phiPrimePow_eq_geom_sum, Nat.cast_sum] at h0
  have h0' : (∑ i ∈ Finset.range ℓ, (A : ZMod (ℓ ^ 2)) ^ i) = 0 := by
    simpa [A, Nat.cast_pow] using h0
  rw [hsum] at h0'
  have hℓ2_dvd_ℓ : ℓ ^ 2 ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ (ℓ ^ 2)).mp h0'
  have hle : ℓ ^ 2 ≤ ℓ := Nat.le_of_dvd hℓ.pos hℓ2_dvd_ℓ
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  nlinarith

/-- Decomposition `Φ_{ℓ^j}(q) = (if q % ℓ = 1 then ℓ else 1) * ψ_{ℓ^j}(q)`. -/
theorem phiPrimePow_eq_mul_psiPrimePow {ℓ j q : ℕ} (hℓ : ℓ.Prime) :
    phiPrimePow ℓ j q = (if q % ℓ = 1 then ℓ else 1) * psiPrimePow ℓ j q := by
  unfold psiPrimePow
  split_ifs with hq
  · exact (Nat.mul_div_cancel' ((ell_dvd_phiPrimePow_iff hℓ).mpr hq)).symm
  · rw [one_mul]

/-- `ψ_{ℓ^j}(q)` divides `Φ_{ℓ^j}(q)`. -/
theorem psiPrimePow_dvd_phiPrimePow {ℓ j q : ℕ} (hℓ : ℓ.Prime) :
    psiPrimePow ℓ j q ∣ phiPrimePow ℓ j q := by
  rw [phiPrimePow_eq_mul_psiPrimePow hℓ]
  exact dvd_mul_left _ _

/-- For every odd prime `ℓ`, `ℓ` never divides the stripped factor `ψ_{ℓ^j}(q)`. -/
theorem not_ell_dvd_psiPrimePow {ℓ j q : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    ¬ (ℓ ∣ psiPrimePow ℓ j q) := by
  intro hdvd
  by_cases hq : q % ℓ = 1
  · have hmul : phiPrimePow ℓ j q = ℓ * psiPrimePow ℓ j q := by
      simpa [hq] using phiPrimePow_eq_mul_psiPrimePow (j := j) (q := q) hℓ
    have hsq : ℓ ^ 2 ∣ phiPrimePow ℓ j q := by
      rw [hmul, sq]
      exact mul_dvd_mul_left ℓ hdvd
    exact not_ell_sq_dvd_phiPrimePow hℓ hℓ_odd hq hsq
  · have heq : psiPrimePow ℓ j q = phiPrimePow ℓ j q := by
      unfold psiPrimePow
      rw [ite_eq_right_iff]
      intro hq1
      exact absurd hq1 hq
    rw [heq] at hdvd
    exact hq ((ell_dvd_phiPrimePow_iff hℓ).mp hdvd)

/-- Exact `ℓ`-adic valuation of `Φ_{ℓ^j}(q)` for every odd prime `ℓ`. -/
theorem factorization_phiPrimePow_ell {ℓ j q : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    (phiPrimePow ℓ j q).factorization ℓ = if q % ℓ = 1 then 1 else 0 := by
  have hpos : 0 < phiPrimePow ℓ j q := phiPrimePow_pos hℓ.pos
  split_ifs with hq
  · have hge1 : 1 ≤ (phiPrimePow ℓ j q).factorization ℓ := by
      have hdvd : ℓ ^ 1 ∣ phiPrimePow ℓ j q := by
        rw [pow_one]
        exact (ell_dvd_phiPrimePow_iff hℓ).mpr hq
      exact (hℓ.pow_dvd_iff_le_factorization hpos.ne').mp hdvd
    have hlt2 : ¬ 2 ≤ (phiPrimePow ℓ j q).factorization ℓ := fun h2 ↦
      not_ell_sq_dvd_phiPrimePow hℓ hℓ_odd hq
        ((hℓ.pow_dvd_iff_le_factorization hpos.ne').mpr h2)
    omega
  · have hndvd : ¬ (ℓ ∣ phiPrimePow ℓ j q) := fun hd ↦ hq ((ell_dvd_phiPrimePow_iff hℓ).mp hd)
    exact Nat.factorization_eq_zero_of_not_dvd hndvd

/-- Pure-`ℕ` Lifting-the-Exponent (LTE) for geometric sums at odd primes `ℓ`:
if `q % ℓ = 1`, then `v_ℓ(∑_{i < a + 1} q^i) = v_ℓ(a + 1)`. -/
theorem factorization_geom_sum_ell_of_mod_one {ℓ q a : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hq : q % ℓ = 1) :
    (∑ i ∈ Finset.range (a + 1), q ^ i).factorization ℓ = (a + 1).factorization ℓ := by
  set e : ℕ := (a + 1).factorization ℓ
  set c : ℕ := (a + 1) / ℓ ^ e
  have hord : ℓ ^ e ∣ a + 1 := Nat.ordProj_dvd (a + 1) ℓ
  have hec : ℓ ^ e * c = a + 1 := Nat.mul_div_cancel' hord
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hec
    omega
  have hℓ_not_dvd_c : ¬ (ℓ ∣ c) := by
    intro hdvd
    have hpow_dvd : ℓ ^ (e + 1) ∣ a + 1 := by
      rw [← hec, pow_succ]
      exact mul_dvd_mul_left (ℓ ^ e) hdvd
    have hle : e + 1 ≤ (a + 1).factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization (Nat.succ_ne_zero a)).mp hpow_dvd
    omega
  have hsplit : ∑ i ∈ Finset.range (a + 1), q ^ i =
      (∑ i ∈ Finset.range (ℓ ^ e), q ^ i) * ∑ j ∈ Finset.range c, (q ^ (ℓ ^ e)) ^ j := by
    rw [← hec, geom_sum_range_mul_local]
  have hA_ne0 : ∑ i ∈ Finset.range (ℓ ^ e), q ^ i ≠ 0 := by
    have h0 : 0 ∈ Finset.range (ℓ ^ e) := Finset.mem_range.mpr (pow_pos hℓ.pos e)
    have h1 : 1 ≤ ∑ i ∈ Finset.range (ℓ ^ e), q ^ i := by
      simpa using Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0
    omega
  have hB_ne0 : ∑ j ∈ Finset.range c, (q ^ (ℓ ^ e)) ^ j ≠ 0 := by
    have h0 : 0 ∈ Finset.range c := Finset.mem_range.mpr (Nat.pos_of_ne_zero hc_ne0)
    have h1 : 1 ≤ ∑ j ∈ Finset.range c, (q ^ (ℓ ^ e)) ^ j := by
      simpa using Finset.single_le_sum (f := fun j ↦ (q ^ (ℓ ^ e)) ^ j)
        (fun _ _ ↦ Nat.zero_le _) h0
    omega
  have hA_fact : (∑ i ∈ Finset.range (ℓ ^ e), q ^ i).factorization ℓ = e := by
    rw [← prod_phiPrimePow_Icc_one,
      Nat.factorization_prod_apply (fun j _ ↦ (phiPrimePow_pos hℓ.pos).ne')]
    have hcongr : ∑ j ∈ Finset.Icc 1 e, (phiPrimePow ℓ j q).factorization ℓ =
        ∑ _j ∈ Finset.Icc 1 e, 1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [factorization_phiPrimePow_ell hℓ hℓ_odd]
      split_ifs
      rfl
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  have hB_ndvd : ¬ (ℓ ∣ ∑ j ∈ Finset.range c, (q ^ (ℓ ^ e)) ^ j) := by
    intro hdvd
    have h0 : ((∑ j ∈ Finset.range c, (q ^ (ℓ ^ e)) ^ j : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hq_z : (q : ZMod ℓ) = 1 := by
      rw [← Nat.cast_one (R := ZMod ℓ), ZMod.natCast_eq_natCast_iff]
      change q % ℓ = 1 % ℓ
      rw [hq, Nat.mod_eq_of_lt hℓ.one_lt]
    have hsum_z : ((∑ j ∈ Finset.range c, (q ^ (ℓ ^ e)) ^ j : ℕ) : ZMod ℓ) = (c : ZMod ℓ) := by
      rw [Nat.cast_sum]
      simp [hq_z]
    rw [hsum_z] at h0
    exact hℓ_not_dvd_c ((ZMod.natCast_eq_zero_iff c ℓ).mp h0)
  have hB_fact : (∑ j ∈ Finset.range c, (q ^ (ℓ ^ e)) ^ j).factorization ℓ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hB_ndvd
  rw [hsplit, Nat.factorization_mul hA_ne0 hB_ne0, add_apply, hA_fact, hB_fact, add_zero]

/-- **Primitive divisor congruence for `ψ_{ℓ^j}(q)`**:
for every odd prime `ℓ`, `1 ≤ j`, and prime `r ∣ ψ_{ℓ^j}(q)`, we have `r ≠ ℓ` and
`r % (ℓ ^ j) = 1`. -/
theorem prime_dvd_psiPrimePow_mod_eq_one {ℓ j q r : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hj : 1 ≤ j) (hr : r.Prime) (hdvd : r ∣ psiPrimePow ℓ j q) :
    r ≠ ℓ ∧ r % (ℓ ^ j) = 1 := by
  have hr_ne_ℓ : r ≠ ℓ := by
    intro hreq
    subst hreq
    exact not_ell_dvd_psiPrimePow hℓ hℓ_odd hdvd
  refine ⟨hr_ne_ℓ, ?_⟩
  have hr_dvd_phi : r ∣ phiPrimePow ℓ j q := dvd_trans hdvd (psiPrimePow_dvd_phiPrimePow hℓ)
  have : Fact r.Prime := ⟨hr⟩
  set x : ZMod r := (q : ZMod r)
  set A : ZMod r := x ^ (ℓ ^ (j - 1))
  have hsum_zero : ∑ i ∈ Finset.range ℓ, A ^ i = 0 := by
    have h0 : ((phiPrimePow ℓ j q : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hr_dvd_phi
    rw [phiPrimePow_eq_geom_sum, Nat.cast_sum] at h0
    simpa [x, A, Nat.cast_pow] using h0
  have hA_pow_ℓ : A ^ ℓ = 1 := by
    have hgeom : (∑ i ∈ Finset.range ℓ, A ^ i) * (A - 1) = A ^ ℓ - 1 := geom_sum_mul A ℓ
    rw [hsum_zero, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hpow_j : x ^ (ℓ ^ j) = 1 := by
    have hexp : ℓ ^ (j - 1) * ℓ = ℓ ^ j := by
      rw [← pow_succ, Nat.sub_add_cancel hj]
    calc
      x ^ (ℓ ^ j) = x ^ (ℓ ^ (j - 1) * ℓ) := by rw [hexp]
      _ = A ^ ℓ := by rw [pow_mul]
      _ = 1 := hA_pow_ℓ
  have hA_ne1 : A ≠ 1 := by
    intro hA1
    rw [hA1] at hsum_zero
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_zero
    have hr_dvd_ℓ : r ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ r).mp hsum_zero
    exact hr_ne_ℓ ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hr_dvd_ℓ)
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (pow_ne_zero j hℓ.ne_zero)] at hpow_j
    exact zero_ne_one hpow_j
  set u : (ZMod r)ˣ := Units.mk0 x hx_ne0
  have hu_pow_j : u ^ (ℓ ^ j) = 1 := by
    ext
    simpa [u] using hpow_j
  have hu_pow_jm1 : u ^ (ℓ ^ (j - 1)) ≠ 1 := by
    intro h1
    apply hA_ne1
    have hval := congrArg Units.val h1
    simpa [u, A] using hval
  have hord_dvd : orderOf u ∣ ℓ ^ j := orderOf_dvd_of_pow_eq_one hu_pow_j
  obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hℓ).mp hord_dvd
  have ht_eq_j : t = j := by
    by_contra hne
    have ht_le_jm1 : t ≤ j - 1 := by omega
    have hdiv_jm1 : orderOf u ∣ ℓ ^ (j - 1) := by
      rw [ht_eq]
      exact pow_dvd_pow ℓ ht_le_jm1
    exact hu_pow_jm1 (orderOf_dvd_iff_pow_eq_one.mp hdiv_jm1)
  have hord_eq : orderOf u = ℓ ^ j := by rw [ht_eq, ht_eq_j]
  have hℓj_dvd : ℓ ^ j ∣ r - 1 := by
    have hcard := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units r, hord_eq] at hcard
  rcases hℓj_dvd with ⟨w, hw⟩
  have hℓj_gt1 : 1 < ℓ ^ j := one_lt_pow₀ hℓ.one_lt (by omega)
  have hr2 : 2 ≤ r := hr.two_le
  have hr_eq : r = ℓ ^ j * w + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓj_gt1]

/-- For every odd prime `ℓ` and every odd prime `q`, `1 < ψ_{ℓ^j}(q)`. -/
theorem one_lt_psiPrimePow {ℓ j q : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hq : q.Prime) (hq_odd : Odd q) : 1 < psiPrimePow ℓ j q := by
  have hℓ3 : 3 ≤ ℓ := by
    have := hℓ.two_le
    have := Nat.odd_iff.mp hℓ_odd
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  set A : ℕ := q ^ (ℓ ^ (j - 1))
  have hq_le_A : q ≤ A := by
    have h1 : 1 ≤ ℓ ^ (j - 1) := Nat.one_le_pow _ _ hℓ.pos
    calc
      q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (ℓ ^ (j - 1)) := Nat.pow_le_pow_right hq.pos h1
  have h1A_le_phi : 1 + A ≤ phiPrimePow ℓ j q := by
    rw [phiPrimePow_eq_geom_sum]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range ℓ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    have hsum_pair : ∑ i ∈ ({0, 1} : Finset ℕ), A ^ i = 1 + A := by
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one]
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset hsub
  unfold psiPrimePow
  split_ifs with hmod
  · have h2ℓ1_le_q : 2 * ℓ + 1 ≤ q := by
      have hdiv : ℓ * (q / ℓ) + 1 = q := by
        have := Nat.div_add_mod q ℓ
        omega
      have hge1 : 1 ≤ q / ℓ := by
        by_contra h0
        have hq0 : q / ℓ = 0 := Nat.eq_zero_of_not_pos (by omega)
        rw [hq0, mul_zero, zero_add] at hdiv
        omega
      have hne1 : q / ℓ ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hdiv
        have := Nat.odd_iff.mp hℓ_odd
        have := Nat.odd_iff.mp hq_odd
        omega
      have hge2 : 2 ≤ q / ℓ := by omega
      have hmul : 2 * ℓ ≤ ℓ * (q / ℓ) := by
        calc
          2 * ℓ = ℓ * 2 := mul_comm 2 ℓ
          _ ≤ ℓ * (q / ℓ) := Nat.mul_le_mul_left ℓ hge2
      omega
    have h2ℓ_le : 2 * ℓ ≤ phiPrimePow ℓ j q := by omega
    have hdiv_ge2 : 2 ≤ phiPrimePow ℓ j q / ℓ := by
      rw [Nat.le_div_iff_mul_le hℓ.pos]
      exact h2ℓ_le
    omega
  · omega

/-! ### Block 2 — Global Multi-Level $\ell$-adic Valuation Cap & Prime-Power Mass-Transfer Divisibility -/

private theorem prime_dvd_finset_prod_exists {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem mod_pow_of_mod_pow_ge {r ℓ k j : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hmod : r % (ℓ ^ j) = 1) : r % (ℓ ^ k) = 1 := by
  have hℓj_gt1 : 1 < ℓ ^ j := one_lt_pow₀ hℓ.one_lt (by omega)
  have hℓk_gt1 : 1 < ℓ ^ k := one_lt_pow₀ hℓ.one_lt (by omega)
  have hdvd_pow : ℓ ^ k ∣ ℓ ^ j := pow_dvd_pow ℓ hkj
  rcases hdvd_pow with ⟨c, hc⟩
  have hr_eq : r = ℓ ^ j * (r / ℓ ^ j) + 1 := by
    have := Nat.div_add_mod r (ℓ ^ j)
    omega
  rw [hr_eq, hc, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓk_gt1]

/-- **Global Multi-Level $\ell$-adic Valuation Cap**:
for every perfect number `n`, every odd prime `ℓ`, and every `k ≥ 1`:
1. `∑_{q ∈ n.primeFactors, ℓ ∣ v_q(n)+1, q % ℓ = 1} v_ℓ(v_q(n) + 1) ≤ v_ℓ(n)`;
2. `k * #{q ∈ n.primeFactors : ℓ^k ∣ v_q(n) + 1 ∧ q % ℓ = 1} ≤ v_ℓ(n)`. -/
theorem odd_perfect_ell_valuation_cap_multi_level {n ℓ k : ℕ}
    (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) :
    (∑ q ∈ n.primeFactors.filter (fun q ↦ ℓ ∣ n.factorization q + 1 ∧ q % ℓ = 1),
        (n.factorization q + 1).factorization ℓ ≤ n.factorization ℓ) ∧
    k * ((n.primeFactors.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)).filter
        (fun q ↦ q % ℓ = 1)).card ≤ n.factorization ℓ := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  set F : Finset ℕ :=
    n.primeFactors.filter (fun q ↦ ℓ ∣ n.factorization q + 1 ∧ q % ℓ = 1)
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hdvd_each : ∀ q ∈ F,
      ℓ ^ ((n.factorization q + 1).factorization ℓ) ∣ σ 1 (q ^ n.factorization q) := by
    intro q hq
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_mod : q % ℓ = 1 := (Finset.mem_filter.mp hq).2.2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    set m_q : ℕ := (n.factorization q + 1).factorization ℓ
    have hord : ℓ ^ m_q ∣ n.factorization q + 1 := Nat.ordProj_dvd _ ℓ
    have hphi_dvd : ∏ j ∈ Finset.Icc 1 m_q, phiPrimePow ℓ j q ∣ σ 1 (q ^ n.factorization q) := by
      rw [sigma_one_prime_pow hq_prime]
      exact phiPrimePow_prod_dvd_geom_sum le_rfl hord
    have hℓ_dvd_prod : ℓ ^ m_q ∣ ∏ j ∈ Finset.Icc 1 m_q, phiPrimePow ℓ j q := by
      have hpow_eq : ℓ ^ m_q = ∏ _j ∈ Finset.Icc 1 m_q, ℓ := by
        rw [Finset.prod_const, Nat.card_Icc]
        have : m_q + 1 - 1 = m_q := by omega
        rw [this]
      rw [hpow_eq]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ (ell_dvd_phiPrimePow_iff hℓ).mpr hq_mod
    exact dvd_trans hℓ_dvd_prod hphi_dvd
  have hprod_dvd : ℓ ^ (∑ q ∈ F, (n.factorization q + 1).factorization ℓ) ∣ 2 * n := by
    rw [← Finset.prod_pow_eq_pow_sum, ← hσ_eq]
    have h1 : ∏ q ∈ F, ℓ ^ ((n.factorization q + 1).factorization ℓ) ∣
        ∏ q ∈ F, σ 1 (q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_dvd _ _ hdvd_each
    have h2 : ∏ q ∈ F, σ 1 (q ^ n.factorization q) ∣
        ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    exact dvd_trans h1 h2
  have hcop2 : Nat.Coprime (ℓ ^ (∑ q ∈ F, (n.factorization q + 1).factorization ℓ)) 2 := by
    have hℓ_ne2 : ℓ ≠ 2 := by
      have := Nat.odd_iff.mp hℓ_odd
      omega
    exact ((Nat.coprime_primes hℓ Nat.prime_two).mpr hℓ_ne2).pow_left _
  have hpow_dvd_n : ℓ ^ (∑ q ∈ F, (n.factorization q + 1).factorization ℓ) ∣ n :=
    hcop2.dvd_of_dvd_mul_left hprod_dvd
  have hmain : ∑ q ∈ F, (n.factorization q + 1).factorization ℓ ≤ n.factorization ℓ :=
    (hℓ.pow_dvd_iff_le_factorization hn0).mp hpow_dvd_n
  refine ⟨hmain, ?_⟩
  set B : Finset ℕ :=
    (n.primeFactors.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)).filter (fun q ↦ q % ℓ = 1)
  have hB_sub : B ⊆ F := by
    intro q hq
    simp only [B, F, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1.1, dvd_trans (dvd_pow_self ℓ (by omega)) hq.1.2, hq.2⟩
  have hB_le : k * B.card ≤ ∑ q ∈ B, (n.factorization q + 1).factorization ℓ := by
    calc
      k * B.card = ∑ _q ∈ B, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ B, (n.factorization q + 1).factorization ℓ := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hdvd : ℓ ^ k ∣ n.factorization q + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        exact (hℓ.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hdvd
  exact le_trans hB_le (le_trans (Finset.sum_le_sum_of_subset hB_sub) hmain)

/-- **Prime-Power Mass-Transfer Divisibility** (full tower and single layer `k`):
for every perfect number `n`, odd prime `ℓ`, and `1 ≤ k`, setting
`D := {q ∈ n.primeFactors : ℓ^k ∣ v_q(n) + 1}` and `M := {r ∈ n.primeFactors : r % ℓ^k = 1}`,
1. `(∏ q ∈ D, ∏ j ∈ Icc k (v_ℓ(v_q(n) + 1)), ψ_{ℓ^j}(q)) ∣ ∏ r ∈ M, r ^ v_r(n)`;
2. `(∏ q ∈ D, ψ_{ℓ^k}(q)) ∣ ∏ r ∈ M, r ^ v_r(n)`. -/
theorem odd_perfect_prime_pow_mass_transfer_dvd {n ℓ k : ℕ}
    (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) :
    let D := n.primeFactors.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)
    let M := n.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)
    ((∏ q ∈ D, ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ),
        psiPrimePow ℓ j q) ∣ ∏ r ∈ M, r ^ n.factorization r) ∧
    ((∏ q ∈ D, psiPrimePow ℓ k q) ∣ ∏ r ∈ M, r ^ n.factorization r) := by
  intro D M
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  set X : ℕ :=
    ∏ q ∈ D, ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), psiPrimePow ℓ j q
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hX_dvd_2n : X ∣ 2 * n := by
    rw [← hσ_eq]
    have h1 : X ∣ ∏ q ∈ D, σ 1 (q ^ n.factorization q) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
      have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hpsi_dvd_phi :
          ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), psiPrimePow ℓ j q ∣
          ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), phiPrimePow ℓ j q :=
        Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ psiPrimePow_dvd_phiPrimePow hℓ
      have hphi_dvd_σ :
          ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), phiPrimePow ℓ j q ∣
          σ 1 (q ^ n.factorization q) := by
        rw [sigma_one_prime_pow hq_prime]
        exact phiPrimePow_prod_dvd_geom_sum hk (Nat.ordProj_dvd _ ℓ)
      exact dvd_trans hpsi_dvd_phi hphi_dvd_σ
    have h2 : ∏ q ∈ D, σ 1 (q ^ n.factorization q) ∣
        ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    exact dvd_trans h1 h2
  have hr_mem_M : ∀ r : ℕ, r.Prime → r ∣ X → r ∈ M := by
    intro r hr hr_dvd_X
    obtain ⟨q, _, hr_dvd_q⟩ := prime_dvd_finset_prod_exists D _ hr hr_dvd_X
    obtain ⟨j, hj_mem, hr_dvd_j⟩ := prime_dvd_finset_prod_exists _ _ hr hr_dvd_q
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj_mem).1
    have hj1 : 1 ≤ j := le_trans hk hkj
    have hmod_j : r % (ℓ ^ j) = 1 :=
      (prime_dvd_psiPrimePow_mod_eq_one hℓ hℓ_odd hj1 hr hr_dvd_j).2
    have hmod_k : r % (ℓ ^ k) = 1 := mod_pow_of_mod_pow_ge hℓ hk hkj hmod_j
    have hℓk_ge3 : 3 ≤ ℓ ^ k := by
      have hℓ3 : 3 ≤ ℓ := by
        have := hℓ.two_le
        have := Nat.odd_iff.mp hℓ_odd
        omega
      calc
        3 ≤ ℓ := hℓ3
        _ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ k := Nat.pow_le_pow_right hℓ.pos hk
    have hr_ne2 : r ≠ 2 := by
      intro hr2
      rw [hr2, Nat.mod_eq_of_lt (by omega : 2 < ℓ ^ k)] at hmod_k
      omega
    have hr_dvd_2n : r ∣ 2 * n := dvd_trans hr_dvd_X hX_dvd_2n
    have hr_dvd_n : r ∣ n := by
      rcases hr.dvd_mul.mp hr_dvd_2n with hr2 | hrn
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
      · exact hrn
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_n, hn0⟩, hmod_k⟩
  have hsplit_n : n = (∏ r ∈ M, r ^ n.factorization r) *
      (∏ r ∈ n.primeFactors \ M, r ^ n.factorization r) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
    exact (Finset.prod_sdiff (Finset.filter_subset _ _)).symm.trans (mul_comm _ _)
  have hX_dvd_mul : X ∣ (∏ r ∈ M, r ^ n.factorization r) *
      (2 * ∏ r ∈ n.primeFactors \ M, r ^ n.factorization r) := by
    have heq : 2 * n = (∏ r ∈ M, r ^ n.factorization r) *
        (2 * ∏ r ∈ n.primeFactors \ M, r ^ n.factorization r) := by
      conv_lhs => rw [hsplit_n]
      ring
    rwa [← heq]
  have hcop : Nat.Coprime X (2 * ∏ r ∈ n.primeFactors \ M, r ^ n.factorization r) := by
    refine Nat.coprime_of_dvd fun r hr hrX hrR ↦ ?_
    have hrM : r ∈ M := hr_mem_M r hr hrX
    have hmod_k : r % (ℓ ^ k) = 1 := (Finset.mem_filter.mp hrM).2
    have hℓk_ge3 : 3 ≤ ℓ ^ k := by
      have hℓ3 : 3 ≤ ℓ := by
        have := hℓ.two_le
        have := Nat.odd_iff.mp hℓ_odd
        omega
      calc
        3 ≤ ℓ := hℓ3
        _ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ k := Nat.pow_le_pow_right hℓ.pos hk
    rcases hr.dvd_mul.mp hrR with hr2 | hrS
    · have h2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
      rw [h2, Nat.mod_eq_of_lt (by omega : 2 < ℓ ^ k)] at hmod_k
      omega
    · obtain ⟨r', hr'_mem, hr_dvd_r'⟩ := prime_dvd_finset_prod_exists _ _ hr hrS
      have hr'_prime : r'.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr'_mem).1
      have hreq : r = r' :=
        (Nat.prime_dvd_prime_iff_eq hr hr'_prime).mp (hr.dvd_of_dvd_pow hr_dvd_r')
      rw [hreq] at hrM
      exact (Finset.mem_sdiff.mp hr'_mem).2 hrM
  have hfull : X ∣ ∏ r ∈ M, r ^ n.factorization r := hcop.dvd_of_dvd_mul_right hX_dvd_mul
  refine ⟨hfull, ?_⟩
  have hsingle_dvd_X : (∏ q ∈ D, psiPrimePow ℓ k q) ∣ X := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
    have hdvd_k : ℓ ^ k ∣ n.factorization q + 1 := (Finset.mem_filter.mp hq).2
    have hk_le : k ≤ (n.factorization q + 1).factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hdvd_k
    exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hk_le⟩)
  exact dvd_trans hsingle_dvd_X hfull

/-! ### Block 3 — Universal $\ell$-Flux & Unconditional Kill of Wall 1 Adversary `F4` -/

private theorem bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).primeFactorsList.length = ∑ i ∈ s, (f i).primeFactorsList.length := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, bigOmega_mul hfa hprod_ne0, ih hfs]

private theorem bigOmega_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    a.primeFactorsList.length ≤ b.primeFactorsList.length := by
  rcases hdvd with ⟨c, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [bigOmega_mul ha hc]
  omega

private theorem one_le_bigOmega_of_one_lt {x : ℕ} (hx : 1 < x) :
    1 ≤ x.primeFactorsList.length := by
  by_contra hlt
  have h0 : x.primeFactorsList.length = 0 := by omega
  have hnil : x.primeFactorsList = [] := List.eq_nil_of_length_eq_zero h0
  have hprod : x.primeFactorsList.prod = x := Nat.prod_primeFactorsList (by omega)
  rw [hnil, List.prod_nil] at hprod
  omega

private theorem bigOmega_prime_pow {r : ℕ} (hr : r.Prime) (e : ℕ) :
    (r ^ e).primeFactorsList.length = e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, bigOmega_mul (pow_ne_zero e hr.ne_zero) hr.ne_zero, ih,
      Nat.primeFactorsList_prime hr]
    simp

private theorem odd_of_mem_primeFactors_of_odd {n q : ℕ} (hodd : Odd n)
    (hq : q ∈ n.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  rcases Nat.even_or_odd q with hqev | hqod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hqev) hqdvd))
  · exact hqod

/-- **Universal $\ell$-Flux Inequality**:
for every odd perfect number `n`, odd prime `ℓ`, and `1 ≤ k`, setting
`D := {q ∈ n.primeFactors : ℓ^k ∣ v_q(n) + 1}` and `M := {r ∈ n.primeFactors : r % ℓ^k = 1}`,
`∑ q ∈ D, (v_ℓ(v_q(n) + 1) - k + 1) ≤ ∑ r ∈ M, v_r(n)` and `D.card ≤ ∑ r ∈ M, v_r(n)`. -/
theorem odd_perfect_universal_ell_flux {n ℓ k : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) :
    let D := n.primeFactors.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)
    let M := n.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)
    (∑ q ∈ D, ((n.factorization q + 1).factorization ℓ - k + 1) ≤
      ∑ r ∈ M, n.factorization r) ∧
    D.card ≤ ∑ r ∈ M, n.factorization r := by
  intro D M
  have hdvd := (odd_perfect_prime_pow_mass_transfer_dvd hperf hℓ hℓ_odd hk).1
  set X : ℕ :=
    ∏ q ∈ D, ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), psiPrimePow ℓ j q
  set Y : ℕ := ∏ r ∈ M, r ^ n.factorization r
  have hY_ne0 : Y ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero
  have hY_len : Y.primeFactorsList.length = ∑ r ∈ M, n.factorization r := by
    rw [bigOmega_finset_prod M _ (fun r hr ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact bigOmega_prime_pow (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) _
  have hpsi_gt1 : ∀ q ∈ D, ∀ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ),
      1 < psiPrimePow ℓ j q := by
    intro q hq j _
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    exact one_lt_psiPrimePow hℓ hℓ_odd (Nat.prime_of_mem_primeFactors hq_mem)
      (odd_of_mem_primeFactors_of_odd hodd hq_mem)
  have hX_len :
      X.primeFactorsList.length =
        ∑ q ∈ D, ∑ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ),
          (psiPrimePow ℓ j q).primeFactorsList.length := by
    rw [bigOmega_finset_prod D _ (fun q hq ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ by have := hpsi_gt1 q hq j hj; omega)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    exact bigOmega_finset_prod _ _ fun j hj ↦ by have := hpsi_gt1 q hq j hj; omega
  have hsum_le_X :
      ∑ q ∈ D, ((n.factorization q + 1).factorization ℓ - k + 1) ≤ X.primeFactorsList.length := by
    rw [hX_len]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hk_le : k ≤ (n.factorization q + 1).factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp (Finset.mem_filter.mp hq).2
    have hcard_eq : (n.factorization q + 1).factorization ℓ - k + 1 =
        ∑ _j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), 1 := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      omega
    rw [hcard_eq]
    exact Finset.sum_le_sum fun j hj ↦ one_le_bigOmega_of_one_lt (hpsi_gt1 q hq j hj)
  have hmain :
      ∑ q ∈ D, ((n.factorization q + 1).factorization ℓ - k + 1) ≤ ∑ r ∈ M, n.factorization r :=
    le_trans hsum_le_X (hY_len ▸ bigOmega_le_of_dvd hY_ne0 hdvd)
  refine ⟨hmain, ?_⟩
  have hcard_le : D.card ≤ ∑ q ∈ D, ((n.factorization q + 1).factorization ℓ - k + 1) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ ↦ by omega
  exact le_trans hcard_le hmain

private theorem params_factorization_structure {n : ℕ} (P : OddPerfectParams n) :
    0 < P.m ∧
    n.primeFactors = insert P.p P.m.primeFactors ∧
    P.p ∉ P.m.primeFactors ∧
    omega n = P.m.primeFactors.card + 1 ∧
    n.factorization P.p = P.α ∧
    (∀ q : ℕ, q ≠ P.p → n.factorization q = 2 * P.m.factorization q) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hα0 : P.α ≠ 0 := by have := P.hα4; omega
  have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.primeFactors_mul hpα0 hm20, Nat.primeFactors_prime_pow hα0 P.hp_prime,
      Nat.primeFactors_pow P.m (by decide), Finset.singleton_union]
  have hp_not_mem : P.p ∉ P.m.primeFactors := by
    intro hp_mem
    have hp_dvd_m : P.p ∣ P.m := Nat.dvd_of_mem_primeFactors hp_mem
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)
  have homega : omega n = P.m.primeFactors.card + 1 := by
    unfold omega
    rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
  have hfact_p : n.factorization P.p = P.α := by
    have h1 : n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p :=
      congrArg (fun x ↦ x.factorization P.p) P.hn_eq
    rw [h1, Nat.factorization_mul hpα0 hm20, add_apply, P.hp_prime.factorization_pow,
      Nat.factorization_pow]
    have hpm0 : P.m.factorization P.p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hdvd
      exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
    simp [hpm0]
  have hfact_ne : ∀ q : ℕ, q ≠ P.p → n.factorization q = 2 * P.m.factorization q := by
    intro q hqp
    have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
      congrArg (fun x ↦ x.factorization q) P.hn_eq
    rw [h1, Nat.factorization_mul hpα0 hm20, add_apply, P.hp_prime.factorization_pow,
      Nat.factorization_pow]
    simp [hqp.symm]
  exact ⟨hm_pos, hpf, hp_not_mem, homega, hfact_p, hfact_ne⟩

/-- **Bounded-exponent $\omega(n)$ upper bound from prime-power $\ell$-flux**:
if every `q ∈ P.m.primeFactors` has `v_q(n) ≤ E` and at most `k₀` primes in `P.m.primeFactors`
fail `ℓ ^ k ∣ v_q(n) + 1`, then:
1. If `P.p ≠ ℓ ∧ P.p % ℓ ^ k ≠ 1`: `omega n ≤ E * (E / k) + (E + 1) * k₀ + 1`;
2. If `P.p ≠ ℓ ∧ P.p % ℓ ^ k = 1`: `omega n ≤ P.α + E * (E / k) + (E + 1) * k₀ + 1`;
3. If `P.p = ℓ`: `omega n ≤ E * (P.α / k) + (E + 1) * k₀ + 1`. -/
theorem odd_perfect_omega_le_of_bounded_exp_and_ell_pow {n ℓ k E k₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E)
    (hk₀ : (P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1)).card ≤ k₀) :
    (P.p ≠ ℓ ∧ P.p % ℓ ^ k ≠ 1 → omega n ≤ E * (E / k) + (E + 1) * k₀ + 1) ∧
    (P.p ≠ ℓ ∧ P.p % ℓ ^ k = 1 → omega n ≤ P.α + E * (E / k) + (E + 1) * k₀ + 1) ∧
    (P.p = ℓ → omega n ≤ E * (P.α / k) + (E + 1) * k₀ + 1) := by
  obtain ⟨_, hpf, hp_not_mem, homega, hfact_p, _⟩ := params_factorization_structure P
  set D := n.primeFactors.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)
  set M := n.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)
  set B := D.filter (fun q ↦ q % ℓ = 1)
  set D_m := P.m.primeFactors.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)
  set U_m := P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1)
  set M_m := P.m.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)
  have hflux : D.card ≤ ∑ r ∈ M, n.factorization r :=
    (odd_perfect_universal_ell_flux hodd hperf hℓ hℓ_odd hk).2
  have hcap : k * B.card ≤ n.factorization ℓ :=
    (odd_perfect_ell_valuation_cap_multi_level hperf hℓ hℓ_odd hk).2
  have hB_le : B.card ≤ n.factorization ℓ / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k), mul_comm]
    exact hcap
  have hDm_le_D : D_m.card ≤ D.card := by
    refine Finset.card_le_card fun q hq ↦ ?_
    simp only [D_m, D, Finset.mem_filter] at hq ⊢
    exact ⟨by rw [hpf]; exact Finset.mem_insert_of_mem hq.1, hq.2⟩
  have hMm_card : M_m.card ≤ n.factorization ℓ / k + U_m.card := by
    have hsplit : (M_m.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)).card +
        (M_m.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1)).card = M_m.card :=
      Finset.card_filter_add_card_filter_not (s := M_m) (p := fun q ↦ ℓ ^ k ∣ n.factorization q + 1)
    have hsub1 : M_m.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1) ⊆ B := by
      intro q hq
      simp only [M_m, B, D, Finset.mem_filter] at hq ⊢
      have hmod1 : q % ℓ = 1 := by
        simpa [pow_one] using mod_pow_of_mod_pow_ge hℓ le_rfl hk hq.1.2
      exact ⟨⟨by rw [hpf]; exact Finset.mem_insert_of_mem hq.1.1, hq.2⟩, hmod1⟩
    have hsub2 : M_m.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1) ⊆ U_m := by
      intro q hq
      simp only [M_m, U_m, Finset.mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    have hc1 := le_trans (Finset.card_le_card hsub1) hB_le
    have hc2 := Finset.card_le_card hsub2
    omega
  have hsum_Mm : ∑ r ∈ M_m, n.factorization r ≤ E * (n.factorization ℓ / k) + E * U_m.card := by
    have h1 : ∑ r ∈ M_m, n.factorization r ≤ ∑ _r ∈ M_m, E :=
      Finset.sum_le_sum fun r hr ↦ hE r (Finset.mem_filter.mp hr).1
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
    calc
      ∑ r ∈ M_m, n.factorization r ≤ E * M_m.card := h1
      _ ≤ E * (n.factorization ℓ / k + U_m.card) := Nat.mul_le_mul_left E hMm_card
      _ = E * (n.factorization ℓ / k) + E * U_m.card := mul_add E _ _
  have hm_card : P.m.primeFactors.card = D_m.card + U_m.card :=
    (Finset.card_filter_add_card_filter_not (s := P.m.primeFactors)
      (p := fun q ↦ ℓ ^ k ∣ n.factorization q + 1)).symm
  have hM_eq_no_p : P.p % ℓ ^ k ≠ 1 → M = M_m := by
    intro hne
    ext r
    simp only [M, M_m, Finset.mem_filter, hpf, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hrm, hmod⟩
      · exact absurd hmod hne
      · exact ⟨hrm, hmod⟩
    · rintro ⟨hrm, hmod⟩
      exact ⟨Or.inr hrm, hmod⟩
  have hM_eq_with_p : P.p % ℓ ^ k = 1 → M = insert P.p M_m := by
    intro heq
    ext r
    simp only [M, M_m, Finset.mem_filter, hpf, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hrm, hmod⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hrm, hmod⟩
    · rintro (rfl | ⟨hrm, hmod⟩)
      · exact ⟨Or.inl rfl, heq⟩
      · exact ⟨Or.inr hrm, hmod⟩
  have hfact_ℓ_le_E : P.p ≠ ℓ → n.factorization ℓ ≤ E := by
    intro hpne
    by_cases hℓm : ℓ ∈ P.m.primeFactors
    · exact hE ℓ hℓm
    · have hℓn : ℓ ∉ n.primeFactors := by
        rw [hpf, Finset.mem_insert]
        rintro (h | h)
        · exact hpne h.symm
        · exact hℓm h
      have h0 : n.factorization ℓ = 0 := by
        by_contra hne
        exact hℓn (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      omega
  have hUk : (E + 1) * U_m.card ≤ (E + 1) * k₀ := Nat.mul_le_mul_left (E + 1) hk₀
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hpne, hpmod⟩
    have hM_sum : ∑ r ∈ M, n.factorization r = ∑ r ∈ M_m, n.factorization r := by
      rw [hM_eq_no_p hpmod]
    have hdiv_le : n.factorization ℓ / k ≤ E / k := Nat.div_le_div_right (hfact_ℓ_le_E hpne)
    have hEdiv : E * (n.factorization ℓ / k) ≤ E * (E / k) := Nat.mul_le_mul_left E hdiv_le
    have hDm_le : D_m.card ≤ E * (E / k) + E * U_m.card :=
      le_trans hDm_le_D (le_trans hflux (by rw [hM_sum]; exact le_trans hsum_Mm (by omega)))
    have hEu : E * U_m.card + U_m.card = (E + 1) * U_m.card := by ring
    omega
  · rintro ⟨hpne, hpmod⟩
    have hp_not_Mm : P.p ∉ M_m := fun h ↦ hp_not_mem (Finset.mem_filter.mp h).1
    have hM_sum : ∑ r ∈ M, n.factorization r = P.α + ∑ r ∈ M_m, n.factorization r := by
      rw [hM_eq_with_p hpmod, Finset.sum_insert hp_not_Mm, hfact_p]
    have hdiv_le : n.factorization ℓ / k ≤ E / k := Nat.div_le_div_right (hfact_ℓ_le_E hpne)
    have hEdiv : E * (n.factorization ℓ / k) ≤ E * (E / k) := Nat.mul_le_mul_left E hdiv_le
    have hDm_le : D_m.card ≤ P.α + E * (E / k) + E * U_m.card :=
      le_trans hDm_le_D (le_trans hflux (by rw [hM_sum]; exact le_trans (Nat.add_le_add_left hsum_Mm P.α) (by omega)))
    have hEu : E * U_m.card + U_m.card = (E + 1) * U_m.card := by ring
    omega
  · intro hp_eq
    have hpmod : P.p % ℓ ^ k ≠ 1 := by
      rw [hp_eq]
      intro hmod
      have h1 : ℓ % ℓ = 1 := by
        simpa [pow_one] using mod_pow_of_mod_pow_ge hℓ le_rfl hk hmod
      rw [Nat.mod_self] at h1
      omega
    have hM_sum : ∑ r ∈ M, n.factorization r = ∑ r ∈ M_m, n.factorization r := by
      rw [hM_eq_no_p hpmod]
    have hfact_ℓ : n.factorization ℓ = P.α := by rw [← hp_eq, hfact_p]
    have hDm_le : D_m.card ≤ E * (P.α / k) + E * U_m.card := by
      rw [← hfact_ℓ]
      exact le_trans hDm_le_D (le_trans hflux (hM_sum ▸ hsum_Mm))
    have hEu : E * U_m.card + U_m.card = (E + 1) * U_m.card := by ring
    omega

/-- **Unconditional Kill of Single-Exponent Wall 1 Adversary `F4` (`Q`-Regular OPNs)**:
if every `q ∈ P.m.primeFactors` has `v_q(n) = Q` and `ℓ ^ k ∣ Q + 1` (`ℓ` odd prime, `1 ≤ k`),
then:
1. `omega n ≤ max (P.α + Q * (Q / k) + 1) (Q * (P.α / k) + 1)`;
2. when `P.α = 1`, `omega n ≤ Q * (Q / k) + 2` and `omega n ≤ Q ^ 2 + 2`. -/
theorem odd_perfect_uniform_Q_regular_omega_le {n ℓ k Q : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hQ : ∀ q ∈ P.m.primeFactors, n.factorization q = Q)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) (hℓQ : ℓ ^ k ∣ Q + 1) :
    omega n ≤ max (P.α + Q * (Q / k) + 1) (Q * (P.α / k) + 1) ∧
    (P.α = 1 → omega n ≤ Q * (Q / k) + 2 ∧ omega n ≤ Q ^ 2 + 2) := by
  have hk₀ : (P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1)).card ≤ 0 := by
    have hempty : P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hndvd
      exact hndvd (by rw [hQ q hq]; exact hℓQ)
    rw [hempty, Finset.card_empty]
  have hcases := odd_perfect_omega_le_of_bounded_exp_and_ell_pow hodd hperf P hℓ hℓ_odd hk
    (fun q hq ↦ le_of_eq (hQ q hq)) hk₀
  have hmax : omega n ≤ max (P.α + Q * (Q / k) + 1) (Q * (P.α / k) + 1) := by
    by_cases hpℓ : P.p = ℓ
    · have h3 := hcases.2.2 hpℓ
      simp only [mul_zero, add_zero] at h3
      exact le_trans h3 (le_max_right _ _)
    · by_cases hmod : P.p % ℓ ^ k = 1
      · have h2 := hcases.2.1 ⟨hpℓ, hmod⟩
        simp only [mul_zero, add_zero] at h2
        exact le_trans h2 (le_max_left _ _)
      · have h1 := hcases.1 ⟨hpℓ, hmod⟩
        simp only [mul_zero, add_zero] at h1
        exact le_trans (by omega : omega n ≤ P.α + Q * (Q / k) + 1) (le_max_left _ _)
  refine ⟨hmax, fun hα1 ↦ ?_⟩
  rw [hα1] at hmax
  have h1 : omega n ≤ Q * (Q / k) + 2 := by
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.div_one] at hmax ⊢
      have hQ_le_sq : Q ≤ Q * Q := by
        cases Q with
        | zero => omega
        | succ m => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      have hle : max (1 + Q * Q + 1) (Q * 1 + 1) ≤ Q * Q + 2 := by
        apply max_le <;> omega
      exact le_trans hmax hle
    · have hk2 : 2 ≤ k := by omega
      have hdiv0 : 1 / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0, mul_zero, zero_add] at hmax
      have hle : max (1 + Q * (Q / k) + 1) 1 ≤ Q * (Q / k) + 2 := by
        apply max_le <;> omega
      exact le_trans hmax hle
  have h2 : omega n ≤ Q ^ 2 + 2 := by
    have hdiv : Q / k ≤ Q := Nat.div_le_self Q k
    have hmul : Q * (Q / k) ≤ Q * Q := Nat.mul_le_mul_left Q hdiv
    rw [sq]
    omega
  exact ⟨h1, h2⟩

/-! ### Block 4 — Universal Prime-Power-Shifted Euler Congruence & Exact $\ell$-Valuation Identity -/

/-- **Universal Prime-Power-Shifted Euler Congruence & Exact $\ell$-Valuation Identity (Theorem A2)**:
if every `q ∈ P.m.primeFactors` satisfies `v_q(n) + 1 = ℓ ^ k_q` (`1 ≤ k_q`, `ℓ` odd prime), then:
1. `P.p = ℓ ∨ P.p % ℓ = 1` (hence `ℓ % 4 = 3 → P.p % (4 * ℓ) = 1`);
2. If `P.p % ℓ = 1`, setting `A_ℓ := {q ∈ P.m.primeFactors : q % ℓ ≠ 1}` and
   `B_ℓ := {q ∈ P.m.primeFactors : q % ℓ = 1}`:
   - `(∏ q ∈ A_ℓ.erase ℓ, q ^ v_q(n)) ∣ (σ 1 (P.p ^ P.α) / 2)`;
   - `∏ q ∈ A_ℓ.erase ℓ, q ^ v_q(n) < P.p ^ P.α`;
   - Exact identity `v_ℓ(n) = v_ℓ(P.α + 1) + ∑ r ∈ B_ℓ, v_ℓ(v_r(n) + 1)`. -/
theorem odd_perfect_all_prime_pow_shifted_euler_mod {n ℓ : ℕ} (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hpow : ∀ q ∈ P.m.primeFactors, ∃ k_q : ℕ, 1 ≤ k_q ∧ n.factorization q + 1 = ℓ ^ k_q) :
    let A_ℓ := P.m.primeFactors.filter (fun q ↦ q % ℓ ≠ 1)
    let B_ℓ := P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)
    (P.p = ℓ ∨ P.p % ℓ = 1) ∧
    (ℓ % 4 = 3 → P.p % (4 * ℓ) = 1) ∧
    (P.p % ℓ = 1 →
      (∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q) ∣ (σ 1 (P.p ^ P.α) / 2) ∧
      (∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q) < P.p ^ P.α ∧
      n.factorization ℓ =
        (P.α + 1).factorization ℓ + ∑ r ∈ B_ℓ, (n.factorization r + 1).factorization ℓ) := by
  intro A_ℓ B_ℓ
  obtain ⟨hm_pos, hpf, hp_not_mem, _, _, hfact_ne⟩ := params_factorization_structure P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hn_pos : 0 < n := by
    rw [P.hn_eq]
    exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_ne : q ≠ P.p := fun h ↦ hp_not_mem (h ▸ hq)
    have hfm : (P.m ^ 2).factorization q = n.factorization q := by
      rw [hfact_ne q hq_ne, Nat.factorization_pow]
      simp
    rw [hfm]
  have hσq_eq_prod : ∀ q ∈ P.m.primeFactors,
      σ 1 (q ^ n.factorization q) =
        ∏ j ∈ Finset.Icc 1 ((n.factorization q + 1).factorization ℓ), phiPrimePow ℓ j q := by
    intro q hq
    obtain ⟨k_q, _, hk_eq⟩ := hpow q hq
    have hfk : (n.factorization q + 1).factorization ℓ = k_q := by
      rw [hk_eq, hℓ.factorization_pow]
      simp
    rw [hfk, sigma_one_prime_pow (Nat.prime_of_mem_primeFactors hq), hk_eq,
      prod_phiPrimePow_Icc_one]
  have hprime_dvd_σm : ∀ r : ℕ, r.Prime → r ∣ σ 1 (P.m ^ 2) → r = ℓ ∨ r % ℓ = 1 := by
    intro r hr hr_dvd
    rw [hσm_prod] at hr_dvd
    obtain ⟨q, hq_mem, hr_dvd_q⟩ := prime_dvd_finset_prod_exists P.m.primeFactors _ hr hr_dvd
    rw [hσq_eq_prod q hq_mem] at hr_dvd_q
    obtain ⟨j, hj_mem, hr_dvd_j⟩ := prime_dvd_finset_prod_exists _ _ hr hr_dvd_q
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
    rw [phiPrimePow_eq_mul_psiPrimePow hℓ] at hr_dvd_j
    rcases hr.dvd_mul.mp hr_dvd_j with hr_left | hr_psi
    · split_ifs at hr_left with hqmod
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hr_left)
      · exact absurd hr_left hr.not_dvd_one
    · right
      have hmod_j := (prime_dvd_psiPrimePow_mod_eq_one hℓ hℓ_odd hj1 hr hr_psi).2
      simpa [pow_one] using mod_pow_of_mod_pow_ge hℓ le_rfl hj1 hmod_j
  have hp_dvd_σm : P.p ∣ σ 1 (P.m ^ 2) := by
    rw [P.hsigma_m]
    have hα_ne0 : P.α ≠ 0 := by have := P.hα4; omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self P.p hα_ne0) _) _
  have hp_dich : P.p = ℓ ∨ P.p % ℓ = 1 := hprime_dvd_σm P.p P.hp_prime hp_dvd_σm
  have hp_mod4ℓ : ℓ % 4 = 3 → P.p % (4 * ℓ) = 1 := by
    intro hℓ4
    have hp_ne_ℓ : P.p ≠ ℓ := by have := P.hp4; omega
    have hp_mod_ℓ : P.p % ℓ = 1 := hp_dich.resolve_left hp_ne_ℓ
    have h4_dvd : 4 ∣ P.p - 1 := by have := P.hp4; omega
    have hℓ_dvd : ℓ ∣ P.p - 1 := by
      have hp1 : 1 ≤ P.p := P.hp_prime.one_le
      have hdiv := Nat.div_add_mod P.p ℓ
      exact ⟨P.p / ℓ, by omega⟩
    have hcop4ℓ : Nat.Coprime 4 ℓ := by
      have hℓ_ne2 : ℓ ≠ 2 := by omega
      have h2ℓ : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ).mpr hℓ_ne2.symm
      simpa using h2ℓ.pow_left 2
    have h4ℓ_dvd : 4 * ℓ ∣ P.p - 1 := hcop4ℓ.mul_dvd_of_dvd_of_dvd h4_dvd hℓ_dvd
    rcases h4ℓ_dvd with ⟨w, hw⟩
    have h4ℓ_gt1 : 1 < 4 * ℓ := by have := hℓ.two_le; omega
    have hp_eq : P.p = 4 * ℓ * w + 1 := by have := P.hp_prime.one_le; omega
    rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h4ℓ_gt1]
  refine ⟨hp_dich, hp_mod4ℓ, fun hp_mod_ℓ ↦ ?_⟩
  have hn_split : n = (σ 1 (P.p ^ P.α) / 2) * σ 1 (P.m ^ 2) := by
    have hdiv2 : σ 1 (P.p ^ P.α) / 2 = P.s * P.v ^ 2 := by
      rw [P.hsigma_p]
      have : 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv2, P.hsigma_m]
    conv_lhs => rw [P.hn_eq]
    ring
  have hA_sub : A_ℓ.erase ℓ ⊆ n.primeFactors := by
    intro q hq
    rw [hpf]
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1
  have hA_dvd_n : (∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q) ∣ n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hA_sub
  have hcop_A : Nat.Coprime (∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q) (σ 1 (P.m ^ 2)) := by
    refine Nat.coprime_of_dvd fun r hr hrA hrσ ↦ ?_
    obtain ⟨q, hq_mem, hr_dvd_q⟩ := prime_dvd_finset_prod_exists _ _ hr hrA
    have hq_ne_ℓ : q ≠ ℓ := (Finset.mem_erase.mp hq_mem).1
    have hq_filt := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq_mem)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_filt.1
    have hreq : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr hq_prime).mp (hr.dvd_of_dvd_pow hr_dvd_q)
    rw [hreq] at hrσ
    rcases hprime_dvd_σm q hq_prime hrσ with hqℓ | hq1
    · exact hq_ne_ℓ hqℓ
    · exact hq_filt.2 hq1
  have hA_dvd_half : (∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q) ∣ (σ 1 (P.p ^ P.α) / 2) := by
    have hA_dvd_mul :
        (∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q) ∣ (σ 1 (P.p ^ P.α) / 2) * σ 1 (P.m ^ 2) :=
      hn_split ▸ hA_dvd_n
    exact hcop_A.dvd_of_dvd_mul_right hA_dvd_mul
  have hhalf_pos : 0 < σ 1 (P.p ^ P.α) / 2 := by
    rw [P.hsigma_p]
    have : 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
    exact Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hA_lt : (∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q) < P.p ^ P.α := by
    have hle : ∏ q ∈ A_ℓ.erase ℓ, q ^ n.factorization q ≤ σ 1 (P.p ^ P.α) / 2 :=
      Nat.le_of_dvd hhalf_pos hA_dvd_half
    have hab := (odd_perfect_abundancy_bounds P).1
    have hhalf_lt : σ 1 (P.p ^ P.α) / 2 < P.p ^ P.α := by omega
    exact lt_of_le_of_lt hle hhalf_lt
  have h2n_eq : 2 * n = σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by
    rw [P.hsigma_p, P.hsigma_m]
    conv_lhs => rw [P.hn_eq]
    ring
  have hσp_ne0 : σ 1 (P.p ^ P.α) ≠ 0 := by
    rw [P.hsigma_p]
    exact (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2)).ne'
  have hσm_ne0 : σ 1 (P.m ^ 2) ≠ 0 := by
    rw [P.hsigma_m]
    exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos)
      (pow_pos P.hu_pos 2)).ne'
  have h2_fact : (2 : ℕ).factorization ℓ = 0 := by
    have hndvd : ¬ (ℓ ∣ 2) := fun hd ↦ by
      have hle := Nat.le_of_dvd (by decide) hd
      have := hℓ.two_le
      have := Nat.odd_iff.mp hℓ_odd
      omega
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  have hn_fact_eq : n.factorization ℓ =
      (σ 1 (P.p ^ P.α)).factorization ℓ + (σ 1 (P.m ^ 2)).factorization ℓ := by
    have h1 : (2 * n).factorization ℓ = n.factorization ℓ := by
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply, h2_fact, zero_add]
    rw [← h1, h2n_eq, Nat.factorization_mul hσp_ne0 hσm_ne0, add_apply]
  have hσp_fact : (σ 1 (P.p ^ P.α)).factorization ℓ = (P.α + 1).factorization ℓ := by
    rw [sigma_one_prime_pow P.hp_prime]
    exact factorization_geom_sum_ell_of_mod_one hℓ hℓ_odd hp_mod_ℓ
  have hσm_fact : (σ 1 (P.m ^ 2)).factorization ℓ =
      ∑ r ∈ B_ℓ, (n.factorization r + 1).factorization ℓ := by
    rw [hσm_prod, Nat.factorization_prod_apply (fun q hq ↦ by
      rw [hσq_eq_prod q hq]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (phiPrimePow_pos hℓ.pos).ne')]
    have hterm : ∀ q ∈ P.m.primeFactors,
        (σ 1 (q ^ n.factorization q)).factorization ℓ =
          if q % ℓ = 1 then (n.factorization q + 1).factorization ℓ else 0 := by
      intro q hq
      rw [hσq_eq_prod q hq,
        Nat.factorization_prod_apply (fun j _ ↦ (phiPrimePow_pos hℓ.pos).ne')]
      have hcongr :
          ∑ j ∈ Finset.Icc 1 ((n.factorization q + 1).factorization ℓ),
            (phiPrimePow ℓ j q).factorization ℓ =
          ∑ _j ∈ Finset.Icc 1 ((n.factorization q + 1).factorization ℓ),
            (if q % ℓ = 1 then 1 else 0) :=
        Finset.sum_congr rfl fun j _ ↦ factorization_phiPrimePow_ell hℓ hℓ_odd
      rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      split_ifs
      · omega
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  exact ⟨hA_dvd_half, hA_lt, by rw [hn_fact_eq, hσp_fact, hσm_fact]⟩

/-- **Unconditional Uniform Prime-Power Exponent `α ≠ 1` Criterion**:
if `ℓ.Prime`, `ℓ % 4 = 3`, `1 ≤ k`, every `q ∈ P.m.primeFactors` satisfies `v_q(n) + 1 = ℓ ^ k`,
and `¬ (k ∣ ℓ ^ k - 1)`, then unconditionally `ℓ ∣ n`, `ℓ ∣ (P.α + 1)`, and `P.α ≠ 1`. -/
theorem odd_perfect_all_prime_pow_uniform_alpha_ne_one {n ℓ k : ℕ} (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 3) (hk : 1 ≤ k)
    (hunif : ∀ q ∈ P.m.primeFactors, n.factorization q + 1 = ℓ ^ k)
    (hndvd : ¬ (k ∣ ℓ ^ k - 1)) :
    ℓ ∣ n ∧ ℓ ∣ (P.α + 1) ∧ P.α ≠ 1 := by
  have hℓ_odd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hpow : ∀ q ∈ P.m.primeFactors, ∃ k_q : ℕ, 1 ≤ k_q ∧ n.factorization q + 1 = ℓ ^ k_q :=
    fun q hq ↦ ⟨k, hk, hunif q hq⟩
  have hmain := odd_perfect_all_prime_pow_shifted_euler_mod P hℓ hℓ_odd hpow
  have hp_ne_ℓ : P.p ≠ ℓ := by have := P.hp4; omega
  have hp_mod_ℓ : P.p % ℓ = 1 := hmain.1.resolve_left hp_ne_ℓ
  obtain ⟨hA_dvd, _, hval_id⟩ := hmain.2.2 hp_mod_ℓ
  obtain ⟨hm_pos, hpf, hp_not_mem, _, _, hfact_ne⟩ := params_factorization_structure P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  set B_ℓ := P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)
  have hsum_B : ∑ r ∈ B_ℓ, (n.factorization r + 1).factorization ℓ = k * B_ℓ.card := by
    have hcongr : ∑ r ∈ B_ℓ, (n.factorization r + 1).factorization ℓ = ∑ _r ∈ B_ℓ, k := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hunif r (Finset.mem_filter.mp hr).1, hℓ.factorization_pow]
      simp
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_B] at hval_id
  have hℓ_dvd_n : ℓ ∣ n := by
    by_contra hℓ_ndvd
    have hfact0 : n.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hℓ_ndvd
    rw [hfact0] at hval_id
    have hB0 : B_ℓ.card = 0 := by
      have hmul0 : k * B_ℓ.card = 0 := by omega
      exact (Nat.mul_eq_zero.mp hmul0).resolve_left (by omega)
    have hB_empty : B_ℓ = ∅ := Finset.card_eq_zero.mp hB0
    have hℓ_not_m : ℓ ∉ P.m.primeFactors := fun h ↦ hℓ_ndvd (by
      rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h) (by decide)) _)
    have hA_eq_m : (P.m.primeFactors.filter (fun q ↦ q % ℓ ≠ 1)).erase ℓ = P.m.primeFactors := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · exact fun h ↦ h.2.1
      · intro hqm
        refine ⟨fun hqℓ ↦ hℓ_not_m (hqℓ ▸ hqm), hqm, fun hmod ↦ ?_⟩
        have hmemB : q ∈ B_ℓ := Finset.mem_filter.mpr ⟨hqm, hmod⟩
        rw [hB_empty] at hmemB
        exact Finset.notMem_empty q hmemB
    rw [hA_eq_m] at hA_dvd
    have hprod_m2 : ∏ q ∈ P.m.primeFactors, q ^ n.factorization q = P.m ^ 2 := by
      have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm20]
      rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide)]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq_ne : q ≠ P.p := fun h ↦ hp_not_mem (h ▸ hq)
      rw [hfact_ne q hq_ne, Nat.factorization_pow]
      simp
    have hhalf_eq : σ 1 (P.p ^ P.α) / 2 = P.s * P.v ^ 2 := by
      rw [P.hsigma_p]
      have : 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hprod_m2, hhalf_eq] at hA_dvd
    have hm2_fac : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by
      dsimp only [OddPerfectParams.m]
      ring
    rw [hm2_fac] at hA_dvd
    have hsv_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
    have hsu_dvd1 : P.s * P.u ^ 2 ∣ 1 := by
      have h1 : (P.s * P.v ^ 2) * (P.s * P.u ^ 2) ∣ (P.s * P.v ^ 2) * 1 := by
        simpa using hA_dvd
      exact (Nat.mul_dvd_mul_iff_left hsv_pos).mp h1
    have hsu_eq1 : P.s * P.u ^ 2 = 1 := Nat.eq_one_of_dvd_one hsu_dvd1
    have hs1 : P.s = 1 := Nat.eq_one_of_mul_eq_one_right hsu_eq1
    have hu1 : P.u = 1 := by
      have hu2 : P.u ^ 2 = 1 := Nat.eq_one_of_mul_eq_one_left hsu_eq1
      rw [sq] at hu2
      exact Nat.eq_one_of_mul_eq_one_right hu2
    have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hα_cases with hα1 | hα5
    · have hσm_eq_p : σ 1 (P.m ^ 2) = P.p := by
        rw [P.hsigma_m, hα1, hs1, hu1]
        ring
      have hpm_eq : P.m = P.v := by
        dsimp only [OddPerfectParams.m]
        rw [hs1, hu1]
        ring
      have hp1_eq : P.p + 1 = 2 * P.m ^ 2 := by
        have hσp1 : σ 1 (P.p ^ 1) = P.p + 1 := by
          rw [sigma_one_prime_pow P.hp_prime]
          simp [Finset.sum_range_succ, add_comm]
        have := P.hsigma_p
        rw [hα1, hσp1, hs1, ← hpm_eq] at this
        omega
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      have hm_gt1 : 1 < P.m := by
        by_contra hle
        have hm1 : P.m = 1 := by omega
        rw [hm1] at hp1_eq
        omega
      have hm_odd : Odd P.m := by
        have hp4 := P.hp4
        have hm2_odd : P.m ^ 2 % 2 = 1 := by omega
        rcases Nat.even_or_odd P.m with ⟨t, ht⟩ | hod
        · have : P.m ^ 2 % 2 = 0 := by rw [ht]; ring_nf; omega
          omega
        · exact hod
      obtain ⟨q, hq_mem⟩ := Nat.nonempty_primeFactors.mpr hm_gt1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_odd : Odd q := odd_of_mem_primeFactors_of_odd hm_odd hq_mem
      have hq3 : 3 ≤ q := by
        have := hq_prime.two_le
        have := Nat.odd_iff.mp hq_odd
        omega
      have hσm_prod' : σ 1 (P.m ^ 2) =
          ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
        rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm0),
          Nat.primeFactors_pow P.m (by decide)]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Nat.factorization_pow]
        simp
      have hσr_gt1 : ∀ r ∈ P.m.primeFactors, 1 < σ 1 (r ^ (2 * P.m.factorization r)) := by
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hre_pos : 1 ≤ P.m.factorization r := by
          have hne : P.m.factorization r ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization]
            exact hr
          omega
        rw [sigma_one_prime_pow hr_prime]
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * P.m.factorization r + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          omega
        have hsum_pair : ∑ i ∈ ({0, 1} : Finset ℕ), r ^ i = 1 + r := by
          rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one]
        have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ r ^ i) hsub
        rw [hsum_pair] at hle
        have := hr_prime.two_le
        omega
      have hpf_m_eq : P.m.primeFactors = {q} := by
        ext r
        simp only [Finset.mem_singleton]
        constructor
        · intro hr_mem
          by_contra hr_ne_q
          have hpair_sub : ({q, r} : Finset ℕ) ⊆ P.m.primeFactors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hmul_dvd : σ 1 (q ^ (2 * P.m.factorization q)) *
              σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.p := by
            have hpair :
                ∏ x ∈ ({q, r} : Finset ℕ), σ 1 (x ^ (2 * P.m.factorization x)) =
                  σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 (r ^ (2 * P.m.factorization r)) :=
              Finset.prod_pair (Ne.symm hr_ne_q)
            rw [← hσm_eq_p, hσm_prod', ← hpair]
            exact Finset.prod_dvd_prod_of_subset _ _ _ hpair_sub
          have hq_dvd_p : σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p :=
            dvd_trans (dvd_mul_right _ _) hmul_dvd
          have hr_dvd_p : σ 1 (r ^ (2 * P.m.factorization r)) ∣ P.p :=
            dvd_trans (dvd_mul_left _ _) hmul_dvd
          have hq_eq_p : σ 1 (q ^ (2 * P.m.factorization q)) = P.p :=
            (P.hp_prime.eq_one_or_self_of_dvd _ hq_dvd_p).resolve_left
              (by have := hσr_gt1 q hq_mem; omega)
          have hr_eq_p : σ 1 (r ^ (2 * P.m.factorization r)) = P.p :=
            (P.hp_prime.eq_one_or_self_of_dvd _ hr_dvd_p).resolve_left
              (by have := hσr_gt1 r hr_mem; omega)
          rw [hq_eq_p, hr_eq_p] at hmul_dvd
          have hle := Nat.le_of_dvd P.hp_prime.pos hmul_dvd
          nlinarith
        · rintro rfl
          exact hq_mem
      have hm2_eq_qpow : P.m ^ 2 = q ^ (2 * P.m.factorization q) := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 hm0)]
        rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide),
          hpf_m_eq, Finset.prod_singleton, Nat.factorization_pow]
        simp
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq_prime (2 * P.m.factorization q)
      rw [pow_succ' q (2 * P.m.factorization q), ← hm2_eq_qpow] at hgeom
      have hlt_q : (q - 1) * σ 1 (P.m ^ 2) < q * P.m ^ 2 := by omega
      have h23 : 2 * q ≤ 3 * (q - 1) := by omega
      have hmul_lt : (q - 1) * (2 * σ 1 (P.m ^ 2)) < (q - 1) * (3 * P.m ^ 2) := by
        calc
          (q - 1) * (2 * σ 1 (P.m ^ 2)) = 2 * ((q - 1) * σ 1 (P.m ^ 2)) := by ring
          _ < 2 * (q * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt_q (by decide)
          _ = (2 * q) * P.m ^ 2 := by ring
          _ ≤ (3 * (q - 1)) * P.m ^ 2 := Nat.mul_le_mul_right _ h23
          _ = (q - 1) * (3 * P.m ^ 2) := by ring
      have h2σ_lt : 2 * σ 1 (P.m ^ 2) < 3 * P.m ^ 2 :=
        lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)
      rw [hσm_eq_p] at h2σ_lt
      have hm2_ge4 : 4 ≤ P.m ^ 2 := by
        have h2m : 2 ≤ P.m := by omega
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ P.m ^ 2 := Nat.pow_le_pow_left h2m 2
      omega
    · exact no_odd_perfect_alpha_ge_five_squarefree_one n P hα5 hs1
  have hℓ_mem_m : ℓ ∈ P.m.primeFactors := by
    have hn_pos : 0 < n := by
      rw [P.hn_eq]
      exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)
    have hℓ_mem_n : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_dvd_n, hn_pos.ne'⟩
    rw [hpf, Finset.mem_insert] at hℓ_mem_n
    exact hℓ_mem_n.resolve_left (Ne.symm hp_ne_ℓ)
  have hfact_ℓ : n.factorization ℓ = ℓ ^ k - 1 := by
    have := hunif ℓ hℓ_mem_m
    omega
  rw [hfact_ℓ] at hval_id
  have hℓ_dvd_α1 : ℓ ∣ P.α + 1 := by
    by_contra hnot
    have h0 : (P.α + 1).factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
    rw [h0, zero_add] at hval_id
    exact hndvd ⟨B_ℓ.card, hval_id⟩
  have hα_ne1 : P.α ≠ 1 := by
    intro hα1
    rw [hα1] at hℓ_dvd_α1
    have hle := Nat.le_of_dvd (by decide) hℓ_dvd_α1
    omega
  exact ⟨hℓ_dvd_n, hℓ_dvd_α1, hα_ne1⟩

/-! ### Block 5 — Unique-Leaked-Prime Law (`α = 1`) & Coprime 1-Spoof `ω`-Lower Bound -/

/-- Prime divisors of `σ 1 (m ^ 2)` that do not divide `m` ("leaked primes" of the odd square `m ^ 2`). -/
@[expose] def leakedPrimes (m : ℕ) : Finset ℕ :=
  (σ 1 (m ^ 2)).primeFactors.filter (fun r ↦ ¬ r ∣ m)

private theorem odd_sigma_one_sq_of_odd {m : ℕ} (hm : Odd m) : Odd (σ 1 (m ^ 2)) := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨t, rfl⟩; omega
  have hm20 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow m (by decide)]
  refine Finset.prod_induction (p := fun x ↦ Odd x) _ (fun _ _ ha hb ↦ ha.mul hb) odd_one ?_
  intro q hq
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_mem_primeFactors_of_odd hm hq
  rw [Nat.factorization_pow]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sigma_one_prime_pow hq_pr]
  set e := m.factorization q
  induction e with
  | zero => simp
  | succ e ih =>
    have h2 : 2 * (e + 1) + 1 = (2 * e + 1) + 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hq1 : Odd (q ^ (2 * e + 1)) := hq_odd.pow
    have hq2 : Odd (q ^ (2 * e + 1 + 1)) := hq_odd.pow
    have hev : Even (q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1)) := hq1.add_odd hq2
    exact ih.add_even hev

private theorem sigma_one_pos_of_pos_ppcc {k : ℕ} (hk : 0 < k) : 0 < σ 1 k := by
  rw [sigma_one_apply]
  exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩⟩

private theorem coprime_succ_self_ppcc (c : ℕ) : Nat.Coprime (c + 1) c := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  have hd1 : Nat.gcd (c + 1) c ∣ c + 1 := Nat.gcd_dvd_left (c + 1) c
  have hd2 : Nat.gcd (c + 1) c ∣ c := Nat.gcd_dvd_right (c + 1) c
  have hsub := Nat.dvd_sub hd1 hd2
  rwa [Nat.add_sub_cancel_left] at hsub

/-- **Coprime 1-Spoof Leaked-Prime Lower Bound**:
For any odd `m ≥ 1` and coprime `c ≥ 1` realizing the exact 1-spoof equation
`c * (2 * m ^ 2 - σ 1 (m ^ 2)) = σ 1 (m ^ 2)` (`σ 1 (m ^ 2) < 2 * m ^ 2`),
every leaked prime `r ∈ leakedPrimes m` divides `c` (so `(leakedPrimes m).card ≤ c.primeFactors.card`),
`c` is odd, `(c + 1) ∣ 2 * m ^ 2`, and if `c % 4 = 1` then `(c + 1) / 2 ∣ m ^ 2`. -/
theorem coprime_one_spoof_leakedPrimes_subset {m c : ℕ}
    (hm_odd : Odd m) (hc_pos : 0 < c) (_hcop : Nat.Coprime c m)
    (hlt : σ 1 (m ^ 2) < 2 * m ^ 2) (hspoof : c * (2 * m ^ 2 - σ 1 (m ^ 2)) = σ 1 (m ^ 2)) :
    leakedPrimes m ⊆ c.primeFactors ∧
    (leakedPrimes m).card ≤ c.primeFactors.card ∧
    Odd c ∧
    (c + 1) ∣ 2 * m ^ 2 ∧
    (c % 4 = 1 → (c + 1) / 2 ∣ m ^ 2) := by
  have hm_pos : 0 < m := by rcases hm_odd with ⟨t, rfl⟩; omega
  have hσ_odd : Odd (σ 1 (m ^ 2)) := odd_sigma_one_sq_of_odd hm_odd
  have hbal : (c + 1) * σ 1 (m ^ 2) = c * (2 * m ^ 2) := by
    have hmul : c * (2 * m ^ 2) - c * σ 1 (m ^ 2) = σ 1 (m ^ 2) := by
      rwa [Nat.mul_sub_left_distrib] at hspoof
    have hle : c * σ 1 (m ^ 2) ≤ c * (2 * m ^ 2) := Nat.mul_le_mul_left c (le_of_lt hlt)
    have hadd : (c + 1) * σ 1 (m ^ 2) = c * σ 1 (m ^ 2) + σ 1 (m ^ 2) := by ring
    omega
  have hsub : leakedPrimes m ⊆ c.primeFactors := by
    intro r hr
    simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hr
    rcases hr with ⟨⟨hr_pr, hr_dvd_σ, _⟩, hr_ndvd_m⟩
    have hr_dvd_prod : r ∣ c * (2 * m ^ 2) := by
      rw [← hbal]
      exact dvd_mul_of_dvd_right hr_dvd_σ (c + 1)
    have hr_ne2 : r ≠ 2 := by
      intro h2
      rw [h2] at hr_dvd_σ
      exact (Nat.not_even_iff_odd.mpr hσ_odd) (even_iff_two_dvd.mpr hr_dvd_σ)
    have hr_ndvd_2 : ¬ (r ∣ 2) := fun h ↦
      hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp h)
    have hr_ndvd_m2 : ¬ (r ∣ m ^ 2) := fun h ↦ hr_ndvd_m (hr_pr.dvd_of_dvd_pow h)
    have hr_dvd_c : r ∣ c := by
      rcases hr_pr.dvd_mul.mp hr_dvd_prod with hc | h2m2
      · exact hc
      · rcases hr_pr.dvd_mul.mp h2m2 with h2 | hm2
        · exact absurd h2 hr_ndvd_2
        · exact absurd hm2 hr_ndvd_m2
    exact Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_c, hc_pos.ne'⟩
  have hodd_c : Odd c := by
    by_contra hnot
    have hev : Even c := Nat.not_odd_iff_even.mp hnot
    have h2c : 2 ∣ c := even_iff_two_dvd.mp hev
    have h2σ : 2 ∣ σ 1 (m ^ 2) := by
      rw [← hspoof]
      exact dvd_mul_of_dvd_left h2c _
    exact (Nat.not_even_iff_odd.mpr hσ_odd) (even_iff_two_dvd.mpr h2σ)
  have hc1_dvd : (c + 1) ∣ 2 * m ^ 2 := by
    have hd : (c + 1) ∣ c * (2 * m ^ 2) := ⟨σ 1 (m ^ 2), hbal.symm⟩
    exact (coprime_succ_self_ppcc c).dvd_of_dvd_mul_left hd
  have hc4_dvd : c % 4 = 1 → (c + 1) / 2 ∣ m ^ 2 := by
    intro hc4
    have h2k : c + 1 = 2 * ((c + 1) / 2) := by omega
    rw [h2k] at hc1_dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hc1_dvd
  exact ⟨hsub, Finset.card_le_card hsub, hodd_c, hc1_dvd, hc4_dvd⟩

/-- **Unique-Leaked-Prime Law for `α = 1` Odd Perfect Numbers**:
Every odd perfect number `n = p * m ^ 2` (`α = 1`) has:
1. `leakedPrimes P.m = {P.p}` (hence `(leakedPrimes P.m).card = 1`),
2. `(P.p + 1) / 2 ∣ P.m ^ 2`,
3. Sharp abundancy window `5 * P.m ^ 2 ≤ 3 * σ 1 (P.m ^ 2)` and `σ 1 (P.m ^ 2) < 2 * P.m ^ 2`. -/
theorem odd_perfect_alpha_one_unique_leaked_prime {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    leakedPrimes P.m = {P.p} ∧
    (leakedPrimes P.m).card = 1 ∧
    (P.p + 1) / 2 ∣ P.m ^ 2 ∧
    5 * P.m ^ 2 ≤ 3 * σ 1 (P.m ^ 2) ∧
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  obtain ⟨hm_pos, _, hp_not_mem, _, _, _⟩ := params_factorization_structure P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := sigma_one_pos_of_pos_ppcc (pow_pos hm_pos 2)
  have hσm_eq : σ 1 (P.m ^ 2) = P.p * (P.s * P.u ^ 2) := by
    rw [P.hsigma_m, hα1, pow_one, mul_assoc]
  have hp_ndvd_m : ¬ (P.p ∣ P.m) := fun h ↦
    hp_not_mem (Nat.mem_primeFactors.mpr ⟨P.hp_prime, h, hm0⟩)
  have hleak_eq : leakedPrimes P.m = {P.p} := by
    ext r
    simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hr_pr, hr_dvd_σ, _⟩, hr_ndvd_m⟩
      rw [hσm_eq] at hr_dvd_σ
      rcases hr_pr.dvd_mul.mp hr_dvd_σ with hr_p | hr_su2
      · exact (Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hr_p
      · exfalso
        have hsu2_dvd_m2 : P.s * P.u ^ 2 ∣ P.m ^ 2 := by
          refine ⟨P.s * P.v ^ 2, ?_⟩
          dsimp only [OddPerfectParams.m]
          ring
        exact hr_ndvd_m (hr_pr.dvd_of_dvd_pow (dvd_trans hr_su2 hsu2_dvd_m2))
    · rintro rfl
      exact ⟨⟨P.hp_prime, ⟨P.s * P.u ^ 2, hσm_eq⟩, hσm_pos.ne'⟩, hp_ndvd_m⟩
  have hhalf_dvd : (P.p + 1) / 2 ∣ P.m ^ 2 := by
    have hσp1 : σ 1 (P.p ^ 1) = P.p + 1 := by
      rw [sigma_one_prime_pow P.hp_prime]
      simp [Finset.sum_range_succ, add_comm]
    have hsp : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
      have := P.hsigma_p
      rw [hα1, hσp1] at this
      linarith
    have hdiv : (P.p + 1) / 2 = P.s * P.v ^ 2 := by omega
    rw [hdiv]
    refine ⟨P.s * P.u ^ 2, ?_⟩
    dsimp only [OddPerfectParams.m]
    ring
  have hbal : (P.p + 1) * σ 1 (P.m ^ 2) = 2 * P.p * P.m ^ 2 := by
    have hσp1 : σ 1 (P.p ^ 1) = P.p + 1 := by
      rw [sigma_one_prime_pow P.hp_prime]
      simp [Finset.sum_range_succ, add_comm]
    have h1 := P.hsigma_p
    have h2 := P.hsigma_m
    rw [hα1, hσp1] at h1
    rw [hα1, pow_one] at h2
    calc
      (P.p + 1) * σ 1 (P.m ^ 2) = (2 * P.s * P.v ^ 2) * (P.p * P.s * P.u ^ 2) := by rw [h1, h2]
      _ = 2 * P.p * (P.s * P.u * P.v) ^ 2 := by ring
      _ = 2 * P.p * P.m ^ 2 := rfl
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hlow : 5 * P.m ^ 2 ≤ 3 * σ 1 (P.m ^ 2) := by
    have hmul : (2 * P.p) * (5 * P.m ^ 2) ≤ (2 * P.p) * (3 * σ 1 (P.m ^ 2)) := by
      calc
        (2 * P.p) * (5 * P.m ^ 2) = 5 * (2 * P.p * P.m ^ 2) := by ring
        _ = 5 * ((P.p + 1) * σ 1 (P.m ^ 2)) := by rw [hbal]
        _ = (5 * (P.p + 1)) * σ 1 (P.m ^ 2) := by ring
        _ ≤ (6 * P.p) * σ 1 (P.m ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * P.p) * (3 * σ 1 (P.m ^ 2)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hhigh : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hmul : (P.p + 1) * σ 1 (P.m ^ 2) < (P.p + 1) * (2 * P.m ^ 2) := by
      rw [hbal]
      have hm2_pos : 0 < P.m ^ 2 := pow_pos hm_pos 2
      nlinarith
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  exact ⟨hleak_eq, by rw [hleak_eq, Finset.card_singleton], hhalf_dvd, hlow, hhigh⟩

/-! ### Block 6 — Anti-Spoof & Descartes Filter (`descartesSpoof`) -/

/-- **Anti-spoof & sharpness certification for `PrimePowerCyclotomicConservation`**:
1. Descartes' spoof `D = 198585576189 = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61` has
   `v_3(D) = 2` while three distinct primes `{7, 13, 19}` in `D.primeFactors` satisfy
   `q % 3 = 1` and `3 ∣ v_q(D) + 1`, violating the `ℓ = 3` Valuation Cap (`3 > 2`);
2. On Descartes' square base `m = 3003` and pretend Euler factor `c = 22021`, the exact
   1-spoof equation `c * (2 * m ^ 2 - σ 1 (m ^ 2)) = σ 1 (m ^ 2)` holds with `Nat.Coprime c m`,
   and `19, 61 ∈ leakedPrimes 3003` force `2 ≤ (leakedPrimes 3003).card ≤ (22021).primeFactors.card`
   (certifying why `c = 22021` is forced composite);
3. Small-`ℓ` witnesses `¬ (3 ∣ 3 ^ 3 - 1)` (`Q = 26`) and `¬ (5 ∣ 3 ^ 5 - 1)` (`Q = 242`)
   triggering `odd_perfect_all_prime_pow_uniform_alpha_ne_one`. -/
theorem descartesSpoof_prime_pow_conservation_filter :
    let D := (spoofValue descartesSpoof).natAbs
    (D.factorization 3 = 2 ∧
      ∀ q ∈ ({7, 13, 19} : Finset ℕ),
        q ∈ D.primeFactors ∧ q % 3 = 1 ∧ 3 ∣ D.factorization q + 1) ∧
    (22021 * (2 * 3003 ^ 2 - σ 1 (3003 ^ 2)) = σ 1 (3003 ^ 2) ∧
      Nat.Coprime 22021 3003 ∧
      19 ∈ leakedPrimes 3003 ∧ 61 ∈ leakedPrimes 3003 ∧
      2 ≤ (leakedPrimes 3003).card ∧
      2 ≤ (22021 : ℕ).primeFactors.card) ∧
    (¬ (3 ∣ 3 ^ 3 - 1) ∧ ¬ (5 ∣ 3 ^ 5 - 1)) := by
  dsimp only
  have hD : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue; norm_num
  have hfact_pow : ∀ {p k r : ℕ}, p.Prime → ¬ (p ∣ r) → r ≠ 0 →
      (p ^ k * r).factorization p = k := by
    intro p k r hp hndvd hr0
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hr0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have hσ3003_sq : σ 1 (3003 ^ 2) = 18035199 := by
    have hσ3 : σ 1 (3 ^ 2) = 13 := by
      rw [sigma_one_prime_pow Nat.prime_three]; simp [Finset.sum_range_succ]
    have hσ7 : σ 1 (7 ^ 2) = 57 := by
      rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; simp [Finset.sum_range_succ]
    have hσ11 : σ 1 (11 ^ 2) = 133 := by
      rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; simp [Finset.sum_range_succ]
    have hσ13 : σ 1 (13 ^ 2) = 183 := by
      rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; simp [Finset.sum_range_succ]
    rw [show (3003 ^ 2 : ℕ) = 3 ^ 2 * (7 ^ 2 * (11 ^ 2 * 13 ^ 2)) by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      hσ3, hσ7, hσ11, hσ13]
    norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by decide, by decide⟩⟩
  · rw [hD, show (198585576189 : ℕ) = 3 ^ 2 * 22065064021 by norm_num]
    exact hfact_pow Nat.prime_three (by norm_num) (by norm_num)
  · intro q hq
    rw [hD]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩, by decide, ?_⟩
      rw [show (198585576189 : ℕ) = 7 ^ 2 * 4052766861 by norm_num,
        hfact_pow (by norm_num) (by norm_num) (by norm_num)]
    · refine ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩, by decide, ?_⟩
      rw [show (198585576189 : ℕ) = 13 ^ 2 * 1175062581 by norm_num,
        hfact_pow (by norm_num) (by norm_num) (by norm_num)]
    · refine ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩, by decide, ?_⟩
      rw [show (198585576189 : ℕ) = 19 ^ 2 * 550098549 by norm_num,
        hfact_pow (by norm_num) (by norm_num) (by norm_num)]
  · rw [hσ3003_sq]; norm_num
  · norm_num
  · simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors, hσ3003_sq]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors, hσ3003_sq]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · have h19 : 19 ∈ leakedPrimes 3003 := by
      simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors, hσ3003_sq]
      exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
    have h61 : 61 ∈ leakedPrimes 3003 := by
      simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors, hσ3003_sq]
      exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
    have hsub : ({19, 61} : Finset ℕ) ⊆ leakedPrimes 3003 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc
      2 = ({19, 61} : Finset ℕ).card := by decide
      _ ≤ (leakedPrimes 3003).card := Finset.card_le_card hsub
  · have hsp := coprime_one_spoof_leakedPrimes_subset (m := 3003) (c := 22021)
      ⟨1501, by norm_num⟩ (by norm_num) (by norm_num)
      (by rw [hσ3003_sq]; norm_num) (by rw [hσ3003_sq]; norm_num)
    have h19 : 19 ∈ leakedPrimes 3003 := by
      simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors, hσ3003_sq]
      exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
    have h61 : 61 ∈ leakedPrimes 3003 := by
      simp only [leakedPrimes, Finset.mem_filter, Nat.mem_primeFactors, hσ3003_sq]
      exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
    have hsub : ({19, 61} : Finset ℕ) ⊆ leakedPrimes 3003 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact le_trans (by decide : 2 ≤ ({19, 61} : Finset ℕ).card)
      (le_trans (Finset.card_le_card hsub) hsp.2.1)

end Strategy.Proofs
