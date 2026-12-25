module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.LucasLehmer
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.EvenPerfectMersenneStructure
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.SuperNortonPastenCoupling

/-!
# Even Perfect Numbers, *abc* Conjectures, Joint Radical Wall 2, and Barrier M2

Pure-Mathlib Lean `v4.37.0` formalization (zero `sorry`, zero custom `axiom`, zero `native_decide`)
connecting Mersenne numbers `M_n = 2^n - 1` to the *abc* family (`ABCConjectureStmt`,
`EffectiveABCConjectureStmt`, `BakerExplicitABCStmt`, `PastenDec2026ABCStmt`,
`JointRadicalBoundStmt`):

1. **Block 1** — Squarefree & powerful decomposition `M_n = sqfreePart M_n * powerfulPart M_n`
   and Wieferich characterization of prime factors of `powerfulPart M_p`;
2. **Block 2** — `EffectiveABCConjectureStmt K` radical lower, powerful upper, and squarefree
   lower bounds on `M_n`;
3. **Block 3** — `BakerExplicitABCStmt` zero-tower sub-exponential radical bound and polynomial
   bounded-`ω` bound on `powerfulPart M_p`;
4. **Block 4** — `ABCConjectureStmt` → quadratic-over-log greatest prime factor `P^+(M_p)`;
5. **Block 5** — `PastenDec2026ABCStmt C` → polynomial-tower `rad(M_n)`, `log n · log log n`
   log-radical lower bound, and `p · log log p` greatest prime factor bound;
6. **Block 6** — Cumulative log-radical sum bounds (unconditional and under `abc`);
7. **Block 7** — Mersenne divisibility chains and `⌈1/η⌉ - 3 ≤ P.degreeOf 1` lower bound on
   the exceptional hypersurface `P = 0` of `JointRadicalBoundStmt` (OPN Wall 2);
8. **Block 8** — Formal Barrier M2 No-Go theorem showing every squarefree finite prime family
   satisfies all four radical conjectures with constant `1`, with explicit squarefree composite
   spoof witness `{11, 23, 29}`.
-/

public section

namespace Strategy.Proofs

open Assumptions Finset

/-! ### Block 0 — Shared Private Radical & Factorization Helpers (`_eabc`) -/

private theorem radical_pos_eabc (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem radical_mul_of_coprime_eabc {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) : radical (a * b) = radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro q hqa hqb
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqa
  have h1 : q ∣ a := Nat.dvd_of_mem_primeFactors hqa
  have h2 : q ∣ b := Nat.dvd_of_mem_primeFactors hqb
  have hdvd1 : q ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at hdvd1
  exact hqp.not_dvd_one hdvd1

private theorem radical_two_pow_eabc {n : ℕ} (hn : 1 ≤ n) : radical (2 ^ n) = 2 := by
  unfold radical
  rw [Nat.primeFactors_pow 2 (by omega : n ≠ 0), Nat.prime_two.primeFactors, Finset.prod_singleton]

private theorem radical_mersenne_triple_eq_eabc {n : ℕ} (hn : 1 ≤ n) :
    radical (1 * mersenne n * 2 ^ n) = 2 * radical (mersenne n) := by
  rw [one_mul]
  have hm_ne : mersenne n ≠ 0 := mersenne_ne_zero.mpr (by omega)
  have hpow_ne : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hcop : Nat.Coprime (mersenne n) (2 ^ n) :=
    (mersenne_odd.mpr (by omega)).coprime_two_right.pow_right n
  rw [radical_mul_of_coprime_eabc hm_ne hpow_ne hcop, radical_two_pow_eabc hn, mul_comm]

private theorem omega_mersenne_triple_eq_eabc {n : ℕ} (hn : 1 ≤ n) :
    omega (1 * mersenne n * 2 ^ n) = omega (mersenne n) + 1 := by
  unfold omega
  rw [one_mul]
  have hm_ne : mersenne n ≠ 0 := mersenne_ne_zero.mpr (by omega)
  have hpow_ne : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
  rw [Nat.primeFactors_mul hm_ne hpow_ne, Nat.primeFactors_pow 2 (by omega : n ≠ 0),
    Nat.prime_two.primeFactors]
  have h2not : 2 ∉ (mersenne n).primeFactors := by
    intro h2
    have h2dvd : 2 ∣ mersenne n := Nat.dvd_of_mem_primeFactors h2
    have hodd : Odd (mersenne n) := mersenne_odd.mpr (by omega)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem h2not]

private theorem radical_le_self_eabc {m : ℕ} (hm : m ≠ 0) : radical m ≤ m := by
  unfold radical
  have hdvd : (∏ q ∈ m.primeFactors, q) ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
    have hpos : 1 ≤ m.factorization q :=
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm
        (Nat.dvd_of_mem_primeFactors hq)
    exact dvd_pow_self q (by omega)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd

private theorem prime_dvd_finset_prod_eabc {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨i, hi, hqi⟩ := ih hqs
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private theorem log_le_sqrt_eabc {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hs_pos (by norm_num))
  rw [Real.log_div hs_pos.ne' (by norm_num), Real.log_sqrt hx.le] at h1
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith

/-! ### Block 1 — Squarefree & Powerful Decomposition of `M_n` -/

/-- Squarefree part of `m`: product of primes dividing `m` to exact exponent `1`. -/
@[expose] noncomputable def sqfreePart (m : ℕ) : ℕ :=
  ∏ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1), q

/-- Powerful (squarefull) part of `m`: product of `q^{v_q(m)}` over primes with `v_q(m) ≥ 2`. -/
@[expose] noncomputable def powerfulPart (m : ℕ) : ℕ :=
  ∏ q ∈ m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q), q ^ (m.factorization q)

/-- Every nonzero `m` factors as `sqfreePart m * powerfulPart m = m`. -/
theorem sqfreePart_mul_powerfulPart {m : ℕ} (hm : m ≠ 0) :
    sqfreePart m * powerfulPart m = m := by
  unfold sqfreePart powerfulPart
  have h1 :
      ∏ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1), q =
        ∏ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1), q ^ (m.factorization q) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2, pow_one]
  have h2 :
      m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q) =
        m.primeFactors.filter (fun q ↦ ¬ (m.factorization q = 1)) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, hge⟩
      exact ⟨hq, by omega⟩
    · rintro ⟨hq, hne1⟩
      have hpos : 1 ≤ m.factorization q :=
        (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm
          (Nat.dvd_of_mem_primeFactors hq)
      exact ⟨hq, by omega⟩
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]
  have hself := Nat.prod_factorization_pow_eq_self hm
  rwa [Finsupp.prod, Nat.support_factorization] at hself

/-- `sqfreePart m` and `powerfulPart m` are coprime. -/
theorem coprime_sqfreePart_powerfulPart (m : ℕ) :
    Nat.Coprime (sqfreePart m) (powerfulPart m) := by
  unfold sqfreePart powerfulPart
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  rcases Finset.mem_filter.mp hp with ⟨hpm, hp1⟩
  rcases Finset.mem_filter.mp hq with ⟨hqm, hq2⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hne : p ≠ q := by
    rintro rfl
    omega
  exact ((Nat.coprime_primes hpp hqp).mpr hne).pow_right _

/-- Fundamental radical-powerful inequality: `rad(m)^2 * powerfulPart m ≤ m^2` for `m ≠ 0`. -/
theorem radical_sq_mul_powerfulPart_le_sq {m : ℕ} (hm : m ≠ 0) :
    radical m ^ 2 * powerfulPart m ≤ m ^ 2 := by
  unfold radical powerfulPart
  have hrad2 : (∏ q ∈ m.primeFactors, q) ^ 2 = ∏ q ∈ m.primeFactors, q ^ 2 :=
    (Finset.prod_pow m.primeFactors 2 id).symm
  have hpow :
      ∏ q ∈ m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q), q ^ (m.factorization q) =
        ∏ q ∈ m.primeFactors,
          if 2 ≤ m.factorization q then q ^ (m.factorization q) else 1 := by
    rw [Finset.prod_filter]
  have hm2 : m ^ 2 = ∏ q ∈ m.primeFactors, (q ^ (m.factorization q)) ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization, Finset.prod_pow]
  rw [hrad2, hpow, hm2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun q hq ↦ ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hpos : 1 ≤ m.factorization q :=
    hqp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hq)
  split_ifs with hge
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hqp.pos (by omega)
  · have he1 : m.factorization q = 1 := by omega
    rw [he1, pow_one, mul_one]

/-- Every prime divisor `q` of `powerfulPart (M_p)` (`p` prime) is a base-2 Wieferich prime. -/
theorem powerfulPart_mersenne_prime_all_wieferich {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ powerfulPart (mersenne p)) :
    2 ^ (q - 1) % q ^ 2 = 1 := by
  unfold powerfulPart at hdvd
  obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod_eabc hq _ _ hdvd
  rcases Finset.mem_filter.mp hr with ⟨hrm, hr2⟩
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
  have hq_dvd_r : q ∣ r := hq.dvd_of_dvd_pow hqr
  have hq_eq_r : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hq_dvd_r
  subst hq_eq_r
  have hqdvd : q ∣ mersenne p := Nat.dvd_of_mem_primeFactors hrm
  have hsq : q ^ 2 ∣ mersenne p :=
    (hq.pow_dvd_iff_le_factorization (mersenne_ne_zero.mpr hp.ne_zero)).mpr hr2
  exact (sq_dvd_mersenne_prime_iff_wieferich hp hq hqdvd).mp hsq

/-! ### Block 2 — `EffectiveABCConjectureStmt K` Bounds on `M_n` -/

/-- Under `EffectiveABCConjectureStmt K`, `2^n < K(ε) * (2 * rad(M_n))^(1 + ε)` for all `n ≥ 1`. -/
theorem effective_abc_mersenne_radical_lower {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ n : ℝ) < K ε * (2 * (radical (mersenne n) : ℝ)) ^ (1 + ε) := by
  have h := (hABC ε hε).2 1 (mersenne n) (2 ^ n) one_pos (mersenne_pos.mpr hn)
    (by rw [add_comm, succ_mersenne]) (Nat.coprime_one_left _)
  rw [radical_mersenne_triple_eq_eabc hn] at h
  push_cast at h
  exact h

/-- Under `EffectiveABCConjectureStmt K`, the powerful part of `M_n` satisfies
`powerfulPart(M_n)^(1 + ε) < 4^(1 + ε) * K(ε)^2 * (2^n)^(2ε)`. -/
theorem effective_abc_mersenne_powerful_upper {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (powerfulPart (mersenne n) : ℝ) ^ (1 + ε) <
      (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε) := by
  have hm_ne : mersenne n ≠ 0 := mersenne_ne_zero.mpr (by omega)
  have hR_pos : (0 : ℝ) < (radical (mersenne n) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos_eabc (mersenne n))
  have hP_pos : (0 : ℝ) < (powerfulPart (mersenne n) : ℝ) := by
    unfold powerfulPart
    exact Nat.cast_pos.mpr (Finset.prod_pos fun q hq ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _)
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have hrad_le_nat := radical_sq_mul_powerfulPart_le_sq hm_ne
  have hm_lt_2n : (mersenne n : ℝ) < (2 ^ n : ℝ) := by
    have h : mersenne n < 2 ^ n := by have := succ_mersenne n; omega
    exact_mod_cast h
  have hprod_lt :
      (radical (mersenne n) : ℝ) ^ 2 * (powerfulPart (mersenne n) : ℝ) < (2 ^ n : ℝ) ^ 2 := by
    calc
      (radical (mersenne n) : ℝ) ^ 2 * (powerfulPart (mersenne n) : ℝ)
          ≤ (mersenne n : ℝ) ^ 2 := by exact_mod_cast hrad_le_nat
      _ < (2 ^ n : ℝ) ^ 2 := sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (mersenne n)]) hm_lt_2n
  have hpow_lt :
      ((radical (mersenne n) : ℝ) ^ 2 * (powerfulPart (mersenne n) : ℝ)) ^ (1 + ε) <
        ((2 ^ n : ℝ) ^ 2) ^ (1 + ε) :=
    Real.rpow_lt_rpow (by positivity) hprod_lt h1e_pos
  have habc := effective_abc_mersenne_radical_lower hABC hε hn
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have habc_sq :
      (2 ^ n : ℝ) ^ 2 <
        (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 := by
    have hsq : (2 ^ n : ℝ) ^ 2 < (K ε * (2 * (radical (mersenne n) : ℝ)) ^ (1 + ε)) ^ 2 :=
      pow_lt_pow_left₀ habc h2n_pos.le (by decide : 2 ≠ 0)
    have h2R :
        (K ε * (2 * (radical (mersenne n) : ℝ)) ^ (1 + ε)) ^ 2 =
          (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR_pos.le]
      have h2sq : ((2 : ℝ) ^ (1 + ε)) ^ 2 = (4 : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      calc
        (K ε * ((2 : ℝ) ^ (1 + ε) * (radical (mersenne n) : ℝ) ^ (1 + ε))) ^ 2
            = ((2 : ℝ) ^ (1 + ε)) ^ 2 * (K ε) ^ 2 * ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 := by
                ring
        _ = (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 := by
            rw [h2sq]
    rwa [h2R] at hsq
  have hR2_eq :
      ((radical (mersenne n) : ℝ) ^ 2 * (powerfulPart (mersenne n) : ℝ)) ^ (1 + ε) =
        ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 * (powerfulPart (mersenne n) : ℝ) ^ (1 + ε) := by
    rw [Real.mul_rpow (by positivity) hP_pos.le]
    congr 1
    rw [← Real.rpow_natCast (radical (mersenne n) : ℝ) 2,
      ← Real.rpow_mul hR_pos.le, mul_comm, Real.rpow_mul hR_pos.le, Real.rpow_natCast]
  have h2n_eq :
      ((2 ^ n : ℝ) ^ 2) ^ (1 + ε) = (2 ^ n : ℝ) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε) := by
    rw [← Real.rpow_natCast (2 ^ n : ℝ) 2, ← Real.rpow_mul h2n_pos.le,
      show ((2 : ℕ) : ℝ) * (1 + ε) = ((2 : ℕ) : ℝ) + 2 * ε by push_cast; ring,
      Real.rpow_add h2n_pos, Real.rpow_natCast]
  rw [hR2_eq, h2n_eq] at hpow_lt
  have hcomb :
      ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 * (powerfulPart (mersenne n) : ℝ) ^ (1 + ε) <
        ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 *
          ((4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε)) := by
    calc
      ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 * (powerfulPart (mersenne n) : ℝ) ^ (1 + ε)
          < (2 ^ n : ℝ) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε) := hpow_lt
      _ < ((4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2) *
            (2 ^ n : ℝ) ^ (2 * ε) :=
          mul_lt_mul_of_pos_right habc_sq (Real.rpow_pos_of_pos h2n_pos _)
      _ = ((radical (mersenne n) : ℝ) ^ (1 + ε)) ^ 2 *
            ((4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε)) := by ring
  exact lt_of_mul_lt_mul_left hcomb (by positivity)

/-- Under `EffectiveABCConjectureStmt K`, the squarefree part of `M_n` satisfies
`M_n^(1 + ε) < 4^(1 + ε) * K(ε)^2 * (2^n)^(2ε) * sqfreePart(M_n)^(1 + ε)`. -/
theorem effective_abc_mersenne_sqfree_lower {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (mersenne n : ℝ) ^ (1 + ε) <
      (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε) *
        (sqfreePart (mersenne n) : ℝ) ^ (1 + ε) := by
  have hm_ne : mersenne n ≠ 0 := mersenne_ne_zero.mpr (by omega)
  have hS_pos : (0 : ℝ) < (sqfreePart (mersenne n) : ℝ) := by
    unfold sqfreePart
    exact Nat.cast_pos.mpr (Finset.prod_pos fun q hq ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
  have hP_nn : (0 : ℝ) ≤ (powerfulPart (mersenne n) : ℝ) := Nat.cast_nonneg _
  have hfac : (mersenne n : ℝ) = (powerfulPart (mersenne n) : ℝ) * (sqfreePart (mersenne n) : ℝ) := by
    have h := sqfreePart_mul_powerfulPart hm_ne
    rw [mul_comm] at h
    exact_mod_cast h.symm
  rw [hfac, Real.mul_rpow hP_nn hS_pos.le]
  exact mul_lt_mul_of_pos_right (effective_abc_mersenne_powerful_upper hABC hε hn)
    (Real.rpow_pos_of_pos hS_pos _)

/-! ### Block 3 — `BakerExplicitABCStmt` Zero-Tower Sub-Exponential & Bounded-`ω` Bounds -/

/-- Under `BakerExplicitABCStmt`, choosing `ε = 1 / log(2p + 1)` yields a zero-tower explicit
lower bound on `log(2 * rad(M_p))` for all odd primes `p`. -/
theorem baker_explicit_abc_mersenne_subexp_rad (hBaker : BakerExplicitABCStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
      (p : ℝ) * Real.log 2 <
        Real.log C + ((omega (mersenne p) + 1 : ℕ) : ℝ) * Real.log (Real.log (2 * (p : ℝ) + 1)) +
          (1 + 1 / Real.log (2 * (p : ℝ) + 1)) * Real.log (2 * (radical (mersenne p) : ℝ)) := by
  obtain ⟨C, hC, hB⟩ := hBaker
  refine ⟨C, hC, fun p hp hp3 ↦ ?_⟩
  have h2p1_gt1 : (1 : ℝ) < 2 * (p : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hlog_pos : 0 < Real.log (2 * (p : ℝ) + 1) := Real.log_pos h2p1_gt1
  set ε : ℝ := 1 / Real.log (2 * (p : ℝ) + 1)
  have hε_pos : 0 < ε := div_pos one_pos hlog_pos
  have habc := hB ε hε_pos 1 (mersenne p) (2 ^ p) one_pos (mersenne_pos.mpr hp.pos)
    (by rw [add_comm, succ_mersenne]) (Nat.coprime_one_left _)
  rw [radical_mersenne_triple_eq_eabc hp.one_le, omega_mersenne_triple_eq_eabc hp.one_le] at habc
  have hR_pos : (0 : ℝ) < 2 * (radical (mersenne p) : ℝ) := by
    have := Nat.cast_pos (α := ℝ).mpr (radical_pos_eabc (mersenne p))
    linarith
  have hinv : ε ^ (-((omega (mersenne p) + 1 : ℕ) : ℤ)) =
      (Real.log (2 * (p : ℝ) + 1)) ^ (omega (mersenne p) + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    simp only [ε, one_div, inv_inv]
  have habc' :
      (2 : ℝ) ^ p <
        C * (Real.log (2 * (p : ℝ) + 1)) ^ (omega (mersenne p) + 1) *
          (2 * (radical (mersenne p) : ℝ)) ^ (1 + ε) := by
    rw [hinv] at habc
    push_cast at habc
    exact habc
  have hlog := Real.log_lt_log (by positivity) habc'
  have hlog_lhs : Real.log ((2 : ℝ) ^ p) = (p : ℝ) * Real.log 2 := Real.log_pow 2 p
  have hlog_rhs :
      Real.log (C * (Real.log (2 * (p : ℝ) + 1)) ^ (omega (mersenne p) + 1) *
          (2 * (radical (mersenne p) : ℝ)) ^ (1 + ε)) =
        Real.log C + ((omega (mersenne p) + 1 : ℕ) : ℝ) * Real.log (Real.log (2 * (p : ℝ) + 1)) +
          (1 + ε) * Real.log (2 * (radical (mersenne p) : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hC.ne' (by positivity),
      Real.log_pow, Real.log_rpow hR_pos]
  rw [hlog_lhs, hlog_rhs] at hlog
  exact hlog

/-- Explicit `O(p log log p / log p)` form of `baker_explicit_abc_mersenne_subexp_rad`,
eliminating `ω(M_p)` via `ω(M_p) ≤ p log 2 / log(2p + 1)`. -/
theorem baker_explicit_abc_mersenne_subexp_rad_explicit (hBaker : BakerExplicitABCStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
      (p : ℝ) * Real.log 2 <
        Real.log C +
          ((p : ℝ) * Real.log 2 / Real.log (2 * (p : ℝ) + 1) + 1) *
            Real.log (Real.log (2 * (p : ℝ) + 1)) +
          (1 + 1 / Real.log (2 * (p : ℝ) + 1)) * Real.log (2 * (radical (mersenne p) : ℝ)) := by
  obtain ⟨C, hC, hsub⟩ := baker_explicit_abc_mersenne_subexp_rad hBaker
  refine ⟨C, hC, fun p hp hp3 ↦ ?_⟩
  have hp2 : p ≠ 2 := by omega
  have h2p1_gt_e : Real.exp 1 < 2 * (p : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith [Real.exp_one_lt_d9]
  have hlog_gt1 : 1 < Real.log (2 * (p : ℝ) + 1) := by
    have h := Real.log_lt_log (Real.exp_pos 1) h2p1_gt_e
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (2 * (p : ℝ) + 1) := by linarith
  have hloglog_nn : 0 ≤ Real.log (Real.log (2 * (p : ℝ) + 1)) := (Real.log_pos hlog_gt1).le
  have hω_le_Ω : omega (mersenne p) ≤ bigOmega (mersenne p) := by
    unfold omega bigOmega
    rw [← Nat.toFinset_factors]
    exact List.toFinset_card_le _
  have hpow_lt : ((2 * p + 1 : ℕ) : ℝ) ^ omega (mersenne p) < (2 : ℝ) ^ p := by
    have h1 : (2 * p + 1) ^ omega (mersenne p) ≤ mersenne p :=
      le_trans (Nat.pow_le_pow_right (by omega) hω_le_Ω) (bigOmega_mersenne_prime_pow_le hp hp2)
    have h2 : mersenne p < 2 ^ p := by have := succ_mersenne p; omega
    have hlt : (2 * p + 1) ^ omega (mersenne p) < 2 ^ p := lt_of_le_of_lt h1 h2
    exact_mod_cast hlt
  have hω_bound : (omega (mersenne p) : ℝ) ≤ (p : ℝ) * Real.log 2 / Real.log (2 * (p : ℝ) + 1) := by
    have hlog := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow, Real.log_pow] at hlog
    have hcast : ((2 * p + 1 : ℕ) : ℝ) = 2 * (p : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlog
    exact (le_div_iff₀ hlog_pos).mpr hlog.le
  have hbase := hsub p hp hp3
  have hmul_le :
      ((omega (mersenne p) + 1 : ℕ) : ℝ) * Real.log (Real.log (2 * (p : ℝ) + 1)) ≤
        ((p : ℝ) * Real.log 2 / Real.log (2 * (p : ℝ) + 1) + 1) *
          Real.log (Real.log (2 * (p : ℝ) + 1)) := by
    have hstep : ((omega (mersenne p) + 1 : ℕ) : ℝ) ≤
        (p : ℝ) * Real.log 2 / Real.log (2 * (p : ℝ) + 1) + 1 := by
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_right hstep hloglog_nn
  linarith

/-- Under `BakerExplicitABCStmt`, whenever `ω(M_p) ≤ k` (`1 ≤ k`, `p` odd prime),
the powerful part of `M_p` obeys the polynomial bound
`powerfulPart(M_p) < 16 * C^2 * exp(2(k + 1)) * p^(2(k + 1))`. -/
theorem baker_explicit_abc_mersenne_bounded_omega (hBaker : BakerExplicitABCStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ k p : ℕ, 1 ≤ k → p.Prime → 3 ≤ p → omega (mersenne p) ≤ k →
      (powerfulPart (mersenne p) : ℝ) <
        16 * C ^ 2 * Real.exp (2 * ((k + 1 : ℕ) : ℝ)) * (p : ℝ) ^ (2 * (k + 1)) := by
  obtain ⟨C₀, hC₀, hB⟩ := hBaker
  set C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC1
  refine ⟨C, hC_pos, fun k p hk hp hp3 hω ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  by_cases hsmall : (p : ℝ) * Real.log 2 < ((k + 1 : ℕ) : ℝ)
  · have hP_lt_2p : (powerfulPart (mersenne p) : ℝ) < (2 : ℝ) ^ p := by
      have hm_ne : mersenne p ≠ 0 := mersenne_ne_zero.mpr hp.ne_zero
      have hP_le_m : powerfulPart (mersenne p) ≤ mersenne p := by
        have hfac := sqfreePart_mul_powerfulPart hm_ne
        have hS_pos : 1 ≤ sqfreePart (mersenne p) := by
          unfold sqfreePart
          exact Finset.one_le_prod fun q hq ↦
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_le
        calc
          powerfulPart (mersenne p) = 1 * powerfulPart (mersenne p) := (one_mul _).symm
          _ ≤ sqfreePart (mersenne p) * powerfulPart (mersenne p) :=
              Nat.mul_le_mul_right _ hS_pos
          _ = mersenne p := hfac
      have hm_lt : mersenne p < 2 ^ p := by have := succ_mersenne p; omega
      exact_mod_cast lt_of_le_of_lt hP_le_m hm_lt
    have h2p_eq : (2 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast 2 p, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hexp_lt : Real.exp ((p : ℝ) * Real.log 2) < Real.exp (2 * ((k + 1 : ℕ) : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (2 * (k + 1)) := one_le_pow₀ (by linarith)
    have hcoef_ge1 : (1 : ℝ) ≤ 16 * C ^ 2 := by nlinarith
    calc
      (powerfulPart (mersenne p) : ℝ) < Real.exp (2 * ((k + 1 : ℕ) : ℝ)) := by
        linarith [hP_lt_2p, h2p_eq, hexp_lt]
      _ = 1 * Real.exp (2 * ((k + 1 : ℕ) : ℝ)) * 1 := by ring
      _ ≤ (16 * C ^ 2) * Real.exp (2 * ((k + 1 : ℕ) : ℝ)) * (p : ℝ) ^ (2 * (k + 1)) := by
          have hexp_pos : 0 < Real.exp (2 * ((k + 1 : ℕ) : ℝ)) := Real.exp_pos _
          have h1 : 1 * Real.exp (2 * ((k + 1 : ℕ) : ℝ)) ≤
              (16 * C ^ 2) * Real.exp (2 * ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef_ge1 hexp_pos.le
          exact mul_le_mul h1 hpow_ge1 zero_le_one (by positivity)
  · push Not at hsmall
    set ε : ℝ := ((k + 1 : ℕ) : ℝ) / ((p : ℝ) * Real.log 2)
    have hε_pos : 0 < ε := div_pos hk1_pos (mul_pos hp_pos hlog2_pos)
    have hε_le1 : ε ≤ 1 := (div_le_one (mul_pos hp_pos hlog2_pos)).mpr hsmall
    have hinv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le1
    have hinv_le_p : ε⁻¹ ≤ (p : ℝ) := by
      have hinv_eq : ε⁻¹ = (p : ℝ) * Real.log 2 / ((k + 1 : ℕ) : ℝ) := inv_div _ _
      rw [hinv_eq]
      have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      calc
        (p : ℝ) * Real.log 2 / ((k + 1 : ℕ) : ℝ) ≤ (p : ℝ) * Real.log 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos hk1_ge1
        _ = (p : ℝ) * Real.log 2 := div_one _
        _ ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_lt1.le hp_pos.le
        _ = (p : ℝ) := mul_one _
    have habc0 := hB ε hε_pos 1 (mersenne p) (2 ^ p) one_pos (mersenne_pos.mpr hp.pos)
      (by rw [add_comm, succ_mersenne]) (Nat.coprime_one_left _)
    rw [radical_mersenne_triple_eq_eabc hp.one_le, omega_mersenne_triple_eq_eabc hp.one_le] at habc0
    have hR_pos : (0 : ℝ) < (radical (mersenne p) : ℝ) :=
      Nat.cast_pos.mpr (radical_pos_eabc (mersenne p))
    have hP_pos : (0 : ℝ) < (powerfulPart (mersenne p) : ℝ) := by
      unfold powerfulPart
      exact Nat.cast_pos.mpr (Finset.prod_pos fun q hq ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _)
    have hP_ge1 : (1 : ℝ) ≤ (powerfulPart (mersenne p) : ℝ) := by
      unfold powerfulPart
      exact_mod_cast Finset.one_le_prod fun q hq ↦
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_le
    have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
    have habc_K :
        (2 ^ p : ℝ) <
          (C * (p : ℝ) ^ (k + 1)) * (2 * (radical (mersenne p) : ℝ)) ^ (1 + ε) := by
      have h1 : ε ^ (-((omega (mersenne p) + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (k + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        calc
          (ε⁻¹) ^ (omega (mersenne p) + 1) ≤ (ε⁻¹) ^ (k + 1) :=
            pow_le_pow_right₀ hinv_ge1 (by omega)
          _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hinv_le_p (k + 1)
      have hC0_le : C₀ ≤ C := le_max_right 1 C₀
      have hcoef : C₀ * ε ^ (-((omega (mersenne p) + 1 : ℕ) : ℤ)) ≤ C * (p : ℝ) ^ (k + 1) :=
        mul_le_mul hC0_le h1 (by positivity) hC_pos.le
      have hmul := mul_le_mul_of_nonneg_right hcoef
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (radical (mersenne p) : ℝ)) (1 + ε))
      have habc0' :
          (2 ^ p : ℝ) <
            C₀ * ε ^ (-((omega (mersenne p) + 1 : ℕ) : ℤ)) *
              (2 * (radical (mersenne p) : ℝ)) ^ (1 + ε) := by
        simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using habc0
      exact lt_of_lt_of_le habc0' hmul
    set K_eff : ℝ := C * (p : ℝ) ^ (k + 1)
    have hKeff_pos : 0 < K_eff := by positivity
    have hrad_le := radical_sq_mul_powerfulPart_le_sq (mersenne_ne_zero.mpr hp.ne_zero)
    have hm_lt_2p : (mersenne p : ℝ) < (2 ^ p : ℝ) := by
      have h : mersenne p < 2 ^ p := by have := succ_mersenne p; omega
      exact_mod_cast h
    have hprod_lt :
        (radical (mersenne p) : ℝ) ^ 2 * (powerfulPart (mersenne p) : ℝ) < (2 ^ p : ℝ) ^ 2 := by
      calc
        (radical (mersenne p) : ℝ) ^ 2 * (powerfulPart (mersenne p) : ℝ)
            ≤ (mersenne p : ℝ) ^ 2 := by exact_mod_cast hrad_le
        _ < (2 ^ p : ℝ) ^ 2 :=
            sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (mersenne p)]) hm_lt_2p
    have hpow_lt :
        ((radical (mersenne p) : ℝ) ^ 2 * (powerfulPart (mersenne p) : ℝ)) ^ (1 + ε) <
          ((2 ^ p : ℝ) ^ 2) ^ (1 + ε) :=
      Real.rpow_lt_rpow (by positivity) hprod_lt (by linarith)
    have habc_sq :
        (2 ^ p : ℝ) ^ 2 <
          (4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 := by
      have hsq := pow_lt_pow_left₀ habc_K h2p_pos.le (by decide : 2 ≠ 0)
      have h2R :
          (K_eff * (2 * (radical (mersenne p) : ℝ)) ^ (1 + ε)) ^ 2 =
            (4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR_pos.le]
        have h2sq : ((2 : ℝ) ^ (1 + ε)) ^ 2 = (4 : ℝ) ^ (1 + ε) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + ε)) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        calc
          (K_eff * ((2 : ℝ) ^ (1 + ε) * (radical (mersenne p) : ℝ) ^ (1 + ε))) ^ 2
              = ((2 : ℝ) ^ (1 + ε)) ^ 2 * K_eff ^ 2 *
                  ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 := by ring
          _ = (4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 := by
              rw [h2sq]
      rwa [h2R] at hsq
    have hR2_eq :
        ((radical (mersenne p) : ℝ) ^ 2 * (powerfulPart (mersenne p) : ℝ)) ^ (1 + ε) =
          ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 *
            (powerfulPart (mersenne p) : ℝ) ^ (1 + ε) := by
      rw [Real.mul_rpow (by positivity) hP_pos.le]
      congr 1
      rw [← Real.rpow_natCast (radical (mersenne p) : ℝ) 2,
        ← Real.rpow_mul hR_pos.le, mul_comm, Real.rpow_mul hR_pos.le, Real.rpow_natCast]
    have h2p_eq :
        ((2 ^ p : ℝ) ^ 2) ^ (1 + ε) = (2 ^ p : ℝ) ^ 2 * (2 ^ p : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_natCast (2 ^ p : ℝ) 2, ← Real.rpow_mul h2p_pos.le,
        show ((2 : ℕ) : ℝ) * (1 + ε) = ((2 : ℕ) : ℝ) + 2 * ε by push_cast; ring,
        Real.rpow_add h2p_pos, Real.rpow_natCast]
    rw [hR2_eq, h2p_eq] at hpow_lt
    have hP_rpow_lt :
        (powerfulPart (mersenne p) : ℝ) ^ (1 + ε) <
          (4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * (2 ^ p : ℝ) ^ (2 * ε) := by
      have hcomb :
          ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 *
              (powerfulPart (mersenne p) : ℝ) ^ (1 + ε) <
            ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 *
              ((4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * (2 ^ p : ℝ) ^ (2 * ε)) := by
        calc
          ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 *
              (powerfulPart (mersenne p) : ℝ) ^ (1 + ε)
              < (2 ^ p : ℝ) ^ 2 * (2 ^ p : ℝ) ^ (2 * ε) := hpow_lt
          _ < ((4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2) *
                (2 ^ p : ℝ) ^ (2 * ε) :=
              mul_lt_mul_of_pos_right habc_sq (Real.rpow_pos_of_pos h2p_pos _)
          _ = ((radical (mersenne p) : ℝ) ^ (1 + ε)) ^ 2 *
                ((4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * (2 ^ p : ℝ) ^ (2 * ε)) := by ring
      exact lt_of_mul_lt_mul_left hcomb (by positivity)
    have hP_le_rpow : (powerfulPart (mersenne p) : ℝ) ≤
        (powerfulPart (mersenne p) : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (powerfulPart (mersenne p) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
    have h4_le : (4 : ℝ) ^ (1 + ε) ≤ 16 := by
      have h : (4 : ℝ) ^ (1 + ε) ≤ (4 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      norm_num at h
      exact h
    have h2p_2e : (2 ^ p : ℝ) ^ (2 * ε) = Real.exp (2 * ((k + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos h2p_pos, Real.log_pow]
      congr 1
      have hne : (p : ℝ) * Real.log 2 ≠ 0 := (mul_pos hp_pos hlog2_pos).ne'
      simp only [ε]
      field_simp [hne]
    have hKeff_sq : K_eff ^ 2 = C ^ 2 * (p : ℝ) ^ (2 * (k + 1)) := by
      simp only [K_eff, mul_pow, ← pow_mul, mul_comm (k + 1) 2]
    calc
      (powerfulPart (mersenne p) : ℝ)
          ≤ (powerfulPart (mersenne p) : ℝ) ^ (1 + ε) := hP_le_rpow
      _ < (4 : ℝ) ^ (1 + ε) * K_eff ^ 2 * (2 ^ p : ℝ) ^ (2 * ε) := hP_rpow_lt
      _ ≤ 16 * K_eff ^ 2 * (2 ^ p : ℝ) ^ (2 * ε) := by
          gcongr
      _ = 16 * C ^ 2 * Real.exp (2 * ((k + 1 : ℕ) : ℝ)) * (p : ℝ) ^ (2 * (k + 1)) := by
          rw [h2p_2e, hKeff_sq]
          ring

/-! ### Block 4 — `ABCConjectureStmt` → Quadratic/log Greatest Prime Factor `P^+(M_p)` -/

/-- Largest prime factor `P^+(m)` of a natural number `m` (`0` if `m ≤ 1`). -/
@[expose] def maxPrimeFac (m : ℕ) : ℕ :=
  m.primeFactors.sup id

private theorem radical_le_maxPrimeFac_pow_omega_eabc (m : ℕ) :
    radical m ≤ maxPrimeFac m ^ omega m := by
  unfold radical maxPrimeFac omega
  calc
    ∏ q ∈ m.primeFactors, q ≤ ∏ _q ∈ m.primeFactors, m.primeFactors.sup id :=
      Finset.prod_le_prod fun q hq ↦ Finset.le_sup (f := id) hq
    _ = (m.primeFactors.sup id) ^ m.primeFactors.card := Finset.prod_const _

private theorem abc_log_radical_mersenne_lower_eabc (hABC : ABCConjectureStmt) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (1 - δ) * (p : ℝ) * Real.log 2 ≤ Real.log (radical (mersenne p) : ℝ) := by
  have hε : 0 < δ / 2 := by linarith
  obtain ⟨K, hK, hB⟩ := hABC (δ / 2) hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set P₀ : ℕ := max 3 (Nat.ceil ((Real.log K + (1 + δ / 2) * Real.log 2) /
    ((δ / 2) * Real.log 2)) + 1)
  refine ⟨P₀, le_max_left _ _, fun p hp hpP₀ ↦ ?_⟩
  have habc := hB 1 (mersenne p) (2 ^ p) one_pos (mersenne_pos.mpr hp.pos)
    (by rw [add_comm, succ_mersenne]) (Nat.coprime_one_left _)
  rw [radical_mersenne_triple_eq_eabc hp.one_le] at habc
  have hR_pos : (0 : ℝ) < (radical (mersenne p) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos_eabc (mersenne p))
  have habc' : (2 : ℝ) ^ p < K * (2 * (radical (mersenne p) : ℝ)) ^ (1 + δ / 2) := by
    push_cast at habc
    exact habc
  have hlog := Real.log_lt_log (by positivity) habc'
  rw [Real.log_pow, Real.log_mul hK.ne' (by positivity),
    Real.log_rpow (by positivity), Real.log_mul (by norm_num) hR_pos.ne'] at hlog
  have hp_ge_ceil :
      (Real.log K + (1 + δ / 2) * Real.log 2) / ((δ / 2) * Real.log 2) ≤ (p : ℝ) := by
    calc
      (Real.log K + (1 + δ / 2) * Real.log 2) / ((δ / 2) * Real.log 2)
          ≤ (Nat.ceil ((Real.log K + (1 + δ / 2) * Real.log 2) / ((δ / 2) * Real.log 2)) : ℝ) :=
            Nat.le_ceil _
      _ ≤ (p : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 3 _) hpP₀)
  have hconst_le : Real.log K + (1 + δ / 2) * Real.log 2 ≤ (δ / 2) * Real.log 2 * (p : ℝ) := by
    have h := (div_le_iff₀ (mul_pos hε hlog2_pos)).mp hp_ge_ceil
    linarith
  have h1e_pos : 0 < 1 + δ / 2 := by linarith
  have hcoef : (1 + δ / 2) * (1 - δ) ≤ 1 - δ / 2 := by nlinarith
  have hstep :
      (1 + δ / 2) * ((1 - δ) * (p : ℝ) * Real.log 2) ≤
        (1 + δ / 2) * Real.log (radical (mersenne p) : ℝ) := by
    have hmul : (1 + δ / 2) * (1 - δ) * ((p : ℝ) * Real.log 2) ≤
        (1 - δ / 2) * ((p : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith
  exact le_of_mul_le_mul_left hstep h1e_pos

/-- Under `ABCConjectureStmt`, the greatest prime factor of `M_p` satisfies
`P^+(M_p) ≥ (1 - δ) * log 2 * p^2 / log p` for all sufficiently large primes `p`. -/
theorem abc_mersenne_largest_prime_factor_quadratic_div_log (hABC : ABCConjectureStmt) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (1 - δ) * Real.log 2 * (p : ℝ) ^ 2 / Real.log (p : ℝ) ≤
        (maxPrimeFac (mersenne p) : ℝ) := by
  intro δ hδ0 hδ1
  obtain ⟨P₀, hP₀3, hlog_rad⟩ := abc_log_radical_mersenne_lower_eabc hABC hδ0 hδ1
  refine ⟨P₀, fun p hp hpP₀ ↦ ?_⟩
  have hp3 : 3 ≤ p := le_trans hP₀3 hpP₀
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlog2_lt_logp : Real.log 2 < Real.log (p : ℝ) :=
    Real.log_lt_log (by norm_num) (by linarith)
  set P₁ : ℕ := maxPrimeFac (mersenne p)
  have hP₁_ge1 : 1 ≤ P₁ := by
    have hmin_mem : (mersenne p).minFac ∈ (mersenne p).primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (one_lt_mersenne.mpr hp.one_lt).ne',
          Nat.minFac_dvd _, mersenne_ne_zero.mpr hp.ne_zero⟩
    have hle : (mersenne p).minFac ≤ P₁ := Finset.le_sup (f := id) hmin_mem
    have h2 := (Nat.minFac_prime (one_lt_mersenne.mpr hp.one_lt).ne').one_le
    omega
  have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hbig : (p : ℝ) ^ 2 < (P₁ : ℝ)
  · have hratio : (1 - δ) * Real.log 2 / Real.log (p : ℝ) ≤ 1 := by
      rw [div_le_one hlogp_pos]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    calc
      (1 - δ) * Real.log 2 * (p : ℝ) ^ 2 / Real.log (p : ℝ)
          = ((1 - δ) * Real.log 2 / Real.log (p : ℝ)) * (p : ℝ) ^ 2 := by ring
      _ ≤ 1 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (p : ℝ) ^ 2 := one_mul _
      _ ≤ (P₁ : ℝ) := hbig.le
  · push Not at hbig
    have hlogP₁_le : Real.log (P₁ : ℝ) ≤ 2 * Real.log (p : ℝ) := by
      have h := Real.log_le_log hP₁_pos hbig
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hω_le : (omega (mersenne p) : ℝ) ≤ (P₁ : ℝ) / (2 * (p : ℝ)) := by
      have hnat : omega (mersenne p) ≤ P₁ / (2 * p) :=
        mersenne_prime_omega_le_maxPrime_div hp hp2
      have hmul : omega (mersenne p) * (2 * p) ≤ P₁ :=
        le_trans (Nat.mul_le_mul_right (2 * p) hnat) (Nat.div_mul_le_self P₁ (2 * p))
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hmul
    have hlog_rad_le : Real.log (radical (mersenne p) : ℝ) ≤
        (omega (mersenne p) : ℝ) * Real.log (P₁ : ℝ) := by
      have hnat := radical_le_maxPrimeFac_pow_omega_eabc (mersenne p)
      have hR_pos : (0 : ℝ) < (radical (mersenne p) : ℝ) :=
        Nat.cast_pos.mpr (radical_pos_eabc (mersenne p))
      have hreal : (radical (mersenne p) : ℝ) ≤ (P₁ : ℝ) ^ omega (mersenne p) := by
        exact_mod_cast hnat
      have hlog := Real.log_le_log hR_pos hreal
      rwa [Real.log_pow] at hlog
    have hlogP₁_nn : 0 ≤ Real.log (P₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₁_ge1)
    have hchain :
        (1 - δ) * (p : ℝ) * Real.log 2 ≤ (P₁ : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
      calc
        (1 - δ) * (p : ℝ) * Real.log 2
            ≤ Real.log (radical (mersenne p) : ℝ) := hlog_rad p hp hpP₀
        _ ≤ (omega (mersenne p) : ℝ) * Real.log (P₁ : ℝ) := hlog_rad_le
        _ ≤ ((P₁ : ℝ) / (2 * (p : ℝ))) * (2 * Real.log (p : ℝ)) :=
            mul_le_mul hω_le hlogP₁_le hlogP₁_nn (by positivity)
        _ = (P₁ : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
            field_simp [hp_pos.ne']
    rw [div_le_iff₀ hlogp_pos]
    have hmul := (le_div_iff₀ hp_pos).mp hchain
    linarith

/-! ### Block 5 — `PastenDec2026ABCStmt C` Super-Polynomial `rad(M_n)` & `P^+(M_p)` -/

/-- Under `PastenDec2026ABCStmt C`, `rad(M_n)` grows faster than every polynomial power of `n`. -/
theorem pasten_dec2026_mersenne_rad_poly_tower {C : ℝ} (hPasten : PastenDec2026ABCStmt C)
    {A : ℝ} (hA : 0 < A) :
    ∃ cA : ℝ, 0 < cA ∧ ∀ n : ℕ, 1 ≤ n →
      cA * ((n : ℝ) * Real.log 2) ^ A ≤ (radical (mersenne n) : ℝ) := by
  have hε : 0 < 1 / A := div_pos one_pos hA
  obtain ⟨hK_pos, hSub⟩ := pasten_dec2026_imp_subexponential_abc_pure hPasten hε
  set K : ℝ := Real.exp (C * Real.exp (C / (1 / A)) / Real.log (Real.log 3))
  refine ⟨1 / (2 * K ^ A), by positivity, fun n hn ↦ ?_⟩
  have h := hSub 1 (mersenne n) (2 ^ n) one_pos (mersenne_pos.mpr hn)
    (by rw [add_comm, succ_mersenne]) (Nat.coprime_one_left _)
  rw [radical_mersenne_triple_eq_eabc hn] at h
  have hR_pos : (0 : ℝ) < (radical (mersenne n) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos_eabc (mersenne n))
  have hlog_lhs : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    push_cast
    exact Real.log_pow 2 n
  rw [hlog_lhs] at h
  have h' : (n : ℝ) * Real.log 2 ≤ K * (2 * (radical (mersenne n) : ℝ)) ^ (1 / A) := by
    push_cast at h
    exact h
  have hpow := Real.rpow_le_rpow (by positivity) h' hA.le
  rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (radical (mersenne n) : ℝ)),
    one_div_mul_cancel hA.ne', Real.rpow_one] at hpow
  have hdenom_pos : 0 < 2 * K ^ A := by positivity
  rw [one_div, inv_mul_le_iff₀ hdenom_pos]
  linarith

/-- Under `PastenDec2026ABCStmt C`, `log(2 * rad(M_n)) ≥ (1 / (2C)) * log n * log(log n)` for all
sufficiently large `n`. -/
theorem pasten_dec2026_mersenne_rad_log_loglog {C : ℝ} (hPasten : PastenDec2026ABCStmt C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (1 / (2 * C)) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Real.log (2 * (radical (mersenne n) : ℝ)) := by
  have hC : 0 < C := hPasten.1
  obtain ⟨c₂, hc₂, hpoly⟩ := pasten_dec2026_mersenne_rad_poly_tower hPasten (by norm_num : (0 : ℝ) < 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N₀ : ℕ := max 16 (Nat.ceil (1 / (c₂ * (Real.log 2) ^ 2)) + 1)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have hlt : Real.exp 1 < (n : ℝ) := lt_trans Real.exp_one_lt_d9 (by linarith)
    have h := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hn_ge_rad : (n : ℝ) ≤ 2 * (radical (mersenne n) : ℝ) := by
    have hceil : 1 / (c₂ * (Real.log 2) ^ 2) ≤ (n : ℝ) := by
      calc
        1 / (c₂ * (Real.log 2) ^ 2)
            ≤ (Nat.ceil (1 / (c₂ * (Real.log 2) ^ 2)) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 16 _) hn)
    have hmul1 : 1 ≤ c₂ * (Real.log 2) ^ 2 * (n : ℝ) := by
      have h := (div_le_iff₀ (by positivity : 0 < c₂ * (Real.log 2) ^ 2)).mp hceil
      linarith
    have hpoly_n := hpoly n (by omega)
    rw [Real.rpow_two] at hpoly_n
    have hsq_eq : c₂ * ((n : ℝ) * Real.log 2) ^ 2 = (c₂ * (Real.log 2) ^ 2 * (n : ℝ)) * (n : ℝ) := by
      ring
    rw [hsq_eq] at hpoly_n
    have hrad_ge_n : (n : ℝ) ≤ (radical (mersenne n) : ℝ) := by
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (c₂ * (Real.log 2) ^ 2 * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hmul1 hn_pos.le
        _ ≤ (radical (mersenne n) : ℝ) := hpoly_n
    linarith
  set u : ℝ := Real.log (2 * (radical (mersenne n) : ℝ))
  have hu_ge_logn : Real.log (n : ℝ) ≤ u := Real.log_le_log hn_pos hn_ge_rad
  have hu_gt1 : 1 < u := lt_of_lt_of_le hlogn_gt1 hu_ge_logn
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have hlogu_ge : Real.log (Real.log (n : ℝ)) ≤ Real.log u :=
    Real.log_le_log hlogn_pos hu_ge_logn
  have h3_le_2n : 3 ≤ 2 ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hP := hPasten.2 1 (mersenne n) (2 ^ n) one_pos (mersenne_pos.mpr (by omega)) h3_le_2n
    (by rw [add_comm, succ_mersenne]) (Nat.coprime_one_left _)
  rw [radical_mersenne_triple_eq_eabc (by omega)] at hP
  have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    push_cast
    exact Real.log_pow 2 n
  have hRcast : ((2 * radical (mersenne n) : ℕ) : ℝ) = 2 * (radical (mersenne n) : ℝ) := by
    push_cast; ring
  rw [hlog2n, hRcast] at hP
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]
        nlinarith
      exact le_of_sq_le_sq h1 (by linarith)
    nlinarith
  have hlog_nlog2 : Real.log (n : ℝ) / 2 ≤ Real.log ((n : ℝ) * Real.log 2) := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_le
    rwa [Real.log_sqrt hn_pos.le] at h
  have hP_mul : Real.log ((n : ℝ) * Real.log 2) * Real.log u ≤ C * u :=
    (le_div_iff₀ hlogu_pos).mp hP
  have hchain : (1 / 2 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ C * u := by
    calc
      (1 / 2 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
          = (Real.log (n : ℝ) / 2) * Real.log (Real.log (n : ℝ)) := by ring
      _ ≤ Real.log ((n : ℝ) * Real.log 2) * Real.log u :=
          mul_le_mul hlog_nlog2 hlogu_ge hloglogn_pos.le (by linarith)
      _ ≤ C * u := hP_mul
  have hdiv := (div_le_iff₀ hC).mpr (by linarith :
    (1 / 2 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ u * C)
  calc
    (1 / (2 * C)) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
        = (1 / 2 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / C := by ring
    _ ≤ u := hdiv

/-- Under `PastenDec2026ABCStmt C`, the greatest prime factor of `M_p` satisfies
`P^+(M_p) ≥ (1 / (4C)) * p * log(log p)` for all sufficiently large primes `p`. -/
theorem pasten_dec2026_mersenne_largest_prime_factor_loglog {C : ℝ}
    (hPasten : PastenDec2026ABCStmt C) :
    ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (1 / (4 * C)) * (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤
        (maxPrimeFac (mersenne p) : ℝ) := by
  have hC : 0 < C := hPasten.1
  obtain ⟨N₀, hN₀⟩ := pasten_dec2026_mersenne_rad_log_loglog hPasten
  set P₀ : ℕ :=
    max (max N₀ 16)
      (max (Nat.ceil (Real.exp (Real.exp (4 * C))) + 1)
        (Nat.ceil ((1 / (4 * C)) ^ 2) + 1))
  refine ⟨P₀, fun p hp hpP₀ ↦ ?_⟩
  have hpN₀ : N₀ ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hpP₀)
  have hp16 : 16 ≤ p := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hpP₀)
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
  have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
    have hlt : Real.exp 1 < (p : ℝ) := lt_trans Real.exp_one_lt_d9 (by linarith)
    have h := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at h
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hloglogp_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos hlogp_gt1
  have hloglogp_ge : 4 * C ≤ Real.log (Real.log (p : ℝ)) := by
    have h1 : Real.exp (Real.exp (4 * C)) ≤ (p : ℝ) := by
      calc
        Real.exp (Real.exp (4 * C))
            ≤ (Nat.ceil (Real.exp (Real.exp (4 * C))) : ℝ) := Nat.le_ceil _
        _ ≤ (p : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _)
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hpP₀))
    have h2 : Real.exp (4 * C) ≤ Real.log (p : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  set P₁ : ℕ := maxPrimeFac (mersenne p)
  have hP₁_ge1 : 1 ≤ P₁ := by
    have hmin_mem : (mersenne p).minFac ∈ (mersenne p).primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (one_lt_mersenne.mpr hp.one_lt).ne',
          Nat.minFac_dvd _, mersenne_ne_zero.mpr hp.ne_zero⟩
    have hle : (mersenne p).minFac ≤ P₁ := Finset.le_sup (f := id) hmin_mem
    have h2 := (Nat.minFac_prime (one_lt_mersenne.mpr hp.one_lt).ne').one_le
    omega
  have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hbig : (p : ℝ) ^ 2 < (P₁ : ℝ)
  · have hsqrt_ge : 1 / (4 * C) ≤ Real.sqrt (p : ℝ) := by
      have hsq : (1 / (4 * C)) ^ 2 ≤ (p : ℝ) := by
        calc
          (1 / (4 * C)) ^ 2 ≤ (Nat.ceil ((1 / (4 * C)) ^ 2) : ℝ) := Nat.le_ceil _
          _ ≤ (p : ℝ) := by
              exact_mod_cast le_trans (Nat.le_succ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hpP₀))
      calc
        1 / (4 * C) = Real.sqrt ((1 / (4 * C)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hsq
    have hll_le_sqrt : Real.log (Real.log (p : ℝ)) ≤ Real.sqrt (p : ℝ) := by
      calc
        Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) :=
          (Real.log_le_sub_one_of_pos hlogp_pos).trans (by linarith)
        _ ≤ Real.sqrt (p : ℝ) := log_le_sqrt_eabc hp_pos
    have hprod : (1 / (4 * C)) * Real.log (Real.log (p : ℝ)) ≤ (p : ℝ) := by
      calc
        (1 / (4 * C)) * Real.log (Real.log (p : ℝ))
            ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
              mul_le_mul hsqrt_ge hll_le_sqrt hloglogp_pos.le (Real.sqrt_nonneg _)
        _ = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    calc
      (1 / (4 * C)) * (p : ℝ) * Real.log (Real.log (p : ℝ))
          = ((1 / (4 * C)) * Real.log (Real.log (p : ℝ))) * (p : ℝ) := by ring
      _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hprod hp_pos.le
      _ = (p : ℝ) ^ 2 := (sq (p : ℝ)).symm
      _ ≤ (P₁ : ℝ) := hbig.le
  · push Not at hbig
    have hlog2_le : Real.log 2 ≤ (1 / (4 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
      have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have h1 : 1 ≤ (1 / (4 * C)) * Real.log (Real.log (p : ℝ)) := by
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        exact hloglogp_ge
      calc
        Real.log 2 ≤ 1 * 1 := by linarith
        _ ≤ ((1 / (4 * C)) * Real.log (Real.log (p : ℝ))) * Real.log (p : ℝ) :=
            mul_le_mul h1 hlogp_gt1.le zero_le_one (by positivity)
        _ = (1 / (4 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by ring
    have hR_pos : (0 : ℝ) < (radical (mersenne p) : ℝ) :=
      Nat.cast_pos.mpr (radical_pos_eabc (mersenne p))
    have hlog_rad_ge :
        (1 / (4 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤
          Real.log (radical (mersenne p) : ℝ) := by
      have h2R := hN₀ p hpN₀
      rw [Real.log_mul (by norm_num) hR_pos.ne'] at h2R
      have hhalf :
          (1 / (2 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) =
            (1 / (4 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) +
              (1 / (4 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by ring
      linarith
    have hlogP₁_le : Real.log (P₁ : ℝ) ≤ 2 * Real.log (p : ℝ) := by
      have h := Real.log_le_log hP₁_pos hbig
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hω_le : (omega (mersenne p) : ℝ) ≤ (P₁ : ℝ) / (2 * (p : ℝ)) := by
      have hnat : omega (mersenne p) ≤ P₁ / (2 * p) :=
        mersenne_prime_omega_le_maxPrime_div hp hp2
      have hmul : omega (mersenne p) * (2 * p) ≤ P₁ :=
        le_trans (Nat.mul_le_mul_right (2 * p) hnat) (Nat.div_mul_le_self P₁ (2 * p))
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hmul
    have hlog_rad_le : Real.log (radical (mersenne p) : ℝ) ≤
        (omega (mersenne p) : ℝ) * Real.log (P₁ : ℝ) := by
      have hnat := radical_le_maxPrimeFac_pow_omega_eabc (mersenne p)
      have hreal : (radical (mersenne p) : ℝ) ≤ (P₁ : ℝ) ^ omega (mersenne p) := by
        exact_mod_cast hnat
      have hlog := Real.log_le_log hR_pos hreal
      rwa [Real.log_pow] at hlog
    have hlogP₁_nn : 0 ≤ Real.log (P₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hP₁_ge1)
    have hchain :
        (1 / (4 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤
          (P₁ : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
      calc
        (1 / (4 * C)) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))
            ≤ Real.log (radical (mersenne p) : ℝ) := hlog_rad_ge
        _ ≤ (omega (mersenne p) : ℝ) * Real.log (P₁ : ℝ) := hlog_rad_le
        _ ≤ ((P₁ : ℝ) / (2 * (p : ℝ))) * (2 * Real.log (p : ℝ)) :=
            mul_le_mul hω_le hlogP₁_le hlogP₁_nn (by positivity)
        _ = (P₁ : ℝ) * Real.log (p : ℝ) / (p : ℝ) := by
            field_simp [hp_pos.ne']
    have hmul := (le_div_iff₀ hp_pos).mp hchain
    have hcancel :
        Real.log (p : ℝ) * ((1 / (4 * C)) * (p : ℝ) * Real.log (Real.log (p : ℝ))) ≤
          Real.log (p : ℝ) * (P₁ : ℝ) := by linarith
    exact le_of_mul_le_mul_left hcancel hlogp_pos

/-! ### Block 6 — Cumulative Log-Radical Sum Bounds -/

/-- Unconditional cumulative log-radical lower bound: `∑_{3 ≤ p ≤ x} log p ≤ ∑ log rad(M_p)`. -/
theorem mersenne_sum_log_radical_unconditional (x : ℕ) :
    ∑ p ∈ (Finset.Icc 3 x).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 3 x).filter Nat.Prime, Real.log (radical (mersenne p) : ℝ) := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hpp⟩
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hIcc).1
  have hp2 : p ≠ 2 := by omega
  set q := (mersenne p).minFac
  have hqp : q.Prime := Nat.minFac_prime (one_lt_mersenne.mpr hpp.one_lt).ne'
  have hqdvd : q ∣ mersenne p := Nat.minFac_dvd (mersenne p)
  have hq_ge : 2 * p + 1 ≤ q := (euler_lagrange_mersenne_divisor hpp hp2 hqp hqdvd).2.2.1
  have hq_mem : q ∈ (mersenne p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, mersenne_ne_zero.mpr hpp.ne_zero⟩
  have hq_dvd_rad : q ∣ radical (mersenne p) := Finset.dvd_prod_of_mem id hq_mem
  have hp_le_rad : p ≤ radical (mersenne p) :=
    le_trans (by omega : p ≤ q) (Nat.le_of_dvd (radical_pos_eabc _) hq_dvd_rad)
  exact Real.log_le_log (Nat.cast_pos.mpr hpp.pos) (by exact_mod_cast hp_le_rad)

/-- Under `ABCConjectureStmt`, the cumulative log-radical sum grows quadratically:
`(1 - δ) log 2 * ∑_{X₀ ≤ p ≤ x} p ≤ ∑_{X₀ ≤ p ≤ x} log rad(M_p)`. -/
theorem mersenne_sum_log_radical_of_abc (hABC : ABCConjectureStmt) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      (1 - δ) * Real.log 2 * (∑ p ∈ (Finset.Icc X₀ x).filter Nat.Prime, (p : ℝ)) ≤
        ∑ p ∈ (Finset.Icc X₀ x).filter Nat.Prime, Real.log (radical (mersenne p) : ℝ) := by
  intro δ hδ0 hδ1
  obtain ⟨P₀, _, hlog_rad⟩ := abc_log_radical_mersenne_lower_eabc hABC hδ0 hδ1
  refine ⟨P₀, fun x _ ↦ ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hpp⟩
  have hpP₀ : P₀ ≤ p := (Finset.mem_Icc.mp hIcc).1
  have h := hlog_rad p hpp hpP₀
  linarith

/-! ### Block 7 — Mersenne Divisibility Chains & `Ω(1/η)` Degree Lower Bound on `JointRadicalBound` Wall 2 -/

private theorem radical_finset_prod_of_pairwise_coprime_eabc {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (hne : ∀ i ∈ s, f i ≠ 0)
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ Nat.Coprime (f i) (f j))) :
    radical (∏ i ∈ s, f i) = ∏ i ∈ s, radical (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, radical, Nat.primeFactors_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_ne : f a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs_ne : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      rw [Nat.coprime_prod_right_iff]
      intro i hi
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun heq ↦ ha (heq ▸ hi))
    rw [radical_mul_of_coprime_eabc ha_ne hs_ne hcop_a,
      ih (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
        (hcop.mono (by intro i hi; exact Finset.mem_insert_of_mem hi))]

private theorem radical_mersenne_finset_prod_eabc {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (p : ι → ℕ) (hp : ∀ i ∈ s, (p i).Prime)
    (hinj : Set.InjOn p (s : Set ι)) :
    radical (∏ i ∈ s, 1 * mersenne (p i) * 2 ^ (p i)) =
      2 * ∏ i ∈ s, radical (mersenne (p i)) := by
  have hprod_eq :
      ∏ i ∈ s, 1 * mersenne (p i) * 2 ^ (p i) =
        (∏ i ∈ s, mersenne (p i)) * 2 ^ (∑ i ∈ s, p i) := by
    simp only [one_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_eq]
  have hsum_pos : 1 ≤ ∑ i ∈ s, p i := by
    rcases hs with ⟨i₀, hi₀⟩
    calc
      1 ≤ p i₀ := (hp i₀ hi₀).one_le
      _ ≤ ∑ i ∈ s, p i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀
  have hm_ne : ∏ i ∈ s, mersenne (p i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ mersenne_ne_zero.mpr (hp i hi).ne_zero
  have h2_ne : 2 ^ (∑ i ∈ s, p i) ≠ 0 := pow_ne_zero _ (by decide)
  have hcop2 : Nat.Coprime (∏ i ∈ s, mersenne (p i)) (2 ^ (∑ i ∈ s, p i)) := by
    rw [Nat.coprime_prod_left_iff]
    intro i hi
    exact (mersenne_odd.mpr (hp i hi).ne_zero).coprime_two_right.pow_right _
  have hpair : Set.Pairwise (s : Set ι) (fun i j ↦ Nat.Coprime (mersenne (p i)) (mersenne (p j))) := by
    intro i hi j hj hne
    exact coprime_mersenne_primes (hp i hi) (hp j hj) (fun heq ↦ hne (hinj hi hj heq))
  rw [radical_mul_of_coprime_eabc hm_ne h2_ne hcop2, radical_two_pow_eabc hsum_pos,
    radical_finset_prod_of_pairwise_coprime_eabc s (fun i ↦ mersenne (p i))
      (fun i hi ↦ mersenne_ne_zero.mpr (hp i hi).ne_zero) hpair,
    mul_comm]

/-- For injective prime-valued exponents `p : Fin k → ℕ` (`k > 0`), the joint radical of the
`k` Mersenne triples `(1, M_{p_i}, 2^{p_i})` factors completely:
`rad(∏ i, 1 * M_{p_i} * 2^{p_i}) = 2 * ∏ i, rad(M_{p_i})`. -/
theorem jointRadicalBound_mersenne_coprime_rad_eq {k : ℕ} (hk : 0 < k) (p : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    radical (∏ i : Fin k, 1 * mersenne (p i) * 2 ^ (p i)) =
      2 * ∏ i : Fin k, radical (mersenne (p i)) :=
  radical_mersenne_finset_prod_eabc Finset.univ
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p (fun i _ ↦ hp i) (fun _ _ _ _ h ↦ hinj h)

private theorem radical_mul_of_dvd_eabc {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : a ∣ b) :
    radical (a * b) = radical b := by
  unfold radical
  congr 1
  rw [Nat.primeFactors_mul ha hb]
  exact Finset.union_eq_right.mpr fun q hqa ↦
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hqa, dvd_trans (Nat.dvd_of_mem_primeFactors hqa) hdvd, hb⟩

private theorem finsupp_prod_fin2_eabc {R : Type*} [CommMonoid R] (d : Fin 2 →₀ ℕ) (g : Fin 2 → R) :
    d.prod (fun i e ↦ g i ^ e) = g 0 ^ (d 0) * g 1 ^ (d 1) := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]

private theorem eval_poly_aeval_curve_eabc (P : MvPolynomial (Fin 2) ℚ) (m : ℕ) (t : ℚ) :
    Polynomial.eval t
      (MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ m] : Fin 2 → Polynomial ℚ) P) =
      MvPolynomial.aeval ![t, t ^ m] P := by
  have hcomp :
      (Polynomial.aeval t).comp
          (MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ m] : Fin 2 → Polynomial ℚ)) =
        MvPolynomial.aeval (![t, t ^ m] : Fin 2 → ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    match i with
    | 0 =>
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Polynomial.aeval_X]
    | 1 =>
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, map_pow, Polynomial.aeval_X]
  have h := congrArg (fun φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ ↦ φ P) hcomp
  simpa only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id] using h

private theorem eval_poly_aeval_slice_eabc (P : MvPolynomial (Fin 2) ℚ) (t y : ℚ) :
    Polynomial.eval y
      (MvPolynomial.aeval (![Polynomial.C t, Polynomial.X] : Fin 2 → Polynomial ℚ) P) =
      MvPolynomial.aeval ![t, y] P := by
  have hcomp :
      (Polynomial.aeval y).comp
          (MvPolynomial.aeval (![Polynomial.C t, Polynomial.X] : Fin 2 → Polynomial ℚ)) =
        MvPolynomial.aeval (![t, y] : Fin 2 → ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    match i with
    | 0 =>
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    | 1 =>
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.aeval_X]
  have h := congrArg (fun φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ ↦ φ P) hcomp
  simpa only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id] using h

private theorem aeval_slice_as_sum_eabc (P : MvPolynomial (Fin 2) ℚ) (t : ℚ) :
    MvPolynomial.aeval (![Polynomial.C t, Polynomial.X] : Fin 2 → Polynomial ℚ) P =
      ∑ d ∈ P.support, Polynomial.C (P.coeff d * t ^ (d 0)) * Polynomial.X ^ (d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, finsupp_prod_fin2_eabc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq, ← Polynomial.C_pow]
  rw [← mul_assoc, ← Polynomial.C_mul]

private theorem natDegree_aeval_slice_le_degreeOf_eabc (P : MvPolynomial (Fin 2) ℚ) (t : ℚ) :
    (MvPolynomial.aeval (![Polynomial.C t, Polynomial.X] : Fin 2 → Polynomial ℚ) P).natDegree ≤
      P.degreeOf 1 := by
  rw [aeval_slice_as_sum_eabc]
  refine le_trans (Polynomial.natDegree_sum_le P.support _) (Finset.sup_le fun d hd ↦ ?_)
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (MvPolynomial.monomial_le_degreeOf 1 hd)

private theorem exists_rat_ge_two_aeval_slice_ne_zero_eabc {P : MvPolynomial (Fin 2) ℚ}
    (hP : P ≠ 0) :
    ∃ t : ℚ, 2 ≤ t ∧
      MvPolynomial.aeval (![Polynomial.C t, Polynomial.X] : Fin 2 → Polynomial ℚ) P ≠ 0 := by
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨d₀, hd₀⟩ := hsupp_ne
  set j : ℕ := d₀ 1
  set h_j : Polynomial ℚ :=
    ∑ d ∈ P.support.filter (fun d ↦ d 1 = j), Polynomial.C (P.coeff d) * Polynomial.X ^ (d 0)
  have hcoeff_eq : ∀ t : ℚ,
      (MvPolynomial.aeval (![Polynomial.C t, Polynomial.X] : Fin 2 → Polynomial ℚ) P).coeff j =
        Polynomial.eval t h_j := by
    intro t
    rw [aeval_slice_as_sum_eabc, Polynomial.finsetSum_coeff,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  have h_j_ne : h_j ≠ 0 := by
    intro h0
    have hc : h_j.coeff (d₀ 0) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcalc : h_j.coeff (d₀ 0) = P.coeff d₀ := by
      simp only [h_j, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single d₀]
      · simp only [↓reduceIte]
      · intro d hd hne
        have hd1 : d 1 = d₀ 1 := (Finset.mem_filter.mp hd).2
        have hd0 : d 0 ≠ d₀ 0 := by
          intro heq0
          apply hne
          ext i
          match i with
          | 0 => exact heq0
          | 1 => exact hd1
        have hd0' : d₀ 0 ≠ d 0 := hd0.symm
        simp only [hd0', ↓reduceIte]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr (show d₀ ∈ P.support ∧ d₀ 1 = j from ⟨hd₀, rfl⟩)) hnot
    rw [hcalc] at hc
    exact (MvPolynomial.mem_support_iff.mp hd₀) hc
  by_contra hall
  push Not at hall
  set I : Finset ℕ := Finset.Icc 2 (h_j.natDegree + 2)
  have hsub : I.image (fun k : ℕ ↦ (k : ℚ)) ⊆ h_j.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hslice0 := hall (k : ℚ) hk2
    have hev0 : Polynomial.eval (k : ℚ) h_j = 0 := by
      rw [← hcoeff_eq (k : ℚ), hslice0, Polynomial.coeff_zero]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h_j_ne).mpr hev0)
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ℚ)) (I : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.cast_injective h
  have hcard1 : I.card ≤ h_j.natDegree := by
    calc
      I.card = (I.image (fun k : ℕ ↦ (k : ℚ))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ h_j.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ h_j.roots.card := Multiset.toFinset_card_le _
      _ ≤ h_j.natDegree := Polynomial.card_roots' h_j
  have hcard2 : I.card = h_j.natDegree + 1 := by
    simp only [I, Nat.card_Icc]
    omega
  omega

/-- If `(P, C)` witnesses `JointRadicalBoundStmt` at `k = 2, η > 0`, then `P` vanishes identically
along every power curve `(t, t^m)` with `m ≥ 2` and `η * (m + 1) < 1`. -/
theorem jointRadicalBound_vanishes_on_power_curve {η : ℝ}
    {P : MvPolynomial (Fin 2) ℚ} {C : ℝ} (hC : 0 < C)
    (hJRB : ∀ (a b c : Fin 2 → ℕ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
      (∀ i, Nat.Coprime (a i) (b i)) →
      MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin 2, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ))
    {m : ℕ} (hm : 2 ≤ m) (hηm : η * ((m : ℝ) + 1) < 1) :
    ∀ t : ℚ, MvPolynomial.aeval ![t, t ^ m] P = 0 := by
  set γ : ℝ := 1 - η * ((m : ℝ) + 1)
  have hγ_pos : 0 < γ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Q₀ : ℕ := max 1 (Nat.ceil (Real.log (2 * C) / (γ * Real.log 2)) + 1)
  have hroot : ∀ q : ℕ, Q₀ ≤ q →
      MvPolynomial.aeval ![((2 : ℚ) ^ q)⁻¹, (((2 : ℚ) ^ q)⁻¹) ^ m] P = 0 := by
    intro q hqQ₀
    have hq1 : 1 ≤ q := le_trans (le_max_left _ _) hqQ₀
    have hmq1 : 1 ≤ m * q := by
      calc
        1 ≤ 2 * 1 := by decide
        _ ≤ m * q := Nat.mul_le_mul hm hq1
    let a : Fin 2 → ℕ := ![1, 1]
    let b : Fin 2 → ℕ := ![mersenne q, mersenne (m * q)]
    let c : Fin 2 → ℕ := ![2 ^ q, 2 ^ (m * q)]
    have ha_pos : ∀ i, 0 < a i := fun i ↦ by match i with | 0 => decide | 1 => decide
    have hb_pos : ∀ i, 0 < b i := fun i ↦ by
      match i with
      | 0 => exact mersenne_pos.mpr hq1
      | 1 => exact mersenne_pos.mpr hmq1
    have hadd : ∀ i, a i + b i = c i := fun i ↦ by
      match i with
      | 0 => simp only [a, b, c, Matrix.cons_val_zero, add_comm, succ_mersenne]
      | 1 => simp only [a, b, c, Matrix.cons_val_one, Matrix.cons_val_zero, add_comm, succ_mersenne]
    have hcop : ∀ i, Nat.Coprime (a i) (b i) := fun i ↦ by
      match i with
      | 0 => exact Nat.coprime_one_left _
      | 1 => exact Nat.coprime_one_left _
    have hratio_eq :
        (fun i : Fin 2 ↦ (a i : ℚ) / (c i : ℚ)) =
          ![((2 : ℚ) ^ q)⁻¹, (((2 : ℚ) ^ q)⁻¹) ^ m] := by
      ext i
      match i with
      | 0 => simp only [a, c, Matrix.cons_val_zero, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]
      | 1 => simp only [a, c, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, Nat.cast_pow,
          Nat.cast_ofNat, one_div, inv_pow, ← pow_mul, mul_comm m q]
    by_contra hne0
    have hne0' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 := by
      rwa [hratio_eq]
    have hbound := hJRB a b c ha_pos hb_pos hadd hcop hne0'
    have hrad_le : radical (∏ i : Fin 2, a i * b i * c i) ≤ 2 * 2 ^ (m * q) := by
      have hprod :
          ∏ i : Fin 2, a i * b i * c i = (mersenne q * mersenne (m * q)) * 2 ^ ((m + 1) * q) := by
        rw [Fin.prod_univ_two]
        simp only [a, b, c, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        have hpow : 2 ^ q * 2 ^ (m * q) = 2 ^ ((m + 1) * q) := by
          rw [← pow_add]
          congr 1
          ring
        calc
          mersenne q * 2 ^ q * (mersenne (m * q) * 2 ^ (m * q))
              = (mersenne q * mersenne (m * q)) * (2 ^ q * 2 ^ (m * q)) := by ring
          _ = (mersenne q * mersenne (m * q)) * 2 ^ ((m + 1) * q) := by rw [hpow]
      rw [hprod]
      have hm1_ne : mersenne q ≠ 0 := mersenne_ne_zero.mpr (by omega)
      have hm2_ne : mersenne (m * q) ≠ 0 := mersenne_ne_zero.mpr (by omega)
      have h2_ne : 2 ^ ((m + 1) * q) ≠ 0 := pow_ne_zero _ (by decide)
      have hodd_prod : Odd (mersenne q * mersenne (m * q)) :=
        (mersenne_odd.mpr (by omega)).mul (mersenne_odd.mpr (by omega))
      have hcop2 : Nat.Coprime (mersenne q * mersenne (m * q)) (2 ^ ((m + 1) * q)) :=
        hodd_prod.coprime_two_right.pow_right _
      have hdvd_m : mersenne q ∣ mersenne (m * q) :=
        mersenne_dvd_mersenne_iff.mpr (dvd_mul_left q m)
      have hmq_pos : 1 ≤ (m + 1) * q := by
        calc
          1 ≤ 1 * 1 := by decide
          _ ≤ (m + 1) * q := Nat.mul_le_mul (by omega) hq1
      rw [radical_mul_of_coprime_eabc (mul_ne_zero hm1_ne hm2_ne) h2_ne hcop2,
        radical_two_pow_eabc hmq_pos, radical_mul_of_dvd_eabc hm1_ne hm2_ne hdvd_m, mul_comm]
      have hle1 : radical (mersenne (m * q)) ≤ mersenne (m * q) := radical_le_self_eabc hm2_ne
      have hle2 : mersenne (m * q) ≤ 2 ^ (m * q) := by have := succ_mersenne (m * q); omega
      exact Nat.mul_le_mul_left 2 (le_trans hle1 hle2)
    have hprod_c :
        (∏ i : Fin 2, (c i : ℝ)) ^ (1 - η) =
          (2 : ℝ) ^ (((1 - η) * ((m : ℝ) + 1)) * (q : ℝ)) := by
      rw [Fin.prod_univ_two]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_add, ← Real.rpow_natCast 2 (q + m * q), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    have hrhs_le :
        C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) ≤
          (2 * C) * (2 : ℝ) ^ ((m : ℝ) * (q : ℝ)) := by
      have hcast : (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) ≤ 2 * (2 : ℝ) ^ (m * q) := by
        exact_mod_cast hrad_le
      have hpow_eq : (2 : ℝ) ^ (m * q) = (2 : ℝ) ^ ((m : ℝ) * (q : ℝ)) := by
        rw [← Real.rpow_natCast 2 (m * q), Nat.cast_mul]
      rw [hpow_eq] at hcast
      have := mul_le_mul_of_nonneg_left hcast hC.le
      linarith
    have hgt : (2 * C) * (2 : ℝ) ^ ((m : ℝ) * (q : ℝ)) <
        (2 : ℝ) ^ (((1 - η) * ((m : ℝ) + 1)) * (q : ℝ)) := by
      have hq_gt : Real.log (2 * C) / (γ * Real.log 2) < (q : ℝ) := by
        have h1 : Real.log (2 * C) / (γ * Real.log 2) ≤
            (Nat.ceil (Real.log (2 * C) / (γ * Real.log 2)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.log (2 * C) / (γ * Real.log 2)) : ℝ) < (q : ℝ) := by
          exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right 1 _) hqQ₀)
        linarith
      have hlog_lt : Real.log (2 * C) < γ * (q : ℝ) * Real.log 2 := by
        have h := (div_lt_iff₀ (mul_pos hγ_pos hlog2_pos)).mp hq_gt
        linarith
      have h2C_lt : 2 * C < (2 : ℝ) ^ (γ * (q : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hexp := Real.exp_lt_exp.mpr hlog_lt
        rw [Real.exp_log (by positivity)] at hexp
        have hcomm : Real.log 2 * (γ * (q : ℝ)) = γ * (q : ℝ) * Real.log 2 := by ring
        rwa [hcomm]
      have hmul := mul_lt_mul_of_pos_right h2C_lt
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((m : ℝ) * (q : ℝ)))
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
      have hexp_eq : γ * (q : ℝ) + (m : ℝ) * (q : ℝ) = ((1 - η) * ((m : ℝ) + 1)) * (q : ℝ) := by
        simp only [γ]
        ring
      rwa [hexp_eq] at hmul
    rw [hprod_c] at hbound
    linarith
  set f : Polynomial ℚ :=
    MvPolynomial.aeval (![Polynomial.X, Polynomial.X ^ m] : Fin 2 → Polynomial ℚ) P
  have hf_zero : f = 0 := by
    by_contra hf_ne
    set I : Finset ℕ := Finset.Icc Q₀ (Q₀ + f.natDegree)
    let r : ℕ → ℚ := fun q ↦ ((2 : ℚ) ^ q)⁻¹
    have hsub : I.image r ⊆ f.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      have hqQ₀ : Q₀ ≤ q := (Finset.mem_Icc.mp hq).1
      have hev : Polynomial.eval (r q) f = 0 := by
        rw [eval_poly_aeval_curve_eabc]
        exact hroot q hqQ₀
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr hev)
    have hinj : Set.InjOn r (I : Set ℕ) := by
      intro a _ b _ hab
      have hpow : (2 : ℚ) ^ a = (2 : ℚ) ^ b := inv_injective hab
      have hstrict : StrictMono (fun k : ℕ ↦ (2 : ℚ) ^ k) :=
        pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)
      exact hstrict.injective hpow
    have hcard1 : I.card ≤ f.natDegree := by
      calc
        I.card = (I.image r).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
    have hcard2 : I.card = f.natDegree + 1 := by
      simp only [I, Nat.card_Icc]
      omega
    omega
  intro t
  rw [← eval_poly_aeval_curve_eabc P m t]
  change Polynomial.eval t f = 0
  rw [hf_zero, Polynomial.eval_zero]

/-- **OPN Wall 2 Degree Lower Bound via Mersenne Divisibility Chains**:
for any `η ∈ (0, 1/3)` and any witness `(P, C)` of `JointRadicalBoundStmt` at `k = 2, η`,
the exceptional polynomial `P` vanishes identically on `(t, t^m)` for every
`m ∈ [2, ⌈1/η⌉ - 2]`, and consequently its `Y`-degree satisfies `⌈1/η⌉ - 3 ≤ P.degreeOf 1`. -/
theorem jointRadicalBound_poly_degreeOf_ge_of_mersenne_chains {η : ℝ} (hη : 0 < η)
    (hη3 : η < 1 / 3) {P : MvPolynomial (Fin 2) ℚ} {C : ℝ} (hP : P ≠ 0) (hC : 0 < C)
    (hJRB : ∀ (a b c : Fin 2 → ℕ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
      (∀ i, Nat.Coprime (a i) (b i)) →
      MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
      (∏ i : Fin 2, (c i : ℝ)) ^ (1 - η) ≤
        C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)) :
    (∀ m ∈ Finset.Icc 2 (Nat.ceil (1 / η) - 2), ∀ t : ℚ, MvPolynomial.aeval ![t, t ^ m] P = 0) ∧
      Nat.ceil (1 / η) - 3 ≤ P.degreeOf 1 := by
  have h1η_gt3 : (3 : ℝ) < 1 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  have hceil_ge4 : 4 ≤ Nat.ceil (1 / η) := by
    have hgt3 : (3 : ℝ) < (Nat.ceil (1 / η) : ℝ) := lt_of_lt_of_le h1η_gt3 (Nat.le_ceil _)
    have hnat : 3 < Nat.ceil (1 / η) := by exact_mod_cast hgt3
    omega
  have hvanish : ∀ m ∈ Finset.Icc 2 (Nat.ceil (1 / η) - 2),
      ∀ t : ℚ, MvPolynomial.aeval ![t, t ^ m] P = 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm2, hm_le⟩
    have hm1_lt : ((m : ℝ) + 1) < 1 / η := by
      have hceil_lt : (Nat.ceil (1 / η) : ℝ) < 1 / η + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hnat_le : m + 1 ≤ Nat.ceil (1 / η) - 1 := by omega
      have hreal_le : ((m + 1 : ℕ) : ℝ) ≤ ((Nat.ceil (1 / η) - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      have hsub : ((Nat.ceil (1 / η) - 1 : ℕ) : ℝ) = (Nat.ceil (1 / η) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil (1 / η)), Nat.cast_one]
      push_cast at hreal_le
      linarith
    have hηm : η * ((m : ℝ) + 1) < 1 := by
      have h := mul_lt_mul_of_pos_left hm1_lt hη
      rwa [mul_one_div_cancel hη.ne'] at h
    exact jointRadicalBound_vanishes_on_power_curve hC hJRB hm2 hηm
  refine ⟨hvanish, ?_⟩
  obtain ⟨t, ht2, hgt_ne⟩ := exists_rat_ge_two_aeval_slice_ne_zero_eabc hP
  set g : Polynomial ℚ :=
    MvPolynomial.aeval (![Polynomial.C t, Polynomial.X] : Fin 2 → Polynomial ℚ) P
  set S : Finset ℕ := Finset.Icc 2 (Nat.ceil (1 / η) - 2)
  have hsub : S.image (fun m : ℕ ↦ t ^ m) ⊆ g.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
    have hev : Polynomial.eval (t ^ m) g = 0 := by
      rw [eval_poly_aeval_slice_eabc]
      exact hvanish m hm t
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgt_ne).mpr hev)
  have hinj : Set.InjOn (fun m : ℕ ↦ t ^ m) (S : Set ℕ) := by
    intro a _ b _ hab
    exact (pow_right_strictMono₀ (by linarith : (1 : ℚ) < t)).injective hab
  have hcard_S : S.card = Nat.ceil (1 / η) - 3 := by
    simp only [S, Nat.card_Icc]
    omega
  calc
    Nat.ceil (1 / η) - 3 = S.card := hcard_S.symm
    _ = (S.image (fun m : ℕ ↦ t ^ m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ ≤ P.degreeOf 1 := natDegree_aeval_slice_le_degreeOf_eabc P t

/-! ### Block 8 — Formal Barrier M2 No-Go Theorem & Squarefree Composite Spoof Witness -/

private theorem radical_eq_self_of_squarefree_eabc {m : ℕ} (hm : m ≠ 0) (hsf : Squarefree m) :
    radical m = m := by
  unfold radical
  have hcongr : ∏ q ∈ m.primeFactors, q = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpos : 1 ≤ m.factorization q :=
      hqp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hq)
    have hle1 : m.factorization q ≤ 1 := by
      by_contra hgt
      have hsq : q ^ 2 ∣ m := (hqp.pow_dvd_iff_le_factorization hm).mpr (by omega)
      have hu : IsUnit q := hsf q (by simpa only [sq] using hsq)
      exact hqp.ne_one (Nat.isUnit_iff.mp hu)
    have heq1 : m.factorization q = 1 := by omega
    rw [heq1, pow_one]
  rw [hcongr]
  have hself := Nat.prod_factorization_pow_eq_self hm
  rwa [Finsupp.prod, Nat.support_factorization] at hself

private theorem weierstrass_prod_lower_eabc (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sub_zero, Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1 := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx ↦ (hfs x hx).1
    have hprod_ge : (1 - f a) * (1 - ∑ x ∈ s, f x) ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) :=
      mul_le_mul_of_nonneg_left (ih hfs) (by linarith)
    nlinarith

private theorem sum_inv_two_pow_odd_eabc (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (2 * k + 3) = (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, mul_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (1 / 2 : ℝ) ^ (2 * N + 3) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ N := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [hpow, pow_succ]
    ring

private theorem sum_inv_two_pow_primes_lt_half_eabc {S : Finset ℕ} (hSp : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (1 / 2 : ℝ) ^ p < 1 / 2 := by
  set N : ℕ := S.sup id
  set T : Finset ℕ := insert 2 ((Finset.range N).image (fun k ↦ 2 * k + 3))
  have hsub : S ⊆ T := by
    intro p hp
    have hpp : p.Prime := hSp p hp
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Finset.mem_insert_self 2 _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      have hp_odd : Odd p := hpp.odd_of_ne_two hp2
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have hp_le_N : p ≤ N := Finset.le_sup (f := id) hp
      rcases hp_odd with ⟨r, hr⟩
      refine ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hle1 : ∑ p ∈ S, (1 / 2 : ℝ) ^ p ≤ ∑ p ∈ T, (1 / 2 : ℝ) ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  have h2not : 2 ∉ (Finset.range N).image (fun k ↦ 2 * k + 3) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    omega
  have hinj : Set.InjOn (fun k : ℕ ↦ 2 * k + 3) (Finset.range N : Set ℕ) :=
    fun _ _ _ _ h ↦ by dsimp only at h; omega
  have hsumT : ∑ p ∈ T, (1 / 2 : ℝ) ^ p =
      (1 / 4 : ℝ) + (1 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
    simp only [T]
    rw [Finset.sum_insert h2not, Finset.sum_image hinj, sum_inv_two_pow_odd_eabc]
    norm_num
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
  linarith

/-- **Formal Barrier M2 No-Go Theorem**:
every nonempty finite family `S` of primes with squarefree `M_p` (regardless of whether `M_p`
is prime or composite!) simultaneously satisfies:
1. `EffectiveABC` with constant `K ≡ 1`;
2. `BakerExplicitABC` with constant `C = 1`;
3. `PastenDec2026` with constant `C = 1`;
4. `JointRadicalBound` with `C = 1, η = 0, P = 1`.
Hence no radical inequality of the *abc* family can distinguish squarefree composite Mersenne
numbers from Mersenne primes. -/
theorem mersenne_abc_barrier_no_go {S : Finset ℕ} (hS : S.Nonempty)
    (hSp : ∀ p ∈ S, p.Prime) (hSqf : ∀ p ∈ S, Squarefree (mersenne p)) :
    (∀ p ∈ S, ∀ ε : ℝ, 0 < ε →
      (2 ^ p : ℝ) < 1 * (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
    (∀ p ∈ S, ∀ ε : ℝ, 0 < ε →
      (2 ^ p : ℝ) < 1 * ε ^ (-(omega (1 * mersenne p * 2 ^ p) : ℤ)) *
        (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
    (∀ p ∈ S,
      Real.log (Real.log ((2 ^ p : ℕ) : ℝ)) ≤
        1 * Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ) /
          Real.log (Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ))) ∧
    ((∏ p ∈ S, (2 ^ p : ℝ)) < (radical (∏ p ∈ S, 1 * mersenne p * 2 ^ p) : ℝ)) := by
  have hrad_p : ∀ p ∈ S, radical (1 * mersenne p * 2 ^ p) = 2 * mersenne p := by
    intro p hp
    have hpp := hSp p hp
    rw [radical_mersenne_triple_eq_eabc hpp.one_le,
      radical_eq_self_of_squarefree_eabc (mersenne_ne_zero.mpr hpp.ne_zero) (hSqf p hp)]
  have h2p_lt_2m : ∀ p ∈ S, 2 ^ p < 2 * mersenne p := by
    intro p hp
    have hpp := hSp p hp
    have hpow4 : 4 ≤ 2 ^ p := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hpp.two_le)
    have hsucc := succ_mersenne p
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: EffectiveABC with K ≡ 1
    intro p hp ε hε
    rw [hrad_p p hp, one_mul]
    have hlt : (2 ^ p : ℝ) < ((2 * mersenne p : ℕ) : ℝ) := by exact_mod_cast h2p_lt_2m p hp
    have hge1 : (1 : ℝ) ≤ ((2 * mersenne p : ℕ) : ℝ) := by
      have hpos : 0 < mersenne p := mersenne_pos.mpr (hSp p hp).pos
      exact_mod_cast (by omega : 1 ≤ 2 * mersenne p)
    have hrpow : ((2 * mersenne p : ℕ) : ℝ) ≤ ((2 * mersenne p : ℕ) : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one ((2 * mersenne p : ℕ) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    exact lt_of_lt_of_le hlt hrpow
  · -- Part 2: BakerExplicitABC with C = 1
    intro p hp ε hε
    set R : ℕ := radical (1 * mersenne p * 2 ^ p)
    set w : ℕ := omega (1 * mersenne p * 2 ^ p)
    have hpp := hSp p hp
    have hR_eq : R = 2 * mersenne p := hrad_p p hp
    have h2p_lt_R : (2 ^ p : ℝ) < (R : ℝ) := by
      rw [hR_eq]
      exact_mod_cast h2p_lt_2m p hp
    have hR_ge6 : 6 ≤ R := by
      have h4 : 4 ≤ 2 ^ p := le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) hpp.two_le)
      have hsucc := succ_mersenne p
      omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_pos : 0 < w := by
      simp only [w, omega_mersenne_triple_eq_eabc hpp.one_le]
      omega
    have hw_posR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
    have h2w_le_R : 2 ^ w ≤ R := by
      unfold R w radical omega
      calc
        2 ^ (1 * mersenne p * 2 ^ p).primeFactors.card
            = ∏ _q ∈ (1 * mersenne p * 2 ^ p).primeFactors, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ q ∈ (1 * mersenne p * 2 ^ p).primeFactors, q :=
            Finset.prod_le_prod fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le
    set A : ℝ := Real.log (R : ℝ) / (w : ℝ)
    have hlog2_le_A : Real.log 2 ≤ A := by
      rw [le_div_iff₀ hw_posR]
      have hreal : ((2 : ℝ) ^ w) ≤ (R : ℝ) := by exact_mod_cast h2w_le_R
      have hlog := Real.log_le_log (by positivity) hreal
      rwa [Real.log_pow, mul_comm] at hlog
    have hA_pos : 0 < A := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2_le_A
    have heA_gt1 : 1 < Real.exp 1 * A := by
      have he_gt2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      nlinarith
    have h1_add_logA : 0 < 1 + Real.log A := by
      have h := Real.log_pos heA_gt1
      rwa [Real.log_mul (Real.exp_pos 1).ne' hA_pos.ne', Real.log_exp] at h
    have hlog_eps : Real.log ε < A * ε := by
      have h := Real.log_le_sub_one_of_pos (mul_pos hA_pos hε)
      rw [Real.log_mul hA_pos.ne' hε.ne'] at h
      linarith
    have hlog_pow : Real.log (ε ^ w) < Real.log ((R : ℝ) ^ ε) := by
      rw [Real.log_pow, Real.log_rpow hR_pos]
      have hmul := mul_lt_mul_of_pos_left hlog_eps hw_posR
      have hA_cancel : (w : ℝ) * (A * ε) = ε * Real.log (R : ℝ) := by
        simp only [A]
        field_simp [hw_posR.ne']
      rwa [hA_cancel] at hmul
    have heps_lt_R : ε ^ w < (R : ℝ) ^ ε := by
      have hexp := Real.exp_lt_exp.mpr hlog_pow
      rwa [Real.exp_log (by positivity), Real.exp_log (Real.rpow_pos_of_pos hR_pos ε)] at hexp
    have hone_lt : 1 < ε ^ (-(w : ℤ)) * (R : ℝ) ^ ε := by
      rw [zpow_neg, zpow_natCast]
      have hpos : 0 < ε ^ w := pow_pos hε w
      rw [inv_mul_eq_div, one_lt_div hpos]
      exact heps_lt_R
    have hR_eq_rpow : (R : ℝ) ^ (1 + ε) = (R : ℝ) * (R : ℝ) ^ ε := by
      rw [Real.rpow_add hR_pos, Real.rpow_one]
    rw [one_mul, hR_eq_rpow]
    calc
      (2 ^ p : ℝ) < (R : ℝ) := h2p_lt_R
      _ = 1 * (R : ℝ) := (one_mul _).symm
      _ < (ε ^ (-(w : ℤ)) * (R : ℝ) ^ ε) * (R : ℝ) := mul_lt_mul_of_pos_right hone_lt hR_pos
      _ = ε ^ (-(w : ℤ)) * ((R : ℝ) * (R : ℝ) ^ ε) := by ring
  · -- Part 3: PastenDec2026 with C = 1
    intro p hp
    rw [one_mul, hrad_p p hp]
    have hpp := hSp p hp
    have h2p_ge4 : 4 ≤ 2 ^ p :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hpp.two_le)
    have h2p_lt : ((2 ^ p : ℕ) : ℝ) < ((2 * mersenne p : ℕ) : ℝ) := by
      exact_mod_cast h2p_lt_2m p hp
    have h2m_ge6 : (6 : ℝ) ≤ ((2 * mersenne p : ℕ) : ℝ) := by
      have h := h2p_lt_2m p hp
      have hsucc := succ_mersenne p
      exact_mod_cast (by omega : 6 ≤ 2 * mersenne p)
    set u : ℝ := Real.log ((2 * mersenne p : ℕ) : ℝ)
    set v : ℝ := Real.log ((2 ^ p : ℕ) : ℝ)
    have hv_pos : 0 < v := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 ^ p))
    have hv_lt_u : v < u := Real.log_lt_log (by positivity) h2p_lt
    have hu_gt1 : 1 < u := by
      have h6_gt_e : Real.exp 1 < ((2 * mersenne p : ℕ) : ℝ) :=
        lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
      have h := Real.log_lt_log (Real.exp_pos 1) h6_gt_e
      rwa [Real.log_exp] at h
    have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt1
    have hlogu_le_sqrt : Real.log u ≤ Real.sqrt u := log_le_sqrt_eabc (by linarith)
    have hsq_le : Real.log u * Real.log u ≤ u := by
      calc
        Real.log u * Real.log u ≤ Real.sqrt u * Real.sqrt u :=
          mul_le_mul hlogu_le_sqrt hlogu_le_sqrt hlogu_pos.le (Real.sqrt_nonneg u)
        _ = u := Real.mul_self_sqrt (by linarith)
    have hlogu_le_div : Real.log u ≤ u / Real.log u := (le_div_iff₀ hlogu_pos).mpr hsq_le
    have hlogv_lt_logu : Real.log v < Real.log u := Real.log_lt_log hv_pos hv_lt_u
    exact le_trans hlogv_lt_logu.le hlogu_le_div
  · -- Part 4: JointRadicalBound with C = 1, η = 0, P = 1
    have hrad_S : radical (∏ p ∈ S, 1 * mersenne p * 2 ^ p) = 2 * ∏ p ∈ S, mersenne p := by
      rw [radical_mersenne_finset_prod_eabc S hS (fun p ↦ p) hSp (fun _ _ _ _ h ↦ h)]
      congr 1
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      exact radical_eq_self_of_squarefree_eabc (mersenne_ne_zero.mpr (hSp p hp).ne_zero) (hSqf p hp)
    rw [hrad_S]
    have h2p_prod_pos : (0 : ℝ) < ∏ p ∈ S, (2 ^ p : ℝ) :=
      Finset.prod_pos fun p _ ↦ by positivity
    have hweier : (1 / 2 : ℝ) < ∏ p ∈ S, (1 - (1 / 2 : ℝ) ^ p) := by
      have hsum := sum_inv_two_pow_primes_lt_half_eabc hSp
      have hw := weierstrass_prod_lower_eabc S (fun p ↦ (1 / 2 : ℝ) ^ p) fun p _ ↦
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      linarith
    have hratio_eq :
        (∏ p ∈ S, (1 - (1 / 2 : ℝ) ^ p)) * (∏ p ∈ S, (2 ^ p : ℝ)) =
          ∏ p ∈ S, (mersenne p : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hsucc : (mersenne p : ℝ) + 1 = (2 : ℝ) ^ p := by
        exact_mod_cast succ_mersenne p
      have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
      calc
        (1 - (1 / 2 : ℝ) ^ p) * (2 ^ p : ℝ)
            = (2 : ℝ) ^ p - ((1 / 2 : ℝ) * 2) ^ p := by rw [sub_mul, one_mul, ← mul_pow]
        _ = (2 : ℝ) ^ p - 1 := by norm_num
        _ = (mersenne p : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_right hweier h2p_prod_pos
    rw [hratio_eq] at hmul
    push_cast
    linarith

/-- `M_11 = 2047 = 23 * 89` is composite and squarefree. -/
theorem mersenne_composite_squarefree_11 :
    ¬ (mersenne 11).Prime ∧ Squarefree (mersenne 11) := by
  have heq : mersenne 11 = 23 * 89 := by norm_num [mersenne]
  rw [heq]
  have h23 : Nat.Prime 23 := by norm_num
  have h89 : Nat.Prime 89 := by norm_num
  refine ⟨Nat.not_prime_mul (by norm_num) (by norm_num), ?_⟩
  exact Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes h23 h89).mpr (by decide), h23.squarefree, h89.squarefree⟩

/-- `M_23 = 8388607 = 47 * 178481` is composite and squarefree. -/
theorem mersenne_composite_squarefree_23 :
    ¬ (mersenne 23).Prime ∧ Squarefree (mersenne 23) := by
  have heq : mersenne 23 = 47 * 178481 := by norm_num [mersenne]
  rw [heq]
  have h47 : Nat.Prime 47 := by norm_num
  have h178481 : Nat.Prime 178481 := by norm_num
  refine ⟨Nat.not_prime_mul (by norm_num) (by norm_num), ?_⟩
  exact Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes h47 h178481).mpr (by decide), h47.squarefree, h178481.squarefree⟩

/-- `M_29 = 536870911 = 233 * 1103 * 2089` is composite and squarefree. -/
theorem mersenne_composite_squarefree_29 :
    ¬ (mersenne 29).Prime ∧ Squarefree (mersenne 29) := by
  have heq : mersenne 29 = 233 * (1103 * 2089) := by norm_num [mersenne]
  rw [heq]
  have h233 : Nat.Prime 233 := by norm_num
  have h1103 : Nat.Prime 1103 := by norm_num
  have h2089 : Nat.Prime 2089 := by norm_num
  have hsf2 : Squarefree (1103 * 2089) :=
    Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes h1103 h2089).mpr (by decide), h1103.squarefree, h2089.squarefree⟩
  have hcop : Nat.Coprime 233 (1103 * 2089) :=
    ((Nat.coprime_primes h233 h1103).mpr (by decide)).mul_right
      ((Nat.coprime_primes h233 h2089).mpr (by decide))
  refine ⟨Nat.not_prime_mul (by norm_num) (by norm_num), ?_⟩
  exact Nat.squarefree_mul_iff.mpr ⟨hcop, h233.squarefree, hsf2⟩

/-- Concrete "Mersenne semiprime spoof" witness `S₀ = {11, 23, 29}`: every `p ∈ S₀` is prime,
`M_p` is composite and squarefree, and `S₀` simultaneously satisfies all four *abc*-family
radical inequalities (`EffectiveABC`, `BakerExplicitABC`, `PastenDec2026`, `JointRadicalBound`)
with constant `1`. -/
theorem mersenne_semiprime_spoof_barrier_witness :
    let S₀ : Finset ℕ := {11, 23, 29}
    (∀ p ∈ S₀, p.Prime ∧ ¬ (mersenne p).Prime ∧ Squarefree (mersenne p)) ∧
    (∀ p ∈ S₀, ∀ ε : ℝ, 0 < ε →
      (2 ^ p : ℝ) < 1 * (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
    (∀ p ∈ S₀, ∀ ε : ℝ, 0 < ε →
      (2 ^ p : ℝ) < 1 * ε ^ (-(omega (1 * mersenne p * 2 ^ p) : ℤ)) *
        (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
    (∀ p ∈ S₀,
      Real.log (Real.log ((2 ^ p : ℕ) : ℝ)) ≤
        1 * Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ) /
          Real.log (Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ))) ∧
    ((∏ p ∈ S₀, (2 ^ p : ℝ)) < (radical (∏ p ∈ S₀, 1 * mersenne p * 2 ^ p) : ℝ)) := by
  dsimp only
  set S₀ : Finset ℕ := {11, 23, 29}
  have hAll : ∀ p ∈ S₀, p.Prime ∧ ¬ (mersenne p).Prime ∧ Squarefree (mersenne p) := by
    intro p hp
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, mersenne_composite_squarefree_11⟩
    · exact ⟨by norm_num, mersenne_composite_squarefree_23⟩
    · exact ⟨by norm_num, mersenne_composite_squarefree_29⟩
  have hbar := mersenne_abc_barrier_no_go
    ⟨11, Finset.mem_insert_self 11 _⟩
    (fun p hp ↦ (hAll p hp).1)
    (fun p hp ↦ (hAll p hp).2.2)
  exact ⟨hAll, hbar⟩

end Strategy.Proofs
