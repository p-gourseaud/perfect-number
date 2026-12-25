module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import PerfectNumber.Basic
public import Assumptions.Helpers
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Cyclotomic In-Degree Barrier in `ZMod w`

Pure `ℕ` / `ZMod` formalization (zero `ℝ`, zero `sorry`, zero `axiom`, zero new global
`instance`) of Pillar 4A:

1. **Block 1 — Cyclotomic Root-Counting in `ZMod w`**:
   exact cardinality `#(cyclotomicRootSet w L) = Nat.gcd (w - 1) L - 1` for prime `w` and
   `1 ≤ L`, forcing `S_L(w) = ∅` whenever `Nat.gcd (w - 1) L = 1`.
2. **Block 2 — Residue-Class Spacing & Factorial Product Barriers**:
   `cyclotomic_in_degree_max_lower_bound`, `cyclotomic_in_degree_factorial_prod_bound`,
   and `cyclotomic_in_degree_small_card_le`.
3. **Block 3 — Odd Perfect Number Specialization**:
   `opn_cyclotomic_in_degree_barrier` and the `L = 3` (`e_q = 1`, `g ≤ 2`) barrier
   `opn_cubic_in_degree_barrier`.
4. **Block 4 — Sharpness & Anti-Spoof Filter**:
   `descartesSpoof_cyclotomic_in_degree_filter` certifying `w = 7, L = 3` sharpness and
   Descartes's spoof composite `22021 = 19 ^ 2 * 61` (with `≥ 4` square roots and `≥ 3`
   nontrivial cube roots of unity in `ZMod 22021`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-- Non-identity `L`-th roots of unity in `ZMod w`. -/
@[expose] def cyclotomicRootSet (w L : ℕ) [NeZero w] : Finset (ZMod w) :=
  Finset.univ.filter fun x : ZMod w => x ^ L = 1 ∧ x ≠ 1

/-- Prime factors `q ≠ w` of `n` satisfying `w ∣ σ 1 (q ^ (L - 1))`. -/
@[expose] def cyclotomicInSet (n w L : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q => q ≠ w ∧ w ∣ σ 1 (q ^ (L - 1))

/-- Prime factors `q ≠ w` of `n` of exact exponent `a_q = L - 1` with `w ∣ σ 1 (q ^ a_q)`. -/
@[expose] def opnCyclotomicInSet (n w L : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q =>
    q ≠ w ∧ n.factorization q + 1 = L ∧ w ∣ σ 1 (q ^ n.factorization q)

/-! ### Block 1 — Cyclotomic Root-Counting in `ZMod w` -/

/-- If prime `w ∤ L` divides `∑_{i < L} q ^ i`, then `(q : ZMod w)` is a non-identity
`L`-th root of unity in `ZMod w`. -/
theorem zmod_pow_eq_one_and_ne_one_of_dvd_geom_sum {w L q : ℕ}
    (hndvd : ¬ w ∣ L) (hdvd : w ∣ ∑ i ∈ Finset.range L, q ^ i) :
    (q : ZMod w) ^ L = 1 ∧ (q : ZMod w) ≠ 1 := by
  have hsum0 : (∑ i ∈ Finset.range L, (q : ZMod w) ^ i) = 0 := by
    have h0 : ((∑ i ∈ Finset.range L, q ^ i : ℕ) : ZMod w) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa only [Nat.cast_sum, Nat.cast_pow] using h0
  have hne1 : (q : ZMod w) ≠ 1 := by
    intro h1
    rw [h1] at hsum0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum0
    exact hndvd ((ZMod.natCast_eq_zero_iff L w).mp hsum0)
  have hpow : (q : ZMod w) ^ L = 1 := by
    have hg := geom_sum_mul (q : ZMod w) L
    rw [hsum0, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  exact ⟨hpow, hne1⟩

/-- Specialization of `zmod_pow_eq_one_and_ne_one_of_dvd_geom_sum` to `σ 1 (q ^ (L - 1))`
for prime `q`. -/
theorem zmod_pow_eq_one_and_ne_one_of_dvd_sigma_prime_pow {w L q : ℕ}
    (hq : q.Prime) (hL : 1 ≤ L) (hndvd : ¬ w ∣ L) (hdvd : w ∣ σ 1 (q ^ (L - 1))) :
    (q : ZMod w) ^ L = 1 ∧ (q : ZMod w) ≠ 1 := by
  rw [sigma_one_apply_prime_pow hq, Nat.sub_add_cancel hL] at hdvd
  exact zmod_pow_eq_one_and_ne_one_of_dvd_geom_sum hndvd hdvd

/-- Exact cardinality of the non-identity `L`-th roots of unity in `ZMod w` for prime `w`. -/
theorem card_cyclotomicRootSet_eq {w L : ℕ} (hw : w.Prime) (hL : 1 ≤ L) [NeZero w] :
    (cyclotomicRootSet w L).card = Nat.gcd (w - 1) L - 1 := by
  classical
  have : Fact w.Prime := ⟨hw⟩
  set d := Nat.gcd (w - 1) L
  have hd_dvd : d ∣ Fintype.card (ZMod w)ˣ := by
    rw [ZMod.card_units w]
    exact Nat.gcd_dvd_left (w - 1) L
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (w - 1) (by omega)
  have hunits_card : (Finset.univ.filter fun u : (ZMod w)ˣ => u ^ d = 1).card = d := by
    have hsum := sum_card_orderOf_eq_card_pow_eq_one (G := (ZMod w)ˣ) hd_pos.ne'
    have htot :
        ∑ m ∈ d.divisors, (Finset.univ.filter fun u : (ZMod w)ˣ => orderOf u = m).card =
          ∑ m ∈ d.divisors, Nat.totient m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      exact IsCyclic.card_orderOf_eq_totient ((Nat.dvd_of_mem_divisors hm).trans hd_dvd)
    rw [← hsum, htot, Nat.sum_totient]
  have hall_eq : (Finset.univ.filter fun x : ZMod w => x ^ L = 1).card = d := by
    rw [← hunits_card]
    refine Finset.card_bij (fun (x : ZMod w) hx =>
      Units.mk0 x (by
        intro hx0
        have hpow := (Finset.mem_filter.mp hx).2
        rw [hx0, zero_pow (by omega)] at hpow
        exact zero_ne_one hpow)) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      set u : (ZMod w)ˣ := Units.mk0 x _
      have huL : u ^ L = 1 := Units.ext (by simpa [u] using (Finset.mem_filter.mp hx).2)
      have huw : u ^ (w - 1) = 1 := by
        rw [← ZMod.card_units w]
        exact pow_card_eq_one
      have hord : orderOf u ∣ d :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one huw) (orderOf_dvd_of_pow_eq_one huL)
      exact orderOf_dvd_iff_pow_eq_one.mp hord
    · intro x₁ _ x₂ _ h
      exact congrArg Units.val h
    · intro u hu
      refine ⟨(u : ZMod w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hud : u ^ d = 1 := (Finset.mem_filter.mp hu).2
        have hdiv : d ∣ L := Nat.gcd_dvd_right (w - 1) L
        rcases hdiv with ⟨k, hk⟩
        have huL : u ^ L = 1 := by rw [hk, pow_mul, hud, one_pow]
        simpa using congrArg Units.val huL
      · exact Units.ext rfl
  have h1mem : (1 : ZMod w) ∈ Finset.univ.filter (fun x : ZMod w => x ^ L = 1) := by
    simp
  have herase :
      cyclotomicRootSet w L = (Finset.univ.filter fun x : ZMod w => x ^ L = 1).erase 1 := by
    ext x
    simp only [cyclotomicRootSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_comm]
  rw [herase, Finset.card_erase_of_mem h1mem, hall_eq]

/-- Upper bound `#(cyclotomicRootSet w L) ≤ L - 1`. -/
theorem card_cyclotomicRootSet_le {w L : ℕ} (hw : w.Prime) (hL : 1 ≤ L) [NeZero w] :
    (cyclotomicRootSet w L).card ≤ L - 1 := by
  rw [card_cyclotomicRootSet_eq hw hL]
  exact Nat.sub_le_sub_right (Nat.gcd_le_right (w - 1) (by omega)) 1

/-- If `Nat.gcd (w - 1) L = 1`, there are no non-identity `L`-th roots of unity in `ZMod w`. -/
theorem cyclotomicRootSet_eq_empty_of_gcd_eq_one {w L : ℕ}
    (hw : w.Prime) (hL : 1 ≤ L) (hgcd : Nat.gcd (w - 1) L = 1) [NeZero w] :
    cyclotomicRootSet w L = ∅ := by
  rw [← Finset.card_eq_zero, card_cyclotomicRootSet_eq hw hL, hgcd]

/-- If `Nat.gcd (w - 1) L = 1`, no prime `q` satisfies `w ∣ σ 1 (q ^ (L - 1))`. -/
theorem no_dvd_sigma_prime_pow_of_gcd_eq_one {w L q : ℕ}
    (hw : w.Prime) (hq : q.Prime) (hL : 1 ≤ L) (hndvd : ¬ w ∣ L)
    (hgcd : Nat.gcd (w - 1) L = 1) : ¬ w ∣ σ 1 (q ^ (L - 1)) := by
  intro hdvd
  have : NeZero w := ⟨hw.ne_zero⟩
  have hmem : (q : ZMod w) ∈ cyclotomicRootSet w L :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, zmod_pow_eq_one_and_ne_one_of_dvd_sigma_prime_pow hq hL hndvd hdvd⟩
  rw [cyclotomicRootSet_eq_empty_of_gcd_eq_one hw hL hgcd] at hmem
  exact Finset.notMem_empty _ hmem

/-! ### Block 2 — Residue-Class Spacing & Factorial Product Barriers -/

private theorem mod_eq_of_zmod_eq {w a b : ℕ} (h : (a : ZMod w) = (b : ZMod w)) :
    a % w = b % w :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mp h

private theorem mod_two_mul_eq_of_odd_of_zmod_eq {w a b : ℕ}
    (hw : Odd w) (ha : Odd a) (hb : Odd b) (h : (a : ZMod w) = (b : ZMod w)) :
    a % (2 * w) = b % (2 * w) := by
  have hmodw : a % w = b % w := mod_eq_of_zmod_eq h
  have hmod2 : a % 2 = b % 2 := by
    rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; omega
  have hcop : Nat.Coprime 2 w := Nat.coprime_two_left.mpr hw
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod2, hmodw⟩

private theorem exists_mem_ge_of_mod_eq {M a₀ : ℕ} :
    ∀ {T : Finset ℕ} (hT : T.Nonempty),
      (∀ a ∈ T, a₀ ≤ a) →
      (∀ a ∈ T, ∀ b ∈ T, a % M = b % M) →
      a₀ + (T.card - 1) * M ≤ T.max' hT := by
  intro T
  induction hk : T.card using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    intro hT hlow hmod
    by_cases hk1 : k ≤ 1
    · have hsub : k - 1 = 0 := by omega
      have h0 := hlow (T.max' hT) (T.max'_mem hT)
      rw [hsub, zero_mul, add_zero]
      exact h0
    · set m := T.max' hT
      set T' := T.erase m
      have hm : m ∈ T := T.max'_mem hT
      have hcard' : T'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hm, hk]
      have hT' : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hih := ih (k - 1) (by omega) hcard' hT'
        (fun a ha => hlow a (Finset.mem_of_mem_erase ha))
        (fun a ha b hb => hmod a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      set m' := T'.max' hT'
      have hm'_mem' : m' ∈ T' := T'.max'_mem hT'
      have hm'_mem : m' ∈ T := Finset.mem_of_mem_erase hm'_mem'
      have hm'_lt : m' < m :=
        lt_of_le_of_ne (Finset.le_max' T m' hm'_mem) (Finset.ne_of_mem_erase hm'_mem')
      have hmod' : m' % M = m % M := hmod m' hm'_mem m hm
      have hstep : m' + M ≤ m := by
        have h1 : M * (m' / M) + m' % M = m' := Nat.div_add_mod m' M
        have h2 : M * (m / M) + m % M = m := Nat.div_add_mod m M
        have hq : m' / M + 1 ≤ m / M := by
          by_contra hle
          have hge_q : m / M ≤ m' / M := by omega
          have := Nat.mul_le_mul_left M hge_q
          omega
        have := Nat.mul_le_mul_left M hq
        rw [Nat.mul_add, mul_one] at this
        omega
      have hcard_eq : (k - 1) * M = (k - 1 - 1) * M + M := by
        have hsub : k - 1 = (k - 1 - 1) + 1 := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mul, one_mul]
      rw [hcard_eq]
      omega

private theorem prod_ge_pow_mul_factorial_of_mod_eq {M : ℕ} :
    ∀ {T : Finset ℕ},
      (∀ a ∈ T, 1 ≤ a) →
      (∀ a ∈ T, ∀ b ∈ T, a % M = b % M) →
      M ^ (T.card - 1) * Nat.factorial (T.card - 1) ≤ ∏ a ∈ T, a := by
  intro T
  induction hk : T.card using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    intro hpos hmod
    by_cases hk1 : k ≤ 1
    · have hsub : k - 1 = 0 := by omega
      rw [hsub, pow_zero, Nat.factorial_zero, one_mul]
      exact Finset.one_le_prod fun a ha => hpos a ha
    · have hT : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.max' hT
      set T' := T.erase m
      have hm : m ∈ T := T.max'_mem hT
      have hcard' : T'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hm, hk]
      have hih := ih (k - 1) (by omega) hcard'
        (fun a ha => hpos a (Finset.mem_of_mem_erase ha))
        (fun a ha b hb => hmod a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      have hm_ge : (k - 1) * M ≤ m := by
        have h := exists_mem_ge_of_mod_eq hT hpos hmod
        rw [hk] at h
        omega
      have hprod : ∏ a ∈ T, a = m * ∏ a ∈ T', a := (Finset.mul_prod_erase T id hm).symm
      rw [hprod]
      set r := k - 1 - 1
      have hstep : k - 1 = r + 1 := by omega
      calc
        M ^ (k - 1) * Nat.factorial (k - 1)
            = ((k - 1) * M) * (M ^ r * Nat.factorial r) := by
              rw [hstep, pow_succ, Nat.factorial_succ]
              ring
        _ ≤ m * ∏ a ∈ T', a := Nat.mul_le_mul hm_ge hih

private theorem factorial_mul_pow_le_factorial {q d : ℕ} (h : q ≤ d) :
    Nat.factorial q * (q + 1) ^ (d - q) ≤ Nat.factorial d := by
  induction d with
  | zero =>
    have hq : q = 0 := by omega
    subst hq; simp
  | succ n ih =>
    by_cases hqn : q ≤ n
    · have hsub : n + 1 - q = (n - q) + 1 := by omega
      rw [hsub, pow_succ, ← mul_assoc, Nat.factorial_succ]
      calc
        Nat.factorial q * (q + 1) ^ (n - q) * (q + 1)
            ≤ Nat.factorial n * (n + 1) := Nat.mul_le_mul (ih hqn) (by omega)
        _ = (n + 1) * Nat.factorial n := mul_comm _ _
    · have hq : q = n + 1 := by omega
      subst hq; simp

private theorem factorial_le_factorial_mul_pow {d q : ℕ} (h : d ≤ q) :
    Nat.factorial q ≤ Nat.factorial d * (q + 1) ^ (q - d) := by
  induction q with
  | zero =>
    have hd : d = 0 := by omega
    subst hd; simp
  | succ n ih =>
    by_cases hdn : d ≤ n
    · have hsub : n + 1 - d = (n - d) + 1 := by omega
      rw [hsub, pow_succ, ← mul_assoc, Nat.factorial_succ]
      calc
        (n + 1) * Nat.factorial n
            ≤ (n + 1) * (Nat.factorial d * (n + 1) ^ (n - d)) :=
              Nat.mul_le_mul_left _ (ih hdn)
        _ ≤ (n + 1 + 1) * (Nat.factorial d * (n + 1 + 1) ^ (n - d)) :=
              Nat.mul_le_mul (by omega)
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = Nat.factorial d * (n + 1 + 1) ^ (n - d) * (n + 1 + 1) := by ring
    · have hd : d = n + 1 := by omega
      subst hd; simp

private theorem factorial_pow_le_prod_factorial {α : Type*} [DecidableEq α]
    {R : Finset α} {d : α → ℕ} {g q : ℕ}
    (hR : R.card ≤ g) (hsum : g * q ≤ ∑ r ∈ R, d r) :
    (Nat.factorial q) ^ g ≤ ∏ r ∈ R, Nat.factorial (d r) := by
  set A := R.filter fun r => q ≤ d r
  set B := R.filter fun r => ¬ q ≤ d r
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : A ∪ B = R := Finset.filter_union_filter_not_eq _ R
  have hcardAB : A.card + B.card = R.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsumAB : ∑ r ∈ A, d r + ∑ r ∈ B, d r = ∑ r ∈ R, d r := by
    rw [← Finset.sum_union hdisj, hunion]
  have hprodAB :
      (∏ r ∈ A, Nat.factorial (d r)) * (∏ r ∈ B, Nat.factorial (d r)) =
        ∏ r ∈ R, Nat.factorial (d r) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hexp_le :
      ∑ r ∈ B, (q - d r) + (g - R.card) * q ≤ ∑ r ∈ A, (d r - q) := by
    have hA : ∑ r ∈ A, (d r - q) + A.card * q = ∑ r ∈ A, d r := by
      calc
        ∑ r ∈ A, (d r - q) + A.card * q
            = ∑ r ∈ A, (d r - q) + ∑ _r ∈ A, q := by
                rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ r ∈ A, (d r - q + q) := (Finset.sum_add_distrib).symm
        _ = ∑ r ∈ A, d r := Finset.sum_congr rfl fun r hr =>
              Nat.sub_add_cancel (Finset.mem_filter.mp hr).2
    have hB : ∑ r ∈ B, (q - d r) + ∑ r ∈ B, d r = B.card * q := by
      calc
        ∑ r ∈ B, (q - d r) + ∑ r ∈ B, d r
            = ∑ r ∈ B, (q - d r + d r) := (Finset.sum_add_distrib).symm
        _ = ∑ _r ∈ B, q := Finset.sum_congr rfl fun r hr =>
              Nat.sub_add_cancel (le_of_not_ge (Finset.mem_filter.mp hr).2)
        _ = B.card * q := by rw [Finset.sum_const, smul_eq_mul]
    have hgq : g * q = A.card * q + B.card * q + (g - R.card) * q := by
      have hgs : g = A.card + B.card + (g - R.card) := by omega
      calc g * q = (A.card + B.card + (g - R.card)) * q := by rw [← hgs]
        _ = A.card * q + B.card * q + (g - R.card) * q := by ring
    omega
  have hA_prod :
      (Nat.factorial q) ^ A.card * (q + 1) ^ (∑ r ∈ A, (d r - q)) ≤
        ∏ r ∈ A, Nat.factorial (d r) := by
    calc
      (Nat.factorial q) ^ A.card * (q + 1) ^ (∑ r ∈ A, (d r - q))
          = (∏ _r ∈ A, Nat.factorial q) * (∏ r ∈ A, (q + 1) ^ (d r - q)) := by
              rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = ∏ r ∈ A, (Nat.factorial q * (q + 1) ^ (d r - q)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ r ∈ A, Nat.factorial (d r) :=
          Finset.prod_le_prod fun r hr =>
            factorial_mul_pow_le_factorial (Finset.mem_filter.mp hr).2
  have hB_prod :
      (Nat.factorial q) ^ B.card ≤
        (∏ r ∈ B, Nat.factorial (d r)) * (q + 1) ^ (∑ r ∈ B, (q - d r)) := by
    calc
      (Nat.factorial q) ^ B.card
          = ∏ _r ∈ B, Nat.factorial q := (Finset.prod_const _).symm
      _ ≤ ∏ r ∈ B, (Nat.factorial (d r) * (q + 1) ^ (q - d r)) :=
          Finset.prod_le_prod fun r hr =>
            factorial_le_factorial_mul_pow (le_of_not_ge (Finset.mem_filter.mp hr).2)
      _ = (∏ r ∈ B, Nat.factorial (d r)) * (∏ r ∈ B, (q + 1) ^ (q - d r)) :=
          Finset.prod_mul_distrib
      _ = (∏ r ∈ B, Nat.factorial (d r)) * (q + 1) ^ (∑ r ∈ B, (q - d r)) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have hC_prod : (Nat.factorial q) ^ (g - R.card) ≤ (q + 1) ^ ((g - R.card) * q) := by
    have h0 : Nat.factorial q ≤ (q + 1) ^ q := by
      simpa using factorial_le_factorial_mul_pow (Nat.zero_le q)
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h0 (g - R.card)
  set E₁ := ∑ r ∈ B, (q - d r) + (g - R.card) * q
  set E₂ := ∑ r ∈ A, (d r - q)
  have hE_pos : 0 < (q + 1) ^ E₁ := pow_pos (Nat.succ_pos q) E₁
  have hpow_le : (q + 1) ^ E₁ ≤ (q + 1) ^ E₂ := Nat.pow_le_pow_right (Nat.succ_pos q) hexp_le
  have hcomb :
      (Nat.factorial q) ^ g * (q + 1) ^ E₁ ≤
        (∏ r ∈ R, Nat.factorial (d r)) * (q + 1) ^ E₁ := by
    have hg_split :
        (Nat.factorial q) ^ g =
          (Nat.factorial q) ^ A.card * (Nat.factorial q) ^ B.card *
            (Nat.factorial q) ^ (g - R.card) := by
      rw [← pow_add, ← pow_add, show A.card + B.card + (g - R.card) = g by omega]
    calc
      (Nat.factorial q) ^ g * (q + 1) ^ E₁
          ≤ (Nat.factorial q) ^ g * (q + 1) ^ E₂ := Nat.mul_le_mul_left _ hpow_le
      _ = ((Nat.factorial q) ^ A.card * (q + 1) ^ E₂) *
            ((Nat.factorial q) ^ B.card * (Nat.factorial q) ^ (g - R.card)) := by
            rw [hg_split]; ring
      _ ≤ (∏ r ∈ A, Nat.factorial (d r)) *
            (((∏ r ∈ B, Nat.factorial (d r)) * (q + 1) ^ (∑ r ∈ B, (q - d r))) *
              (q + 1) ^ ((g - R.card) * q)) :=
            Nat.mul_le_mul hA_prod (Nat.mul_le_mul hB_prod hC_prod)
      _ = ((∏ r ∈ A, Nat.factorial (d r)) * (∏ r ∈ B, Nat.factorial (d r))) *
            ((q + 1) ^ (∑ r ∈ B, (q - d r)) * (q + 1) ^ ((g - R.card) * q)) := by ring
      _ = (∏ r ∈ R, Nat.factorial (d r)) * (q + 1) ^ E₁ := by
            rw [hprodAB, ← pow_add]
  exact Nat.le_of_mul_le_mul_right hcomb hE_pos

private theorem pigeonhole_max_lower_bound {α : Type*} [DecidableEq α]
    {S : Finset ℕ} {R : Finset α} {f : ℕ → α} {M g : ℕ}
    (hg : 1 ≤ g) (hK : 1 ≤ S.card)
    (hR : R.card ≤ g) (hf : ∀ a ∈ S, f a ∈ R)
    (hpos : ∀ a ∈ S, 1 ≤ a)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a % M = b % M) :
    ∃ q ∈ S, ((S.card - 1) / g) * M < q ∧ (S.card - g) * M < g * q := by
  have hex : ∃ r ∈ R, (S.card - 1) / g + 1 ≤ (S.filter fun a => f a = r).card := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ r ∈ R, (S.filter fun a => f a = r).card = S.card := by
      have hbi : R.biUnion (fun r => S.filter fun a => f a = r) = S := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨f a, hf a ha, ha, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (R : Set α) (fun r => S.filter fun a => f a = r) :=
        fun r₁ _ r₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
      rw [← Finset.card_biUnion hdisj, hbi]
    have hle : S.card ≤ R.card * ((S.card - 1) / g) := by
      calc
        S.card = ∑ r ∈ R, (S.filter fun a => f a = r).card := hsum_eq.symm
        _ ≤ ∑ _r ∈ R, ((S.card - 1) / g) :=
            Finset.sum_le_sum fun r hr => Nat.lt_succ_iff.mp (hall r hr)
        _ = R.card * ((S.card - 1) / g) := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : g * ((S.card - 1) / g) ≤ S.card - 1 := Nat.mul_div_le (S.card - 1) g
    have hmul' : R.card * ((S.card - 1) / g) ≤ g * ((S.card - 1) / g) :=
      Nat.mul_le_mul_right _ hR
    omega
  rcases hex with ⟨r, _, hcard⟩
  set T := S.filter fun a => f a = r
  have hT : T.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) hcard)
  have hge := exists_mem_ge_of_mod_eq hT
    (fun a ha => hpos a (Finset.mem_filter.mp ha).1)
    (fun a ha b hb =>
      hmod a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
  have hdiv_le : (S.card - 1) / g ≤ T.card - 1 := Nat.le_sub_of_add_le hcard
  have hlt_max : ((S.card - 1) / g) * M < T.max' hT := by
    have hmul : ((S.card - 1) / g) * M ≤ (T.card - 1) * M :=
      Nat.mul_le_mul_right M hdiv_le
    exact Nat.lt_of_le_of_lt hmul (by omega)
  refine ⟨T.max' hT, (Finset.mem_filter.mp (T.max'_mem hT)).1, hlt_max, ?_⟩
  have hdiv_ge : S.card - g ≤ g * ((S.card - 1) / g) := by
    have hdm := Nat.div_add_mod (S.card - 1) g
    have hlt := Nat.mod_lt (S.card - 1) (by omega : 0 < g)
    omega
  have h1 : (S.card - g) * M ≤ g * (((S.card - 1) / g) * M) := by
    calc
      (S.card - g) * M ≤ (g * ((S.card - 1) / g)) * M := Nat.mul_le_mul_right M hdiv_ge
      _ = g * (((S.card - 1) / g) * M) := mul_assoc _ _ _
  exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left hlt_max (by omega))

private theorem pigeonhole_factorial_prod_bound {α : Type*} [DecidableEq α]
    {S : Finset ℕ} {R : Finset α} {f : ℕ → α} {M g : ℕ}
    (hM : 1 ≤ M) (hg : 1 ≤ g)
    (hR : R.card ≤ g) (hf : ∀ a ∈ S, f a ∈ R)
    (hpos : ∀ a ∈ S, 1 ≤ a)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a % M = b % M) :
    M ^ (S.card - g) * (Nat.factorial (S.card / g - 1)) ^ g ≤ ∏ a ∈ S, a := by
  let T : α → Finset ℕ := fun r => S.filter fun a => f a = r
  have hbi : R.biUnion T = S := by
    ext a
    simp only [T, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨f a, hf a ha, ha, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (R : Set α) T := by
    intro r₁ _ r₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hcard_sum : ∑ r ∈ R, (T r).card = S.card := by
    rw [← hbi, Finset.card_biUnion hdisj]
  have hprod_eq : ∏ a ∈ S, a = ∏ r ∈ R, ∏ a ∈ T r, a := by
    rw [← hbi, Finset.prod_biUnion hdisj]
  have hsum_sub : S.card - g ≤ ∑ r ∈ R, ((T r).card - 1) := by
    have hle : ∑ r ∈ R, (T r).card ≤ ∑ r ∈ R, ((T r).card - 1 + 1) :=
      Finset.sum_le_sum fun r _ => by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard_sum] at hle
    omega
  have hgq_le : g * (S.card / g - 1) ≤ ∑ r ∈ R, ((T r).card - 1) := by
    have h1 : g * (S.card / g - 1) ≤ S.card - g := by
      by_cases hKg : g ≤ S.card
      · have hq1 : 1 ≤ S.card / g := Nat.div_pos hKg (by omega)
        have hdm := Nat.mul_div_le S.card g
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      · have hq0 : S.card / g = 0 := Nat.div_eq_of_lt (by omega)
        rw [hq0]; simp
    exact h1.trans hsum_sub
  have hfac : (Nat.factorial (S.card / g - 1)) ^ g ≤ ∏ r ∈ R, Nat.factorial ((T r).card - 1) :=
    factorial_pow_le_prod_factorial hR hgq_le
  have hpow : M ^ (S.card - g) ≤ ∏ r ∈ R, M ^ ((T r).card - 1) := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right hM hsum_sub
  rw [hprod_eq]
  calc
    M ^ (S.card - g) * (Nat.factorial (S.card / g - 1)) ^ g
        ≤ (∏ r ∈ R, M ^ ((T r).card - 1)) * (∏ r ∈ R, Nat.factorial ((T r).card - 1)) :=
          Nat.mul_le_mul hpow hfac
    _ = ∏ r ∈ R, (M ^ ((T r).card - 1) * Nat.factorial ((T r).card - 1)) :=
          Finset.prod_mul_distrib.symm
    _ ≤ ∏ r ∈ R, ∏ a ∈ T r, a :=
          Finset.prod_le_prod fun r _ =>
            prod_ge_pow_mul_factorial_of_mod_eq
              (fun a ha => hpos a (Finset.mem_filter.mp ha).1)
              (fun a ha b hb =>
                hmod a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
                  ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))

/-- **Max-element lower bound**: any finite set `S` of primes `q` with `w ∣ σ 1 (q ^ (L - 1))`
(for prime `w ∤ L`, `1 ≤ L`) either vanishes when `Nat.gcd (w - 1) L = 1`, or satisfies the
pigeonhole spacing lower bound with `g = Nat.gcd (w - 1) L - 1` (and doubled spacing `2 * w`
when `w` and all elements of `S` are odd). -/
theorem cyclotomic_in_degree_max_lower_bound {w L : ℕ} {S : Finset ℕ}
    (hw : w.Prime) (hL : 1 ≤ L) (hndvd : ¬ w ∣ L)
    (hS : ∀ q ∈ S, q.Prime ∧ w ∣ σ 1 (q ^ (L - 1))) :
    (Nat.gcd (w - 1) L = 1 → S = ∅) ∧
    (1 ≤ S.card →
      let g := Nat.gcd (w - 1) L - 1
      1 ≤ g ∧
      (∃ q ∈ S, ((S.card - 1) / g) * w < q ∧ (S.card - g) * w < g * q) ∧
      (Odd w → (∀ q ∈ S, Odd q) →
        ∃ q ∈ S, 2 * ((S.card - 1) / g) * w < q ∧ (S.card - g) * (2 * w) < g * q)) := by
  have : NeZero w := ⟨hw.ne_zero⟩
  have hmap : ∀ q ∈ S, (q : ZMod w) ∈ cyclotomicRootSet w L := fun q hq =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,
        zmod_pow_eq_one_and_ne_one_of_dvd_sigma_prime_pow (hS q hq).1 hL hndvd (hS q hq).2⟩
  refine ⟨fun hgcd => ?_, fun hK => ?_⟩
  · by_contra hne
    rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨q, hq⟩
    exact no_dvd_sigma_prime_pow_of_gcd_eq_one hw (hS q hq).1 hL hndvd hgcd (hS q hq).2
  · dsimp only
    set g := Nat.gcd (w - 1) L - 1
    have hcardR : (cyclotomicRootSet w L).card = g := card_cyclotomicRootSet_eq hw hL
    have hg : 1 ≤ g := by
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
      have hpos : 0 < (cyclotomicRootSet w L).card := Finset.card_pos.mpr ⟨(q : ZMod w), hmap q hq⟩
      omega
    refine ⟨hg, ?_, fun hw_odd hS_odd => ?_⟩
    · exact pigeonhole_max_lower_bound hg hK (le_of_eq hcardR) hmap
        (fun q hq => (hS q hq).1.one_le) (fun _ _ _ _ h => mod_eq_of_zmod_eq h)
    · rcases pigeonhole_max_lower_bound
        hg hK (le_of_eq hcardR) hmap (fun q hq => (hS q hq).1.one_le)
        (fun a ha b hb h => mod_two_mul_eq_of_odd_of_zmod_eq hw_odd (hS_odd a ha) (hS_odd b hb) h)
        with ⟨q, hq, h1, h2⟩
      exact ⟨q, hq, by simpa only [mul_assoc, mul_left_comm, mul_comm] using h1, h2⟩

/-- **Factorial product lower bound**: for any prime `w ∤ L`, `1 ≤ L`, with
`2 ≤ Nat.gcd (w - 1) L` and `g := Nat.gcd (w - 1) L - 1`, every finite set `S` of primes `q`
with `w ∣ σ 1 (q ^ (L - 1))` satisfies both the base-`w` and odd-doubled `2 * w` factorial
product lower bounds. -/
theorem cyclotomic_in_degree_factorial_prod_bound {w L : ℕ} {S : Finset ℕ}
    (hw : w.Prime) (hL : 1 ≤ L) (hndvd : ¬ w ∣ L) (hgcd : 2 ≤ Nat.gcd (w - 1) L)
    (hS : ∀ q ∈ S, q.Prime ∧ w ∣ σ 1 (q ^ (L - 1))) :
    let g := Nat.gcd (w - 1) L - 1
    w ^ (S.card - g) * (Nat.factorial (S.card / g - 1)) ^ g ≤ ∏ q ∈ S, q ∧
    (Odd w → (∀ q ∈ S, Odd q) →
      (2 * w) ^ (S.card - g) * (Nat.factorial (S.card / g - 1)) ^ g ≤ ∏ q ∈ S, q) := by
  have : NeZero w := ⟨hw.ne_zero⟩
  dsimp only
  set g := Nat.gcd (w - 1) L - 1
  have hg : 1 ≤ g := by omega
  have hcardR : (cyclotomicRootSet w L).card = g := card_cyclotomicRootSet_eq hw hL
  have hmap : ∀ q ∈ S, (q : ZMod w) ∈ cyclotomicRootSet w L := fun q hq =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,
        zmod_pow_eq_one_and_ne_one_of_dvd_sigma_prime_pow (hS q hq).1 hL hndvd (hS q hq).2⟩
  refine ⟨?_, fun hw_odd hS_odd => ?_⟩
  · exact pigeonhole_factorial_prod_bound hw.one_le hg (le_of_eq hcardR) hmap
      (fun q hq => (hS q hq).1.one_le) (fun _ _ _ _ h => mod_eq_of_zmod_eq h)
  · exact pigeonhole_factorial_prod_bound (by have := hw.one_le; omega : 1 ≤ 2 * w)
      hg (le_of_eq hcardR) hmap (fun q hq => (hS q hq).1.one_le)
      (fun a ha b hb h => mod_two_mul_eq_of_odd_of_zmod_eq hw_odd (hS_odd a ha) (hS_odd b hb) h)

/-- At most `Nat.gcd (w - 1) L - 1` odd primes `q < 2 * w` satisfy `w ∣ σ 1 (q ^ (L - 1))`. -/
theorem cyclotomic_in_degree_small_card_le {w L : ℕ} {S : Finset ℕ}
    (hw : w.Prime) (hw_odd : Odd w) (hL : 1 ≤ L) (hndvd : ¬ w ∣ L)
    (hS : ∀ q ∈ S, q.Prime ∧ Odd q ∧ w ∣ σ 1 (q ^ (L - 1))) :
    (S.filter fun q => q < 2 * w).card ≤ Nat.gcd (w - 1) L - 1 := by
  have : NeZero w := ⟨hw.ne_zero⟩
  rw [← card_cyclotomicRootSet_eq hw hL]
  refine Finset.card_le_card_of_injOn (fun q : ℕ => (q : ZMod w)) ?_ ?_
  · intro q hq
    have hqS := (Finset.mem_filter.mp hq).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,
        zmod_pow_eq_one_and_ne_one_of_dvd_sigma_prime_pow (hS q hqS).1 hL hndvd (hS q hqS).2.2⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hmod := mod_two_mul_eq_of_odd_of_zmod_eq hw_odd (hS a ha'.1).2.1 (hS b hb'.1).2.1 hab
    rw [Nat.mod_eq_of_lt ha'.2, Nat.mod_eq_of_lt hb'.2] at hmod
    exact hmod

/-! ### Block 3 — Odd Perfect Number Specialization -/

private theorem odd_of_odd_mem_primeFactors {n q : ℕ} (hodd : Odd n)
    (hq : q ∈ n.primeFactors) : Odd q := by
  have hpr := Nat.prime_of_mem_primeFactors hq
  rcases hpr.eq_two_or_odd with rfl | hmod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  · exact Nat.odd_iff.mpr hmod

/-- **OPN Cyclotomic In-Degree Barrier**: for any odd perfect number `n`, any prime factor
`w ∈ n.primeFactors`, and any odd `L ≥ 3` with `¬ w ∣ L`, the set `S := opnCyclotomicInSet n w L`
of primes `q ≠ w` with `a_q = L - 1` and `w ∣ σ 1 (q ^ a_q)` satisfies the exact vanishing,
small-scale cap, max-element spacing bound, and factorial product bound. -/
theorem opn_cyclotomic_in_degree_barrier {n w L : ℕ}
    (hodd : Odd n) (_hperf : Nat.Perfect n) (hw : w ∈ n.primeFactors)
    (_hL_odd : Odd L) (hL3 : 3 ≤ L) (hndvd : ¬ w ∣ L) :
    let S := opnCyclotomicInSet n w L
    let g := Nat.gcd (w - 1) L - 1
    (Nat.gcd (w - 1) L = 1 → S = ∅) ∧
    (S.filter fun q => q < 2 * w).card ≤ g ∧
    (1 ≤ S.card →
      1 ≤ g ∧
      (∃ q ∈ S, 2 * ((S.card - 1) / g) * w < q ∧ (S.card - g) * (2 * w) < g * q) ∧
      (2 * w) ^ (S.card - g) * (Nat.factorial (S.card / g - 1)) ^ g ≤ ∏ q ∈ S, q) := by
  dsimp only
  have hw_pr : w.Prime := Nat.prime_of_mem_primeFactors hw
  have hw_odd : Odd w := odd_of_odd_mem_primeFactors hodd hw
  have hL1 : 1 ≤ L := by omega
  have hS : ∀ q ∈ opnCyclotomicInSet n w L, q.Prime ∧ Odd q ∧ w ∣ σ 1 (q ^ (L - 1)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_pf, _, hfact, hdvd⟩
    refine ⟨Nat.prime_of_mem_primeFactors hq_pf, odd_of_odd_mem_primeFactors hodd hq_pf, ?_⟩
    rwa [show L - 1 = n.factorization q by omega]
  have hmax := cyclotomic_in_degree_max_lower_bound hw_pr hL1 hndvd
    (fun q hq => ⟨(hS q hq).1, (hS q hq).2.2⟩)
  refine ⟨hmax.1, cyclotomic_in_degree_small_card_le hw_pr hw_odd hL1 hndvd hS, fun hK => ?_⟩
  rcases hmax.2 hK with ⟨hg, _, hodd_ex⟩
  have hgcd2 : 2 ≤ Nat.gcd (w - 1) L := by omega
  have hprod := (cyclotomic_in_degree_factorial_prod_bound hw_pr hL1 hndvd hgcd2
    (fun q hq => ⟨(hS q hq).1, (hS q hq).2.2⟩)).2 hw_odd (fun q hq => (hS q hq).2.1)
  exact ⟨hg, hodd_ex hw_odd (fun q hq => (hS q hq).2.1), hprod⟩

/-- **Cubic (`L = 3`, `e_q = 1`, `g ≤ 2`) OPN In-Degree Barrier**: every prime factor `w ≠ 3`
of an odd perfect number `n` has no incoming `e_q = 1` (`a_q = 2`) primes when `w % 3 = 2`,
and at most `2` incoming `e_q = 1` primes `< 2 * w` when `w % 3 = 1`, together with the
exact `2 * w` spacing and quadratic-factorial product bounds. -/
theorem opn_cubic_in_degree_barrier {n w : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hw : w ∈ n.primeFactors) (hw3 : w ≠ 3) :
    let S := n.primeFactors.filter fun q => q ≠ w ∧ n.factorization q = 2 ∧ w ∣ σ 1 (q ^ 2)
    (w % 3 = 2 → S = ∅) ∧
    (w % 3 = 1 →
      (S.filter fun q => q < 2 * w).card ≤ 2 ∧
      (1 ≤ S.card → ∃ q ∈ S, ((S.card - 1) / 2) * (2 * w) < q) ∧
      (2 * w) ^ (S.card - 2) * (Nat.factorial (S.card / 2 - 1)) ^ 2 ≤ ∏ q ∈ S, q) := by
  dsimp only
  have hw_pr : w.Prime := Nat.prime_of_mem_primeFactors hw
  have hndvd : ¬ w ∣ 3 := fun hd =>
    hw3 ((Nat.prime_dvd_prime_iff_eq hw_pr (by norm_num : Nat.Prime 3)).mp hd)
  have hSeq :
      (n.primeFactors.filter fun q => q ≠ w ∧ n.factorization q = 2 ∧ w ∣ σ 1 (q ^ 2)) =
        opnCyclotomicInSet n w 3 := by
    ext q
    simp only [opnCyclotomicInSet, Finset.mem_filter]
    constructor
    · rintro ⟨hq, hne, ha, hd⟩; exact ⟨hq, hne, by omega, by rwa [ha]⟩
    · rintro ⟨hq, hne, ha, hd⟩; exact ⟨hq, hne, by omega, by rwa [show n.factorization q = 2 by omega] at hd⟩
  have hbar := opn_cyclotomic_in_degree_barrier (L := 3) hodd hperf hw ⟨1, rfl⟩ (by decide) hndvd
  dsimp only at hbar
  rw [← hSeq] at hbar
  refine ⟨fun hw2 => hbar.1 ?_, fun hw1 => ?_⟩
  · have hnd3 : ¬ 3 ∣ w - 1 := by omega
    have hdvd := Nat.gcd_dvd_right (w - 1) 3
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact h1
    · exfalso; exact hnd3 (h3 ▸ Nat.gcd_dvd_left (w - 1) 3)
  · have hgcd : Nat.gcd (w - 1) 3 = 3 := by
      have h3 : 3 ∣ w - 1 := by omega
      exact Nat.gcd_eq_right h3
    have hg : Nat.gcd (w - 1) 3 - 1 = 2 := by rw [hgcd]
    rw [hg] at hbar
    refine ⟨hbar.2.1, fun hK => ?_, ?_⟩
    · rcases (hbar.2.2 hK).2.1 with ⟨q, hq, h1, _⟩
      exact ⟨q, hq, by simpa only [mul_assoc, mul_left_comm, mul_comm] using h1⟩
    · by_cases hK : 1 ≤ (n.primeFactors.filter fun q =>
          q ≠ w ∧ n.factorization q = 2 ∧ w ∣ σ 1 (q ^ 2)).card
      · exact (hbar.2.2 hK).2.2
      · have h0 : (n.primeFactors.filter fun q =>
            q ≠ w ∧ n.factorization q = 2 ∧ w ∣ σ 1 (q ^ 2)) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        rw [h0]; simp

/-! ### Block 4 — Sharpness & Anti-Spoof Certificate (`descartesSpoof`) -/

/-- Concrete sharpness certification at `w = 7, L = 3` (`g = 2`, roots `{2, 4}`, odd solutions
`< 14` are `{9, 11}`, primes `11, 23, 37` divide into `w = 7`) and anti-spoof filter on
Descartes's spoof (`22021 = 19 ^ 2 * 61` is composite and admits `≥ 4` square roots and
`≥ 3` nontrivial cube roots of unity in `ZMod 22021`, violating the prime root-count bound). -/
theorem descartesSpoof_cyclotomic_in_degree_filter :
    (cyclotomicRootSet 7 3 = {(2 : ZMod 7), 4} ∧ (cyclotomicRootSet 7 3).card = 2 ∧
      7 ∣ σ 1 (11 ^ 2) ∧ 7 ∣ σ 1 (23 ^ 2) ∧ 7 ∣ σ 1 (37 ^ 2) ∧
      (Finset.range 14).filter (fun q => Odd q ∧ (q % 7 = 2 ∨ q % 7 = 4)) = {9, 11}) ∧
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧
      4 ≤ (Finset.univ.filter fun x : ZMod 22021 => x ^ 2 = 1).card ∧
      3 ≤ (cyclotomicRootSet 22021 3).card) := by
  refine ⟨⟨by decide, by decide, ?_, ?_, ?_, by decide⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  · rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37)]
    norm_num [Finset.sum_range_succ]
  · unfold descartesSpoof spoofValue; norm_num
  · norm_num
  · have hsub : ({(1 : ZMod 22021), 8663, 13358, 22020} : Finset (ZMod 22021)) ⊆
        Finset.univ.filter fun x : ZMod 22021 => x ^ 2 = 1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    have hcard : ({(1 : ZMod 22021), 8663, 13358, 22020} : Finset (ZMod 22021)).card = 4 := by
      decide
    exact hcard ▸ Finset.card_le_card hsub
  · have hsub : ({(1084 : ZMod 22021), 2819, 4039} : Finset (ZMod 22021)) ⊆
        cyclotomicRootSet 22021 3 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl <;> decide
    have hcard : ({(1084 : ZMod 22021), 2819, 4039} : Finset (ZMod 22021)).card = 3 := by
      decide
    exact hcard ▸ Finset.card_le_card hsub

end Strategy.Proofs
