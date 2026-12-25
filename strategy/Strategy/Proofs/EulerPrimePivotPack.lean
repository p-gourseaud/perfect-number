module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.ZMod.Basic
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Euler prime-pivot pack (uses primality of the Euler prime `p`; spoof-excluding)

Let `p` be an odd prime, `q ≠ p` a prime, `e ≥ 1` with `p ∣ σ(q^{2e})`, and
`d = orderOf (q : ZMod p)`.  Then

* (a) `d ∣ 2e+1`; `d = 1 ↔ q ≡ 1 [MOD p]`; and in that case `p ∣ 2e+1`;
* (b) if `d > 1` (and `p ≡ 1 [MOD 4]`): `d` odd, `d ≥ 3`, `4 d ∣ p - 1`, `p ≥ 13`,
  so `p ≤ 2e+1 ∨ 4d+1 ≤ p`;
* (c) `(q : ZMod p)` is a `2^k`-th power for every `k` (in particular a 4th power and a
  `2^{v₂(p-1)}`-th power);
* (d) exact valuation (lifting the exponent):
  `v_p(σ(q^{2e})) = v_p(2e+1) + (if d > 1 then v_p(q^d - 1) else 0)`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped ArithmeticFunction.sigma

/-- Cast of `σ₁(q^n)` to `ZMod p` is the geometric sum. -/
theorem pivot_cast_sigma_pow {p q : ℕ} (hq : q.Prime) (n : ℕ) :
    ((σ 1 (q ^ n) : ℕ) : ZMod p) = ∑ i ∈ range (n + 1), (q : ZMod p) ^ i := by
  rw [sigma_one_apply_prime_pow hq]
  push_cast
  rfl

/-- `p ∣ σ₁(q^{2e})` gives `q^{2e+1} = 1` in `ZMod p`. -/
theorem pivot_pow_eq_one {p q e : ℕ} (hq : q.Prime) (hdiv : p ∣ σ 1 (q ^ (2 * e))) :
    (q : ZMod p) ^ (2 * e + 1) = 1 := by
  have h0 : ((σ 1 (q ^ (2 * e)) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  rw [pivot_cast_sigma_pow hq] at h0
  have := geom_sum_mul (q : ZMod p) (2 * e + 1)
  rw [h0, zero_mul] at this
  exact (sub_eq_zero.1 this.symm)

/-- `q ≠ p` primes ⇒ `(q : ZMod p) ≠ 0`. -/
theorem pivot_cast_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) :
    (q : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm

/-- (a) order divides `2e+1`. -/
theorem pivot_order_dvd {p q e : ℕ} (hq : q.Prime) (hdiv : p ∣ σ 1 (q ^ (2 * e))) :
    orderOf (q : ZMod p) ∣ 2 * e + 1 :=
  orderOf_dvd_of_pow_eq_one (pivot_pow_eq_one hq hdiv)

/-- order divides `p - 1`. -/
theorem pivot_order_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) :
    orderOf (q : ZMod p) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have := ZMod.orderOf_dvd_card_sub_one (pivot_cast_ne_zero hp hq hqp)
  simpa [ZMod.card] using this

/-- (a) `d = 1 ↔ q ≡ 1 [MOD p]`. -/
theorem pivot_order_eq_one_iff {p q : ℕ} :
    orderOf (q : ZMod p) = 1 ↔ q ≡ 1 [MOD p] := by
  rw [orderOf_eq_one_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

/-- (a) If `q ≡ 1 [MOD p]` then `p ∣ 2e+1`. -/
theorem pivot_dvd_of_modEq_one {p q e : ℕ} (hq : q.Prime) (hdiv : p ∣ σ 1 (q ^ (2 * e)))
    (h1 : q ≡ 1 [MOD p]) : p ∣ 2 * e + 1 := by
  have h0 : ((σ 1 (q ^ (2 * e)) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  rw [pivot_cast_sigma_pow hq] at h0
  have hq1 : (q : ZMod p) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    simpa using this
  rw [hq1] at h0
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h0
  exact (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h0)

/-- (a) summary: `d ∣ 2e+1`, `d = 1 ↔ q ≡ 1`, and `d = 1 → p ∣ 2e+1`. -/
theorem pivot_pack_a {p q e : ℕ} (hq : q.Prime) (hdiv : p ∣ σ 1 (q ^ (2 * e))) :
    orderOf (q : ZMod p) ∣ 2 * e + 1 ∧
      (orderOf (q : ZMod p) = 1 ↔ q ≡ 1 [MOD p]) ∧
      (orderOf (q : ZMod p) = 1 → p ∣ 2 * e + 1) :=
  ⟨pivot_order_dvd hq hdiv, pivot_order_eq_one_iff,
    fun h => pivot_dvd_of_modEq_one hq hdiv (pivot_order_eq_one_iff.1 h)⟩

/-- (b) If `d > 1`: `d` odd, `d ≥ 3`, `d ∣ p-1`, `4 d ∣ p-1`, `p ≥ 13`, `p ≥ 4d+1`. -/
theorem pivot_pack_b {p q e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime)
    (hqp : q ≠ p) (hdiv : p ∣ σ 1 (q ^ (2 * e)))
    (hd : 1 < orderOf (q : ZMod p)) :
    Odd (orderOf (q : ZMod p)) ∧ 3 ≤ orderOf (q : ZMod p) ∧
      orderOf (q : ZMod p) ∣ p - 1 ∧ 4 * orderOf (q : ZMod p) ∣ p - 1 ∧
      13 ≤ p ∧ 4 * orderOf (q : ZMod p) + 1 ≤ p := by
  set d := orderOf (q : ZMod p) with hd_def
  have hodd : Odd d := Odd.of_dvd_nat (odd_two_mul_add_one e) (pivot_order_dvd hq hdiv)
  have h3 : 3 ≤ d := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hdp : d ∣ p - 1 := pivot_order_dvd_pred hp hq hqp
  have h4 : 4 ∣ p - 1 := by omega
  have hcop : Nat.Coprime 4 d := by
    have : Nat.Coprime 2 d := (Nat.coprime_two_left).2 hodd
    simpa using Nat.Coprime.pow_left 2 this
  have h4d : 4 * d ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd h4 hdp
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hle := Nat.le_of_dvd hp1 h4d
  refine ⟨hodd, h3, hdp, h4d, ?_, ?_⟩ <;> omega

/-- (b) dichotomy: `p ≤ 2e+1 ∨ 4d+1 ≤ p`. -/
theorem pivot_dichotomy {p q e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime)
    (hqp : q ≠ p) (hdiv : p ∣ σ 1 (q ^ (2 * e))) :
    p ≤ 2 * e + 1 ∨ 4 * orderOf (q : ZMod p) + 1 ≤ p := by
  rcases Nat.lt_or_ge 1 (orderOf (q : ZMod p)) with hd | hd
  · exact Or.inr (pivot_pack_b hp hp4 hq hqp hdiv hd).2.2.2.2.2
  · left
    have hpos : 0 < orderOf (q : ZMod p) :=
      orderOf_pos_iff.2 ((isOfFinOrder_iff_pow_eq_one).2 ⟨2 * e + 1, by omega, pivot_pow_eq_one hq hdiv⟩)
    have h1 : orderOf (q : ZMod p) = 1 := by omega
    exact Nat.le_of_dvd (by omega) (pivot_pack_a hq hdiv |>.2.2 h1)

/-- (c) `(q : ZMod p)` is a `2^k`-th power for every `k`. -/
theorem pivot_pow_two_pow {p q e : ℕ} (hq : q.Prime) (hdiv : p ∣ σ 1 (q ^ (2 * e))) (k : ℕ) :
    ∃ y : ZMod p, y ^ (2 ^ k) = (q : ZMod p) := by
  have hodd : Odd (orderOf (q : ZMod p)) :=
    Odd.of_dvd_nat (odd_two_mul_add_one e) (pivot_order_dvd hq hdiv)
  have hcop : Nat.Coprime (2 ^ k) (orderOf (q : ZMod p)) :=
    Nat.Coprime.pow_left k ((Nat.coprime_two_left).2 hodd)
  rcases Nat.lt_or_ge 1 (orderOf (q : ZMod p)) with hd | hd
  · obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hd
    refine ⟨(q : ZMod p) ^ u, ?_⟩
    rw [← pow_mul, mul_comm, ← pow_mod_orderOf, hu.2, pow_one]
  · have hpos : 0 < orderOf (q : ZMod p) :=
      orderOf_pos_iff.2 ((isOfFinOrder_iff_pow_eq_one).2
        ⟨2 * e + 1, by omega, pivot_pow_eq_one hq hdiv⟩)
    have h1 : orderOf (q : ZMod p) = 1 := by omega
    have hq1 : (q : ZMod p) = 1 := orderOf_eq_one_iff.1 h1
    exact ⟨1, by rw [hq1, one_pow]⟩

/-- Pure-`ℕ` form of the geometric-sum identity: `σ₁(q^n) (q-1) = q^(n+1) - 1`. -/
theorem pivot_sigma_mul_pred {q : ℕ} (hq : q.Prime) (n : ℕ) :
    σ 1 (q ^ n) * (q - 1) = q ^ (n + 1) - 1 := by
  have h1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ hq.pos
  have hq1 : 1 ≤ q := hq.one_le
  have := geom_sum_mul (q : ℤ) (n + 1)
  rw [sigma_one_apply_prime_pow hq]
  zify [h1, hq1]
  rw [← this]

/-- `σ₁(q^n) ≠ 0` for `q` prime. -/
theorem pivot_sigma_ne_zero {q : ℕ} (hq : q.Prime) (n : ℕ) : σ 1 (q ^ n) ≠ 0 := by
  have : 0 < σ 1 (q ^ n) := by
    rw [sigma_one_apply_prime_pow hq]
    exact Finset.sum_pos (fun i _ => pow_pos hq.pos i) ⟨0, mem_range.2 (Nat.succ_pos n)⟩
  exact this.ne'

/-- `p` does not divide the order of `q` in `ZMod p`. -/
theorem pivot_not_dvd_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) :
    ¬ p ∣ orderOf (q : ZMod p) := by
  intro h
  have hdp := pivot_order_dvd_pred hp hq hqp
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have h1 := Nat.le_of_dvd hpos (h.trans hdp)
  have := hp.two_le
  omega

/-- (d) Exact `p`-adic valuation of `σ₁(q^{2e})` via lifting the exponent. -/
theorem pivot_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : Odd p) (hq : q.Prime)
    (hqp : q ≠ p) (hdiv : p ∣ σ 1 (q ^ (2 * e))) :
    padicValNat p (σ 1 (q ^ (2 * e))) =
      padicValNat p (2 * e + 1) +
        (if 1 < orderOf (q : ZMod p) then padicValNat p (q ^ orderOf (q : ZMod p) - 1) else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (q : ZMod p) with hd_def
  have hdvd : d ∣ 2 * e + 1 := pivot_order_dvd hq hdiv
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < d := orderOf_pos_iff.2 ((isOfFinOrder_iff_pow_eq_one).2
    ⟨2 * e + 1, by omega, pivot_pow_eq_one hq hdiv⟩)
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hq2 : 2 ≤ q := hq.two_le
  have hx1 : 1 < q ^ d := Nat.one_lt_pow hpos.ne' (by omega)
  have hpx : p ∣ q ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx1.le]
    push_cast
    rw [hd_def, pow_orderOf_eq_one, sub_self]
  have hpnx : ¬ p ∣ q ^ d := fun h =>
    hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)).symm
  have hLTE : multiplicity p ((q ^ d) ^ k - 1 ^ k) =
      multiplicity p (q ^ d - 1) + multiplicity p k :=
    Nat.multiplicity_pow_sub_pow hp2 (by simpa using hx1) hpx hpnx hk0
  rw [one_pow, ← pow_mul, ← hk] at hLTE
  have hv2 : multiplicity p (2 * e + 1) = multiplicity p k := by
    rw [hk, Nat.multiplicity_mul hpos.ne' hk0,
      multiplicity_eq_zero_of_not_dvd (pivot_not_dvd_order hp hq hqp), zero_add]
  have hmul := pivot_sigma_mul_pred hq (2 * e)
  have hσ0 := pivot_sigma_ne_zero hq (2 * e)
  have hq10 : q - 1 ≠ 0 := by omega
  have hprod : multiplicity p (σ 1 (q ^ (2 * e))) + multiplicity p (q - 1) =
      multiplicity p (q ^ (2 * e + 1) - 1) := by
    rw [← Nat.multiplicity_mul hσ0 hq10, hmul]
  simp only [Nat.padicValNat_def]
  by_cases hd1 : 1 < d
  · have hnd : ¬ p ∣ q - 1 := by
      intro h
      have h1 : 1 ≡ q [MOD p] := (Nat.modEq_iff_dvd' hq.one_le).2 h
      have : d = 1 := pivot_order_eq_one_iff.2 h1.symm
      omega
    rw [multiplicity_eq_zero_of_not_dvd hnd, add_zero, hLTE] at hprod
    simp only [hd1, ↓reduceIte]
    rw [hprod, hv2, add_comm]
  · have hd1' : d = 1 := by omega
    rw [hd1', pow_one] at hLTE
    rw [hLTE] at hprod
    simp only [hd1, ↓reduceIte]
    rw [add_zero, hv2]
    omega

/-- (c) corollary: a 4th power. -/
theorem pivot_fourth_power {p q e : ℕ} (hq : q.Prime) (hdiv : p ∣ σ 1 (q ^ (2 * e))) :
    ∃ y : ZMod p, y ^ 4 = (q : ZMod p) := by
  obtain ⟨y, hy⟩ := pivot_pow_two_pow hq hdiv 2
  exact ⟨y, by simpa using hy⟩

/-- (c) corollary: a `2^s`-th power with `s = v₂(p-1)`. -/
theorem pivot_two_pow_val_power {p q e : ℕ} (hq : q.Prime) (hdiv : p ∣ σ 1 (q ^ (2 * e))) :
    ∃ y : ZMod p, y ^ (2 ^ padicValNat 2 (p - 1)) = (q : ZMod p) :=
  pivot_pow_two_pow hq hdiv _

/-- (e) Valuation conservation for a square: `v_p(σ(m²)) = Σ_{q ∣ m} v_p(σ(q^{2 v_q(m)}))`. -/
theorem pivot_valuation_conservation {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    padicValNat p (σ 1 (m ^ 2)) =
      ∑ q ∈ m.primeFactors, padicValNat p (σ 1 (q ^ (2 * m.factorization q))) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  rw [Assumptions.Proofs.sigma_one_eq_prod_primeFactors hm2, Nat.primeFactors_pow m (by norm_num)]
  have hfac : ∀ q, (m ^ 2).factorization q = 2 * m.factorization q := by
    intro q
    rw [Nat.factorization_pow]
    simp
  simp only [hfac, Nat.padicValNat_def]
  rw [← Nat.factorization_def _ hp, Nat.factorization_prod
    (fun q hq => pivot_sigma_ne_zero (Nat.prime_of_mem_primeFactors hq) _)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.factorization_def _ hp]

/-- A sum of naturals equal to `1` has exactly one nonzero term. -/
theorem pivot_unique_of_sum_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  classical
  have hex : ∃ i ∈ s, f i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at h
    exact zero_ne_one h
  obtain ⟨i, hi, hfi⟩ := hex
  have hle : f i ≤ 1 := h ▸ Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi
  have hf1 : f i = 1 := by omega
  have hsplit := Finset.add_sum_erase s f hi
  have hzero : ∑ j ∈ s.erase i, f j = 0 := by omega
  refine ⟨i, hi, hf1, fun j hj hji => ?_⟩
  exact (Finset.sum_eq_zero_iff.1 hzero) j (Finset.mem_erase.2 ⟨hji, hj⟩)

/-- (e) For OPN-type data, `v_p(σ(m²)) = α`. -/
theorem pivot_params_valuation {n : ℕ} (P : OddPerfectParams n) :
    padicValNat P.p (σ 1 (P.m ^ 2)) = P.α := by
  have hp := P.hp_prime
  have hps : ¬ P.p ∣ P.s := fun h =>
    (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_right
      (Dvd.intro (P.u * P.v) (by ring) : P.s ∣ P.s * P.u * P.v) P.hcop) h
  have hpu : ¬ P.p ∣ P.u := fun h =>
    (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_right
      (Dvd.intro (P.s * P.v) (by ring) : P.u ∣ P.s * P.u * P.v) P.hcop) h
  have hs0 := P.hs_pos.ne'
  have hu0 := P.hu_pos.ne'
  have hpne := hp.ne_zero
  simp only [Nat.padicValNat_def]
  rw [← Nat.factorization_def _ hp]
  have hm := P.hsigma_m
  change (σ 1 ((P.s * P.u * P.v) ^ 2)).factorization P.p = P.α
  rw [hm, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hpne) hs0) (pow_ne_zero _ hu0),
    Nat.factorization_mul (pow_ne_zero _ hpne) hs0]
  simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hps,
    Nat.factorization_eq_zero_of_not_dvd hpu, hp.factorization_self]

/-- (e) For OPN-type data: `α = Σ_{q ∣ m} v_p(σ(q^{2 v_q(m)}))`. -/
theorem pivot_params_alpha_eq_sum {n : ℕ} (P : OddPerfectParams n) :
    P.α = ∑ q ∈ P.m.primeFactors, padicValNat P.p (σ 1 (q ^ (2 * P.m.factorization q))) := by
  have hm0 : P.m ≠ 0 :=
    mul_ne_zero (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne'
  rw [← pivot_valuation_conservation P.hp_prime hm0, pivot_params_valuation]

/-- (e) For OPN-type data with `α = 1`: exactly one pivot prime `q ∣ m` with `p ∣ σ(q^{2e_q})`
(and `q ≠ p`); all other prime divisors `q'` of `m` have `p ∤ σ(q'^{2e_{q'}})`. -/
theorem pivot_params_unique_pivot {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    ∃ q ∈ P.m.primeFactors, q.Prime ∧ q ≠ P.p ∧
      P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧
      padicValNat P.p (σ 1 (q ^ (2 * P.m.factorization q))) = 1 ∧
      ∀ q' ∈ P.m.primeFactors, q' ≠ q → ¬ P.p ∣ σ 1 (q' ^ (2 * P.m.factorization q')) := by
  have hp := P.hp_prime
  have : Fact P.p.Prime := ⟨hp⟩
  have hsum := pivot_params_alpha_eq_sum P
  rw [hα] at hsum
  obtain ⟨q, hq, h1, hrest⟩ := pivot_unique_of_sum_eq_one _ _ hsum.symm
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqm : q ∣ P.m := Nat.dvd_of_mem_primeFactors hq
  refine ⟨q, hq, hqpr, ?_, ?_, h1, ?_⟩
  · rintro rfl
    have := Nat.Coprime.eq_one_of_dvd P.hcop hqm
    exact hqpr.one_lt.ne' this
  · have hne := pivot_sigma_ne_zero hqpr (2 * P.m.factorization q)
    have : multiplicity P.p (σ 1 (q ^ (2 * P.m.factorization q))) ≠ 0 := by
      rw [← Nat.padicValNat_def, h1]; exact one_ne_zero
    exact (dvd_iff_multiplicity_ne_zero hne).2 this
  · intro q' hq' hne hdvd
    have hne0 := pivot_sigma_ne_zero (Nat.prime_of_mem_primeFactors hq')
      (2 * P.m.factorization q')
    have h0 := (dvd_iff_multiplicity_ne_zero hne0).1 hdvd
    rw [← Nat.padicValNat_def, hrest q' hq' hne] at h0
    exact h0 rfl

end Strategy.Proofs
