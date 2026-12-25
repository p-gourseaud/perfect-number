module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.SigmaIncidence
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow
public import Strategy.Proofs.SigmaQROrientation
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# `2^k`-Power-Residue Orientation of the `σ`-Digraph (Front A1)

Power-residue orientation of prime edges `q → r` (`r ∣ σ 1 (q ^ a_q)`) in an odd perfect number:
- Non-Euler edges (`Even a`): `orderOf (q : ZMod r)` is odd and divides `oddPart (r - 1)`,
  so `q` is a `2^k`-th power mod `r` for all `k` (`non_euler_sigma_edge_power_residue`).
- Euler edges (`α ≡ 1 [MOD 4]`): spectral dichotomy A/B via `σ(p^α) = σ(p^(k-1)) * (p^k + 1)`
  (`euler_sigma_edge_power_residue`), Legendre criterion (`euler_edge_legendre_neg_one_iff`),
  and exclusion of Euler 2-cycles (`no_euler_two_cycle_of_three_mod_four_dvd_B_half`).
- Global consequences: universal biquadratic pivot (`universal_biquadratic_pivot`), `2`-adic
  filtration cut (`sigma_two_adic_filtration_cut`), forced bridge for `p ≡ 5 [MOD 8]`
  (`euler_five_mod_eight_forced_bridge`), and Descartes spoof filter (`descartes_power_residue_filter`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### 1. Odd part and `2^k`-th root extraction -/

/-- Odd part `m / 2 ^ v₂(m)` of a natural number `m`. -/
@[expose] def oddPart (m : ℕ) : ℕ :=
  m / 2 ^ m.factorization 2

/-- Fundamental factorization `2 ^ v₂(m) * oddPart m = m`. -/
theorem two_pow_mul_oddPart (m : ℕ) : 2 ^ m.factorization 2 * oddPart m = m :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)

/-- For every `m ≠ 0`, `oddPart m` is odd. -/
theorem odd_oddPart {m : ℕ} (hm : m ≠ 0) : Odd (oddPart m) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have hpow : 2 ^ (m.factorization 2 + 1) ∣ m := by
    conv_rhs => rw [← two_pow_mul_oddPart m]
    rw [pow_succ]
    exact mul_dvd_mul_left _ h2
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp hpow
  omega

/-- Every odd divisor of `m` divides `oddPart m`. -/
theorem oddPart_dvd_of_odd_dvd {d m : ℕ} (hd : Odd d) (hdm : d ∣ m) : d ∣ oddPart m := by
  have hcop2 : Nat.Coprime d 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr h2)).symm
  rw [← two_pow_mul_oddPart m] at hdm
  exact (hcop2.pow_right _).dvd_of_dvd_mul_left hdm

/-- In any commutative monoid, an element with `x ^ u = 1` for odd `u` admits a `2^k`-th root
for every `k : ℕ`. -/
theorem exists_pow_two_pow_eq_of_pow_odd_eq_one {M : Type*} [CommMonoid M] {x : M} {u : ℕ}
    (hu : Odd u) (hxu : x ^ u = 1) (k : ℕ) :
    ∃ y : M, y ^ (2 ^ k) = x := by
  obtain ⟨s, rfl⟩ := hu
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    have hsq : (x ^ (s + 1)) ^ 2 = x := by
      calc (x ^ (s + 1)) ^ 2 = x ^ (2 * s + 1) * x := by
            rw [← pow_mul, ← pow_succ]; congr 1; ring
        _ = x := by rw [hxu, one_mul]
    have hpow : (x ^ (s + 1)) ^ (2 * s + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hxu, one_pow]
    obtain ⟨y, hy⟩ := ih hpow
    exact ⟨y, by rw [pow_succ, pow_mul, hy, hsq]⟩

/-! ### 2. Non-Euler `σ`-edge power-residue law -/

/-- For a prime `q`, an odd prime `r`, and an even exponent `a` with `r ∣ σ 1 (q ^ a)`,
`q` has odd order dividing `oddPart (r - 1)` in `ZMod r`, and is a `2^k`-th power for all `k`. -/
theorem non_euler_sigma_edge_power_residue {q r a : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (ha : Even a) (hdvd : r ∣ σ 1 (q ^ a)) :
    Odd (orderOf (q : ZMod r)) ∧
    orderOf (q : ZMod r) ∣ oddPart (r - 1) ∧
    (q : ZMod r) ^ oddPart (r - 1) = 1 ∧
    ∀ k : ℕ, ∃ y : ZMod r, y ^ (2 ^ k) = (q : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨e, rfl⟩ := ha
  have h1 : (q : ZMod r) ^ (e + e + 1) = 1 := by
    have h0 : ((σ 1 (q ^ (e + e)) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [sigma_one_apply_prime_pow hq] at h0
    push_cast at h0
    have hg := geom_sum_mul (q : ZMod r) (e + e + 1)
    rw [h0, zero_mul] at hg; exact sub_eq_zero.mp hg.symm
  have hodd_ord : Odd (orderOf (q : ZMod r)) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have h2' : 2 ∣ 2 * e + 1 :=
      h2.trans (show 2 * e + 1 = e + e + 1 by omega ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  have hq0 : (q : ZMod r) ≠ 0 := fun hq0 => by
    rw [hq0, zero_pow (by omega : e + e + 1 ≠ 0)] at h1; exact zero_ne_one h1
  have hord_dvd_u := oddPart_dvd_of_odd_dvd hodd_ord (ZMod.orderOf_dvd_card_sub_one hq0)
  have hqu := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_u
  exact ⟨hodd_ord, hord_dvd_u, hqu,
    exists_pow_two_pow_eq_of_pow_odd_eq_one (odd_oddPart (by omega)) hqu⟩

/-! ### 3. Euler `σ`-edge spectral dichotomy A/B -/

private theorem sigma_euler_split {p α : ℕ} (hp : p.Prime) (hα : α % 4 = 1) :
    σ 1 (p ^ α) = σ 1 (p ^ ((α + 1) / 2 - 1)) * (p ^ ((α + 1) / 2) + 1) := by
  set k := (α + 1) / 2
  have hαk : α + 1 = 2 * k := by omega
  have hk1 : k - 1 + 1 = k := by omega
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, hαk, sum_range_mul_eq,
    hk1, mul_comm]
  simp [sum_range_succ, add_comm]

private theorem neg_one_ne_one_zmod {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    (-1 : ZMod r) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod r) = 0 := by
    have h11 : (1 : ZMod r) + 1 = 0 := (congrArg (· + 1) h.symm).trans (neg_add_cancel 1)
    simpa [Nat.cast_ofNat, one_add_one_eq_two] using h11
  have hr_prime : r.Prime := Fact.out
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 r).mp h2))

private theorem exists_pow_two_pow_pred_of_pow_two_mul_oddPart {r : ℕ} [Fact r.Prime]
    (hr2 : r ≠ 2) {x : ZMod r} (hx0 : x ≠ 0) (hx : x ^ (2 * oddPart (r - 1)) = 1) :
    ∃ y : ZMod r, y ^ (2 ^ ((r - 1).factorization 2 - 1)) = x := by
  have hr : r.Prime := Fact.out
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  set t := (r - 1).factorization 2
  set u := oddPart (r - 1)
  have ht1 : 1 ≤ t := by
    obtain ⟨m, hm⟩ := hr.odd_of_ne_two hr2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp
      ⟨m, by omega⟩
  let xu : (ZMod r)ˣ := Units.mk0 x hx0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hord_g : orderOf g = r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (hg xu)
  dsimp only at he
  have hxu_pow : xu ^ (2 * u) = 1 := Units.ext (by simpa [xu] using hx)
  have hdvd : r - 1 ∣ e * (2 * u) := by
    rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, he, hxu_pow])
  have hr1_eq : r - 1 = 2 ^ (t - 1) * (2 * u) := by
    calc r - 1 = 2 ^ t * u := (two_pow_mul_oddPart _).symm
      _ = 2 ^ (t - 1 + 1) * u := by rw [Nat.sub_add_cancel ht1]
      _ = 2 ^ (t - 1) * (2 * u) := by rw [pow_succ]; ring
  have hu_pos : 0 < u := by obtain ⟨m, hm⟩ := odd_oddPart (by omega : r - 1 ≠ 0); omega
  conv_lhs at hdvd => rw [hr1_eq]
  obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_right (by omega : 2 * u ≠ 0)).mp hdvd
  exact ⟨((g ^ c : (ZMod r)ˣ) : ZMod r), by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, ← hc, he]; rfl⟩

/-- Spectral dichotomy A/B for an Euler `σ`-edge `p → r` (`r ∣ σ 1 (p ^ α)` with `α ≡ 1 [MOD 4]`,
`r` odd prime). -/
theorem euler_sigma_edge_power_residue {p α r : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hα : α % 4 = 1) (hr : r.Prime) (hr2 : r ≠ 2) (hdvd : r ∣ σ 1 (p ^ α)) :
    let t := (r - 1).factorization 2
    let k := (α + 1) / 2
    (p : ZMod r) ^ (2 * oddPart (r - 1)) = 1 ∧
    (∃ y : ZMod r, y ^ (2 ^ (t - 1)) = (p : ZMod r)) ∧
    (r % 8 = 1 → ∃ y : ZMod r, y ^ 4 = (p : ZMod r)) ∧
    (r ∣ σ 1 (p ^ (k - 1)) →
      (p : ZMod r) ^ oddPart (r - 1) = 1 ∧
      ∀ j : ℕ, ∃ y : ZMod r, y ^ (2 ^ j) = (p : ZMod r)) ∧
    (r ∣ p ^ k + 1 →
      (orderOf (p : ZMod r)).factorization 2 = 1 ∧
      (p : ZMod r) ^ oddPart (r - 1) = -1 ∧
      ¬ ∃ y : ZMod r, y ^ (2 ^ t) = (p : ZMod r)) := by
  have : Fact r.Prime := ⟨hr⟩
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  set t := (r - 1).factorization 2
  set k := (α + 1) / 2
  set u := oddPart (r - 1)
  have hu_odd : Odd u := odd_oddPart (by omega)
  have hk_odd : Odd k := ⟨(α - 1) / 4, by omega⟩
  have hbranch : r ∣ σ 1 (p ^ (k - 1)) ∨ r ∣ p ^ k + 1 :=
    hr.dvd_mul.mp (sigma_euler_split hp hα ▸ hdvd)
  have hA : r ∣ σ 1 (p ^ (k - 1)) →
      (p : ZMod r) ^ u = 1 ∧ ∀ j : ℕ, ∃ y : ZMod r, y ^ (2 ^ j) = (p : ZMod r) := fun hrA =>
    let ⟨_, _, hpu, hroots⟩ := non_euler_sigma_edge_power_residue hp hr hr2 ⟨(α - 1) / 4, by omega⟩ hrA
    ⟨hpu, hroots⟩
  have hB : r ∣ p ^ k + 1 →
      (orderOf (p : ZMod r)).factorization 2 = 1 ∧
      (p : ZMod r) ^ u = -1 ∧
      ¬ ∃ y : ZMod r, y ^ (2 ^ t) = (p : ZMod r) := by
    intro hrB
    have hpk : (p : ZMod r) ^ k = -1 := by
      have hpk0 : ((p ^ k + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hrB
      push_cast at hpk0; exact eq_neg_of_add_eq_zero_left hpk0
    have hp0 : (p : ZMod r) ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by omega : k ≠ 0)] at hpk
      exact one_ne_zero (neg_eq_zero.mp hpk.symm)
    have hord_dvd : orderOf (p : ZMod r) ∣ 2 * k :=
      orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hpk, neg_one_sq])
    have hord_ne0 := ne_zero_of_dvd_ne_zero (by omega : 2 * k ≠ 0) hord_dvd
    have h2_dvd_ord : 2 ∣ orderOf (p : ZMod r) := by
      by_contra hndvd
      have hdk := (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm.dvd_of_dvd_mul_left hord_dvd
      exact neg_one_ne_one_zmod hr2 (hpk.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdk))
    have hord_v2 : (orderOf (p : ZMod r)).factorization 2 = 1 := by
      have hle := (Nat.factorization_le_iff_dvd hord_ne0 (by omega : 2 * k ≠ 0)).mpr hord_dvd 2
      have hk2 : k.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2k =>
        (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr h2k)
      rw [Nat.factorization_mul two_ne_zero (by omega : k ≠ 0), add_apply,
        Nat.prime_two.factorization, Finsupp.single_eq_same, hk2, add_zero] at hle
      have hge := (Nat.prime_two.pow_dvd_iff_le_factorization hord_ne0).mp (pow_one 2 ▸ h2_dvd_ord)
      omega
    have hord_eq : orderOf (p : ZMod r) = 2 * oddPart (orderOf (p : ZMod r)) := by
      have h := two_pow_mul_oddPart (orderOf (p : ZMod r)); rw [hord_v2, pow_one] at h; exact h.symm
    have hsq : ((p : ZMod r) ^ u) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]
      refine orderOf_dvd_iff_pow_eq_one.mp (hord_eq ▸ mul_dvd_mul_left 2 ?_)
      exact oddPart_dvd_of_odd_dvd (odd_oddPart hord_ne0)
        ((dvd_mul_left _ 2).trans (hord_eq ▸ ZMod.orderOf_dvd_card_sub_one hp0))
    have hpu : (p : ZMod r) ^ u = -1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact absurd (even_iff_two_dvd.mpr (h2_dvd_ord.trans (orderOf_dvd_of_pow_eq_one h1)))
          (Nat.not_even_iff_odd.mpr hu_odd)
      · exact hm1
    refine ⟨hord_v2, hpu, fun ⟨y, hy⟩ => ?_⟩
    have hy0 : y ≠ 0 := fun h0 => hp0 (by rw [← hy, h0, zero_pow (by positivity)])
    have h1 : (p : ZMod r) ^ u = 1 := by
      rw [← hy, ← pow_mul, two_pow_mul_oddPart]; exact ZMod.pow_card_sub_one_eq_one hy0
    exact neg_one_ne_one_zmod hr2 (hpu.symm.trans h1)
  have hp2u : (p : ZMod r) ^ (2 * u) = 1 := by
    rcases hbranch with hrA | hrB
    · rw [mul_comm, pow_mul, (hA hrA).1, one_pow]
    · rw [mul_comm, pow_mul, (hB hrB).2.1, neg_one_sq]
  have hp0 : (p : ZMod r) ≠ 0 := fun h0 => by
    obtain ⟨m, hm⟩ := hu_odd
    rw [h0, zero_pow (by omega : 2 * u ≠ 0)] at hp2u; exact zero_ne_one hp2u
  have hroot_pred := exists_pow_two_pow_pred_of_pow_two_mul_oddPart hr2 hp0 hp2u
  have hmod8 : r % 8 = 1 → ∃ y : ZMod r, y ^ 4 = (p : ZMod r) := fun hr8 => by
    have ht3 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp
      (⟨(r - 1) / 8, by omega⟩ : 2 ^ 3 ∣ r - 1)
    obtain ⟨y, hy⟩ := hroot_pred
    exact ⟨y ^ (2 ^ (t - 3)), by
      rw [← pow_mul, show 2 ^ (t - 3) * 4 = 2 ^ (t - 1) by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega]; exact hy⟩
  exact (fun _ => ⟨hp2u, hroot_pred, hmod8, hA, hB⟩) hp5

/-! ### 4. Exact Legendre dichotomy and exclusion of Euler 2-cycles -/

/-- Exact Legendre symbol criterion on an Euler edge `p → r`:
`(r / p) = -1 ↔ r ≡ 3 [MOD 4] ∧ r ∣ p ^ ((α + 1) / 2) + 1`. -/
theorem euler_edge_legendre_neg_one_iff {p α r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hp4 : p % 4 = 1) (hα : α % 4 = 1) (hr2 : r ≠ 2) (hdvd : r ∣ σ 1 (p ^ α)) :
    legendreSym p (r : ℤ) = -1 ↔ r % 4 = 3 ∧ r ∣ p ^ ((α + 1) / 2) + 1 := by
  have hp : p.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := r) hp4 hr2,
    legendreSym.eq_neg_one_iff']
  have hspec := euler_sigma_edge_power_residue hp hp4 hα hr hr2 hdvd
  set t := (r - 1).factorization 2
  set k := (α + 1) / 2
  constructor
  · intro hnsq
    have hr4 : r % 4 = 3 := by
      have hmod : r % 4 = 1 ∨ r % 4 = 3 := by obtain ⟨m, hm⟩ := hr.odd_of_ne_two hr2; omega
      rcases hmod with h1 | h3
      · exfalso
        have ht2 : 2 ≤ t := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp
          ⟨(r - 1) / 4, by omega⟩
        obtain ⟨y, hy⟩ := hspec.2.1
        refine hnsq ⟨y ^ (2 ^ (t - 2)), ?_⟩
        rw [← sq, ← pow_mul, show 2 ^ (t - 2) * 2 = 2 ^ (t - 1) by
          rw [← pow_succ]; congr 1; omega]
        exact hy.symm
      · exact h3
    have hrB : r ∣ p ^ k + 1 := by
      rcases hr.dvd_mul.mp (sigma_euler_split hp hα ▸ hdvd) with hrA | hrB
      · obtain ⟨y, hy⟩ := (hspec.2.2.2.1 hrA).2 1
        exact absurd ⟨y, by simpa [sq] using hy.symm⟩ hnsq
      · exact hrB
    exact ⟨hr4, hrB⟩
  · rintro ⟨hr4, hrB⟩
    have ht1 : t = 1 := by
      have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp
        (⟨(r - 1) / 2, by omega⟩ : 2 ^ 1 ∣ r - 1)
      have hlt : ¬ (2 ≤ t) := fun h2le => by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mpr h2le; omega
      omega
    have hno := (hspec.2.2.2.2 hrB).2.2
    rw [ht1, pow_one] at hno
    exact fun ⟨y, hy⟩ => hno ⟨y, by simpa [sq] using hy.symm⟩

/-- No prime `r ≡ 3 [MOD 4]` dividing `p ^ ((α + 1) / 2) + 1` can have a return edge `r → p`. -/
theorem no_euler_two_cycle_of_three_mod_four_dvd_B_half {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr4 : r % 4 = 3) (hrB : r ∣ P.p ^ ((P.α + 1) / 2) + 1) :
    ¬ sigmaEdge n r P.p := by
  intro hedge
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have hrp : r ≠ P.p := by have := P.hp4; omega
  obtain ⟨e, he⟩ := even_val_of_three_mod_four P hr hr4
  have h1 : legendreSym P.p (r : ℤ) = 1 :=
    legendreSym_eq_one_of_dvd_sigma_even (r := P.p) hr hrp (by simpa [he, two_mul] using hedge.2.2)
  have hr_sig : r ∣ σ 1 (P.p ^ P.α) := by
    rw [sigma_euler_split P.hp_prime P.hα4]; exact dvd_mul_of_dvd_right hrB _
  have hm1 := (euler_edge_legendre_neg_one_iff P.hp4 P.hα4 hr2 hr_sig).mpr ⟨hr4, hrB⟩
  rw [h1] at hm1
  exact absurd hm1 (by decide)

/-! ### 5. Universal biquadratic pivot, `2`-adic cuts, and `p ≡ 5 [MOD 8]` bridge -/

private theorem euler_mem_primeFactors {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors := by
  have hp_dvd : P.p ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
  exact Nat.mem_primeFactors.mpr ⟨P.hp_prime, hp_dvd, hperf.2.ne'⟩

/-- **Universal biquadratic pivot**: every odd perfect number has a prime `q ∣ n`, `q ≠ p`,
with `q → p`, odd `v_p(σ(q ^ a_q))`, and `q` both a `4`-th power and a `2 ^ v₂(p - 1)`-th
power modulo `p`. -/
theorem universal_biquadratic_pivot {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    ∃ q ∈ n.primeFactors, q ≠ P.p ∧ sigmaEdge n q P.p ∧
      Odd ((σ 1 (q ^ n.factorization q)).factorization P.p) ∧
      (∃ y : ZMod P.p, y ^ 4 = (q : ZMod P.p)) ∧
      (∃ y : ZMod P.p, y ^ (2 ^ (P.p - 1).factorization 2) = (q : ZMod P.p)) := by
  have hcard_pos : 0 < (n.primeFactors.filter
      fun q => Odd ((σ 1 (q ^ n.factorization q)).factorization P.p)).card := by
    obtain ⟨m, hm⟩ := pivot_parity hodd hperf P; omega
  obtain ⟨q, hq_filt⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hq_mem, hq_odd_val⟩ := Finset.mem_filter.mp hq_filt
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hval_ne0 : (σ 1 (q ^ n.factorization q)).factorization P.p ≠ 0 := by
    obtain ⟨m, hm⟩ := hq_odd_val; omega
  have hqp : q ≠ P.p := by rintro rfl; exact hval_ne0 (valuation_sigma_self_pow P.hp_prime _)
  have hp_dvd : P.p ∣ σ 1 (q ^ n.factorization q) := Nat.dvd_of_factorization_pos hval_ne0
  have hroots := (non_euler_sigma_edge_power_residue hq_prime P.hp_prime (by have := P.hp4; omega)
    (even_val_of_ne_euler P hq_prime hqp) hp_dvd).2.2.2
  exact ⟨q, hq_mem, hqp, ⟨hq_mem, euler_mem_primeFactors hperf P, hp_dvd⟩, hq_odd_val,
    by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hroots 2,
    hroots ((P.p - 1).factorization 2)⟩

private theorem exists_cut_edge_of_perfect {n : ℕ} (hperf : Nat.Perfect n) {C : Finset ℕ}
    (hC : C ⊆ n.primeFactors) (hne : C.Nonempty) (hneq : C ≠ n.primeFactors) :
    ∃ q ∈ C, ∃ r ∈ n.primeFactors, r ∉ C ∧ sigmaEdge n q r := by
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  by_contra h
  push Not at h
  exact hneq (closed_eq_primeFactors hperf.2.ne' hσ hC hne fun q hq r hr hdvd =>
    by_contra fun hrC => h q hq r hr hrC ⟨hC hq, hr, hdvd⟩)

/-- **2-adic filtration cut**: whenever `V_k = {r ∣ n : 2^k ∣ r - 1}` is nonempty and proper
in `n.primeFactors`, some crossing edge `q → r` enters `V_k` from its complement with a `2^k`-th
root if `q ≠ p` and a `2^(k - 1)`-th root if `q = p`. -/
theorem sigma_two_adic_filtration_cut {n k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hk : 1 ≤ k)
    (hne : (n.primeFactors.filter fun r => 2 ^ k ∣ r - 1).Nonempty)
    (hproper : n.primeFactors.filter (fun r => 2 ^ k ∣ r - 1) ≠ n.primeFactors) :
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors,
      ¬ (2 ^ k ∣ q - 1) ∧ 2 ^ k ∣ r - 1 ∧ sigmaEdge n q r ∧
      (q ≠ P.p → ∃ y : ZMod r, y ^ (2 ^ k) = (q : ZMod r)) ∧
      (q = P.p → ∃ y : ZMod r, y ^ (2 ^ (k - 1)) = (q : ZMod r)) := by
  set V := n.primeFactors.filter fun r => 2 ^ k ∣ r - 1
  set C := n.primeFactors \ V
  have hCne : C.Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hproper (Finset.Subset.antisymm (Finset.filter_subset _ _) h)
  have hCneq : C ≠ n.primeFactors := fun hEq => by
    obtain ⟨v, hv⟩ := hne
    exact (Finset.mem_sdiff.mp (hEq.symm ▸ (Finset.filter_subset _ _ hv))).2 hv
  obtain ⟨q, hqC, r, hrS, hrNotC, hedge⟩ :=
    exists_cut_edge_of_perfect hperf Finset.sdiff_subset hCne hCneq
  obtain ⟨hqS, hqNotV⟩ := Finset.mem_sdiff.mp hqC
  have hr_div : 2 ^ k ∣ r - 1 :=
    (Finset.mem_filter.mp (by_contra fun h => hrNotC (Finset.mem_sdiff.mpr ⟨hrS, h⟩))).2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hrS
  have hr2 : r ≠ 2 := fun h =>
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hrS))
  refine ⟨q, hqS, r, hrS, fun h => hqNotV (Finset.mem_filter.mpr ⟨hqS, h⟩), hr_div, hedge,
    fun hqp => (non_euler_sigma_edge_power_residue hq_prime hr_prime hr2
      (even_val_of_ne_euler P hq_prime hqp) hedge.2.2).2.2.2 k, ?_⟩
  rintro rfl
  have hdvd : r ∣ σ 1 (P.p ^ P.α) := by simpa [factorization_euler_prime P] using hedge.2.2
  obtain ⟨y, hy⟩ := (euler_sigma_edge_power_residue P.hp_prime P.hp4 P.hα4 hr_prime hr2 hdvd).2.1
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; omega
  have hkt := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r - 1 ≠ 0)).mp hr_div
  exact ⟨y ^ (2 ^ ((r - 1).factorization 2 - k)), by
    rw [← pow_mul, ← pow_add, show (r - 1).factorization 2 - k + (k - 1) =
        (r - 1).factorization 2 - 1 by omega]; exact hy⟩

private theorem exists_prime_three_mod_four_odd_val {M : ℕ} (hM : M % 4 = 3) :
    ∃ r ∈ M.primeFactors, r % 4 = 3 ∧ Odd (M.factorization r) := by
  by_contra h
  push Not at h
  have hmod4 : ∀ a : ℕ, (a : ZMod 4) = ((a % 4 : ℕ) : ZMod 4) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a 4]
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide]; ring
  have hcast : (M : ZMod 4) = ∏ r ∈ M.primeFactors, (r : ZMod 4) ^ M.factorization r := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : M ≠ 0)]
    push_cast; rfl
  have hterm : ∀ r ∈ M.primeFactors, (r : ZMod 4) ^ M.factorization r = 1 := fun r hr => by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hr; omega
    rcases (by obtain ⟨m, hm⟩ := hrp.odd_of_ne_two hr2; omega : r % 4 = 1 ∨ r % 4 = 3) with h1 | h3
    · rw [hmod4 r, h1]; simp
    · obtain ⟨j, hj⟩ := h r hr h3
      rw [hmod4 r, h3, hj, ← two_mul, pow_mul, show ((3 : ℕ) : ZMod 4) ^ 2 = 1 by decide, one_pow]
  have hM1 : (M : ZMod 4) = 1 := by rw [hcast, Finset.prod_eq_one hterm]
  rw [hmod4 M, hM] at hM1; exact absurd hM1 (by decide)

/-- **Forced bridge for `p ≡ 5 [MOD 8]`**: existence of a Branch-B prime `r₀ ≡ 3 [MOD 4]` with
odd `v_{r₀}(σ(p^α))`, no return edge `r₀ → p`, and parity-cover edge `q₀ → r₀`, together with a
directed bridge `r₁ → q₁` escaping the quadratic-nonresidue class modulo `p`. -/
theorem euler_five_mod_eight_forced_bridge {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hp8 : P.p % 8 = 5) :
    haveI : Fact P.p.Prime := ⟨P.hp_prime⟩
    (∃ r₀ ∈ n.primeFactors, ∃ q₀ ∈ n.primeFactors,
      r₀ % 4 = 3 ∧ r₀ ∣ P.p ^ ((P.α + 1) / 2) + 1 ∧
      Odd ((σ 1 (P.p ^ P.α)).factorization r₀) ∧
      legendreSym P.p (r₀ : ℤ) = -1 ∧ ¬ sigmaEdge n r₀ P.p ∧
      q₀ ≠ P.p ∧ q₀ ≠ r₀ ∧ sigmaEdge n q₀ r₀ ∧
      Odd ((σ 1 (q₀ ^ n.factorization q₀)).factorization r₀)) ∧
    (∃ r₁ ∈ n.primeFactors, ∃ q₁ ∈ n.primeFactors,
      r₁ ≠ P.p ∧ q₁ ≠ P.p ∧
      legendreSym P.p (r₁ : ℤ) = -1 ∧ legendreSym P.p (q₁ : ℤ) = 1 ∧
      sigmaEdge n r₁ q₁) := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  set k := (P.α + 1) / 2
  have hpk8 : P.p ^ k % 8 = 5 := by
    have hp28 : P.p ^ 2 % 8 = 1 := by rw [Nat.pow_mod, hp8]
    obtain ⟨m, hm⟩ : Odd k := ⟨(P.α - 1) / 4, by have := P.hα4; omega⟩
    rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp28, hp8]
    norm_num
  set M := (P.p ^ k + 1) / 2
  obtain ⟨r₀, hr₀M, hr₀4, hr₀_oddM⟩ := exists_prime_three_mod_four_odd_val (by omega : M % 4 = 3)
  have hr₀_prime : r₀.Prime := Nat.prime_of_mem_primeFactors hr₀M
  have : Fact r₀.Prime := ⟨hr₀_prime⟩
  have hr₀2 : r₀ ≠ 2 := by omega
  have hr₀p : r₀ ≠ P.p := by have := P.hp4; omega
  have hr₀B : r₀ ∣ P.p ^ k + 1 := (Nat.dvd_of_mem_primeFactors hr₀M).trans ⟨2, by omega⟩
  have hr₀_sig : r₀ ∣ σ 1 (P.p ^ P.α) := by
    rw [sigma_euler_split P.hp_prime P.hα4]; exact dvd_mul_of_dvd_right hr₀B _
  have hr₀_ndvd_A : ¬ (r₀ ∣ σ 1 (P.p ^ (k - 1))) := fun hrA => by
    have hspec := euler_sigma_edge_power_residue P.hp_prime P.hp4 P.hα4 hr₀_prime hr₀2 hr₀_sig
    exact neg_one_ne_one_zmod hr₀2 ((hspec.2.2.2.2 hr₀B).2.1.symm.trans (hspec.2.2.2.1 hrA).1)
  have hr₀_odd_sig : Odd ((σ 1 (P.p ^ P.α)).factorization r₀) := by
    have hA0 : σ 1 (P.p ^ (k - 1)) ≠ 0 := (sigma_pos _ _ (pow_ne_zero _ P.hp_prime.ne_zero)).ne'
    have hval : (σ 1 (P.p ^ P.α)).factorization r₀ = M.factorization r₀ := by
      rw [sigma_euler_split P.hp_prime P.hα4, show P.p ^ k + 1 = 2 * M by omega,
        Nat.factorization_mul hA0 (mul_ne_zero two_ne_zero (by omega)), add_apply,
        Nat.factorization_mul two_ne_zero (by omega), add_apply,
        Nat.factorization_eq_zero_of_not_dvd hr₀_ndvd_A, Nat.prime_two.factorization,
        Finsupp.single_apply]
      simp only [hr₀2, ↓reduceIte, zero_add]
    exact hval.symm ▸ hr₀_oddM
  have hr₀_mem : r₀ ∈ n.primeFactors := by
    have hsig_dvd_2n : σ 1 (P.p ^ P.α) ∣ 2 * n := by
      have hσn : σ 1 n = 2 * n :=
        sigma_one_apply n ▸ (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      rw [← hσn, isMultiplicative_sigma.multiplicative_factorization _ hperf.2.ne',
        ← factorization_euler_prime P]
      exact Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ n.factorization q))
        (euler_mem_primeFactors hperf P)
    rcases hr₀_prime.dvd_mul.mp (hr₀_sig.trans hsig_dvd_2n) with h2 | hn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr₀_prime Nat.prime_two).mp h2) hr₀2
    · exact Nat.mem_primeFactors.mpr ⟨hr₀_prime, hn, hperf.2.ne'⟩
  have hleg_r₀ : legendreSym P.p (r₀ : ℤ) = -1 :=
    (euler_edge_legendre_neg_one_iff P.hp4 P.hα4 hr₀2 hr₀_sig).mpr ⟨hr₀4, hr₀B⟩
  have hno_ret : ¬ sigmaEdge n r₀ P.p :=
    no_euler_two_cycle_of_three_mod_four_dvd_B_half P hr₀_prime hr₀4 hr₀B
  obtain ⟨q₀, hq₀_mem, hq₀p, hq₀_odd⟩ := parity_cover hodd hperf P hr₀_prime hr₀2 hr₀p
    (euler_mem_primeFactors hperf P) (by rwa [factorization_euler_prime P])
  have hq₀_ne0 : (σ 1 (q₀ ^ n.factorization q₀)).factorization r₀ ≠ 0 := by
    obtain ⟨m, hm⟩ := hq₀_odd; omega
  have hq₀r₀ : q₀ ≠ r₀ := by rintro rfl; exact hq₀_ne0 (valuation_sigma_self_pow hr₀_prime _)
  -- Part 2: cut from the quadratic-nonresidue class modulo `p`
  have hp_leg0 : legendreSym P.p (P.p : ℤ) = 0 :=
    (legendreSym.eq_zero_iff P.p (P.p : ℤ)).mpr (by simp)
  set C : Finset ℕ := n.primeFactors.filter fun w : ℕ => legendreSym P.p (w : ℤ) = -1
  have hCneq : C ≠ n.primeFactors := fun hEq => by
    have hp_leg := (Finset.mem_filter.mp (hEq.symm ▸ euler_mem_primeFactors hperf P)).2
    rw [hp_leg0] at hp_leg; exact absurd hp_leg (by decide)
  obtain ⟨r₁, hr₁C, q₁, hq₁_mem, hq₁NotC, hedge₁⟩ := exists_cut_edge_of_perfect hperf
    (Finset.filter_subset _ _) ⟨r₀, Finset.mem_filter.mpr ⟨hr₀_mem, hleg_r₀⟩⟩ hCneq
  obtain ⟨hr₁_mem, hleg_r₁⟩ := Finset.mem_filter.mp hr₁C
  have hr₁p : r₁ ≠ P.p := by rintro rfl; rw [hp_leg0] at hleg_r₁; exact absurd hleg_r₁ (by decide)
  have hq₁p : q₁ ≠ P.p := by
    rintro rfl
    have hr₁_prime := Nat.prime_of_mem_primeFactors hr₁_mem
    obtain ⟨e, he⟩ := even_val_of_ne_euler P hr₁_prime hr₁p
    have h1 := legendreSym_eq_one_of_dvd_sigma_even (r := P.p) hr₁_prime hr₁p
      (by simpa [he, two_mul] using hedge₁.2.2)
    rw [h1] at hleg_r₁; exact absurd hleg_r₁ (by decide)
  have hleg_q₁ : legendreSym P.p (q₁ : ℤ) = 1 := by
    have hne0 : ((q₁ : ℤ) : ZMod P.p) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hq₁p ((Nat.prime_dvd_prime_iff_eq P.hp_prime
        (Nat.prime_of_mem_primeFactors hq₁_mem)).mp hd).symm
    rcases legendreSym.eq_one_or_neg_one P.p hne0 with h1 | hm1
    · exact h1
    · exact absurd (Finset.mem_filter.mpr ⟨hq₁_mem, hm1⟩) hq₁NotC
  exact ⟨⟨r₀, hr₀_mem, q₀, hq₀_mem, hr₀4, hr₀B, hr₀_odd_sig, hleg_r₀, hno_ret,
      hq₀p, hq₀r₀, ⟨hq₀_mem, hr₀_mem, Nat.dvd_of_factorization_pos hq₀_ne0⟩, hq₀_odd⟩,
    ⟨r₁, hr₁_mem, q₁, hq₁_mem, hr₁p, hq₁p, hleg_r₁, hleg_q₁, hedge₁⟩⟩

/-! ### 6. Anti-spoof certificate on Descartes' spoof -/

/-- Concrete anti-spoof certificate on `descartesSpoof`:
`D = 198585576189` is spoof-perfect with composite formal Euler base `22021 = 19^2 * 61`;
its true Euler prime `61 ≡ 5 [MOD 8]` forces `31 ∣ σ 1 61` (`31 ≡ 3 [MOD 4]`), yet `31 ∤ D`
and `¬ Nat.Perfect D`. -/
theorem descartes_power_residue_filter :
    let D := (spoofValue descartesSpoof).natAbs
    IsSpoofPerfect descartesSpoof ∧
    D = 198585576189 ∧
    Nat.Prime 61 ∧ 61 % 8 = 5 ∧
    Nat.Prime 31 ∧ 31 % 4 = 3 ∧ 31 ∣ σ 1 61 ∧
    ¬ (31 ∣ D) ∧
    ¬ Nat.Perfect D ∧
    22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 := by
  have hD : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue; norm_num
  have hσ61 : σ 1 61 = 62 := by
    rw [← pow_one 61, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [sum_range_succ]
  exact ⟨descartesSpoof_isSpoofPerfect, hD, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hσ61]; norm_num, by rw [hD]; norm_num,
    descartesSpoof_true_radical_eq_and_not_perfect.2, by norm_num, by norm_num⟩

end Strategy.Proofs
