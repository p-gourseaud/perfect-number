module

public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.LockBGeneralAlphaCardTight
public import Strategy.Proofs.RadicalAndSpoof

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.EulerExponent
import Strategy.Proofs.EvenExponentsObstructions
import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
import Strategy.Proofs.LockBDrisDeepClosure
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockCEoThreeFourTight

/-!
# Lock B Telescoping, Cofactor-Graph Bipartite Kill, 0-`Poly` Tightening & Fixed-`k` `JRB`

Pure Mathlib `v4.37.0` formalization (`0 sorry`, `0 axiom`, `0 native_decide`, `0 instance`
[`IMP-06`], strictly anti-`IMP-12`) covering five blocks:
1. **Block 1**: Unconditional `ℤ_p`-branch telescoping & factorial product theorem (`100% ℕ`);
2. **Block 2**: Unconditional cofactor-graph `U_out` obstruction & bipartite kill (`100% ℕ`);
3. **Block 3**: Unconditional `q ∤ (p + 1) / 2` for odd primes with `p ∣ q² + q + 1`, plus
   0-`Poly` `ResLockBAlphaGe17` halved valuation cap on `F₁, F₂` and nonemptiness of both halves;
4. **Block 4**: Fixed-`k` (`k = 2, 3`, independent of `|S_p|`) `JointRadicalBoundStmt` bounds;
5. **Block 5**: Anti-spoof `descartesSpoof` filter and small-digit `p = 1801` witness certificate.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Transparent Definitions (`@[expose]`) & Private Helpers (`_lbtcg`) -/

/-- Lower `ℤ_p`-branch of roots of `q² + q + 1 ≡ 0 [MOD p]`: residues `< p / 2`. -/
@[expose] def phi3BranchLo (p : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun q ↦ q % p < p / 2)

/-- Upper `ℤ_p`-branch of roots of `q² + q + 1 ≡ 0 [MOD p]`: residues `≥ p / 2`. -/
@[expose] def phi3BranchHi (p : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun q ↦ p / 2 ≤ q % p)

/-- The `P.p`-free cofactor `t_q = (q² + q + 1) / P.p ^ v_p(q² + q + 1)` of `σ(q²)`. -/
@[expose] def lockBCofactor {n : ℕ} (P : OddPerfectParams n) (q : ℕ) : ℕ :=
  (q ^ 2 + q + 1) / P.p ^ ((q ^ 2 + q + 1).factorization P.p)

private theorem m_pos_lbtcg {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem p_ge_five_lbtcg {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have := P.hp_prime.two_le; have := P.hp4; omega

private theorem sigma_sq_eq_phi3_lbtcg {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem odd_prime_of_mem_m_lbtcg {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hqm : q ∈ P.m.primeFactors) : q.Prime ∧ Odd q ∧ 3 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqn : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide : 2 ≠ 0)) _
  have hqodd : Odd q := hqp.odd_of_ne_two fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hqn))
  have hq3 : 3 ≤ q := by obtain ⟨t, ht⟩ := hqodd; have := hqp.two_le; omega
  exact ⟨hqp, hqodd, hq3⟩

private theorem prime_dvd_finset_prod_iff_lbtcg {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem sq_half_add_factorial_le_mul_factorial_lbtcg (x y : ℕ) :
    ((x + y) / 2).factorial ^ 2 ≤ x.factorial * y.factorial := by
  suffices h : ∀ d x y : ℕ, x ≤ y → y - x = d →
      ((x + y) / 2).factorial ^ 2 ≤ x.factorial * y.factorial by
    rcases le_total x y with hxy | hyx
    · exact h (y - x) x y hxy rfl
    · rw [add_comm x y, mul_comm x.factorial y.factorial]; exact h (x - y) y x hyx rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x y hxy hd
    match d with
    | 0 =>
      have : x = y := by omega
      subst this; rw [show (x + x) / 2 = x by omega, sq]
    | 1 =>
      have : y = x + 1 := by omega
      subst this; rw [show (x + (x + 1)) / 2 = x by omega, sq]
      exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
    | t + 2 =>
      have hih := ih t (by omega) (x + 1) (y - 1) (by omega) (by omega)
      rw [show (x + 1) + (y - 1) = x + y by omega] at hih
      refine le_trans hih ?_
      have hy_eq : y = (y - 1) + 1 := by omega
      calc (x + 1).factorial * (y - 1).factorial
          = (x + 1) * (x.factorial * (y - 1).factorial) := by rw [Nat.factorial_succ]; ring
        _ ≤ y * (x.factorial * (y - 1).factorial) := Nat.mul_le_mul_right _ (by omega)
        _ = x.factorial * (y * (y - 1).factorial) := by ring
        _ = x.factorial * y.factorial := by conv_rhs => rw [hy_eq, Nat.factorial_succ, ← hy_eq]

private theorem finset_spaced_max_ge_lbtcg {a M : ℕ} :
    ∀ (k : ℕ) (C : Finset ℕ) (hne : C.Nonempty), C.card = k + 1 →
      (∀ q ∈ C, a ≤ q) →
      (∀ q₁ ∈ C, ∀ q₂ ∈ C, q₁ < q₂ → q₁ + 2 * M ≤ q₂) →
      a + k * (2 * M) ≤ C.max' hne := by
  intro k
  induction k with
  | zero =>
    intro C hne _ hge _
    simpa only [zero_mul, add_zero] using hge (C.max' hne) (Finset.max'_mem C hne)
  | succ k ih =>
    intro C hne hcard hge hsp
    set qmax := C.max' hne
    have hqmax_mem : qmax ∈ C := Finset.max'_mem C hne
    set C' := C.erase qmax
    have hC'_card : C'.card = k + 1 := by rw [Finset.card_erase_of_mem hqmax_mem, hcard]; omega
    have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
    set q' := C'.max' hC'_ne
    have hq'_mem' : q' ∈ C' := Finset.max'_mem C' hC'_ne
    have hq'_mem : q' ∈ C := Finset.mem_of_mem_erase hq'_mem'
    have hq'_lt : q' < qmax :=
      lt_of_le_of_ne (Finset.le_max' C q' hq'_mem) (Finset.ne_of_mem_erase hq'_mem')
    have hih := ih C' hC'_ne hC'_card (fun q hq ↦ hge q (Finset.mem_of_mem_erase hq))
      (fun q₁ hq₁ q₂ hq₂ hlt ↦
        hsp q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂) hlt)
    have hgap := hsp q' hq'_mem qmax hqmax_mem hq'_lt
    calc a + (k + 1) * (2 * M) = (a + k * (2 * M)) + 2 * M := by ring
      _ ≤ q' + 2 * M := Nat.add_le_add_right hih (2 * M)
      _ ≤ qmax := hgap

private theorem prod_primes_dvd_of_dvd_lbtcg {M : ℕ} (T : Finset ℕ)
    (hpr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ∣ M) : (∏ q ∈ T, q) ∣ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes (hpr a (Finset.mem_insert_self a s))
        (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))

private theorem phi3_roots_mod_prime_lbtcg {p q₁ q₂ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd₁ : p ∣ q₁ ^ 2 + q₁ + 1) (hd₂ : p ∣ q₂ ^ 2 + q₂ + 1) :
    q₁ % p ≠ p / 2 ∧ (q₁ % p = q₂ % p ∨ q₁ % p + q₂ % p = p - 1) := by
  have hp_pos : 0 < p := hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set x₁ := q₁ % p; set x₂ := q₂ % p
  have hx₁_lt : x₁ < p := Nat.mod_lt q₁ hp_pos
  have hx₂_lt : x₂ < p := Nat.mod_lt q₂ hp_pos
  have hx₁_dvd : p ∣ x₁ ^ 2 + x₁ + 1 := Nat.dvd_of_mod_eq_zero (by
    have h : (x₁ ^ 2 + x₁ + 1) % p = (q₁ ^ 2 + q₁ + 1) % p := by
      dsimp only [x₁]; simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    exact h.trans (Nat.mod_eq_zero_of_dvd hd₁))
  have hx₂_dvd : p ∣ x₂ ^ 2 + x₂ + 1 := Nat.dvd_of_mod_eq_zero (by
    have h : (x₂ ^ 2 + x₂ + 1) % p = (q₂ ^ 2 + q₂ + 1) % p := by
      dsimp only [x₂]; simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    exact h.trans (Nat.mod_eq_zero_of_dvd hd₂))
  have hne_half : x₁ ≠ p / 2 := by
    intro h
    have h2x1 : 2 * x₁ + 1 = p := by obtain ⟨k, hk⟩ := hp_odd; omega
    have h4 : p ∣ 4 * (x₁ ^ 2 + x₁ + 1) := dvd_mul_of_dvd_right hx₁_dvd 4
    rw [show 4 * (x₁ ^ 2 + x₁ + 1) = (2 * x₁ + 1) ^ 2 + 3 by ring, h2x1] at h4
    have hp3 : p ∣ 3 := (Nat.dvd_add_right (dvd_pow_self p (by decide : 2 ≠ 0))).mp h4
    have := Nat.le_of_dvd (by decide) hp3; omega
  refine ⟨hne_half, ?_⟩
  have hprodZ : (p : ℤ) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) * ((x₂ : ℤ) + (x₁ : ℤ) + 1) := by
    have h1 : (p : ℤ) ∣ ((x₁ : ℤ) ^ 2 + (x₁ : ℤ) + 1) := by exact_mod_cast hx₁_dvd
    have h2 : (p : ℤ) ∣ ((x₂ : ℤ) ^ 2 + (x₂ : ℤ) + 1) := by exact_mod_cast hx₂_dvd
    rw [show ((x₂ : ℤ) - (x₁ : ℤ)) * ((x₂ : ℤ) + (x₁ : ℤ) + 1) =
        ((x₂ : ℤ) ^ 2 + (x₂ : ℤ) + 1) - ((x₁ : ℤ) ^ 2 + (x₁ : ℤ) + 1) by ring]
    exact dvd_sub h2 h1
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprodZ with hsub | hadd
  · left
    obtain ⟨k, hk⟩ := hsub
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · right
    obtain ⟨k, hk⟩ := hadd
    have hx1_pos : 1 ≤ x₁ := by
      by_contra h0; have : x₁ = 0 := by omega
      rw [this] at hx₁_dvd; have := Nat.le_of_dvd (by decide) hx₁_dvd; omega
    have hx2_pos : 1 ≤ x₂ := by
      by_contra h0; have : x₂ = 0 := by omega
      rw [this] at hx₂_dvd; have := Nat.le_of_dvd (by decide) hx₂_dvd; omega
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk; omega

/-! ### Block 1 — Unconditional `ℤ_p`-Branch Telescoping & Factorial Product Theorem (`100% ℕ`) -/

/-- **Block 1 — Thm 1.1 (`ℤ_p` same-branch spacing)**:
Two odd numbers `q₁ ≤ q₂` on the same branch mod `p` (`q₁ % p = q₂ % p`, `p ≥ 5` prime)
with `p ^ v₁ ∣ q₁² + q₁ + 1` and `p ^ v₂ ∣ q₂² + q₂ + 1` satisfy `2 * p ^ min v₁ v₂ ∣ q₂ - q₁`. -/
theorem same_branch_two_pow_dvd_sub {p q₁ q₂ v₁ v₂ : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hq₁ : Odd q₁) (hq₂ : Odd q₂)
    (hle : q₁ ≤ q₂) (hsame : q₁ % p = q₂ % p)
    (hd₁ : p ^ v₁ ∣ q₁ ^ 2 + q₁ + 1) (hd₂ : p ^ v₂ ∣ q₂ ^ 2 + q₂ + 1) :
    2 * p ^ min v₁ v₂ ∣ q₂ - q₁ := by
  set m := min v₁ v₂
  have h2_dvd : 2 ∣ q₂ - q₁ := by obtain ⟨a, rfl⟩ := hq₁; obtain ⟨b, rfl⟩ := hq₂; exact ⟨b - a, by omega⟩
  by_cases hm0 : m = 0
  · simpa only [hm0, pow_zero, mul_one] using h2_dvd
  · have hm1 : 1 ≤ m := by omega
    have hpm1 : p ^ m ∣ q₁ ^ 2 + q₁ + 1 := dvd_trans (pow_dvd_pow p (min_le_left v₁ v₂)) hd₁
    have hpm2 : p ^ m ∣ q₂ ^ 2 + q₂ + 1 := dvd_trans (pow_dvd_pow p (min_le_right v₁ v₂)) hd₂
    have hdiff : p ^ m ∣ (q₂ - q₁) * (q₁ + q₂ + 1) := by
      have hid : (q₂ - q₁) * (q₁ + q₂ + 1) = (q₂ ^ 2 + q₂ + 1) - (q₁ ^ 2 + q₁ + 1) := by
        zify [hle, show q₁ ^ 2 + q₁ + 1 ≤ q₂ ^ 2 + q₂ + 1 by nlinarith]; ring
      rw [hid]; exact Nat.dvd_sub hpm2 hpm1
    have hp_ndvd_sum : ¬ (p ∣ q₁ + q₂ + 1) := by
      intro hsum
      have h2q1 : p ∣ 2 * q₁ + 1 := Nat.dvd_of_mod_eq_zero (by
        have h1 : (2 * q₁ + 1) % p = (q₁ + q₂ + 1) % p := by
          rw [show 2 * q₁ + 1 = q₁ + q₁ + 1 by ring, Nat.add_mod (q₁ + q₁), Nat.add_mod (q₁ + q₂),
            Nat.add_mod q₁ q₁, Nat.add_mod q₁ q₂, hsame]
        exact h1.trans (Nat.mod_eq_zero_of_dvd hsum))
      have h4 : p ∣ 4 * (q₁ ^ 2 + q₁ + 1) :=
        dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self p (by omega)) hpm1) 4
      rw [show 4 * (q₁ ^ 2 + q₁ + 1) = (2 * q₁ + 1) ^ 2 + 3 by ring] at h4
      have hp3 : p ∣ 3 := (Nat.dvd_add_right (dvd_pow h2q1 (by decide : 2 ≠ 0))).mp h4
      have := Nat.le_of_dvd (by decide) hp3; omega
    have hpm_dvd : p ^ m ∣ q₂ - q₁ :=
      ((hp.coprime_iff_not_dvd.mpr hp_ndvd_sum).pow_left m).dvd_of_dvd_mul_right hdiff
    have hcop2 : Nat.Coprime 2 (p ^ m) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega)).pow ∘ even_iff_two_dvd.mpr)
    exact hcop2.mul_dvd_of_dvd_of_dvd h2_dvd hpm_dvd

/-- **Block 1 — Thm 1.2 (Single-branch telescoping + factorial product bound, `100% ℕ`)**:
Peeling `B.max'` by induction (zero `Finset.sort`, zero `ℕ`-subtraction on levels): for every
nonempty single-branch `B` of odd integers with `1 ≤ v_p(q² + q + 1)`,
`4 ^ |B| * (∏ t ∈ L_B, (r_B t - 1)! ^ 2) * p ^ (2 * V_B + 1) < 8 * (∏ q ∈ B, q) ^ 2 * p ^ (2 * m_B)`. -/
theorem single_branch_telescoping_factorial_bound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (B : Finset ℕ) (hne : B.Nonempty)
    (hodd : ∀ q ∈ B, Odd q)
    (hval : ∀ q ∈ B, 1 ≤ (q ^ 2 + q + 1).factorization p)
    (hsame : ∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % p = q₂ % p) :
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p
    let m_B : ℕ := B.sup v
    let V_B : ℕ := ∑ q ∈ B, v q
    let L_B : Finset ℕ := B.image v
    let r_B : ℕ → ℕ := fun t ↦ (B.filter (fun q ↦ v q = t)).card
    4 ^ B.card * (∏ t ∈ L_B, (r_B t - 1).factorial ^ 2) * p ^ (2 * V_B + 1) <
      8 * (∏ q ∈ B, q) ^ 2 * p ^ (2 * m_B) := by
  classical
  suffices h : ∀ (k : ℕ) (B : Finset ℕ), B.card = k + 1 →
      (∀ q ∈ B, Odd q) →
      (∀ q ∈ B, 1 ≤ (q ^ 2 + q + 1).factorization p) →
      (∀ q₁ ∈ B, ∀ q₂ ∈ B, q₁ % p = q₂ % p) →
      let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p
      4 ^ B.card * (∏ t ∈ B.image v, ((B.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
          p ^ (2 * (∑ q ∈ B, v q) + 1) <
        8 * (∏ q ∈ B, q) ^ 2 * p ^ (2 * B.sup v) from
    h (B.card - 1) B (by have := hne.card_pos; omega) hodd hval hsame
  intro k
  induction k with
  | zero =>
    intro B hcard hodd hval _
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard
    dsimp only
    have hq_mem : q ∈ ({q} : Finset ℕ) := Finset.mem_singleton_self q
    have hq_odd := hodd q hq_mem
    have hq_val := hval q hq_mem
    have hp_dvd : p ∣ q ^ 2 + q + 1 :=
      dvd_trans (dvd_pow_self p (by omega)) (Nat.ordProj_dvd (q ^ 2 + q + 1) p)
    have hp_le : p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hp_dvd
    have hq3 : 3 ≤ q := by
      rcases hq_odd with ⟨t, rfl⟩
      by_contra hlt; have ht0 : t = 0 := by omega
      subst ht0; omega
    have hp_lt_2q2 : p < 2 * q ^ 2 := by nlinarith
    have hfil : ({q} : Finset ℕ).filter
        (fun x ↦ (x ^ 2 + x + 1).factorization p = (q ^ 2 + q + 1).factorization p) = {q} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      intro hx; rw [hx]
    simp only [Finset.card_singleton, Finset.image_singleton, Finset.prod_singleton,
      Finset.sum_singleton, Finset.sup_singleton, hfil, Nat.sub_self, Nat.factorial_zero,
      one_pow, mul_one, pow_one]
    calc 4 * p ^ (2 * (q ^ 2 + q + 1).factorization p + 1)
        = (4 * p) * p ^ (2 * (q ^ 2 + q + 1).factorization p) := by rw [pow_succ]; ring
      _ < (8 * q ^ 2) * p ^ (2 * (q ^ 2 + q + 1).factorization p) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)
  | succ k ih =>
    intro B hcard hodd hval hsame
    dsimp only
    set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    set qmax := B.max' hne
    have hqmax_mem : qmax ∈ B := Finset.max'_mem B hne
    set B' := B.erase qmax
    have hB'_card : B'.card = k + 1 := by rw [Finset.card_erase_of_mem hqmax_mem, hcard]; omega
    have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
    have hB'_sub : B' ⊆ B := Finset.erase_subset qmax B
    have hih := ih B' hB'_card (fun q hq ↦ hodd q (hB'_sub hq))
      (fun q hq ↦ hval q (hB'_sub hq))
      (fun q₁ hq₁ q₂ hq₂ ↦ hsame q₁ (hB'_sub hq₁) q₂ (hB'_sub hq₂))
    have hprod_B : ∏ q ∈ B, q = qmax * ∏ q ∈ B', q := (Finset.mul_prod_erase B _ hqmax_mem).symm
    have hsum_B : ∑ q ∈ B, v q = v qmax + ∑ q ∈ B', v q := (Finset.add_sum_erase B v hqmax_mem).symm
    have hsup_B : B.sup v = max (v qmax) (B'.sup v) := by
      conv_lhs => rw [← Finset.insert_erase hqmax_mem]
      exact Finset.sup_insert
    set c := (B'.filter (fun q ↦ v q = v qmax)).card
    set f_step := max 1 c
    have hfil_ne : ∀ t, t ≠ v qmax →
        (B.filter (fun q ↦ v q = t)).card = (B'.filter (fun q ↦ v q = t)).card := by
      intro t ht
      congr 1; ext q; simp only [Finset.mem_filter, B', Finset.mem_erase]
      refine ⟨fun ⟨hqB, hqt⟩ ↦ ⟨⟨fun hqeq ↦ ht (hqt ▸ hqeq ▸ rfl), hqB⟩, hqt⟩,
        fun ⟨⟨_, hqB⟩, hqt⟩ ↦ ⟨hqB, hqt⟩⟩
    have hfil_eq : (B.filter (fun q ↦ v q = v qmax)).card = c + 1 := by
      have heq : B.filter (fun q ↦ v q = v qmax) = insert qmax (B'.filter (fun q ↦ v q = v qmax)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert, B', Finset.mem_erase]
        constructor
        · rintro ⟨hqB, hqv⟩; by_cases h : q = qmax
          · exact Or.inl h
          · exact Or.inr ⟨⟨h, hqB⟩, hqv⟩
        · rintro (rfl | ⟨⟨_, hqB⟩, hqv⟩)
          · exact ⟨hqmax_mem, rfl⟩
          · exact ⟨hqB, hqv⟩
      rw [heq, Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase qmax B (Finset.mem_filter.mp h).1)]
    have hfac_prod :
        ∏ t ∈ B.image v, ((B.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 =
        f_step ^ 2 * ∏ t ∈ B'.image v, ((B'.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 := by
      have himg : B.image v = insert (v qmax) (B'.image v) := by
        conv_lhs => rw [← Finset.insert_erase hqmax_mem]
        exact Finset.image_insert v qmax B'
      by_cases hmem : v qmax ∈ B'.image v
      · have himg_eq : B.image v = B'.image v := by rw [himg, Finset.insert_eq_of_mem hmem]
        have hc1 : 1 ≤ c := by
          obtain ⟨q₀, hq₀, hv₀⟩ := Finset.mem_image.mp hmem
          exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, hv₀⟩⟩
        have hf_eq : f_step = c := max_eq_right hc1
        rw [himg_eq, ← Finset.mul_prod_erase (B'.image v) _ hmem,
          ← Finset.mul_prod_erase (B'.image v) _ hmem, hfil_eq, Nat.add_sub_cancel, hf_eq]
        have hrest :
            ∏ t ∈ (B'.image v).erase (v qmax), ((B.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 =
            ∏ t ∈ (B'.image v).erase (v qmax), ((B'.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 :=
          Finset.prod_congr rfl fun t ht ↦ by rw [hfil_ne t (Finset.ne_of_mem_erase ht)]
        rw [hrest, ← mul_assoc, ← mul_pow, Nat.mul_factorial_pred (by omega)]
      · have hc0 : c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun q hq hvq ↦ hmem (Finset.mem_image.mpr ⟨q, hq, hvq⟩))
        have hf_eq : f_step = 1 := by rw [show f_step = max 1 c from rfl, hc0]; decide
        rw [himg, Finset.prod_insert hmem, hfil_eq, hc0, hf_eq, zero_add, Nat.sub_self,
          Nat.factorial_zero, one_pow, one_mul, one_mul]
        exact Finset.prod_congr rfl fun t ht ↦ by
          rw [hfil_ne t (fun heq ↦ hmem (heq ▸ ht))]
    have hqmax_pos : ∀ q ∈ B', q < qmax := fun q hq ↦
      lt_of_le_of_ne (Finset.le_max' B q (hB'_sub hq)) (Finset.ne_of_mem_erase hq)
    rcases le_or_gt (v qmax) (B'.sup v) with hle_m | hgt_m
    · -- Subcase 1: `v qmax ≤ B'.sup v`, so `B.sup v = B'.sup v`.
      have hsup_eq : B.sup v = B'.sup v := by rw [hsup_B, max_eq_right hle_m]
      set C := B'.filter (fun q ↦ v qmax ≤ v q)
      have hC_ge_f : f_step ≤ C.card := by
        apply max_le
        · obtain ⟨q₀, hq₀, hv₀⟩ := Finset.exists_mem_eq_sup B' hB'_ne v
          exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀, hv₀ ▸ hle_m⟩⟩
        · exact Finset.card_le_card fun q hq ↦ by
            have := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨this.1, this.2.ge⟩
      set D := insert qmax C
      have hqmax_not_C : qmax ∉ C := fun h ↦ Finset.notMem_erase qmax B (Finset.mem_filter.mp h).1
      have hD_card : D.card = C.card + 1 := Finset.card_insert_of_notMem hqmax_not_C
      have hD_ne : D.Nonempty := ⟨qmax, Finset.mem_insert_self qmax C⟩
      have hD_sub : D ⊆ B := Finset.insert_subset hqmax_mem (Finset.Subset.trans (Finset.filter_subset _ _) hB'_sub)
      have hD_max : D.max' hD_ne = qmax := le_antisymm
        (Finset.max'_le D hD_ne qmax fun q hq ↦ Finset.le_max' B q (hD_sub hq))
        (Finset.le_max' D qmax (Finset.mem_insert_self qmax C))
      have hD_ge1 : ∀ q ∈ D, 1 ≤ q := fun q hq ↦ by obtain ⟨t, ht⟩ := hodd q (hD_sub hq); omega
      have hD_sp : ∀ q₁ ∈ D, ∀ q₂ ∈ D, q₁ < q₂ → q₁ + 2 * p ^ v qmax ≤ q₂ := by
        intro q₁ hq₁ q₂ hq₂ hlt
        have hv1 : v qmax ≤ v q₁ := by
          rcases Finset.mem_insert.mp hq₁ with rfl | hC1
          · exact le_rfl
          · exact (Finset.mem_filter.mp hC1).2
        have hv2 : v qmax ≤ v q₂ := by
          rcases Finset.mem_insert.mp hq₂ with rfl | hC2
          · exact le_rfl
          · exact (Finset.mem_filter.mp hC2).2
        have hdvd := same_branch_two_pow_dvd_sub hp hp5 (hodd q₁ (hD_sub hq₁)) (hodd q₂ (hD_sub hq₂))
          hlt.le (hsame q₁ (hD_sub hq₁) q₂ (hD_sub hq₂))
          (Nat.ordProj_dvd _ p) (Nat.ordProj_dvd _ p)
        have hdvd' : 2 * p ^ v qmax ∣ q₂ - q₁ :=
          dvd_trans (Nat.mul_dvd_mul_left 2 (pow_dvd_pow p (le_min hv1 hv2))) hdvd
        have := Nat.le_of_dvd (by omega) hdvd'; omega
      have hqmax_lb : 1 + C.card * (2 * p ^ v qmax) ≤ qmax := by
        have h := finset_spaced_max_ge_lbtcg C.card D hD_ne hD_card hD_ge1 hD_sp
        rwa [hD_max] at h
      have hqmax_gt : 2 * f_step * p ^ v qmax < qmax := by
        have hmul : f_step * (2 * p ^ v qmax) ≤ C.card * (2 * p ^ v qmax) :=
          Nat.mul_le_mul_right _ hC_ge_f
        calc 2 * f_step * p ^ v qmax = f_step * (2 * p ^ v qmax) := by ring
          _ ≤ C.card * (2 * p ^ v qmax) := hmul
          _ < qmax := by omega
      have hqmax_sq : 4 * f_step ^ 2 * p ^ (2 * v qmax) < qmax ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hqmax_gt (by decide : 2 ≠ 0)
        simpa only [mul_pow, ← pow_mul, mul_comm (v qmax) 2, show (2 : ℕ) ^ 2 = 4 by decide] using hsq
      rw [hcard, show k + 1 + 1 = (k + 1) + 1 by ring, pow_succ, hfac_prod, hsum_B, hprod_B,
        mul_pow, hsup_eq]
      have hL :
          4 ^ (k + 1) * 4 *
            (f_step ^ 2 * ∏ t ∈ B'.image v, ((B'.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
            p ^ (2 * (v qmax + ∑ q ∈ B', v q) + 1) =
          (4 ^ B'.card * (∏ t ∈ B'.image v, ((B'.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
            p ^ (2 * (∑ q ∈ B', v q) + 1)) * (4 * f_step ^ 2 * p ^ (2 * v qmax)) := by
        rw [hB'_card, show 2 * (v qmax + ∑ q ∈ B', v q) + 1 =
          (2 * (∑ q ∈ B', v q) + 1) + 2 * v qmax by ring, pow_add]; ring
      have hR : 8 * (qmax ^ 2 * (∏ q ∈ B', q) ^ 2) * p ^ (2 * B'.sup v) =
          (8 * (∏ q ∈ B', q) ^ 2 * p ^ (2 * B'.sup v)) * qmax ^ 2 := by ring
      rw [hL, hR]
      exact Nat.mul_lt_mul'' hih hqmax_sq
    · -- Subcase 2: `B'.sup v < v qmax`, so `B.sup v = v qmax` and `f_step = 1`.
      have hsup_eq : B.sup v = v qmax := by rw [hsup_B, max_eq_left hgt_m.le]
      have hc0 : c = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq hvq ↦ by
        have hle_sup : v q ≤ B'.sup v := Finset.le_sup (f := v) hq
        omega)
      have hf1 : f_step = 1 := by rw [show f_step = max 1 c from rfl, hc0]; decide
      obtain ⟨q₀, hq₀, hv₀⟩ := Finset.exists_mem_eq_sup B' hB'_ne v
      have hq₀_lt : q₀ < qmax := hqmax_pos q₀ hq₀
      have hq₀_pos : 1 ≤ q₀ := by obtain ⟨t, ht⟩ := hodd q₀ (hB'_sub hq₀); omega
      have hdvd := same_branch_two_pow_dvd_sub hp hp5 (hodd q₀ (hB'_sub hq₀)) (hodd qmax hqmax_mem)
        hq₀_lt.le (hsame q₀ (hB'_sub hq₀) qmax hqmax_mem)
        (Nat.ordProj_dvd _ p) (Nat.ordProj_dvd _ p)
      have hmin_eq : min (v q₀) (v qmax) = B'.sup v := by rw [← hv₀, min_eq_left hgt_m.le]
      rw [hmin_eq] at hdvd
      have hqmax_gt : 2 * p ^ B'.sup v < qmax := by
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hqmax_sq : 4 * p ^ (2 * B'.sup v) < qmax ^ 2 := by
        have hsq := Nat.pow_lt_pow_left hqmax_gt (by decide : 2 ≠ 0)
        simpa only [mul_pow, ← pow_mul, mul_comm (B'.sup v) 2, show (2 : ℕ) ^ 2 = 4 by decide] using hsq
      rw [hcard, show k + 1 + 1 = (k + 1) + 1 by ring, pow_succ, hfac_prod, hf1, one_pow, one_mul,
        hsum_B, hprod_B, mul_pow, hsup_eq]
      refine Nat.lt_of_mul_lt_mul_right (a := p ^ (2 * B'.sup v)) ?_
      have hL :
          4 ^ (k + 1) * 4 *
            (∏ t ∈ B'.image v, ((B'.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
            p ^ (2 * (v qmax + ∑ q ∈ B', v q) + 1) * p ^ (2 * B'.sup v) =
          (4 ^ B'.card * (∏ t ∈ B'.image v, ((B'.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
            p ^ (2 * (∑ q ∈ B', v q) + 1)) * (4 * p ^ (2 * B'.sup v)) * p ^ (2 * v qmax) := by
        rw [hB'_card, show 2 * (v qmax + ∑ q ∈ B', v q) + 1 =
          (2 * (∑ q ∈ B', v q) + 1) + 2 * v qmax by ring, pow_add]; ring
      have hR : 8 * (qmax ^ 2 * (∏ q ∈ B', q) ^ 2) * p ^ (2 * v qmax) * p ^ (2 * B'.sup v) =
          (8 * (∏ q ∈ B', q) ^ 2 * p ^ (2 * B'.sup v)) * qmax ^ 2 * p ^ (2 * v qmax) := by ring
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hih hqmax_sq) (pow_pos hp.pos _)

/-- **Block 1 — Thm 1.3 (Two-branch telescoping + factorial product bound, `100% ℕ`)**:
For every nonempty set `A` of odd integers with `1 ≤ v_p(q² + q + 1)` (`p ≥ 5` prime),
splitting `A` canonically into `phi3BranchLo p A` and `phi3BranchHi p A` yields
`4 ^ |A| * (∏ t ∈ L_A, ((r_A t - 2) / 2)! ^ 4) * p ^ (2 * V_A + 1) < 64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi))`. -/
theorem two_branch_telescoping_factorial_bound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (A : Finset ℕ) (hne : A.Nonempty)
    (hodd : ∀ q ∈ A, Odd q)
    (hval : ∀ q ∈ A, 1 ≤ (q ^ 2 + q + 1).factorization p) :
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p
    let m_lo : ℕ := (phi3BranchLo p A).sup v
    let m_hi : ℕ := (phi3BranchHi p A).sup v
    let V_A : ℕ := ∑ q ∈ A, v q
    let L_A : Finset ℕ := A.image v
    let r_A : ℕ → ℕ := fun t ↦ (A.filter (fun q ↦ v q = t)).card
    4 ^ A.card * (∏ t ∈ L_A, ((r_A t - 2) / 2).factorial ^ 4) * p ^ (2 * V_A + 1) <
      64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi)) := by
  classical
  intro v m_lo m_hi V_A L_A r_A
  set B_lo := phi3BranchLo p A
  set B_hi := phi3BranchHi p A
  have hdisj : Disjoint B_lo B_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : B_lo ∪ B_hi = A := by
    ext q; simp only [B_lo, B_hi, phi3BranchLo, phi3BranchHi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hq; rcases lt_or_ge (q % p) (p / 2) with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩
  have hlo_sub : B_lo ⊆ A := Finset.filter_subset _ _
  have hhi_sub : B_hi ⊆ A := Finset.filter_subset _ _
  have hdvd_A : ∀ q ∈ A, p ∣ q ^ 2 + q + 1 := fun q hq ↦
    dvd_trans (dvd_pow_self p (by have := hval q hq; omega)) (Nat.ordProj_dvd _ p)
  have hsame_lo : ∀ q₁ ∈ B_lo, ∀ q₂ ∈ B_lo, q₁ % p = q₂ % p := fun q₁ h1 q₂ h2 ↦ by
    have hroots := phi3_roots_mod_prime_lbtcg hp hp5 (hdvd_A q₁ (hlo_sub h1)) (hdvd_A q₂ (hlo_sub h2))
    have hlt1 : q₁ % p < p / 2 := (Finset.mem_filter.mp h1).2
    have hlt2 : q₂ % p < p / 2 := (Finset.mem_filter.mp h2).2
    have hp_odd := hp.odd_of_ne_two (by omega)
    rcases hroots.2 with heq | hsum
    · exact heq
    · obtain ⟨k, hk⟩ := hp_odd; omega
  have hsame_hi : ∀ q₁ ∈ B_hi, ∀ q₂ ∈ B_hi, q₁ % p = q₂ % p := fun q₁ h1 q₂ h2 ↦ by
    have hroots1 := phi3_roots_mod_prime_lbtcg hp hp5 (hdvd_A q₁ (hhi_sub h1)) (hdvd_A q₂ (hhi_sub h2))
    have hroots2 := phi3_roots_mod_prime_lbtcg hp hp5 (hdvd_A q₂ (hhi_sub h2)) (hdvd_A q₁ (hhi_sub h1))
    have hge1 : p / 2 ≤ q₁ % p := (Finset.mem_filter.mp h1).2
    have hge2 : p / 2 ≤ q₂ % p := (Finset.mem_filter.mp h2).2
    have hp_odd := hp.odd_of_ne_two (by omega)
    rcases hroots1.2 with heq | hsum
    · exact heq
    · obtain ⟨k, hk⟩ := hp_odd; omega
  have hfac_single : ∀ r : ℕ, ((r - 2) / 2).factorial ^ 4 ≤ (r - 1).factorial ^ 2 := fun r ↦ by
    have h0 := sq_half_add_factorial_le_mul_factorial_lbtcg 0 (r - 2)
    rw [zero_add, Nat.factorial_zero, one_mul] at h0
    have hle : ((r - 2) / 2).factorial ^ 2 ≤ (r - 1).factorial :=
      le_trans h0 (Nat.factorial_le (by omega))
    have hsq := Nat.pow_le_pow_left hle 2
    rwa [← pow_mul] at hsq
  by_cases hlo_ne : B_lo.Nonempty
  · by_cases hhi_ne : B_hi.Nonempty
    · have hb_lo := single_branch_telescoping_factorial_bound hp hp5 B_lo hlo_ne
        (fun q hq ↦ hodd q (hlo_sub hq)) (fun q hq ↦ hval q (hlo_sub hq)) hsame_lo
      have hb_hi := single_branch_telescoping_factorial_bound hp hp5 B_hi hhi_ne
        (fun q hq ↦ hodd q (hhi_sub hq)) (fun q hq ↦ hval q (hhi_sub hq)) hsame_hi
      have hcard_eq : B_lo.card + B_hi.card = A.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hprod_eq : (∏ q ∈ B_lo, q) * (∏ q ∈ B_hi, q) = ∏ q ∈ A, q := by
        rw [← Finset.prod_union hdisj, hunion]
      have hV_eq : (∑ q ∈ B_lo, v q) + (∑ q ∈ B_hi, v q) = V_A := by
        rw [← Finset.sum_union hdisj, hunion]
      have hfac_prod_le :
          ∏ t ∈ L_A, ((r_A t - 2) / 2).factorial ^ 4 ≤
            (∏ t ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
            (∏ t ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) := by
        have hlo_ext :
            ∏ t ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 =
            ∏ t ∈ L_A, ((B_lo.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 := by
          refine Finset.prod_subset (Finset.image_subset_image hlo_sub) fun t _ ht ↦ ?_
          have h0 : (B_lo.filter (fun q ↦ v q = t)).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq hvq ↦
              ht (Finset.mem_image.mpr ⟨q, hq, hvq⟩))
          rw [h0]; rfl
        have hhi_ext :
            ∏ t ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 =
            ∏ t ∈ L_A, ((B_hi.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2 := by
          refine Finset.prod_subset (Finset.image_subset_image hhi_sub) fun t _ ht ↦ ?_
          have h0 : (B_hi.filter (fun q ↦ v q = t)).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq hvq ↦
              ht (Finset.mem_image.mpr ⟨q, hq, hvq⟩))
          rw [h0]; rfl
        rw [hlo_ext, hhi_ext, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun t _ ↦ ?_
        set r1 := (B_lo.filter (fun q ↦ v q = t)).card
        set r2 := (B_hi.filter (fun q ↦ v q = t)).card
        have hr_sum : r1 + r2 = r_A t := by
          have hd : Disjoint (B_lo.filter (fun q ↦ v q = t)) (B_hi.filter (fun q ↦ v q = t)) :=
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
          rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_union, hunion]
        have hsq_le : ((r_A t - 2) / 2).factorial ^ 2 ≤ (r1 - 1).factorial * (r2 - 1).factorial := by
          by_cases hr1 : r1 = 0
          · rw [hr1, Nat.zero_sub, Nat.factorial_zero, one_mul, ← hr_sum, hr1, zero_add]
            have h0 := sq_half_add_factorial_le_mul_factorial_lbtcg 0 (r2 - 2)
            rw [zero_add, Nat.factorial_zero, one_mul] at h0
            exact le_trans h0 (Nat.factorial_le (by omega))
          · by_cases hr2 : r2 = 0
            · rw [hr2, Nat.zero_sub, Nat.factorial_zero, mul_one, ← hr_sum, hr2, add_zero]
              have h0 := sq_half_add_factorial_le_mul_factorial_lbtcg 0 (r1 - 2)
              rw [zero_add, Nat.factorial_zero, one_mul] at h0
              exact le_trans h0 (Nat.factorial_le (by omega))
            · have heq : (r1 - 1) + (r2 - 1) = r_A t - 2 := by omega
              rw [← heq]
              exact sq_half_add_factorial_le_mul_factorial_lbtcg (r1 - 1) (r2 - 1)
        have h4 := Nat.pow_le_pow_left hsq_le 2
        simpa only [← pow_mul, mul_pow] using h4
      have hmul := Nat.mul_lt_mul'' hb_lo hb_hi
      have hR_eq :
          (8 * (∏ q ∈ B_lo, q) ^ 2 * p ^ (2 * m_lo)) * (8 * (∏ q ∈ B_hi, q) ^ 2 * p ^ (2 * m_hi)) =
          64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi)) := by
        rw [← hprod_eq, mul_pow, show 2 * (m_lo + m_hi) = 2 * m_lo + 2 * m_hi by ring, pow_add]; ring
      rw [hR_eq] at hmul
      refine lt_of_le_of_lt ?_ hmul
      calc 4 ^ A.card * (∏ t ∈ L_A, ((r_A t - 2) / 2).factorial ^ 4) * p ^ (2 * V_A + 1)
          ≤ 4 ^ A.card *
              ((∏ t ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
               (∏ t ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2)) *
              p ^ (2 * V_A + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac_prod_le) (Nat.pow_le_pow_right hp.pos (by omega))
        _ = (4 ^ B_lo.card * (∏ t ∈ B_lo.image v, ((B_lo.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
              p ^ (2 * (∑ q ∈ B_lo, v q) + 1)) *
            (4 ^ B_hi.card * (∏ t ∈ B_hi.image v, ((B_hi.filter (fun q ↦ v q = t)).card - 1).factorial ^ 2) *
              p ^ (2 * (∑ q ∈ B_hi, v q) + 1)) := by
            rw [← hcard_eq, pow_add, ← hV_eq,
              show 2 * ((∑ q ∈ B_lo, v q) + ∑ q ∈ B_hi, v q) + 2 =
                (2 * (∑ q ∈ B_lo, v q) + 1) + (2 * (∑ q ∈ B_hi, v q) + 1) by ring, pow_add]; ring
    · have hhi_empty : B_hi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hhi_ne
      have hlo_eq : B_lo = A := by rw [← hunion, hhi_empty, Finset.union_empty]
      have hm_hi0 : m_hi = 0 := by simp only [m_hi, ← hhi_empty.symm, B_hi, Finset.sup_empty]; rfl
      have hb := single_branch_telescoping_factorial_bound hp hp5 A hne hodd hval
        (hlo_eq ▸ hsame_lo)
      have hm_lo_eq : m_lo = A.sup v := by change B_lo.sup v = A.sup v; rw [hlo_eq]
      calc 4 ^ A.card * (∏ t ∈ L_A, ((r_A t - 2) / 2).factorial ^ 4) * p ^ (2 * V_A + 1)
          ≤ 4 ^ A.card * (∏ t ∈ L_A, (r_A t - 1).factorial ^ 2) * p ^ (2 * V_A + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun t _ ↦ hfac_single (r_A t)))
        _ < 8 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * A.sup v) := hb
        _ ≤ 64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi)) := by
            rw [hm_lo_eq, hm_hi0, add_zero]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · have hlo_empty : B_lo = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlo_ne
    have hhi_eq : B_hi = A := by rw [← hunion, hlo_empty, Finset.empty_union]
    have hm_lo0 : m_lo = 0 := by dsimp only [m_lo]; rw [show phi3BranchLo p A = ∅ from hlo_empty]; rfl
    have hb := single_branch_telescoping_factorial_bound hp hp5 A hne hodd hval
      (hhi_eq ▸ hsame_hi)
    have hm_hi_eq : m_hi = A.sup v := by change B_hi.sup v = A.sup v; rw [hhi_eq]
    calc 4 ^ A.card * (∏ t ∈ L_A, ((r_A t - 2) / 2).factorial ^ 4) * p ^ (2 * V_A + 1)
        ≤ 4 ^ A.card * (∏ t ∈ L_A, (r_A t - 1).factorial ^ 2) * p ^ (2 * V_A + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun t _ ↦ hfac_single (r_A t)))
      _ < 8 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * A.sup v) := hb
      _ ≤ 64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi)) := by
          rw [hm_lo0, hm_hi_eq, zero_add]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- **Block 1 — Cor. 1.4 (Empty-safe two-branch telescoping bound, `100% ℕ`)**:
Holds for EVERY finite set `A` (including `A = ∅`, since `1 ≤ 64`). -/
theorem two_branch_telescoping_empty_safe {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (A : Finset ℕ)
    (hodd : ∀ q ∈ A, Odd q)
    (hval : ∀ q ∈ A, 1 ≤ (q ^ 2 + q + 1).factorization p) :
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p
    let m_lo : ℕ := (phi3BranchLo p A).sup v
    let m_hi : ℕ := (phi3BranchHi p A).sup v
    let V_A : ℕ := ∑ q ∈ A, v q
    4 ^ A.card * p ^ (2 * V_A) ≤ 64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi)) := by
  intro v m_lo m_hi V_A
  by_cases hne : A.Nonempty
  · have hstrict := two_branch_telescoping_factorial_bound hp hp5 A hne hodd hval
    have hfac1 : 1 ≤ ∏ t ∈ A.image v, (((A.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4 :=
      Finset.one_le_prod fun _ _ ↦ pow_pos (Nat.factorial_pos _) 4
    calc 4 ^ A.card * p ^ (2 * V_A)
        ≤ 4 ^ A.card * (∏ t ∈ A.image v, (((A.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4) *
            p ^ (2 * V_A + 1) := by
          rw [mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          simpa only [one_mul] using Nat.mul_le_mul hfac1 (Nat.pow_le_pow_right hp.pos (by omega))
      _ ≤ 64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi)) := hstrict.le
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hempty
    simp only [Finset.card_empty, pow_zero, Finset.sum_empty, mul_zero, mul_one,
      Finset.prod_empty, one_pow, V_A]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos hp.pos (2 * (m_lo + m_hi))))

/-! ### Block 2 — Unconditional Cofactor-Graph `U_out` Obstruction & Bipartite Kill (`100% ℕ`) -/

private theorem sigma_prod_sqfreeS_split_lbtcg {n : ℕ} (P : OddPerfectParams n)
    (T : Finset ℕ) (hT : T ⊆ eulerPreimagesSqfreeS P) :
    (∏ q ∈ T, q ^ P.m.factorization q) = (∏ q ∈ T, q) ∧
    (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) =
      P.p ^ eulerPreimagesValSum P T * (∏ q ∈ T, lockBCofactor P q) ∧
    eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p ∧
    Nat.Coprime (P.p ^ P.α) (∏ q ∈ T, lockBCofactor P q) := by
  have hmem_e1 : ∀ q ∈ T, q.Prime ∧ P.m.factorization q = 1 := fun q hq ↦ by
    have hqS := Finset.mem_filter.mp (hT hq)
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS.1).1, hqS.2.2⟩
  have hQ : (∏ q ∈ T, q ^ P.m.factorization q) = ∏ q ∈ T, q :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(hmem_e1 q hq).2, pow_one]
  have hV : eulerPreimagesValSum P T = ∑ q ∈ T, (q ^ 2 + q + 1).factorization P.p := by
    unfold eulerPreimagesValSum
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(hmem_e1 q hq).2, mul_one, sigma_sq_eq_phi3_lbtcg (hmem_e1 q hq).1]
  have hprod : (∏ q ∈ T, σ 1 (q ^ (2 * P.m.factorization q))) =
      P.p ^ eulerPreimagesValSum P T * (∏ q ∈ T, lockBCofactor P q) := by
    rw [hV, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [(hmem_e1 q hq).2, mul_one, sigma_sq_eq_phi3_lbtcg (hmem_e1 q hq).1]
    exact (Nat.mul_div_cancel' (Nat.ordProj_dvd (q ^ 2 + q + 1) P.p)).symm
  have hcop : Nat.Coprime (P.p ^ P.α) (∏ q ∈ T, lockBCofactor P q) := by
    refine Nat.Coprime.pow_left P.α (Nat.Coprime.prod_right fun q hq ↦ ?_)
    refine P.hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    set N := q ^ 2 + q + 1
    have hN_pos : 0 < N := by positivity
    have hmul : P.p ^ (N.factorization P.p) * lockBCofactor P q = N :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd N P.p)
    have htf_pos : 0 < lockBCofactor P q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hmul; omega
    have hfac := congrArg (fun x ↦ x.factorization P.p) hmul
    rw [Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) htf_pos.ne', add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_same] at hfac
    have h1 := (P.hp_prime.dvd_iff_one_le_factorization htf_pos.ne').mp hdvd
    omega
  exact ⟨hQ, hprod, hV, hcop⟩

/-- **Block 2 — Thm 2.1 (Master Cofactor-Graph `U_out` Identity & Bounds, `100% ℕ`)**:
For `S₁ = eulerPreimagesSqfreeS P`, `Q = ∏ S₁`, `V = A(S₁)`, `T = ∏_{q ∈ S₁} t_q`, and
`U_out = (P.s * P.u ^ 2) / T`, under Lock B (`P.m < P.p ^ P.α`):
1. `T ∣ P.s * P.u ^ 2`;
2. `(P.p - 1) * U_out * Q ^ 2 < 2 * P.p ^ (P.α + V + 1)`;
3. `P.p ^ V < 2 * U_out * Q`. -/
theorem lockB_cofactor_Uout_master_pure_nat {n : ℕ} (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) :
    let S1 := eulerPreimagesSqfreeS P
    let Q := ∏ q ∈ S1, q
    let V := eulerPreimagesValSum P S1
    let T := ∏ q ∈ S1, lockBCofactor P q
    let U_out := (P.s * P.u ^ 2) / T
    T ∣ P.s * P.u ^ 2 ∧
    (P.p - 1) * U_out * Q ^ 2 < 2 * P.p ^ (P.α + V + 1) ∧
    P.p ^ V < 2 * U_out * Q := by
  intro S1 Q V T U_out
  have hp5 := p_ge_five_lbtcg P
  have hm_pos := m_pos_lbtcg P
  have hS1_sub_m : S1 ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  obtain ⟨hQ_eq, hprod_eq, _, hcop_T⟩ := sigma_prod_sqfreeS_split_lbtcg P S1 (Finset.Subset.refl _)
  -- 1. `T ∣ P.s * P.u ^ 2`.
  have hσ_m2 : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    have hm_self : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m := by
      rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm_pos.ne'
    have hm2 : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
      conv_lhs => rw [← hm_self, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun q _ ↦ ?_; rw [← pow_mul, mul_comm]
    rw [hm2]
    have hcop_pw : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
        σ 1 (∏ q ∈ S, q ^ (2 * P.m.factorization q)) =
          ∏ q ∈ S, σ 1 (q ^ (2 * P.m.factorization q)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ArithmeticFunction.isMultiplicative_sigma.map_one
      | insert a s ha ih =>
        intro hpr
        have hcop_a : Nat.Coprime (a ^ (2 * P.m.factorization a))
            (∏ q ∈ s, q ^ (2 * P.m.factorization q)) :=
          Nat.Coprime.prod_right fun q hq ↦
            ((Nat.coprime_primes (hpr a (Finset.mem_insert_self a s))
              (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)).pow _ _
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a,
          ih fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)]
    exact hcop_pw P.m.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hprod_dvd_σm2 : (∏ q ∈ S1, σ 1 (q ^ (2 * P.m.factorization q))) ∣ P.p ^ P.α * (P.s * P.u ^ 2) := by
    have hσm_rw : σ 1 (P.m ^ 2) = P.p ^ P.α * (P.s * P.u ^ 2) := by
      dsimp only [OddPerfectParams.m]; rw [P.hsigma_m]; ring
    rw [← hσm_rw, hσ_m2]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS1_sub_m
  have hT_dvd : T ∣ P.s * P.u ^ 2 :=
    hcop_T.symm.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left T (P.p ^ V)) (hprod_eq ▸ hprod_dvd_σm2))
  have hTU_eq : T * U_out = P.s * P.u ^ 2 := Nat.mul_div_cancel' hT_dvd
  have hT_pos : 0 < T := Nat.pos_of_dvd_of_pos hT_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
  -- 2. `(P.p - 1) * U_out * Q ^ 2 < 2 * P.p ^ (P.α + V + 1)`.
  have hQ2_le : Q ^ 2 ≤ P.p ^ V * T := by
    rw [← hprod_eq]
    dsimp only [Q]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hqS := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS.1).1
    rw [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbtcg hqp]; omega
  have hsu2_lt : (P.p - 1) * (P.s * P.u ^ 2) < 2 * P.p ^ (P.α + 1) := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpα_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
      rw [← P.hsigma_p, sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
      have h0 : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
        Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr hα1⟩
      omega
    have hu_lt : P.u < 2 * P.v := Nat.lt_of_mul_lt_mul_left (a := P.s * P.v) (by
      rw [show (P.s * P.v) * P.u = P.m by dsimp only [OddPerfectParams.m]; ring,
        show (P.s * P.v) * (2 * P.v) = 2 * P.s * P.v ^ 2 by ring]
      exact lt_trans hm_lt hpα_lt)
    have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    rw [P.hsigma_p] at h1
    have hu2_lt : P.u ^ 2 < 4 * P.v ^ 2 := by
      have := Nat.pow_lt_pow_left hu_lt (by decide : 2 ≠ 0)
      simpa only [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] using this
    calc (P.p - 1) * (P.s * P.u ^ 2)
        = (P.p - 1) * P.s * P.u ^ 2 := by ring
      _ < (P.p - 1) * P.s * (4 * P.v ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hu2_lt (Nat.mul_pos (by omega) P.hs_pos)
      _ = 2 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := by ring
      _ < 2 * P.p ^ (P.α + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  have hbound1 : (P.p - 1) * U_out * Q ^ 2 < 2 * P.p ^ (P.α + V + 1) := by
    calc (P.p - 1) * U_out * Q ^ 2
        ≤ (P.p - 1) * U_out * (P.p ^ V * T) := Nat.mul_le_mul_left _ hQ2_le
      _ = ((P.p - 1) * (T * U_out)) * P.p ^ V := by ring
      _ = ((P.p - 1) * (P.s * P.u ^ 2)) * P.p ^ V := by rw [hTU_eq]
      _ < (2 * P.p ^ (P.α + 1)) * P.p ^ V := Nat.mul_lt_mul_of_pos_right hsu2_lt (pow_pos P.hp_prime.pos V)
      _ = 2 * P.p ^ (P.α + V + 1) := by
          rw [mul_assoc, ← pow_add, show P.α + 1 + V = P.α + V + 1 by ring]
  -- 3. `P.p ^ V < 2 * U_out * Q`.
  have hmir := (eulerPreimages_product_miracle_pure_nat P S1 hS1_sub_m).1
  rw [hQ_eq, hprod_eq] at hmir
  have hQ_dvd_s : Q ∣ P.s := prod_primes_dvd_of_dvd_lbtcg S1
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (hS1_sub_m hq))
    (fun q hq ↦ (Finset.mem_filter.mp hq).2.1)
  have hQ_le_su2 : Q ≤ T * U_out := by
    rw [hTU_eq]
    exact Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)) (dvd_mul_of_dvd_left hQ_dvd_s _)
  have hbound2 : P.p ^ V < 2 * U_out * Q := by
    refine Nat.lt_of_mul_lt_mul_right (a := T) ?_
    calc P.p ^ V * T < 2 * Q ^ 2 := hmir
      _ = 2 * Q * Q := by rw [sq]; ring
      _ ≤ 2 * (T * U_out) * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 hQ_le_su2)
      _ = 2 * U_out * Q * T := by ring
  exact ⟨hT_dvd, hbound1, hbound2⟩

/-- **Block 2 — Thm 2.2 (Cofactor-Graph No-Length-2-Path Bipartite Kill, `100% ℕ`)**:
Under Lock B (`P.m < P.p ^ P.α`), if `S₁ = eulerPreimagesSqfreeS P` is nonempty and its cofactor
graph has no directed path of length `2` (`q_a ∣ t_{q_b} ∧ q_b ∣ t_{q_c}`), then:
1. `P.p ^ V_out * D_in < 2 * U_out ^ 2`;
2. `(P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in < 8 * P.p ^ (2 * P.α + 2 * V + 2)`;
3. `(P.p - 1) ^ 4 * 4 ^ (4 * |S₁| + |S_in|) * P.p ^ (6 * V) < 64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in)`. -/
theorem lockB_no_length_two_path_obstruction_pure_nat {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α)
    (hS1_ne : (eulerPreimagesSqfreeS P).Nonempty)
    (hno_path : ∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P,
      ∀ q_c ∈ eulerPreimagesSqfreeS P,
      ¬ (q_a ∣ lockBCofactor P q_b ∧ q_b ∣ lockBCofactor P q_c)) :
    let S1 := eulerPreimagesSqfreeS P
    let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
    let Q := ∏ q ∈ S1, q
    let V := eulerPreimagesValSum P S1
    let T := ∏ q ∈ S1, lockBCofactor P q
    let U_out := (P.s * P.u ^ 2) / T
    let S_in := S1.filter (fun q ↦ q ∣ T)
    let S_out := S1.filter (fun q ↦ ¬ (q ∣ T))
    let D_in := ∏ q ∈ S_in, q
    let V_out := eulerPreimagesValSum P S_out
    let Δ_Q := (phi3BranchLo P.p S1).sup v + (phi3BranchHi P.p S1).sup v
    let Δ_in := (phi3BranchLo P.p S_in).sup v + (phi3BranchHi P.p S_in).sup v
    P.p ^ V_out * D_in < 2 * U_out ^ 2 ∧
    (P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in < 8 * P.p ^ (2 * P.α + 2 * V + 2) ∧
    (P.p - 1) ^ 4 * 4 ^ (4 * S1.card + S_in.card) * P.p ^ (6 * V) <
      64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in) := by
  classical
  intro S1 v Q V T U_out S_in S_out D_in V_out Δ_Q Δ_in
  have hp5 := p_ge_five_lbtcg P
  have hS1_sub_m : S1 ⊆ P.m.primeFactors :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSin_sub : S_in ⊆ S1 := Finset.filter_subset _ _
  have hSout_sub : S_out ⊆ S1 := Finset.filter_subset _ _
  have hdisj : Disjoint S_in S_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S_in ∪ S_out = S1 := by
    ext q; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ by by_cases hd : q ∣ T <;> [exact Or.inl ⟨h, hd⟩; exact Or.inr ⟨h, hd⟩]⟩
  obtain ⟨hT_dvd, hU_ub, _⟩ := lockB_cofactor_Uout_master_pure_nat P hm_lt
  have hTU_eq : T * U_out = P.s * P.u ^ 2 := Nat.mul_div_cancel' hT_dvd
  have hU_pos : 0 < U_out := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hTU_eq; have := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2); omega
  -- Prove `D_out ∣ U_out` and `D_in ∣ T_out`.
  set D_out := ∏ q ∈ S_out, q
  set T_out := ∏ q ∈ S_out, lockBCofactor P q
  have hDout_dvd_U : D_out ∣ U_out := prod_primes_dvd_of_dvd_lbtcg S_out
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (hS1_sub_m (hSout_sub hq)))
    (fun q hq ↦ by
      have hqS1 := hSout_sub hq
      have hqp := Nat.prime_of_mem_primeFactors (hS1_sub_m hqS1)
      have hq_not_T : ¬ (q ∣ T) := (Finset.mem_filter.mp hq).2
      have hq_TU : q ∣ T * U_out := hTU_eq.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hqS1).2.1 _
      exact (hqp.dvd_mul.mp hq_TU).resolve_left hq_not_T)
  have hDout_le_U : D_out ≤ U_out := Nat.le_of_dvd hU_pos hDout_dvd_U
  have hDin_dvd_Tout : D_in ∣ T_out := prod_primes_dvd_of_dvd_lbtcg S_in
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (hS1_sub_m (hSin_sub hq)))
    (fun q hq ↦ by
      have hqS1 := hSin_sub hq
      have hqp := Nat.prime_of_mem_primeFactors (hS1_sub_m hqS1)
      have hq_dvd_T : q ∣ T := (Finset.mem_filter.mp hq).2
      obtain ⟨r, hrS1, hq_dvd_tr⟩ := (prime_dvd_finset_prod_iff_lbtcg S1 _ hqp).mp hq_dvd_T
      have hr_out : r ∈ S_out := by
        refine Finset.mem_filter.mpr ⟨hrS1, fun hr_dvd_T ↦ ?_⟩
        have hrp := Nat.prime_of_mem_primeFactors (hS1_sub_m hrS1)
        obtain ⟨w, hwS1, hr_dvd_tw⟩ := (prime_dvd_finset_prod_iff_lbtcg S1 _ hrp).mp hr_dvd_T
        exact hno_path q hqS1 r hrS1 w hwS1 ⟨hq_dvd_tr, hr_dvd_tw⟩
      exact dvd_trans hq_dvd_tr (Finset.dvd_prod_of_mem (fun x ↦ lockBCofactor P x) hr_out))
  -- Apply the Product Miracle on `S_out`.
  obtain ⟨hDout_eq, hSout_prod, _, _⟩ := sigma_prod_sqfreeS_split_lbtcg P S_out hSout_sub
  have hmir_out := (eulerPreimages_product_miracle_pure_nat P S_out
    (Finset.Subset.trans hSout_sub hS1_sub_m)).1
  rw [hDout_eq, hSout_prod] at hmir_out
  have hTout_pos : 0 < T_out := Finset.prod_pos fun q hq ↦ by
    have hmul : P.p ^ (q ^ 2 + q + 1).factorization P.p * lockBCofactor P q = q ^ 2 + q + 1 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have h1 : P.p ^ V_out * D_in < 2 * U_out ^ 2 := by
    calc P.p ^ V_out * D_in
        ≤ P.p ^ V_out * T_out := Nat.mul_le_mul_left _ (Nat.le_of_dvd hTout_pos hDin_dvd_Tout)
      _ < 2 * D_out ^ 2 := hmir_out
      _ ≤ 2 * U_out ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hDout_le_U 2)
  -- Inequality 2: combine `h1` with `hU_ub ^ 2`.
  have hU_sq : (P.p - 1) ^ 2 * U_out ^ 2 * Q ^ 4 < 4 * P.p ^ (2 * P.α + 2 * V + 2) := by
    have hsq := Nat.pow_lt_pow_left hU_ub (by decide : 2 ≠ 0)
    have hL : ((P.p - 1) * U_out * Q ^ 2) ^ 2 = (P.p - 1) ^ 2 * U_out ^ 2 * Q ^ 4 := by ring
    have hR : (2 * P.p ^ (P.α + V + 1)) ^ 2 = 4 * P.p ^ (2 * P.α + 2 * V + 2) := by
      rw [mul_pow, ← pow_mul, show (P.α + V + 1) * 2 = 2 * P.α + 2 * V + 2 by ring]; norm_num
    rwa [hL, hR] at hsq
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hS1_sub_m hq)).pos
  have h2 : (P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in < 8 * P.p ^ (2 * P.α + 2 * V + 2) := by
    have hpos : 0 < (P.p - 1) ^ 2 * Q ^ 4 := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos hQ_pos 4)
    calc (P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in
        = ((P.p - 1) ^ 2 * Q ^ 4) * (P.p ^ V_out * D_in) := by ring
      _ < ((P.p - 1) ^ 2 * Q ^ 4) * (2 * U_out ^ 2) := Nat.mul_lt_mul_of_pos_left h1 hpos
      _ = 2 * ((P.p - 1) ^ 2 * U_out ^ 2 * Q ^ 4) := by ring
      _ < 2 * (4 * P.p ^ (2 * P.α + 2 * V + 2)) := Nat.mul_lt_mul_of_pos_left hU_sq (by decide)
      _ = 8 * P.p ^ (2 * P.α + 2 * V + 2) := by ring
  -- Inequality 3: square `h2` and apply Block 1 telescoping (splitting `S_in.Nonempty` vs `S_in = ∅`).
  have h2_sq : (P.p - 1) ^ 4 * P.p ^ (2 * V_out) * Q ^ 8 * D_in ^ 2 <
      64 * P.p ^ (4 * P.α + 4 * V + 4) := by
    have hsq := Nat.pow_lt_pow_left h2 (by decide : 2 ≠ 0)
    have hL : ((P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in) ^ 2 =
        (P.p - 1) ^ 4 * P.p ^ (2 * V_out) * Q ^ 8 * D_in ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm V_out 2]
    have hR : (8 * P.p ^ (2 * P.α + 2 * V + 2)) ^ 2 = 64 * P.p ^ (4 * P.α + 4 * V + 4) := by
      rw [mul_pow, ← pow_mul, show (2 * P.α + 2 * V + 2) * 2 = 4 * P.α + 4 * V + 4 by ring]; norm_num
    rwa [hL, hR] at hsq
  have hodd_S1 : ∀ q ∈ S1, Odd q := fun q hq ↦ (odd_prime_of_mem_m_lbtcg hodd P (hS1_sub_m hq)).2.1
  have hval_S1 : ∀ q ∈ S1, 1 ≤ v q := fun q hq ↦ by
    have hqS := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors (hS1_sub_m hq)
    have hdvd := (Finset.mem_filter.mp hqS.1).2
    rw [hqS.2.2, mul_one, sigma_sq_eq_phi3_lbtcg hqp] at hdvd
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  have hV_S1_eq : ∑ q ∈ S1, v q = V := (sigma_prod_sqfreeS_split_lbtcg P S1 (Finset.Subset.refl _)).2.2.1.symm
  have htel_S1 : 4 ^ S1.card * P.p ^ (2 * V + 1) < 64 * Q ^ 2 * P.p ^ (2 * Δ_Q) := by
    have ht := two_branch_telescoping_factorial_bound P.hp_prime hp5 S1 hS1_ne hodd_S1 hval_S1
    dsimp only at ht
    have hfac1 : 1 ≤ ∏ t ∈ S1.image v, (((S1.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4 :=
      Finset.one_le_prod fun _ _ ↦ pow_pos (Nat.factorial_pos _) 4
    rw [hV_S1_eq] at ht
    calc 4 ^ S1.card * P.p ^ (2 * V + 1)
        ≤ 4 ^ S1.card * (∏ t ∈ S1.image v, (((S1.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4) *
            P.p ^ (2 * V + 1) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by simpa only [one_mul] using Nat.mul_le_mul_right _ hfac1)
      _ < 64 * Q ^ 2 * P.p ^ (2 * Δ_Q) := ht
  have htel_S1_4 : 4 ^ (4 * S1.card) * P.p ^ (8 * V + 4) < 64 ^ 4 * Q ^ 8 * P.p ^ (8 * Δ_Q) := by
    have h4 := Nat.pow_lt_pow_left htel_S1 (by decide : 4 ≠ 0)
    have hL : (4 ^ S1.card * P.p ^ (2 * V + 1)) ^ 4 = 4 ^ (4 * S1.card) * P.p ^ (8 * V + 4) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm S1.card 4, show (2 * V + 1) * 4 = 8 * V + 4 by ring]
    have hR : (64 * Q ^ 2 * P.p ^ (2 * Δ_Q)) ^ 4 = 64 ^ 4 * Q ^ 8 * P.p ^ (8 * Δ_Q) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * Δ_Q * 4 = 8 * Δ_Q by ring]
    rwa [hL, hR] at h4
  have h3 : (P.p - 1) ^ 4 * 4 ^ (4 * S1.card + S_in.card) * P.p ^ (6 * V) <
      64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in) := by
    refine Nat.lt_of_mul_lt_mul_right (a := P.p ^ (4 * V + 4)) ?_
    by_cases hSin : S_in.Nonempty
    · set V_in := eulerPreimagesValSum P S_in
      have hV_split : V_in + V_out = V := by
        dsimp only [V_in, V_out, V]; unfold eulerPreimagesValSum
        rw [← Finset.sum_union hdisj, hunion]
      have hVin_eq : ∑ q ∈ S_in, v q = V_in :=
        (sigma_prod_sqfreeS_split_lbtcg P S_in hSin_sub).2.2.1.symm
      have htel_Sin : 4 ^ S_in.card * P.p ^ (2 * V_in) < 64 * D_in ^ 2 * P.p ^ (2 * Δ_in) := by
        have ht := two_branch_telescoping_factorial_bound P.hp_prime hp5 S_in hSin
          (fun q hq ↦ hodd_S1 q (hSin_sub hq)) (fun q hq ↦ hval_S1 q (hSin_sub hq))
        dsimp only at ht
        have hfac1 : 1 ≤ ∏ t ∈ S_in.image v,
            (((S_in.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4 :=
          Finset.one_le_prod fun _ _ ↦ pow_pos (Nat.factorial_pos _) 4
        rw [hVin_eq] at ht
        calc 4 ^ S_in.card * P.p ^ (2 * V_in)
            ≤ 4 ^ S_in.card * (∏ t ∈ S_in.image v,
                (((S_in.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4) *
                P.p ^ (2 * V_in + 1) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_left _ (by
                simpa only [one_mul] using Nat.mul_le_mul hfac1 (Nat.pow_le_pow_right P.hp_prime.pos (by omega)))
          _ < 64 * D_in ^ 2 * P.p ^ (2 * Δ_in) := ht
      have hmul_tel := Nat.mul_lt_mul'' htel_S1_4 htel_Sin
      have hpos_pref : 0 < (P.p - 1) ^ 4 * P.p ^ (2 * V_out) :=
        Nat.mul_pos (pow_pos (by omega) 4) (pow_pos P.hp_prime.pos _)
      have hmul1 := Nat.mul_lt_mul_of_pos_left hmul_tel hpos_pref
      have hL :
          (P.p - 1) ^ 4 * 4 ^ (4 * S1.card + S_in.card) * P.p ^ (6 * V) * P.p ^ (4 * V + 4) =
          (P.p - 1) ^ 4 * P.p ^ (2 * V_out) *
            ((4 ^ (4 * S1.card) * P.p ^ (8 * V + 4)) * (4 ^ S_in.card * P.p ^ (2 * V_in))) := by
        calc (P.p - 1) ^ 4 * 4 ^ (4 * S1.card + S_in.card) * P.p ^ (6 * V) * P.p ^ (4 * V + 4)
            = ((P.p - 1) ^ 4 * 4 ^ (4 * S1.card) * 4 ^ S_in.card) * (P.p ^ (6 * V) * P.p ^ (4 * V + 4)) := by
                rw [pow_add 4]; ring
          _ = ((P.p - 1) ^ 4 * 4 ^ (4 * S1.card) * 4 ^ S_in.card) *
                (P.p ^ (2 * V_out) * P.p ^ (8 * V + 4) * P.p ^ (2 * V_in)) := by
                rw [← pow_add, ← pow_add, ← pow_add,
                  show 6 * V + (4 * V + 4) = 2 * V_out + (8 * V + 4) + 2 * V_in by omega]
          _ = (P.p - 1) ^ 4 * P.p ^ (2 * V_out) *
                ((4 ^ (4 * S1.card) * P.p ^ (8 * V + 4)) * (4 ^ S_in.card * P.p ^ (2 * V_in))) := by ring
      have hR_mid :
          (P.p - 1) ^ 4 * P.p ^ (2 * V_out) *
            ((64 ^ 4 * Q ^ 8 * P.p ^ (8 * Δ_Q)) * (64 * D_in ^ 2 * P.p ^ (2 * Δ_in))) =
          64 ^ 5 * P.p ^ (8 * Δ_Q + 2 * Δ_in) *
            ((P.p - 1) ^ 4 * P.p ^ (2 * V_out) * Q ^ 8 * D_in ^ 2) := by
        rw [pow_add P.p (8 * Δ_Q)]; ring
      have hR_end :
          64 ^ 5 * P.p ^ (8 * Δ_Q + 2 * Δ_in) * (64 * P.p ^ (4 * P.α + 4 * V + 4)) =
          64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in) * P.p ^ (4 * V + 4) := by
        calc 64 ^ 5 * P.p ^ (8 * Δ_Q + 2 * Δ_in) * (64 * P.p ^ (4 * P.α + 4 * V + 4))
            = 64 ^ 6 * (P.p ^ (8 * Δ_Q + 2 * Δ_in) * P.p ^ (4 * P.α + 4 * V + 4)) := by ring
          _ = 64 ^ 6 * (P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in) * P.p ^ (4 * V + 4)) := by
                rw [← pow_add, ← pow_add,
                  show (8 * Δ_Q + 2 * Δ_in) + (4 * P.α + 4 * V + 4) =
                    (4 * P.α + 8 * Δ_Q + 2 * Δ_in) + (4 * V + 4) by ring]
          _ = 64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in) * P.p ^ (4 * V + 4) := by ring
      rw [hL]
      calc (P.p - 1) ^ 4 * P.p ^ (2 * V_out) *
              ((4 ^ (4 * S1.card) * P.p ^ (8 * V + 4)) * (4 ^ S_in.card * P.p ^ (2 * V_in)))
          < 64 ^ 5 * P.p ^ (8 * Δ_Q + 2 * Δ_in) *
              ((P.p - 1) ^ 4 * P.p ^ (2 * V_out) * Q ^ 8 * D_in ^ 2) := hR_mid ▸ hmul1
        _ < 64 ^ 5 * P.p ^ (8 * Δ_Q + 2 * Δ_in) * (64 * P.p ^ (4 * P.α + 4 * V + 4)) :=
            Nat.mul_lt_mul_of_pos_left h2_sq (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos _))
        _ = 64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in) * P.p ^ (4 * V + 4) := hR_end
    · -- Empty-`S_in` branch (`S_in = ∅`, `D_in = 1`, `V_out = V`, `Δ_in = 0`).
      have hSin_eq : S_in = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSin
      have hSout_eq : S_out = S1 := by rw [← hunion, hSin_eq, Finset.empty_union]
      have hDin1 : D_in = 1 := by dsimp only [D_in]; rw [hSin_eq, Finset.prod_empty]
      have hVout_eq : V_out = V := by dsimp only [V_out, V]; rw [hSout_eq]
      have hcard0 : S_in.card = 0 := by rw [hSin_eq, Finset.card_empty]
      have hΔin0 : Δ_in = 0 := by
        dsimp only [Δ_in, phi3BranchLo, phi3BranchHi]
        rw [hSin_eq, Finset.filter_empty, Finset.filter_empty]; rfl
      rw [hcard0, add_zero, hΔin0, mul_zero, add_zero]
      rw [hDin1, one_pow, mul_one, hVout_eq] at h2_sq
      have hpos_pref : 0 < (P.p - 1) ^ 4 * P.p ^ (2 * V) :=
        Nat.mul_pos (pow_pos (by omega) 4) (pow_pos P.hp_prime.pos _)
      have hmul1 := Nat.mul_lt_mul_of_pos_left htel_S1_4 hpos_pref
      have hL :
          (P.p - 1) ^ 4 * 4 ^ (4 * S1.card) * P.p ^ (6 * V) * P.p ^ (4 * V + 4) =
          (P.p - 1) ^ 4 * P.p ^ (2 * V) * (4 ^ (4 * S1.card) * P.p ^ (8 * V + 4)) := by
        calc (P.p - 1) ^ 4 * 4 ^ (4 * S1.card) * P.p ^ (6 * V) * P.p ^ (4 * V + 4)
            = ((P.p - 1) ^ 4 * 4 ^ (4 * S1.card)) * (P.p ^ (6 * V) * P.p ^ (4 * V + 4)) := by ring
          _ = ((P.p - 1) ^ 4 * 4 ^ (4 * S1.card)) * (P.p ^ (2 * V) * P.p ^ (8 * V + 4)) := by
                rw [← pow_add, ← pow_add, show 6 * V + (4 * V + 4) = 2 * V + (8 * V + 4) by ring]
          _ = (P.p - 1) ^ 4 * P.p ^ (2 * V) * (4 ^ (4 * S1.card) * P.p ^ (8 * V + 4)) := by ring
      have hR_mid :
          (P.p - 1) ^ 4 * P.p ^ (2 * V) * (64 ^ 4 * Q ^ 8 * P.p ^ (8 * Δ_Q)) =
          64 ^ 4 * P.p ^ (8 * Δ_Q) * ((P.p - 1) ^ 4 * P.p ^ (2 * V) * Q ^ 8) := by ring
      have hR_end :
          64 ^ 4 * P.p ^ (8 * Δ_Q) * (64 * P.p ^ (4 * P.α + 4 * V + 4)) =
          64 ^ 5 * P.p ^ (4 * P.α + 8 * Δ_Q) * P.p ^ (4 * V + 4) := by
        calc 64 ^ 4 * P.p ^ (8 * Δ_Q) * (64 * P.p ^ (4 * P.α + 4 * V + 4))
            = 64 ^ 5 * (P.p ^ (8 * Δ_Q) * P.p ^ (4 * P.α + 4 * V + 4)) := by ring
          _ = 64 ^ 5 * (P.p ^ (4 * P.α + 8 * Δ_Q) * P.p ^ (4 * V + 4)) := by
                rw [← pow_add, ← pow_add,
                  show 8 * Δ_Q + (4 * P.α + 4 * V + 4) = (4 * P.α + 8 * Δ_Q) + (4 * V + 4) by ring]
          _ = 64 ^ 5 * P.p ^ (4 * P.α + 8 * Δ_Q) * P.p ^ (4 * V + 4) := by ring
      rw [hL]
      calc (P.p - 1) ^ 4 * P.p ^ (2 * V) * (4 ^ (4 * S1.card) * P.p ^ (8 * V + 4))
          < 64 ^ 4 * P.p ^ (8 * Δ_Q) * ((P.p - 1) ^ 4 * P.p ^ (2 * V) * Q ^ 8) := hR_mid ▸ hmul1
        _ < 64 ^ 4 * P.p ^ (8 * Δ_Q) * (64 * P.p ^ (4 * P.α + 4 * V + 4)) :=
            Nat.mul_lt_mul_of_pos_left h2_sq (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos _))
        _ = 64 ^ 5 * P.p ^ (4 * P.α + 8 * Δ_Q) * P.p ^ (4 * V + 4) := hR_end
        _ ≤ 64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q) * P.p ^ (4 * V + 4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact ⟨h1, h2, h3⟩

/-! ### Block 3 — Unconditional `q ∤ (p + 1) / 2` & 0-`Poly` `ResLockBAlphaGe17` Tightening -/

/-- **Block 3 — Thm 3.1 (Unconditional pure-`ℕ` non-divisibility `q ∤ (p + 1) / 2`)**:
For ALL odd primes `p, q`, if `p ∣ q² + q + 1` then `¬ (q ∣ (p + 1) / 2)`.
Pure `ℕ` proof via `4 k² (q² + q + 1) = p (p + 2k + 2) + (4k² + 2k + 1)` forcing
`q ∈ {2k - 1, 2k + 1}`, both impossible. -/
theorem not_dvd_half_add_one_of_dvd_phi3_odd_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hdvd : p ∣ q ^ 2 + q + 1) : ¬ (q ∣ (p + 1) / 2) := by
  intro hq_dvd
  have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by obtain ⟨t, rfl⟩ := hq_odd; have := hq.two_le; omega
  obtain ⟨k, hk⟩ := hq_dvd
  have h2p : 2 * ((p + 1) / 2) = p + 1 := by obtain ⟨t, rfl⟩ := hp_odd; omega
  have hp1 : p + 1 = 2 * k * q := by
    calc p + 1 = 2 * ((p + 1) / 2) := h2p.symm
      _ = 2 * (q * k) := by rw [hk]
      _ = 2 * k * q := by ring
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hp1; omega
  have hp_le : p ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hdvd
  have h2k_le : 2 * k ≤ q + 1 := by nlinarith
  have hid : 4 * k ^ 2 * (q ^ 2 + q + 1) = p * (p + 2 * k + 2) + (4 * k ^ 2 + 2 * k + 1) := by
    calc 4 * k ^ 2 * (q ^ 2 + q + 1)
        = (2 * k * q) ^ 2 + 2 * k * (2 * k * q) + 4 * k ^ 2 := by ring
      _ = (p + 1) ^ 2 + 2 * k * (p + 1) + 4 * k ^ 2 := by rw [← hp1]
      _ = p * (p + 2 * k + 2) + (4 * k ^ 2 + 2 * k + 1) := by ring
  have hp_dvd_rem : p ∣ 4 * k ^ 2 + 2 * k + 1 :=
    (Nat.dvd_add_right (dvd_mul_right p _)).mp (hid ▸ dvd_mul_of_dvd_right hdvd (4 * k ^ 2))
  have hp_le_rem : p ≤ 4 * k ^ 2 + 2 * k + 1 := Nat.le_of_dvd (by positivity) hp_dvd_rem
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · have hq_eq3 : q = 3 := by obtain ⟨t, rfl⟩ := hq_odd; omega
    have hp_eq5 : p = 5 := by omega
    rw [hq_eq3, hp_eq5] at hdvd; omega
  · have hq_le : q ≤ 2 * k + 1 := by nlinarith
    have hq_dich : q + 1 = 2 * k ∨ q = 2 * k + 1 := by obtain ⟨t, rfl⟩ := hq_odd; omega
    rcases hq_dich with hq_lo | hq_hi
    · have hrel : q ^ 2 + q + 1 = p + 2 := by nlinarith
      have hp2 : p ∣ 2 := (Nat.dvd_add_right dvd_rfl).mp (hrel ▸ hdvd)
      have := Nat.le_of_dvd (by decide) hp2; omega
    · have hrel : q ^ 2 + q + 1 = p + (2 * q + 2) := by nlinarith
      have hp_dvd_2q2 : p ∣ 2 * q + 2 := (Nat.dvd_add_right dvd_rfl).mp (hrel ▸ hdvd)
      have hp_le_2q2 : p ≤ 2 * q + 2 := Nat.le_of_dvd (by omega) hp_dvd_2q2
      nlinarith

private theorem ten_lt_K_96_lbtcg (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (10 : ℝ) < K (1 / 96) := by
  simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)

private theorem pow_lt_K96_pow_lbtcg (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c d e m : ℕ} (ha : 1 ≤ a) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : (a : ℝ) ^ b < (10 : ℝ) ^ c) (h1 : m ≤ b * d) (h2 : c * d = e) :
    (a : ℝ) ^ m < K (1 / 96) ^ e := calc
  (a : ℝ) ^ m ≤ ((a : ℝ) ^ b) ^ d := by rw [← pow_mul]; exact pow_le_pow_right₀ (by exact_mod_cast ha) h1
  _ < ((10 : ℝ) ^ c) ^ d := pow_lt_pow_left₀ hab (by positivity) hd
  _ < K (1 / 96) ^ e := by rw [← pow_mul, h2]; exact pow_lt_pow_left₀ (ten_lt_K_96_lbtcg K hABC) (by positivity) he

private theorem abc_96_pow_lbtcg {A B K96 : ℝ} {m k : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A < K96 * B ^ (1 + 1 / 96 : ℝ)) (hm : m ≠ 0) (hmk : 97 * m = 96 * k) :
    A ^ m < K96 ^ m * B ^ k := by
  have hpow := pow_lt_pow_left₀ h hA hm
  rwa [mul_pow, ← Real.rpow_natCast (B ^ (1 + 1 / 96 : ℝ)) m, ← Real.rpow_mul hB,
    show (1 + 1 / 96 : ℝ) * (m : ℝ) = (k : ℝ) by
      have : (97 : ℝ) * m = 96 * k := by exact_mod_cast hmk
      linarith, Real.rpow_natCast] at hpow

private theorem n_lt_K_of_p_pow_lt_lbtcg (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n D E T : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α)
    (hD : 0 < D) (hDET : 3 * P.α * E ≤ T * D) (hpD : (P.p : ℝ) ^ D < K (1 / 96) ^ E) :
    (n : ℝ) < K (1 / 96) ^ T := by
  have hK1 : 1 < K (1 / 96) := by linarith [ten_lt_K_96_lbtcg K hABC]
  have hα_pos : 0 < P.α := by have := P.hα4; omega
  have hn3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    exact_mod_cast (show n < P.p ^ (3 * P.α) from calc
      n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos P.α)
      _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring)
  exact lt_of_pow_lt_pow_left₀ D (by positivity) (calc
    (n : ℝ) ^ D < ((P.p : ℝ) ^ D) ^ (3 * P.α) := by
        rw [← pow_mul, mul_comm D, pow_mul]; exact pow_lt_pow_left₀ hn3α (Nat.cast_nonneg _) hD.ne'
    _ < (K (1 / 96) ^ E) ^ (3 * P.α) := pow_lt_pow_left₀ hpD (by positivity) (by omega)
    _ ≤ (K (1 / 96) ^ T) ^ D := by
        rw [← pow_mul, ← pow_mul, mul_comm E]; exact pow_le_pow_right₀ hK1.le hDET)

private theorem sigma_dvd_pow_sub_one_div_four_lbtcg {p t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ht : 1 ≤ t) : 4 ∣ p ^ t - 1 ∧ σ 1 (p ^ (t - 1)) ∣ (p ^ t - 1) / 4 := by
  have h1 := Nat.one_le_pow t p hp.one_le
  have h4 : 4 ∣ p ^ t - 1 := by
    have : p ^ t % 4 = 1 := by rw [Nat.pow_mod, hp4, one_pow]; decide
    omega
  have hg := one_add_pred_mul_sigma_one_prime_pow hp (t - 1)
  rw [show t - 1 + 1 = t by omega] at hg
  refine ⟨h4, ⟨(p - 1) / 4, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩⟩
  rw [Nat.mul_div_cancel' h4]
  have h4p : 4 * ((p - 1) / 4) = p - 1 := Nat.mul_div_cancel' (by omega)
  linarith [show p ^ t - 1 = (p - 1) * σ 1 (p ^ (t - 1)) by omega,
    congrArg (· * σ 1 (p ^ (t - 1))) h4p.symm]

private theorem sv2_half_split_lbtcg {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    P.s * P.v ^ 2 = σ 1 (P.p ^ (k - 1)) * ((P.p ^ k + 1) / 2) ∧
    σ 1 (P.p ^ (k - 1)) ∣ (P.p ^ k - 1) / 4 := by
  intro k
  have hp5 := p_ge_five_lbtcg P
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := by
    obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega
  have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
  rw [show k - 1 + 1 = k by omega] at hg2
  have hσ_split : 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1)
    have hpow : (P.p : ℤ) ^ (P.α + 1) = (P.p : ℤ) ^ k * (P.p : ℤ) ^ k := by
      rw [← pow_add, show k + k = P.α + 1 by omega]
    rw [show 2 * (P.s * P.v ^ 2) = 2 * P.s * P.v ^ 2 by ring, ← P.hsigma_p]
    zify [show 1 ≤ P.p by omega] at hg1 hg2 ⊢
    linear_combination hg1 - hg2 * ((P.p : ℤ) ^ k + 1) + hpow
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (by linarith [hσ_split, congrArg (σ 1 (P.p ^ (k - 1)) * ·) h2pk.symm]),
    (sigma_dvd_pow_sub_one_div_four_lbtcg P.hp_prime P.hp4 (by omega)).2⟩

private theorem sv2_four_split_lbtcg {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hk3 : 3 ∣ (P.α + 1) / 2) :
    let r := (P.α + 1) / 6; let Q := P.p ^ r
    P.s * P.v ^ 2 = σ 1 (P.p ^ (r - 1)) * ((Q + 1) / 2) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by
  intro r Q
  have hp5 := p_ge_five_lbtcg P
  have hr1 : 1 ≤ r := by have := P.hα4; rcases hk3 with ⟨t, ht⟩; dsimp only [r]; omega
  have hQ5 : 5 ≤ Q := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
  have h2Q1 : 2 * ((Q + 1) / 2) = Q + 1 := by
    obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := r); omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (P.p - 1))
  have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1)
  rw [show r - 1 + 1 = r by omega] at hg2
  have hpow6 : P.p ^ (P.α + 1) = Q ^ 6 := by
    dsimp only [Q]; rw [← pow_mul]; congr 1; have := P.hα4; rcases hk3 with ⟨t, ht⟩; dsimp only [r]; omega
  rw [show 2 * (P.p - 1) * (P.s * P.v ^ 2) = Q ^ 6 - 1 by
    rw [← hpow6, show 2 * (P.p - 1) * (P.s * P.v ^ 2) = (P.p - 1) * σ 1 (P.p ^ P.α) by rw [P.hsigma_p]; ring]
    exact Nat.eq_sub_of_add_eq (by linarith [hg1])]
  have hQle : Q ≤ Q ^ 2 := by nlinarith
  have h1p : 1 ≤ P.p := by omega
  have h1Q6 : 1 ≤ Q ^ 6 := pow_pos (by omega : 0 < Q) 6
  have hQ1Z : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ) = (Q : ℤ) - 1 := by
    dsimp only [Q]; zify [h1p] at hg2 ⊢; linarith
  have h2Q1Z : 2 * (((Q + 1) / 2 : ℕ) : ℤ) = (Q : ℤ) + 1 := by exact_mod_cast h2Q1
  zify [hQle, h1p, h1Q6]
  calc (Q : ℤ) ^ 6 - 1
      = ((Q : ℤ) - 1) * ((Q : ℤ) + 1) * ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by ring
    _ = (((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ)) * (2 * (((Q + 1) / 2 : ℕ) : ℤ)) *
          ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by rw [← hQ1Z, ← h2Q1Z]
    _ = 2 * ((P.p : ℤ) - 1) * ((σ 1 (P.p ^ (r - 1)) : ℤ) * (((Q + 1) / 2 : ℕ) : ℤ) *
          ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1)) := by ring

private theorem rad_3_sq_4_pow_le_lbtcg {A B p a : ℕ} (hA : 0 < A) (hB : 0 < B) (hp : p.Prime) :
    radical (3 * A ^ 2 * (4 * B * p ^ a)) ≤ 6 * A * B * p :=
  radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hB) hp.pos) fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr
    exact (hrp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr)).elim
      (fun h1 ↦ (hrp.dvd_mul.mp h1).elim
        (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h (by decide)) A) B) p)
        (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow h) 6) B) p))
      (fun h2 ↦ (hrp.dvd_mul.mp h2).elim
        (fun h3 ↦ (hrp.dvd_mul.mp h3).elim
          (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans (hrp.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using h)) (by decide)) A) B) p)
          (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (6 * A)) p))
        (fun h ↦ dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow h) (6 * A * B)))

private theorem ternary_abc_96_lbtcg (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {p a Z X : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hZ : 0 < Z) (hX : 0 < X)
    (heq : 3 + X ^ 2 = 4 * Z * p ^ a) :
    (p : ℝ) ^ (192 * a) < K (1 / 96) ^ 192 * 16 * 3 ^ 194 * (Z : ℝ) ^ 99 * (p : ℝ) ^ (97 * a + 194) := by
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num)
  have hstep : ((4 * Z * p ^ a : ℕ) : ℝ) < K (1 / 96) * ((6 * X * Z * p : ℕ) : ℝ) ^ (1 + 1 / 96 : ℝ) := by
    by_cases h3X : 3 ∣ X
    · obtain ⟨W, hW⟩ := h3X; have hW_pos : 0 < W := by omega
      have h3_ndvd_p : ¬ (3 ∣ p) := fun h ↦ by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
      obtain ⟨Z', hZ'⟩ : 3 ∣ Z := ((by decide : Nat.Coprime 3 4).mul_right
        ((Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_p).pow_right a)).dvd_of_dvd_mul_left
        (by simpa only [mul_comm, mul_left_comm, mul_assoc] using
          (show 3 ∣ 4 * Z * p ^ a by rw [← heq, hW]; exact ⟨1 + 3 * W ^ 2, by ring⟩))
      have hZ'_pos : 0 < Z' := by omega
      have heq' : 1 + 3 * W ^ 2 = 4 * Z' * p ^ a := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        (by rw [show 3 * (1 + 3 * W ^ 2) = 3 + (3 * W) ^ 2 by ring, ← hW, heq, hZ']; ring)
      have habc := hK 1 (3 * W ^ 2) (4 * Z' * p ^ a) Nat.zero_lt_one (by positivity) heq' (Nat.coprime_one_left _)
      have h3R' : 3 * radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) ≤ 6 * X * Z * p := by
        have hR' : radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) ≤ 6 * W * Z' * p := by
          simpa only [one_mul] using rad_3_sq_4_pow_le_lbtcg hW_pos hZ'_pos hp (a := a)
        have : 3 * (6 * W * Z' * p) = 2 * X * Z * p := by rw [hW, hZ']; ring
        nlinarith only [hR', this]
      have h3le : (3 : ℝ) ≤ (3 : ℝ) ^ (1 + 1 / 96 : ℝ) :=
        (Real.rpow_one 3).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      rw [show ((4 * Z * p ^ a : ℕ) : ℝ) = 3 * ((4 * Z' * p ^ a : ℕ) : ℝ) by rw [hZ']; push_cast; ring]
      calc 3 * ((4 * Z' * p ^ a : ℕ) : ℝ)
          < K (1 / 96) * (3 * (radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) : ℝ) ^ (1 + 1 / 96 : ℝ)) := by
              linarith [mul_lt_mul_of_pos_left habc (by norm_num : (0 : ℝ) < 3)]
        _ ≤ K (1 / 96) * ((3 : ℝ) ^ (1 + 1 / 96 : ℝ) *
              (radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) : ℝ) ^ (1 + 1 / 96 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3le (by positivity)) hK_pos.le
        _ ≤ K (1 / 96) * ((6 * X * Z * p : ℕ) : ℝ) ^ (1 + 1 / 96 : ℝ) := by
            rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
              (by exact_mod_cast h3R') (by norm_num)) hK_pos.le
    · exact lt_of_lt_of_le (hK 3 (X ^ 2) (4 * Z * p ^ a) (by decide) (by positivity) heq
          ((Nat.prime_three.coprime_iff_not_dvd.mpr h3X).pow_right 2))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast rad_3_sq_4_pow_le_lbtcg hX hZ hp (a := a)) (by norm_num)) hK_pos.le)
  have hpow192 := abc_96_pow_lbtcg (by positivity) (by positivity) hstep (by decide : 192 ≠ 0) (by decide : 97 * 192 = 96 * 194)
  have hsq : (((6 * X * Z * p : ℕ) : ℝ)) ^ 194 < (144 * (Z : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ 97 := by
    rw [show (194 : ℕ) = 2 * 97 by decide, pow_mul]; refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
    have hX2 : (X : ℝ) ^ 2 < 4 * (Z : ℝ) * (p : ℝ) ^ a := by exact_mod_cast (show X ^ 2 < 4 * Z * p ^ a by omega)
    calc (((6 * X * Z * p : ℕ) : ℝ)) ^ 2 = 36 * (X : ℝ) ^ 2 * ((Z : ℝ) ^ 2 * (p : ℝ) ^ 2) := by push_cast; ring
      _ < 36 * (4 * (Z : ℝ) * (p : ℝ) ^ a) * ((Z : ℝ) ^ 2 * (p : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hX2 (by norm_num)) (by positivity)
      _ = 144 * (Z : ℝ) ^ 3 * (p : ℝ) ^ (a + 2) := by rw [pow_add]; ring
  have hcomb := lt_trans hpow192 (mul_lt_mul_of_pos_left hsq (by positivity))
  refine lt_of_mul_lt_mul_right (a := (4 : ℝ) ^ 192 * (Z : ℝ) ^ 192) ?_ (by positivity)
  have h144 : (144 : ℝ) ^ 97 = 16 * 3 ^ 194 * 4 ^ 192 := by
    rw [show (144 : ℝ) = 16 * 9 by norm_num, mul_pow,
      show (16 : ℝ) ^ 97 = 16 * (4 : ℝ) ^ 192 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, show (2 * 97 : ℕ) = 2 + 192 by decide, pow_add],
      show (9 : ℝ) ^ 97 = (3 : ℝ) ^ 194 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]]; ac_rfl
  have hL : (p : ℝ) ^ (192 * a) * ((4 : ℝ) ^ 192 * (Z : ℝ) ^ 192) = (((4 * Z * p ^ a : ℕ) : ℝ)) ^ 192 := by
    push_cast; rw [mul_pow, mul_pow, ← pow_mul, mul_comm a 192]; ac_rfl
  have hR : K (1 / 96) ^ 192 * (144 * (Z : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ 97 =
      (K (1 / 96) ^ 192 * 16 * 3 ^ 194 * (Z : ℝ) ^ 99 * (p : ℝ) ^ (97 * a + 194)) *
        ((4 : ℝ) ^ 192 * (Z : ℝ) ^ 192) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, h144, show (3 * 97 : ℕ) = 99 + 192 by decide,
      pow_add, show (a + 2) * 97 = 97 * a + 194 by ring]; ac_rfl
  rwa [hL, ← hR]

private theorem dual_reciprocity_abc_96_param_lbtcg (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {p q a r : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hq3 : 3 ≤ q)
    (hr3 : 3 ≤ r) (ha_le : a ≤ r) (ha_dvd : p ^ a ∣ q ^ 2 + q + 1)
    (hq_div : q ∣ σ 1 (p ^ (r - 1)) ∨ q ∣ (p ^ r + 1) / 2) :
    (p : ℝ) ^ (194 * a) < K (1 / 96) ^ 324 * (p : ℝ) ^ (99 * r + 194) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hpr5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hpa_pr : p ^ a ∣ p ^ r := pow_dvd_pow p ha_le
  obtain ⟨t, ht⟩ := ha_dvd
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht; omega
  have ht_eq : 3 + (2 * q + 1) ^ 2 = 4 * t * p ^ a := by
    rw [show 3 + (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q + 1) by ring, ht]; ring
  obtain ⟨L0, sgn, hsgn, hL02, hL0q⟩ : ∃ (L0 : ℕ) (sgn : ℤ),
      (sgn = -1 ∨ sgn = 1) ∧ 2 ≤ L0 ∧ (L0 : ℤ) * (q : ℤ) = (p : ℤ) ^ r + sgn := by
    rcases hq_div with hqA | hqB
    · have h4d := sigma_dvd_pow_sub_one_div_four_lbtcg hp hp4 (by omega : 1 ≤ r)
      obtain ⟨M, hM⟩ := dvd_trans hqA h4d.2
      have h4Mq : 4 * M * q = p ^ r - 1 := by
        rw [show 4 * M * q = 4 * (q * M) by ring, ← hM, Nat.mul_div_cancel' h4d.1]
      have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero, zero_mul] at h4Mq; omega
      exact ⟨4 * M, -1, Or.inl rfl, by omega, by
        have : 4 * M * q + 1 = p ^ r := by omega
        zify at this; push_cast; linarith⟩
    · obtain ⟨M, hM⟩ := hqB
      have h2pr : 2 * ((p ^ r + 1) / 2) = p ^ r + 1 := by
        obtain ⟨s, hs⟩ := (hp.odd_of_ne_two (by omega)).pow (n := r); omega
      have h2Mq : 2 * M * q = p ^ r + 1 := by rw [show 2 * M * q = 2 * (q * M) by ring, ← hM, h2pr]
      have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero, zero_mul] at h2Mq; omega
      exact ⟨2 * M, 1, Or.inr rfl, by omega, by exact_mod_cast h2Mq⟩
  set N : ℕ := ((L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1).natAbs
  have hN_pos : (0 : ℤ) < (L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1 := by rcases hsgn with rfl | rfl <;> nlinarith only [hL02]
  have hNZ : (N : ℤ) = (L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1 := Int.natAbs_of_nonneg hN_pos.le
  obtain ⟨L, hL⟩ : p ^ a ∣ N := Int.natCast_dvd_natCast.mp (by
    rw [hNZ]; have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (p ^ a : ℤ) * (t : ℤ) := by exact_mod_cast ht
    have hd : (p ^ a : ℤ) ∣ (p : ℤ) ^ r * ((p : ℤ) ^ r + 2 * sgn + (L0 : ℤ)) +
        ((L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1) := by
      rw [show (p : ℤ) ^ r * ((p : ℤ) ^ r + 2 * sgn + (L0 : ℤ)) + ((L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1) =
          (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) by
        rcases hsgn with rfl | rfl
        · linear_combination -((L0 : ℤ) * (q : ℤ) + (p : ℤ) ^ r + (L0 : ℤ) - 1) * hL0q
        · linear_combination -((L0 : ℤ) * (q : ℤ) + (p : ℤ) ^ r + (L0 : ℤ) + 1) * hL0q]
      exact ⟨(L0 : ℤ) ^ 2 * (t : ℤ), by rw [htZ]; ring⟩
    exact (Int.dvd_add_right (dvd_mul_of_dvd_left (by exact_mod_cast hpa_pr) _)).mp hd)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hL; omega
  set X : ℕ := (2 * (L0 : ℤ) + sgn).natAbs
  have hX_pos : 0 < X := Int.natAbs_pos.mpr (by rcases hsgn with rfl | rfl <;> omega)
  have hL_eq : 3 + X ^ 2 = 4 * L * p ^ a := by
    exact_mod_cast (show ((3 + X ^ 2 : ℕ) : ℤ) = ((4 * L * p ^ a : ℕ) : ℤ) by
      push_cast; rw [show (X : ℤ) ^ 2 = (2 * (L0 : ℤ) + sgn) ^ 2 by dsimp only [X]; rw [Int.natAbs_sq]]
      have hLZ : (p : ℤ) ^ a * (L : ℤ) = (L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1 := by
        rw [← hNZ]; exact_mod_cast hL.symm
      rcases hsgn with rfl | rfl <;> linear_combination -4 * hLZ)
  have htl : t * L < 4 * p ^ (2 * (r - a)) := Nat.lt_of_mul_lt_mul_right (a := p ^ (2 * a)) (by
    rw [mul_assoc 4, ← pow_add, show 2 * (r - a) + 2 * a = 2 * r by omega]
    have hN_ub : 4 * N ≤ 7 * L0 ^ 2 := by zify; rw [hNZ]; rcases hsgn with rfl | rfl <;> nlinarith only [hL02]
    have hLq_ub : L0 * q ≤ p ^ r + 1 := by zify; rw [hL0q]; rcases hsgn with rfl | rfl <;> omega
    exact Nat.lt_of_mul_lt_mul_left (a := 36) (calc
      36 * (t * L * p ^ (2 * a)) = (9 * (q ^ 2 + q + 1)) * (4 * N) := by
          rw [ht, hL, show 2 * a = a + a by omega, pow_add]; ring
      _ ≤ (13 * q ^ 2) * (7 * L0 ^ 2) := Nat.mul_le_mul (by nlinarith only [hq3]) hN_ub
      _ ≤ 91 * (p ^ r + 1) ^ 2 := by
          rw [show (13 * q ^ 2) * (7 * L0 ^ 2) = 91 * (L0 * q) ^ 2 by ring]
          exact Nat.mul_le_mul_left 91 (Nat.pow_le_pow_left hLq_ub 2)
      _ < 36 * (4 * p ^ (2 * r)) := by rw [show 2 * r = r * 2 by ring, pow_mul]; nlinarith only [hpr5]))
  have hmin_lt : min t L < 2 * p ^ (r - a) := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (calc
    (min t L) ^ 2 ≤ t * L := by rw [sq]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    _ < (2 * p ^ (r - a)) ^ 2 := by rwa [mul_pow, ← pow_mul, mul_comm (r - a) 2, show (2 : ℕ) ^ 2 = 4 by decide])
  obtain ⟨Z, X', hZ_pos, hX'_pos, hZ_eq, hZ_lt⟩ :
      ∃ Z X' : ℕ, 0 < Z ∧ 0 < X' ∧ 3 + X' ^ 2 = 4 * Z * p ^ a ∧ Z < 2 * p ^ (r - a) :=
    (le_total t L).elim
      (fun h ↦ ⟨t, 2 * q + 1, ht_pos, by omega, ht_eq, by rwa [min_eq_left h] at hmin_lt⟩)
      (fun h ↦ ⟨L, X, hL_pos, hX_pos, hL_eq, by rwa [min_eq_right h] at hmin_lt⟩)
  have hcore := ternary_abc_96_lbtcg K hABC hp hp5 hZ_pos hX'_pos hZ_eq
  have hZ99 : (Z : ℝ) ^ 99 < (2 : ℝ) ^ 99 * (p : ℝ) ^ (99 * (r - a)) := by
    have h := pow_lt_pow_left₀ (by exact_mod_cast hZ_lt : (Z : ℝ) < 2 * (p : ℝ) ^ (r - a))
      (by positivity) (by decide : 99 ≠ 0)
    rwa [mul_pow, ← pow_mul, mul_comm (r - a) 99] at h
  have hc132 : (16 : ℝ) * 3 ^ 194 * 2 ^ 99 < K (1 / 96) ^ 132 := calc
    (16 : ℝ) * 3 ^ 194 * 2 ^ 99 = (2 : ℝ) ^ 103 * (3 : ℝ) ^ 194 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (103 : ℕ) = 4 + 99 by decide, pow_add]; ac_rfl
    _ < K (1 / 96) ^ 132 := by
        rw [show (132 : ℕ) = 32 + 100 by decide, pow_add]
        exact mul_lt_mul''
          (pow_lt_K96_pow_lbtcg K hABC (a := 2) (b := 13) (c := 4) (d := 8)
            (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide))
          (pow_lt_K96_pow_lbtcg K hABC (a := 3) (b := 10) (c := 5) (d := 20)
            (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide))
          (by positivity) (by positivity)
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hK_pos := (hABC (1 / 96) (by norm_num)).1
  refine lt_of_mul_lt_mul_right (a := (p : ℝ) ^ (97 * a)) ?_ (by positivity)
  rw [show (p : ℝ) ^ (194 * a) * (p : ℝ) ^ (97 * a) = (p : ℝ) ^ (192 * a) * (p : ℝ) ^ (99 * a) by
    rw [← pow_add, ← pow_add]; congr 1; omega]
  calc (p : ℝ) ^ (192 * a) * (p : ℝ) ^ (99 * a)
      < (K (1 / 96) ^ 192 * 16 * 3 ^ 194 * (Z : ℝ) ^ 99 * (p : ℝ) ^ (97 * a + 194)) * (p : ℝ) ^ (99 * a) :=
        mul_lt_mul_of_pos_right hcore (by positivity)
    _ < (K (1 / 96) ^ 192 * ((16 : ℝ) * 3 ^ 194 * 2 ^ 99)) *
          ((p : ℝ) ^ (99 * (r - a)) * (p : ℝ) ^ (97 * a + 194) * (p : ℝ) ^ (99 * a)) := by
        rw [show (K (1 / 96) ^ 192 * ((16 : ℝ) * 3 ^ 194 * 2 ^ 99)) *
            ((p : ℝ) ^ (99 * (r - a)) * (p : ℝ) ^ (97 * a + 194) * (p : ℝ) ^ (99 * a)) =
          (K (1 / 96) ^ 192 * 16 * 3 ^ 194 * ((2 : ℝ) ^ 99 * (p : ℝ) ^ (99 * (r - a))) *
            (p : ℝ) ^ (97 * a + 194)) * (p : ℝ) ^ (99 * a) by ac_rfl]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hZ99 (by positivity)) (by positivity)) (by positivity)
    _ < (K (1 / 96) ^ 192 * K (1 / 96) ^ 132) *
          ((p : ℝ) ^ (99 * (r - a)) * (p : ℝ) ^ (97 * a + 194) * (p : ℝ) ^ (99 * a)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc132 (pow_pos hK_pos 192)) (by positivity)
    _ = (K (1 / 96) ^ 324 * (p : ℝ) ^ (99 * r + 194)) * (p : ℝ) ^ (97 * a) := by
        rw [show K (1 / 96) ^ 192 * K (1 / 96) ^ 132 = K (1 / 96) ^ 324 by
          rw [show (324 : ℕ) = 192 + 132 by decide, pow_add],
          ← pow_add (p : ℝ), ← pow_add (p : ℝ),
          show 99 * (r - a) + (97 * a + 194) + 99 * a = (99 * r + 194) + 97 * a by omega,
          pow_add, mul_assoc]

/-- **Block 3 — Thm 3.2 (0-`Poly` Halved Valuation Cap on `F₁, F₂` in `ResLockBAlphaGe17`)**:
Under `EffectiveABCConjectureStmt K`, in `ResLockBAlphaGe17` (`r = (P.α + 1) / 6`), every
`q ∈ eulerPreimagesSqfreeS P` dividing `F₁ = σ 1 (P.p ^ (r - 1))` or `F₂ = (P.p ^ r + 1) / 2`
satisfies `(P.p : ℝ) ^ (194 * v_p(q² + q + 1)) < K (1 / 96) ^ 324 * (P.p : ℝ) ^ (99 * r + 194)`. -/
theorem resLockBAlphaGe17_F1_F2_halved_val_cap_96 (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {a b R S n : ℕ}
    (hodd : Odd n) (P : OddPerfectParams n) (hB : ResLockBAlphaGe17 a b R S n P) :
    let r := (P.α + 1) / 6
    ∀ q ∈ eulerPreimagesSqfreeS P,
      (q ∣ σ 1 (P.p ^ (r - 1)) ∨ q ∣ (P.p ^ r + 1) / 2) →
      (P.p : ℝ) ^ (194 * (q ^ 2 + q + 1).factorization P.p) <
        K (1 / 96) ^ 324 * (P.p : ℝ) ^ (99 * r + 194) := by
  intro r q hq hq_div
  have hr3 : 3 ≤ r := by have := hB.hα17; have := hB.hk3; have := P.hα4; dsimp only [r]; omega
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  obtain ⟨hqp, hqo, hq3⟩ := odd_prime_of_mem_m_lbtcg hodd P hqm
  have hQ5 : 5 ≤ P.p ^ r := le_trans (p_ge_five_lbtcg P) (Nat.le_self_pow (by omega) P.p)
  have hQ_odd : Odd (P.p ^ r) := (P.hp_prime.odd_of_ne_two (by have := hB.hp13; omega)).pow
  have hrec := odd_div_half_add_one_and_sub_one_phi3_reciprocity (P.p ^ r) q hQ_odd hQ5 hqo hq3
  have hv_le : (q ^ 2 + q + 1).factorization P.p ≤ r := by
    rcases hq_div with hq1 | hq2
    · by_contra hgt
      have h4d := sigma_dvd_pow_sub_one_div_four_lbtcg P.hp_prime P.hp4 (by omega : 1 ≤ r)
      have hpr_dvd : P.p ^ r ∣ q ^ 2 + q + 1 :=
        (P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
      have heq := (hrec.2 h4d.1 (dvd_trans hq1 h4d.2)).mp hpr_dvd
      rw [heq, P.hp_prime.factorization_pow, Finsupp.single_eq_same] at hgt; omega
    · by_contra hgt
      exact hrec.1 hq2 ((P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
  exact dual_reciprocity_abc_96_param_lbtcg K hABC P.hp_prime P.hp4 hq3 hr3 hv_le
    (Nat.ordProj_dvd _ P.p) hq_div

private theorem nagell_ljunggren_r_abc_96_lbtcg (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hr3 : 3 ≤ r)
    (heq : q ^ 2 + q + 1 = p ^ r) : (p : ℝ) ^ (47 * r - 97) < K (1 / 96) ^ 111 := by
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num)
  have htri : 1 + (q - 1) * p ^ r = q ^ 3 := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq 2
    rwa [sigma_sq_eq_phi3_lbtcg hq, heq] at h1
  have hrad_lt : radical (1 * ((q - 1) * p ^ r) * q ^ 3) < q ^ 2 * p :=
    lt_of_le_of_lt (radical_le_of_primeFactors_dvd
      (Nat.mul_pos (Nat.mul_pos (show 0 < q - 1 by omega) hp.pos) hq.pos) fun t ht ↦ by
        have htp := Nat.prime_of_mem_primeFactors ht
        have htd : t ∣ ((q - 1) * p ^ r) * q ^ 3 := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors ht
        exact (htp.dvd_mul.mp htd).elim
          (fun h1 ↦ (htp.dvd_mul.mp h1).elim
            (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h p) q)
            (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (htp.dvd_of_dvd_pow h) (q - 1)) q))
          (fun h ↦ dvd_mul_of_dvd_right (htp.dvd_of_dvd_pow h) ((q - 1) * p)))
      (by rw [show (q - 1) * p * q = ((q - 1) * q) * p by ring]
          exact Nat.mul_lt_mul_of_pos_right (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos) hp.pos)
  have hq288 : ((q : ℝ) ^ 3) ^ 96 < K (1 / 96) ^ 96 * ((q : ℝ) ^ 2 * (p : ℝ)) ^ 97 := by
    have hK0 : (q : ℝ) ^ 3 < K (1 / 96) * (radical (1 * ((q - 1) * p ^ r) * q ^ 3) : ℝ) ^ (1 + 1 / 96 : ℝ) := by
      simpa only [Nat.cast_pow] using
        hK 1 ((q - 1) * p ^ r) (q ^ 3) Nat.zero_lt_one (Nat.mul_pos (by omega) (pow_pos hp.pos r))
          htri (Nat.coprime_one_left _)
    have hK1 : (q : ℝ) ^ 3 < K (1 / 96) * ((q : ℝ) ^ 2 * (p : ℝ)) ^ (1 + 1 / 96 : ℝ) :=
      lt_of_lt_of_le hK0 (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_lt.le) (by norm_num)) hK_pos.le)
    exact abc_96_pow_lbtcg (by positivity) (by positivity) hK1 (by decide) (by decide)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq94 : (q : ℝ) ^ 94 < K (1 / 96) ^ 96 * (p : ℝ) ^ 97 :=
    lt_of_mul_lt_mul_right (a := (q : ℝ) ^ 194) (calc
      (q : ℝ) ^ 94 * (q : ℝ) ^ 194 = ((q : ℝ) ^ 3) ^ 96 := by
          rw [← pow_add, ← pow_mul, show (94 + 194 : ℕ) = 3 * 96 by decide]
      _ < K (1 / 96) ^ 96 * ((q : ℝ) ^ 2 * (p : ℝ)) ^ 97 := hq288
      _ = (K (1 / 96) ^ 96 * (p : ℝ) ^ 97) * (q : ℝ) ^ 194 := by
          rw [mul_pow, ← pow_mul, show (2 * 97 : ℕ) = 194 by decide, mul_comm ((q : ℝ) ^ 194), ← mul_assoc])
      (by positivity)
  have hp47 : (p : ℝ) ^ (47 * r - 97) < (2 : ℝ) ^ 47 * K (1 / 96) ^ 96 :=
    lt_of_mul_lt_mul_right (a := (p : ℝ) ^ 97) (calc
      (p : ℝ) ^ (47 * r - 97) * (p : ℝ) ^ 97 = ((p : ℝ) ^ r) ^ 47 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm]
      _ < (2 * (q : ℝ) ^ 2) ^ 47 := pow_lt_pow_left₀
          (by exact_mod_cast (show p ^ r < 2 * q ^ 2 by rw [← heq]; nlinarith only [hq3]))
          (by positivity) (by decide)
      _ = (2 : ℝ) ^ 47 * (q : ℝ) ^ 94 := by rw [mul_pow, ← pow_mul]
      _ < ((2 : ℝ) ^ 47 * K (1 / 96) ^ 96) * (p : ℝ) ^ 97 := by
          rw [mul_assoc]; exact mul_lt_mul_of_pos_left hq94 (by positivity))
      (by positivity)
  calc (p : ℝ) ^ (47 * r - 97) < (2 : ℝ) ^ 47 * K (1 / 96) ^ 96 := hp47
    _ < K (1 / 96) ^ 111 := by
        rw [show (111 : ℕ) = 15 + 96 by decide, pow_add]
        exact mul_lt_mul_of_pos_right (pow_lt_K96_pow_lbtcg K hABC (a := 2) (b := 16) (c := 5) (d := 3)
          (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)) (pow_pos hK_pos 96)

private theorem resLockBAlphaGe17_sv1_cap_and_H_le1_lbtcg (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {a b R S n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hB : ResLockBAlphaGe17 a b R S n P) (hn350 : K (1 / 96) ^ 350 ≤ (n : ℝ)) :
    let r := (P.α + 1) / 6; let Q := P.p ^ r
    let S_sv1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v)
    (∀ q ∈ S_sv1, (q ^ 2 + q + 1).factorization P.p ≤ r ∧
      ((q ^ 2 + q + 1).factorization P.p = r → q ∣ Q ^ 2 + Q + 1)) ∧
    (S_sv1.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = r)).card ≤ 1 := by
  classical
  intro r Q S_sv1
  have hα_eq : P.α = 6 * r - 1 := by have := P.hα4; rcases hB.hk3 with ⟨t, ht⟩; dsimp only [r]; omega
  have hr3 : 3 ≤ r := by have := hB.hα17; omega
  have hQ_ge : 13 ^ 3 ≤ Q := le_trans (Nat.pow_le_pow_left hB.hp13 3) (Nat.pow_le_pow_right P.hp_prime.pos hr3)
  have hcap : ∀ q ∈ S_sv1, (q ^ 2 + q + 1).factorization P.p ≤ r ∧
      ((q ^ 2 + q + 1).factorization P.p = r → q ∣ Q ^ 2 + Q + 1) := fun q hq ↦ by
    have hqE := (Finset.mem_filter.mp hq).1
    have he1 := (Finset.mem_filter.mp hq).2.1
    have hq_sv := (Finset.mem_filter.mp hq).2.2
    obtain ⟨hqp, hqo, hq3⟩ := odd_prime_of_mem_m_lbtcg hodd P (Finset.mem_filter.mp hqE).1
    have hhalv := lock_b_general_alpha_vieta_val_cap_halving_96 K hABC hodd hperf P hB q hqE he1 hq_sv
    have hq_f4 : q ∣ σ 1 (P.p ^ (r - 1)) * ((Q + 1) / 2) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by
      rw [← sv2_four_split_lbtcg P (by omega) hB.hk3, sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v
    have hrecQ := odd_div_half_add_one_and_sub_one_phi3_reciprocity Q q
      ((P.hp_prime.odd_of_ne_two (by have := hB.hp13; omega)).pow) (by omega) hqo hq3
    have hQ4d := sigma_dvd_pow_sub_one_div_four_lbtcg P.hp_prime P.hp4 (by omega : 1 ≤ r)
    have hlt_r : q ∣ σ 1 (P.p ^ (r - 1)) ∨ q ∣ (Q + 1) / 2 ∨ q ∣ Q ^ 2 - Q + 1 →
        (q ^ 2 + q + 1).factorization P.p ≤ r - 1 := by
      rintro (hqσ | hq0 | hq1)
      · by_contra hgt
        exact not_lt_of_ge hn350 (n_lt_K_of_p_pow_lt_lbtcg K hABC P hB.hm_lt (by omega) (by omega)
          (nagell_ljunggren_r_abc_96_lbtcg K hABC P.hp_prime hqp hq3 hr3
            ((hrecQ.2 hQ4d.1 (dvd_trans hqσ hQ4d.2)).mp
              ((P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)))))
      · by_contra hgt
        exact hrecQ.1 hq0 ((P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
      · exact (hhalv.2 hq1).elim id fun habc ↦
          absurd (n_lt_K_of_p_pow_lt_lbtcg K hABC P hB.hm_lt (by omega) (by omega) habc) (not_lt_of_ge hn350)
    rcases hqp.dvd_mul.mp hq_f4 with h123 | hq2
    · have hle := hlt_r ((hqp.dvd_mul.mp h123).elim
        (fun h12 ↦ (hqp.dvd_mul.mp h12).elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr))
      exact ⟨by omega, fun h ↦ absurd h (by omega)⟩
    · exact ⟨hhalv.1 hq2, fun _ ↦ hq2⟩
  refine ⟨hcap, ?_⟩
  set H := S_sv1.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = r)
  by_contra hgt
  obtain ⟨q₁, h1, q₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
  have hvieta : ∀ q ∈ H, q.Prime ∧ q ≠ 3 ∧
      (Q : ℤ) ^ 2 + (q : ℤ) ^ 2 + (Q : ℤ) + (q : ℤ) + 1 = 5 * (Q : ℤ) * (q : ℤ) := fun q hq ↦ by
    have hq1 := (Finset.mem_filter.mp hq).1
    have hvr := (Finset.mem_filter.mp hq).2
    have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hQ_dvd : Q ∣ q ^ 2 + q + 1 :=
      (P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have hcop : Nat.Coprime Q q := (P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦
      P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
        (dvd_trans h (Nat.dvd_of_mem_primeFactors hqm)))).pow_left r
    exact ⟨hqp, by rintro rfl; have := Nat.le_of_dvd (by decide) hQ_dvd; omega,
      by exact_mod_cast ((reciprocal_phi3_vieta_jumping_pure_nat (by omega) hqp.one_le hcop hQ_dvd).1
        ((hcap q hq1).2 hvr)).1⟩
  obtain ⟨hq₁p, hne3₁, hfa⟩ := hvieta q₁ h1
  obtain ⟨hq₂p, hne3₂, hfb⟩ := hvieta q₂ h2
  have hsumZ : (q₁ : ℤ) + (q₂ : ℤ) = 5 * (Q : ℤ) - 1 :=
    (mul_eq_zero.mp (show ((q₁ : ℤ) - (q₂ : ℤ)) * ((q₁ : ℤ) + (q₂ : ℤ) - (5 * (Q : ℤ) - 1)) = 0 by
      linear_combination hfa - hfb)).elim (fun h ↦ absurd (by omega) hne) (fun h ↦ by linarith)
  have hprod : q₁ * q₂ = Q ^ 2 + Q + 1 := by
    exact_mod_cast (show (q₁ : ℤ) * (q₂ : ℤ) = (Q : ℤ) ^ 2 + (Q : ℤ) + 1 by
      linear_combination -hfa + (q₁ : ℤ) * hsumZ)
  have h3_dvd : 3 ∣ q₁ * q₂ := by
    have hQ3 : Q % 3 = 1 := by
      dsimp only [Q]; rw [Nat.pow_mod, show P.p % 3 = 1 by have := hB.hp_mod12_dom.1; omega, one_pow]; rfl
    obtain ⟨m, hm⟩ : ∃ m, Q = 3 * m + 1 := ⟨Q / 3, by omega⟩
    exact hprod.symm ▸ ⟨3 * m ^ 2 + 3 * m + 1, by rw [hm]; ring⟩
  exact (Nat.prime_three.dvd_mul.mp h3_dvd).elim
    (fun h ↦ hne3₁ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₁p).mp h).symm)
    (fun h ↦ hne3₂ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₂p).mp h).symm)

private theorem single_half_telescoping_lt_10r_lbtcg {a b R S n : ℕ}
    (hodd : Odd n) (P : OddPerfectParams n) (hB : ResLockBAlphaGe17 a b R S n P)
    (T : Finset ℕ) (hT_sub : T ⊆ (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v))
    (hT_ne : T.Nonempty)
    (hcap : ∀ q ∈ T, (q ^ 2 + q + 1).factorization P.p ≤ (P.α + 1) / 6 ∧
      ((q ^ 2 + q + 1).factorization P.p = (P.α + 1) / 6 → q ∣ (P.p ^ ((P.α + 1) / 6)) ^ 2 + P.p ^ ((P.α + 1) / 6) + 1))
    (hH1 : (T.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = (P.α + 1) / 6)).card ≤ 1) :
    let k := (P.α + 1) / 2; let r := (P.α + 1) / 6
    ((∀ q ∈ T, q ∣ σ 1 (P.p ^ (k - 1))) → 4 ≤ T.card → 2 * eulerPreimagesValSum P T < 10 * r - 5) ∧
    ((∀ q ∈ T, q ∣ (P.p ^ k + 1) / 2) → 3 ≤ T.card → 2 * eulerPreimagesValSum P T < 10 * r - 5) := by
  classical
  intro k r
  set v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
  have hp5 := p_ge_five_lbtcg P
  have hα_eq : P.α = 6 * r - 1 := by have := P.hα4; rcases hB.hk3 with ⟨t, ht⟩; dsimp only [r]; omega
  have hr3 : 3 ≤ r := by have := hB.hα17; omega
  have hk_eq : k = 3 * r := by have := P.hα4; rcases hB.hk3 with ⟨t, ht⟩; dsimp only [k, r]; omega
  have hT_sub_m : T ⊆ P.m.primeFactors := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hT_sub hq)).1).1
  have hodd_T : ∀ q ∈ T, Odd q := fun q hq ↦ (odd_prime_of_mem_m_lbtcg hodd P (hT_sub_m hq)).2.1
  have hval_T : ∀ q ∈ T, 1 ≤ v q := fun q hq ↦ by
    have hqE := (Finset.mem_filter.mp (hT_sub hq)).1
    have he1 := (Finset.mem_filter.mp (hT_sub hq)).2.1
    have hqp := Nat.prime_of_mem_primeFactors (hT_sub_m hq)
    have hdvd := (Finset.mem_filter.mp hqE).2
    rw [he1, mul_one, sigma_sq_eq_phi3_lbtcg hqp] at hdvd
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  have hVT_eq : ∑ q ∈ T, v q = eulerPreimagesValSum P T := by
    unfold eulerPreimagesValSum
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have he1 := (Finset.mem_filter.mp (hT_sub hq)).2.1
    rw [he1, mul_one, sigma_sq_eq_phi3_lbtcg (Nat.prime_of_mem_primeFactors (hT_sub_m hq))]
  set m_lo := (phi3BranchLo P.p T).sup v
  set m_hi := (phi3BranchHi P.p T).sup v
  set Q_T := ∏ q ∈ T, q
  have htel : 4 ^ T.card * P.p ^ (2 * eulerPreimagesValSum P T + 1) <
      64 * Q_T ^ 2 * P.p ^ (2 * (m_lo + m_hi)) := by
    have ht := two_branch_telescoping_factorial_bound P.hp_prime hp5 T hT_ne hodd_T hval_T
    dsimp only at ht
    rw [hVT_eq] at ht
    have hfac1 : 1 ≤ ∏ t ∈ T.image v, (((T.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4 :=
      Finset.one_le_prod fun _ _ ↦ pow_pos (Nat.factorial_pos _) 4
    calc 4 ^ T.card * P.p ^ (2 * eulerPreimagesValSum P T + 1)
        ≤ 4 ^ T.card * (∏ t ∈ T.image v, (((T.filter (fun q ↦ v q = t)).card - 2) / 2).factorial ^ 4) *
            P.p ^ (2 * eulerPreimagesValSum P T + 1) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by simpa only [one_mul] using Nat.mul_le_mul_right _ hfac1)
      _ < 64 * Q_T ^ 2 * P.p ^ (2 * (m_lo + m_hi)) := ht
  constructor
  · intro hall hcard4
    have hlo_le : m_lo ≤ r := Finset.sup_le fun q hq ↦ (hcap q (Finset.mem_filter.mp hq).1).1
    have hhi_le : m_hi ≤ r := Finset.sup_le fun q hq ↦ (hcap q (Finset.mem_filter.mp hq).1).1
    have hsum_m : m_lo + m_hi ≤ 2 * r - 1 := by
      by_contra hgt
      have hlo_eq : m_lo = r := by omega
      have hhi_eq : m_hi = r := by omega
      have hlo_ne : (phi3BranchLo P.p T).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have : m_lo = 0 := by dsimp only [m_lo]; rw [he]; rfl
        omega
      have hhi_ne : (phi3BranchHi P.p T).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have : m_hi = 0 := by dsimp only [m_hi]; rw [he]; rfl
        omega
      obtain ⟨q₁, hq₁, hv₁⟩ := Finset.exists_mem_eq_sup (phi3BranchLo P.p T) hlo_ne v
      obtain ⟨q₂, hq₂, hv₂⟩ := Finset.exists_mem_eq_sup (phi3BranchHi P.p T) hhi_ne v
      have hne12 : q₁ ≠ q₂ := fun heq ↦ by
        have h1 := (Finset.mem_filter.mp hq₁).2
        have h2 := (Finset.mem_filter.mp hq₂).2
        rw [heq] at h1; omega
      have h1lt : 1 < (T.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = (P.α + 1) / 6)).card :=
        Finset.one_lt_card.mpr ⟨q₁, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₁).1, hv₁.symm.trans hlo_eq⟩,
          q₂, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₂).1, hv₂.symm.trans hhi_eq⟩, hne12⟩
      omega
    have hQT_dvd : Q_T ∣ σ 1 (P.p ^ (k - 1)) := prod_primes_dvd_of_dvd_lbtcg T
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (hT_sub_m hq)) hall
    have hσ_pos : 0 < σ 1 (P.p ^ (k - 1)) := by
      rw [sigma_one_prime_pow P.hp_prime]
      exact Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hg := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    rw [show k - 1 + 1 = k by omega] at hg
    have hQT_lt : (P.p - 1) * Q_T < P.p ^ k := by
      have hle : Q_T ≤ σ 1 (P.p ^ (k - 1)) := Nat.le_of_dvd hσ_pos hQT_dvd
      have := Nat.mul_le_mul_left (P.p - 1) hle; omega
    have hQT_sq : (P.p - 1) ^ 2 * Q_T ^ 2 < P.p ^ (P.α + 1) := by
      have hsq := Nat.pow_lt_pow_left hQT_lt (by decide : 2 ≠ 0)
      rw [mul_pow, ← pow_mul, show k * 2 = P.α + 1 by omega] at hsq; exact hsq
    have h64p2 : 64 * P.p ^ 2 < (P.p - 1) ^ 2 * 4 ^ T.card := by
      have hp2_lt : P.p ^ 2 < 2 * (P.p - 1) ^ 2 := by have := hB.hp13; zify [show 1 ≤ P.p by omega]; nlinarith
      have h4_ge : 256 ≤ 4 ^ T.card := le_trans (by decide : 256 ≤ 4 ^ 4) (Nat.pow_le_pow_right (by decide) hcard4)
      calc 64 * P.p ^ 2 < 64 * (2 * (P.p - 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hp2_lt (by decide)
        _ = (P.p - 1) ^ 2 * 128 := by ring
        _ ≤ (P.p - 1) ^ 2 * 4 ^ T.card := Nat.mul_le_mul_left _ (by omega)
    have hpow_lt : P.p ^ (2 * eulerPreimagesValSum P T + 3) < P.p ^ (P.α + 1 + 2 * (m_lo + m_hi)) := by
      refine Nat.lt_of_mul_lt_mul_left (a := 64) ?_
      calc 64 * P.p ^ (2 * eulerPreimagesValSum P T + 3)
          = (64 * P.p ^ 2) * P.p ^ (2 * eulerPreimagesValSum P T + 1) := by
              rw [show 2 * eulerPreimagesValSum P T + 3 = 2 + (2 * eulerPreimagesValSum P T + 1) by ring,
                pow_add]; ring
        _ < ((P.p - 1) ^ 2 * 4 ^ T.card) * P.p ^ (2 * eulerPreimagesValSum P T + 1) :=
            Nat.mul_lt_mul_of_pos_right h64p2 (pow_pos P.hp_prime.pos _)
        _ = (P.p - 1) ^ 2 * (4 ^ T.card * P.p ^ (2 * eulerPreimagesValSum P T + 1)) := by ring
        _ < (P.p - 1) ^ 2 * (64 * Q_T ^ 2 * P.p ^ (2 * (m_lo + m_hi))) :=
            Nat.mul_lt_mul_of_pos_left htel (pow_pos (by omega) 2)
        _ = 64 * ((P.p - 1) ^ 2 * Q_T ^ 2) * P.p ^ (2 * (m_lo + m_hi)) := by ring
        _ < 64 * P.p ^ (P.α + 1) * P.p ^ (2 * (m_lo + m_hi)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hQT_sq (by decide)) (pow_pos P.hp_prime.pos _)
        _ = 64 * P.p ^ (P.α + 1 + 2 * (m_lo + m_hi)) := by rw [mul_assoc, ← pow_add]
    have hexp := (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hpow_lt
    omega
  · intro hall hcard3
    have hvr_lt : ∀ q ∈ T, v q ≤ r - 1 := fun q hq ↦ by
      have hle : v q ≤ r := (hcap q hq).1
      by_contra hgt
      have hveq : v q = r := by omega
      have hq_plus := (hcap q hq).2 hveq
      set Q := P.p ^ r
      have hQ1 : 1 ≤ Q := Nat.one_le_pow r P.p P.hp_prime.one_le
      have hq_minus1 : q ∣ P.p ^ k - 1 := by
        have hid : P.p ^ k - 1 = (Q - 1) * (Q ^ 2 + Q + 1) := by
          have hpk : P.p ^ k = Q ^ 3 := by dsimp only [Q]; rw [← pow_mul, hk_eq, mul_comm]
          rw [hpk]; zify [hQ1, Nat.one_le_pow 3 Q hQ1]; ring
        rw [hid]; exact dvd_mul_of_dvd_right hq_plus _
      have hq_plus1 : q ∣ P.p ^ k + 1 := by
        have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := by
          obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega
        exact h2pk ▸ dvd_mul_of_dvd_right (hall q hq) 2
      have hq2 : q ∣ 2 := (show (P.p ^ k + 1) - (P.p ^ k - 1) = 2 by
        have := Nat.one_le_pow k P.p P.hp_prime.one_le; omega) ▸ Nat.dvd_sub hq_plus1 hq_minus1
      have hq3 := (odd_prime_of_mem_m_lbtcg hodd P (hT_sub_m hq)).2.2
      have := Nat.le_of_dvd (by decide) hq2; omega
    have hlo_le : m_lo ≤ r - 1 := Finset.sup_le fun q hq ↦ hvr_lt q (Finset.mem_filter.mp hq).1
    have hhi_le : m_hi ≤ r - 1 := Finset.sup_le fun q hq ↦ hvr_lt q (Finset.mem_filter.mp hq).1
    have hQT_dvd : Q_T ∣ (P.p ^ k + 1) / 2 := prod_primes_dvd_of_dvd_lbtcg T
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (hT_sub_m hq)) hall
    have hpk5 : 5 ≤ P.p ^ k := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
    have hQT_le : 2 * Q_T ≤ P.p ^ k + 1 := by
      have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := by
        obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega
      have hle := Nat.le_of_dvd (by omega) hQT_dvd; omega
    have h2QT_sq : 2 * Q_T ^ 2 < P.p ^ (P.α + 1) := by
      have h4sq : 4 * Q_T ^ 2 ≤ (P.p ^ k + 1) ^ 2 := by
        have := Nat.pow_le_pow_left hQT_le 2
        simpa only [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] using this
      have hsq_lt : (P.p ^ k + 1) ^ 2 < 2 * P.p ^ (P.α + 1) := by
        have h2k : P.p ^ (P.α + 1) = (P.p ^ k) ^ 2 := by rw [← pow_mul, show k * 2 = P.α + 1 by omega]
        rw [h2k]; nlinarith only [hpk5]
      omega
    have h32_le : 32 ≤ 4 ^ T.card := le_trans (by decide : 32 ≤ 4 ^ 3) (Nat.pow_le_pow_right (by decide) hcard3)
    have hpow_lt : P.p ^ (2 * eulerPreimagesValSum P T + 1) < P.p ^ (P.α + 1 + 2 * (m_lo + m_hi)) := by
      refine Nat.lt_of_mul_lt_mul_left (a := 32) ?_
      calc 32 * P.p ^ (2 * eulerPreimagesValSum P T + 1)
          ≤ 4 ^ T.card * P.p ^ (2 * eulerPreimagesValSum P T + 1) := Nat.mul_le_mul_right _ h32_le
        _ < 64 * Q_T ^ 2 * P.p ^ (2 * (m_lo + m_hi)) := htel
        _ = 32 * (2 * Q_T ^ 2) * P.p ^ (2 * (m_lo + m_hi)) := by ring
        _ < 32 * P.p ^ (P.α + 1) * P.p ^ (2 * (m_lo + m_hi)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h2QT_sq (by decide)) (pow_pos P.hp_prime.pos _)
        _ = 32 * P.p ^ (P.α + 1 + 2 * (m_lo + m_hi)) := by rw [mul_assoc, ← pow_add]
    have hexp := (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hpow_lt
    omega

private theorem euler_B_bound_1152_lbtcg (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n : ℕ}
    (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) (hn1152 : K (1 / 96) ^ 1152 ≤ (n : ℝ)) :
    let S_sv1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v)
    let S_u1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ ¬ (q ∣ P.s * P.v))
    let S_ge2 := (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)
    eulerPreimagesValSum P S_sv1 + eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2 = P.α ∧
    97 * (2 * eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2) < 5 * P.α + 392 := by
  classical
  intro S_sv1 S_u1 S_ge2
  set B := 2 * eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2
  have hm_pos := m_pos_lbtcg P
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hd_1u : Disjoint S_sv1 S_u1 := Finset.disjoint_left.mpr fun q h1 h2 ↦
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hd_12 : Disjoint S_sv1 S_ge2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  have hd_u2 : Disjoint S_u1 S_ge2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  have hpart : S_sv1 ∪ (S_u1 ∪ S_ge2) = eulerPreimages P := by
    ext q; simp only [S_sv1, S_u1, S_ge2, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hq ↦ ?_⟩
    have hqm := (Finset.mem_filter.mp hq).1
    have he1 := ((Nat.prime_of_mem_primeFactors hqm).dvd_iff_one_le_factorization hm_pos.ne').mp
      (Nat.dvd_of_mem_primeFactors hqm)
    by_cases h2 : 2 ≤ P.m.factorization q
    · exact Or.inr (Or.inr ⟨hq, h2⟩)
    · by_cases hsv : q ∣ P.s * P.v <;> [exact Or.inl ⟨hq, by omega, hsv⟩; exact Or.inr (Or.inl ⟨hq, by omega, hsv⟩)]
  have hval_sum : eulerPreimagesValSum P S_sv1 + eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2 = P.α := by
    unfold eulerPreimagesValSum
    rw [← (eulerPreimages_sum_factorization_and_card_bounds P).1, ← hpart,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd_1u, hd_12⟩), Finset.sum_union hd_u2]; ring
  set W := P.u * Nat.gcd P.s P.v * (P.v / radical P.v)
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkm_pos := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have hkv_pos := Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
  have hg_pos := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hW_lt : W < 2 * eulerVsq P := by
    have hp_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
      rw [← P.hsigma_p, sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
      have := Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr hα1⟩; omega
    have hu_lt : P.u < 2 * P.v := Nat.lt_of_mul_lt_mul_left (a := P.s * P.v) (by
      rw [show (P.s * P.v) * P.u = P.m by dsimp only [OddPerfectParams.m]; ring,
        show (P.s * P.v) * (2 * P.v) = 2 * P.s * P.v ^ 2 by ring]
      exact lt_trans hm_lt hp_lt)
    unfold eulerVsq
    exact (show 2 * (P.v * Nat.gcd P.s P.v * (P.v / radical P.v)) =
      (2 * P.v) * Nat.gcd P.s P.v * (P.v / radical P.v) by ring) ▸
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hu_lt hg_pos) hkv_pos
  have hprod_pow_dvd : ∀ (U : Finset ℕ) (f : ℕ → ℕ),
      (∀ q ∈ U, q.Prime) → (∀ q ∈ U, q ^ f q ∣ W) → (∏ q ∈ U, q ^ f q) ∣ W := by
    intro U f
    induction U using Finset.induction_on with
    | empty => intro _ _; simp only [Finset.prod_empty, one_dvd]
    | insert a s ha ih =>
      intro hpr hdvd
      rw [Finset.prod_insert ha]
      exact (Nat.Coprime.prod_right fun q hq ↦
        ((Nat.coprime_primes (hpr a (Finset.mem_insert_self a s))
          (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)).pow _ _).mul_dvd_of_dvd_of_dvd
        (hdvd a (Finset.mem_insert_self a s))
        (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)) (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))
  have hprod_le_W : (∏ q ∈ S_u1, q) * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ≤ W := by
    let f : ℕ → ℕ := fun q ↦ if q ∈ S_u1 then 1 else P.m.factorization q - 1
    rw [Finset.prod_congr rfl fun q hq ↦ (by simp only [f, hq, ↓reduceIte, pow_one] : q = q ^ f q),
      Finset.prod_congr rfl fun q hq ↦ (by simp only [f, Finset.disjoint_right.mp hd_u2 hq, ↓reduceIte] :
        q ^ (P.m.factorization q - 1) = q ^ f q), ← Finset.prod_union hd_u2]
    refine Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos P.hu_pos hg_pos) hkv_pos)
      (hprod_pow_dvd (S_u1 ∪ S_ge2) f
        (fun q hq ↦ (Finset.mem_union.mp hq).elim
          (fun h ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
          (fun h ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1))
        fun q hq ↦ (Finset.mem_union.mp hq).elim
          (fun h ↦ by
            simp only [f, h, ↓reduceIte, pow_one]
            have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
            exact dvd_trans (((Nat.prime_of_mem_primeFactors hqm).dvd_mul.mp
              ((show P.m = (P.s * P.v) * P.u by dsimp only [OddPerfectParams.m]; ring) ▸
                Nat.dvd_of_mem_primeFactors hqm)).resolve_left (Finset.mem_filter.mp h).2.2)
              ⟨Nat.gcd P.s P.v * (P.v / radical P.v), by dsimp only [W]; ring⟩)
          (fun h ↦ by
            simp only [f, Finset.disjoint_right.mp hd_u2 h, ↓reduceIte]
            have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
            have hrf : (radical P.m).factorization q = 1 := by
              unfold radical
              rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero,
                Finset.sum_congr rfl fun r hr ↦ by rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply],
                Finset.sum_ite_eq]
              simp only [hqm, ↓reduceIte]
            have hfac : (radical P.m).factorization q + (P.m / radical P.m).factorization q = P.m.factorization q := by
              rw [← add_apply, ← Nat.factorization_mul hrad_m.2.ne' hkm_pos.ne', Nat.mul_div_cancel' hrad_m.1]
            exact dvd_trans ((Nat.prime_of_mem_primeFactors hqm).pow_dvd_iff_le_factorization hkm_pos.ne' |>.mpr
              (by omega)) (radical_quotient_m_dvd_u_gcd_Kv P).1))
  have hSu1_sub : S_u1 ⊆ P.m.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSge2_sub : S_ge2 ⊆ P.m.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hm_u : P.p ^ (2 * eulerPreimagesValSum P S_u1) < 4 * (∏ q ∈ S_u1, q) ^ 4 := by
    have h1 := (eulerPreimages_product_miracle_pure_nat P S_u1 hSu1_sub).2
    rw [Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.1, pow_one]] at h1
    have h2 := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_comm _ 2, mul_pow, ← pow_mul] at h2; simpa using h2
  have hm_2 : P.p ^ eulerPreimagesValSum P S_ge2 < 2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4 :=
    lt_of_lt_of_le (eulerPreimages_product_miracle_pure_nat P S_ge2 hSge2_sub).2
      (Nat.mul_le_mul_left 2 (by
        rw [← Finset.prod_pow, ← Finset.prod_pow]
        refine Finset.prod_le_prod fun q hq ↦ ?_
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hSge2_sub hq)).pos
          (by have := (Finset.mem_filter.mp hq).2; omega)))
  have hpB : P.p ^ B < (4 * eulerVsq P) ^ 4 := calc
    P.p ^ B < (4 * (∏ q ∈ S_u1, q) ^ 4) * (2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4) := by
        rw [pow_add]; exact Nat.mul_lt_mul'' hm_u hm_2
    _ < 8 * (2 * eulerVsq P) ^ 4 := by
        rw [show (4 * (∏ q ∈ S_u1, q) ^ 4) * (2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4) =
          8 * ((∏ q ∈ S_u1, q) * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1))) ^ 4 by ring]
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (lt_of_le_of_lt hprod_le_W hW_lt) (by decide)) (by decide)
    _ ≤ (4 * eulerVsq P) ^ 4 := by ring_nf; omega
  refine ⟨hval_sum, ?_⟩
  by_contra hge; push Not at hge
  have hp97 : (P.p : ℝ) ^ (97 * B) < K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := calc
    (P.p : ℝ) ^ (97 * B) = ((P.p : ℝ) ^ B) ^ 97 := by rw [← pow_mul, mul_comm]
    _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ 97 := pow_lt_pow_left₀ (by exact_mod_cast hpB) (by positivity) (by decide)
    _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm 4 97]
    _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (96 + P.α + 2)) ^ 4 := pow_lt_pow_left₀
        (by simpa only [Nat.cast_ofNat] using euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide))
        (by positivity) (by decide)
    _ = K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  exact not_lt_of_ge hn1152 (n_lt_K_of_p_pow_lt_lbtcg K hABC P hm_lt
    (D := 97 * B - (4 * P.α + 392)) (E := 384) (by omega) (by omega)
    (lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (4 * P.α + 392))
      (by rwa [← pow_add, Nat.sub_add_cancel (by omega)]) (by positivity)))

/-- **Block 3 — Thm 3.3 (Both Half-Factors Nonempty in `ResLockBAlphaGe17`, 0-`Poly`)**:
Using Block 1 two-branch telescoping on the two half-factors `σ 1 (P.p ^ (k - 1))` and
`(P.p ^ k + 1) / 2` (`k = (P.α + 1) / 2`):
1. On `S_sv1` (all `17 ≤ P.α`, `K (1 / 96) ^ 1152 ≤ n`): BOTH half-factors carry positive valuation;
2. On `S_1^s = eulerPreimagesSqfreeS P` (`89 ≤ P.α`, `K (1 / 96) ^ 350 ≤ n`): BOTH `S_A` and `S_B`
   carry positive valuation (`1 ≤ V_A ∧ 1 ≤ V_B`). -/
theorem resLockBAlphaGe17_both_half_factors_nonempty (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) {a b R S n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hB : ResLockBAlphaGe17 a b R S n P) :
    let k := (P.α + 1) / 2
    let S_sv1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v)
    let S_sv1_A := S_sv1.filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1)))
    let S_sv1_B := S_sv1.filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2)
    let S_A := (eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1)))
    let S_B := (eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2)
    (K (1 / 96) ^ 1152 ≤ (n : ℝ) →
      1 ≤ eulerPreimagesValSum P S_sv1_A ∧ 1 ≤ eulerPreimagesValSum P S_sv1_B) ∧
    (89 ≤ P.α → K (1 / 96) ^ 350 ≤ (n : ℝ) →
      1 ≤ eulerPreimagesValSum P S_A ∧ 1 ≤ eulerPreimagesValSum P S_B) := by
  classical
  intro k S_sv1 S_sv1_A S_sv1_B S_A S_B
  set r := (P.α + 1) / 6
  have hα_eq : P.α = 6 * r - 1 := by have := P.hα4; rcases hB.hk3 with ⟨t, ht⟩; dsimp only [r]; omega
  have hr3 : 3 ≤ r := by have := hB.hα17; omega
  have hK1 : 1 < K (1 / 96) := by linarith [ten_lt_K_96_lbtcg K hABC]
  have hsplit_any : ∀ (T : Finset ℕ), T ⊆ S_sv1 → K (1 / 96) ^ 350 ≤ (n : ℝ) →
      10 * r - 5 ≤ 2 * eulerPreimagesValSum P T →
      1 ≤ eulerPreimagesValSum P (T.filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1)))) ∧
      1 ≤ eulerPreimagesValSum P (T.filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2)) := by
    intro T hT hn350 hV_ge
    obtain ⟨hcap_all, hH1_all⟩ := resLockBAlphaGe17_sv1_cap_and_H_le1_lbtcg K hABC hodd hperf P hB hn350
    have hT_sub_m : T ⊆ P.m.primeFactors := fun q hq ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hT hq)).1).1
    have hVT_le : eulerPreimagesValSum P T ≤ T.card * r := by
      unfold eulerPreimagesValSum
      calc ∑ q ∈ T, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
          ≤ ∑ _q ∈ T, r := Finset.sum_le_sum fun q hq ↦ by
              have he1 := (Finset.mem_filter.mp (hT hq)).2.1
              rw [he1, mul_one, sigma_sq_eq_phi3_lbtcg (Nat.prime_of_mem_primeFactors (hT_sub_m hq))]
              exact (hcap_all q (hT hq)).1
        _ = T.card * r := by simp only [Finset.sum_const, smul_eq_mul]
    have hcard4 : 4 ≤ T.card := by
      have h10 : 10 * r ≤ 2 * eulerPreimagesValSum P T + 5 := by omega
      nlinarith
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hH1_T : (T.filter (fun q ↦ (q ^ 2 + q + 1).factorization P.p = r)).card ≤ 1 :=
      le_trans (Finset.card_le_card fun q hq ↦ by
        have := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨hT this.1, this.2⟩) hH1_all
    have htel := single_half_telescoping_lt_10r_lbtcg hodd P hB T hT hT_ne
      (fun q hq ↦ hcap_all q (hT hq)) hH1_T
    have hq_mem_either : ∀ q ∈ T, q ∣ σ 1 (P.p ^ (k - 1)) ∨ q ∣ (P.p ^ k + 1) / 2 := fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors (hT_sub_m hq)
      have hq_sv := (Finset.mem_filter.mp (hT hq)).2.2
      exact hqp.dvd_mul.mp ((sv2_half_split_lbtcg P (by have := hB.hα17; omega)).1 ▸
        by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v)
    have hv_ge1 : ∀ q ∈ T, 1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := fun q hq ↦ by
      have hqE := (Finset.mem_filter.mp (hT hq)).1
      have hqp := Nat.prime_of_mem_primeFactors (hT_sub_m hq)
      have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) := by
        rw [sigma_one_prime_pow hqp]
        exact Finset.sum_pos (fun j _ ↦ pow_pos hqp.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      exact (P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp (Finset.mem_filter.mp hqE).2
    constructor
    · by_contra h0
      have hallB : ∀ q ∈ T, q ∣ (P.p ^ k + 1) / 2 := fun q hq ↦ by
        rcases hq_mem_either q hq with hA | hB'
        · exfalso
          have hmemA : q ∈ T.filter (fun x ↦ x ∣ σ 1 (P.p ^ (k - 1))) := Finset.mem_filter.mpr ⟨hq, hA⟩
          have hle : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤
              eulerPreimagesValSum P (T.filter (fun x ↦ x ∣ σ 1 (P.p ^ (k - 1)))) := by
            unfold eulerPreimagesValSum
            exact Finset.single_le_sum (f := fun x ↦ (σ 1 (x ^ (2 * P.m.factorization x))).factorization P.p)
              (fun _ _ ↦ Nat.zero_le _) hmemA
          have := hv_ge1 q hq; omega
        · exact hB'
      have := htel.2 hallB (by omega); omega
    · by_contra h0
      have hallA : ∀ q ∈ T, q ∣ σ 1 (P.p ^ (k - 1)) := fun q hq ↦ by
        rcases hq_mem_either q hq with hA | hB'
        · exact hA
        · exfalso
          have hmemB : q ∈ T.filter (fun x ↦ x ∣ (P.p ^ k + 1) / 2) := Finset.mem_filter.mpr ⟨hq, hB'⟩
          have hle : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤
              eulerPreimagesValSum P (T.filter (fun x ↦ x ∣ (P.p ^ k + 1) / 2)) := by
            unfold eulerPreimagesValSum
            exact Finset.single_le_sum (f := fun x ↦ (σ 1 (x ^ (2 * P.m.factorization x))).factorization P.p)
              (fun _ _ ↦ Nat.zero_le _) hmemB
          have := hv_ge1 q hq; omega
      have := htel.1 hallA hcard4; omega
  constructor
  · intro hn1152
    have hn350 : K (1 / 96) ^ 350 ≤ (n : ℝ) :=
      le_trans (pow_le_pow_right₀ hK1.le (by decide : 350 ≤ 1152)) hn1152
    obtain ⟨hsum, hB_lt⟩ := euler_B_bound_1152_lbtcg K hABC P hB.hm_lt hn1152
    change eulerPreimagesValSum P S_sv1 + _ + _ = P.α at hsum
    have hV_ge : 10 * r - 5 ≤ 2 * eulerPreimagesValSum P S_sv1 := by
      rcases (by have := P.hα4; omega : r = 3 ∨ 5 ≤ r) with hr3' | hr5
      · omega
      · omega
    exact hsplit_any S_sv1 (Finset.Subset.refl _) hn350 hV_ge
  · intro hα89 hn350
    have hS1_sub : eulerPreimagesSqfreeS P ⊆ S_sv1 := fun q hq ↦ by
      have hqS := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqS.1, hqS.2.2, dvd_mul_of_dvd_left hqS.2.1 P.v⟩
    have hdom := hB.hp_mod12_dom.2.2.2.2.2.1
    have hV_ge : 10 * r - 5 ≤ 2 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by omega
    exact hsplit_any (eulerPreimagesSqfreeS P) hS1_sub hn350 hV_ge

/-! ### Block 4 — Fixed-`k` `JointRadicalBoundStmt` Bounds (`k = 2, 3`, Independent of `|S_p|`) -/

private theorem sigma_prime_pow_dvd_sigma_m_sq_lbtcg {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm_pos := m_pos_lbtcg P
  have hm_self : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
    rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm_pos.ne'
  have hm2 : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
    conv_lhs => rw [← hm_self, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq, hm2]
  have hmul : ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime) →
      σ 1 (∏ r ∈ S, r ^ (2 * P.m.factorization r)) = ∏ r ∈ S, σ 1 (r ^ (2 * P.m.factorization r)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ArithmeticFunction.isMultiplicative_sigma.map_one
    | insert a s ha ih =>
      intro hpr
      have hcop : Nat.Coprime (a ^ (2 * P.m.factorization a)) (∏ r ∈ s, r ^ (2 * P.m.factorization r)) :=
        Nat.Coprime.prod_right fun r hr ↦
          ((Nat.coprime_primes (hpr a (Finset.mem_insert_self a s))
            (hpr r (Finset.mem_insert_of_mem hr))).mpr fun h ↦ ha (h ▸ hr)).pow _ _
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ih fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)]
  rw [hmul P.m.primeFactors fun r hr ↦ Nat.prime_of_mem_primeFactors hr]
  exact Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hq

/-- **Block 4 — Thm 4.1 (`k = 2` Euler × Single Prime `JRB`, Independent of `|S_p|`)**:
Applying `JointRadicalBoundStmt` at fixed `k = 2` to `(1, (p-1)σ(p^α), p^(α+1))` and
`(1, (q-1)σ(q^(2e)), q^(2e+1))`, with `60 * R_joint < P.p ^ 2 * q * P.m` (and `< P.p ^ (P.α + 2) * q`
under Lock B `P.m < P.p ^ P.α`). -/
theorem lockB_k2_euler_single_prime_jrb (hJ : JointRadicalBoundStmt) (η : ℝ) (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin 2) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : ℕ),
        q ∈ eulerPreimages P →
        let e := P.m.factorization q
        MvPolynomial.aeval
          (fun idx : Fin 2 ↦ match idx with
            | 0 => (1 : ℚ) / (P.p : ℚ) ^ (P.α + 1)
            | 1 => (1 : ℚ) / (q : ℚ) ^ (2 * e + 1)) Poly ≠ 0 →
        60 * ((P.p ^ (P.α + 1) : ℝ) * (q ^ (2 * e + 1) : ℝ)) ^ (1 - η) <
          C * (P.p : ℝ) ^ 2 * (q : ℝ) * (P.m : ℝ) ∧
        (P.m < P.p ^ P.α →
          60 * ((P.p ^ (P.α + 1) : ℝ) * (q ^ (2 * e + 1) : ℝ)) ^ (1 - η) <
            C * (P.p : ℝ) ^ (P.α + 2) * (q : ℝ)) := by
  obtain ⟨Poly, C, hPoly, hC, hbound⟩ := hJ 2 η hη
  refine ⟨Poly, C, hPoly, hC, ?_⟩
  intro n hodd hperf P q hq e hne_poly
  have hp5 := p_ge_five_lbtcg P
  have h2_halfp : 2 ∣ (P.p - 1) / 2 := by have := P.hp4; omega
  have hp1_eq : P.p - 1 = 2 * ((P.p - 1) / 2) := by have := P.hp4; omega
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  obtain ⟨hqp, hqo, hq3⟩ := odd_prime_of_mem_m_lbtcg hodd P hqm
  have hq1_eq : q - 1 = 2 * ((q - 1) / 2) := by obtain ⟨t, ht⟩ := hqo; omega
  have hσp_pos : 0 < σ 1 (P.p ^ P.α) := by
    rw [sigma_one_prime_pow P.hp_prime]
    exact Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hσq_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hqp]
    exact Finset.sum_pos (fun j _ ↦ pow_pos hqp.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let a : Fin 2 → ℕ := fun _ ↦ 1
  let b : Fin 2 → ℕ := fun idx ↦ match idx with
    | 0 => (P.p - 1) * σ 1 (P.p ^ P.α)
    | 1 => (q - 1) * σ 1 (q ^ (2 * e))
  let c : Fin 2 → ℕ := fun idx ↦ match idx with
    | 0 => P.p ^ (P.α + 1)
    | 1 => q ^ (2 * e + 1)
  have ha_pos : ∀ i, 0 < a i := fun _ ↦ Nat.zero_lt_one
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> [exact Nat.mul_pos (by omega) hσp_pos; exact Nat.mul_pos (by omega) hσq_pos]
  have habc : ∀ i, a i + b i = c i := fun i ↦ by
    fin_cases i
    · exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    · exact one_add_pred_mul_sigma_one_prime_pow hqp (2 * e)
  have hcop : ∀ i, Nat.Coprime (a i) (b i) := fun _ ↦ Nat.coprime_one_left _
  have hpt : (fun i : Fin 2 ↦ (a i : ℚ) / (c i : ℚ)) =
      (fun idx : Fin 2 ↦ match idx with
        | 0 => (1 : ℚ) / (P.p : ℚ) ^ (P.α + 1)
        | 1 => (1 : ℚ) / (q : ℚ) ^ (2 * e + 1)) := by
    funext i; fin_cases i <;> simp [a, c]
  have hJ_ineq := hbound a b c ha_pos hb_pos habc hcop (hpt ▸ hne_poly)
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hJ_ineq
  dsimp only [a, b, c] at hJ_ineq
  set R_joint := radical ((1 * ((P.p - 1) * σ 1 (P.p ^ P.α)) * P.p ^ (P.α + 1)) *
    (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)))
  set M := P.p * ((P.p - 1) / 2) * ((q - 1) / 2) * radical P.m
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self (m_pos_lbtcg P).ne').2
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega)) (by omega)) hrad_m_pos
  have hr_radm : ∀ {x : ℕ}, x.Prime → x ∣ P.m → x ∣ radical P.m := fun hx hxm ↦ by
    unfold radical
    exact Finset.dvd_prod_of_mem (fun t ↦ t) (Nat.mem_primeFactors.mpr ⟨hx, hxm, (m_pos_lbtcg P).ne'⟩)
  have hR_le_M : R_joint ≤ M := radical_le_of_primeFactors_dvd hM_pos fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul, one_mul] at hrd
    rcases hrp.dvd_mul.mp hrd with h0 | h1
    · rcases hrp.dvd_mul.mp h0 with h0b | h0c
      · rcases hrp.dvd_mul.mp h0b with hp1 | hσp
        · rw [hp1_eq] at hp1
          rcases hrp.dvd_mul.mp hp1 with h2 | hh
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2 h2_halfp) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _) _
        · rw [P.hsigma_p] at hσp
          rcases hrp.dvd_mul.mp hσp with h2s | hv2
          · rcases hrp.dvd_mul.mp h2s with h2 | hs
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2 h2_halfp) _) _) _
            · exact dvd_mul_of_dvd_right (hr_radm hrp (dvd_trans hs ⟨P.u * P.v, by dsimp [OddPerfectParams.m]; ring⟩)) _
          · exact dvd_mul_of_dvd_right (hr_radm hrp (dvd_trans (hrp.dvd_of_dvd_pow hv2)
              ⟨P.s * P.u, by dsimp [OddPerfectParams.m]; ring⟩)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow h0c) _) _) _
    · rcases hrp.dvd_mul.mp h1 with h1b | h1c
      · rcases hrp.dvd_mul.mp h1b with hq1 | hσq
        · rw [hq1_eq] at hq1
          rcases hrp.dvd_mul.mp hq1 with h2 | hh
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2 h2_halfp) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
        · rcases hrp.dvd_mul.mp (dvd_trans hσq (sigma_prime_pow_dvd_sigma_m_sq_lbtcg P hqm)) with hxp | hxd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hxp) _) _) _
          · have hd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            exact dvd_mul_of_dvd_right (hr_radm hrp (hrp.dvd_of_dvd_pow (dvd_trans hxd hd_m2))) _
      · exact dvd_mul_of_dvd_right (hr_radm hrp (dvd_trans (hrp.dvd_of_dvd_pow h1c) (Nat.dvd_of_mem_primeFactors hqm))) _
  have h60R : 60 * R_joint < P.p ^ 2 * q * P.m := by
    have h4M : 4 * M < P.p ^ 2 * q * radical P.m := by
      calc 4 * M = P.p * (2 * ((P.p - 1) / 2)) * (2 * ((q - 1) / 2)) * radical P.m := by dsimp only [M]; ring
        _ = P.p * (P.p - 1) * (q - 1) * radical P.m := by rw [← hp1_eq, ← hq1_eq]
        _ < P.p * P.p * q * radical P.m :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul''
              (Nat.mul_lt_mul_of_pos_left (by omega : P.p - 1 < P.p) P.hp_prime.pos) (by omega)) hrad_m_pos
        _ = P.p ^ 2 * q * radical P.m := by rw [sq]
    have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
    calc 60 * R_joint ≤ 15 * (4 * M) := by rw [show 60 * R_joint = 15 * (4 * R_joint) by ring]; exact Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left 4 hR_le_M)
      _ < 15 * (P.p ^ 2 * q * radical P.m) := Nat.mul_lt_mul_of_pos_left h4M (by decide)
      _ = P.p ^ 2 * q * (15 * radical P.m) := by ring
      _ ≤ P.p ^ 2 * q * P.m := Nat.mul_le_mul_left _ h15
  have hmain : 60 * ((P.p ^ (P.α + 1) : ℝ) * (q ^ (2 * e + 1) : ℝ)) ^ (1 - η) <
      C * (P.p : ℝ) ^ 2 * (q : ℝ) * (P.m : ℝ) := by
    have hJ' : ((P.p ^ (P.α + 1) : ℝ) * (q ^ (2 * e + 1) : ℝ)) ^ (1 - η) ≤ C * (R_joint : ℝ) := by
      simpa only [Nat.cast_pow] using hJ_ineq
    calc 60 * ((P.p ^ (P.α + 1) : ℝ) * (q ^ (2 * e + 1) : ℝ)) ^ (1 - η)
        ≤ 60 * (C * (R_joint : ℝ)) := mul_le_mul_of_nonneg_left hJ' (by norm_num)
      _ = C * ((60 * R_joint : ℕ) : ℝ) := by push_cast; ring
      _ < C * ((P.p ^ 2 * q * P.m : ℕ) : ℝ) := mul_lt_mul_of_pos_left (by exact_mod_cast h60R) hC
      _ = C * (P.p : ℝ) ^ 2 * (q : ℝ) * (P.m : ℝ) := by push_cast; ring
  refine ⟨hmain, fun hm_lt ↦ lt_trans hmain ?_⟩
  have hmul : C * (P.p : ℝ) ^ 2 * (q : ℝ) * (P.m : ℝ) < C * (P.p : ℝ) ^ 2 * (q : ℝ) * (P.p : ℝ) ^ P.α :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hm_lt) (by positivity)
  convert hmul using 1
  rw [show P.α + 2 = 2 + P.α by ring, pow_add]; ring

/-- **Block 4 — Thm 4.2 (`k = 2` Cofactor-Graph Edge `JRB`, Independent of `|S_p|`)**:
For `q_i ≠ q_j ∈ eulerPreimagesSqfreeS P` with `q_j ∣ lockBCofactor P q_i`, off the fixed `k = 2`
exceptional curve `Poly(1 / q_i ^ 3, 1 / q_j ^ 3) = 0`, the shared `2`, `P.p`, and `q_j` yield
`2 * R_joint * P.p ^ (v_i + v_j - 1) < q_i ^ 4 * q_j ^ 3` unconditionally for ALL odd primes
(including `q_j = 3`!), giving both `(C / 2)` and `(3 / 2) * C` bounds with exponent `q_i^{1+3η} q_j^{3η}`. -/
theorem lockB_k2_edge_jrb (hJ : JointRadicalBoundStmt) (η : ℝ) (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin 2) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n) (q_i q_j : ℕ),
        q_i ∈ eulerPreimagesSqfreeS P → q_j ∈ eulerPreimagesSqfreeS P → q_i ≠ q_j →
        q_j ∣ lockBCofactor P q_i →
        MvPolynomial.aeval
          (fun idx : Fin 2 ↦ match idx with
            | 0 => (1 : ℚ) / (q_i : ℚ) ^ 3
            | 1 => (1 : ℚ) / (q_j : ℚ) ^ 3) Poly ≠ 0 →
        let v_i := (q_i ^ 2 + q_i + 1).factorization P.p
        let v_j := (q_j ^ 2 + q_j + 1).factorization P.p
        (P.p : ℝ) ^ (v_i + v_j - 1) <
          (C / 2) * (q_i : ℝ) ^ (1 + 3 * η) * (q_j : ℝ) ^ (3 * η) ∧
        (P.p : ℝ) ^ (v_i + v_j - 1) <
          (3 / 2) * C * (q_i : ℝ) ^ (1 + 3 * η) * (q_j : ℝ) ^ (3 * η) := by
  obtain ⟨Poly, C, hPoly, hC, hbound⟩ := hJ 2 η hη
  refine ⟨Poly, C, hPoly, hC, ?_⟩
  intro n hodd P q_i q_j hqi hqj _ hqj_dvd hne_poly v_i v_j
  have hqi_m : q_i ∈ P.m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hqi).1).1
  have hqj_m : q_j ∈ P.m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hqj).1).1
  obtain ⟨hqi_p, hqi_o, hqi3⟩ := odd_prime_of_mem_m_lbtcg hodd P hqi_m
  obtain ⟨hqj_p, hqj_o, hqj3⟩ := odd_prime_of_mem_m_lbtcg hodd P hqj_m
  have hqi1 : q_i - 1 = 2 * ((q_i - 1) / 2) := by obtain ⟨t, ht⟩ := hqi_o; omega
  have hqj1 : q_j - 1 = 2 * ((q_j - 1) / 2) := by obtain ⟨t, ht⟩ := hqj_o; omega
  have hvi1 : 1 ≤ v_i := by
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hqi).1).2
    rw [(Finset.mem_filter.mp hqi).2.2, mul_one, sigma_sq_eq_phi3_lbtcg hqi_p] at hd
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hd
  have hvj1 : 1 ≤ v_j := by
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hqj).1).2
    rw [(Finset.mem_filter.mp hqj).2.2, mul_one, sigma_sq_eq_phi3_lbtcg hqj_p] at hd
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hd
  set t_i := lockBCofactor P q_i
  set t_j := lockBCofactor P q_j
  have hti_eq : P.p ^ v_i * t_i = q_i ^ 2 + q_i + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  have htj_eq : P.p ^ v_j * t_j = q_j ^ 2 + q_j + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  obtain ⟨t_i', hti'⟩ := hqj_dvd
  have hti'_pos : 0 < t_i' := Nat.pos_of_ne_zero fun h0 ↦ by rw [hti', h0, mul_zero, mul_zero] at hti_eq; omega
  have htj_pos : 0 < t_j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at htj_eq; omega
  let a : Fin 2 → ℕ := fun _ ↦ 1
  let b : Fin 2 → ℕ := fun idx ↦ match idx with
    | 0 => (q_i - 1) * (q_i ^ 2 + q_i + 1)
    | 1 => (q_j - 1) * (q_j ^ 2 + q_j + 1)
  let c : Fin 2 → ℕ := fun idx ↦ match idx with
    | 0 => q_i ^ 3
    | 1 => q_j ^ 3
  have habc : ∀ idx, a idx + b idx = c idx := fun idx ↦ by
    fin_cases idx
    · simpa only [a, b, c, sigma_sq_eq_phi3_lbtcg hqi_p] using one_add_pred_mul_sigma_one_prime_pow hqi_p 2
    · simpa only [a, b, c, sigma_sq_eq_phi3_lbtcg hqj_p] using one_add_pred_mul_sigma_one_prime_pow hqj_p 2
  have hpt : (fun idx : Fin 2 ↦ (a idx : ℚ) / (c idx : ℚ)) =
      (fun idx : Fin 2 ↦ match idx with
        | 0 => (1 : ℚ) / (q_i : ℚ) ^ 3
        | 1 => (1 : ℚ) / (q_j : ℚ) ^ 3) := by
    funext idx; fin_cases idx <;> simp [a, c]
  have hJ_ineq := hbound a b c (fun _ ↦ Nat.zero_lt_one)
    (fun idx ↦ by fin_cases idx <;> exact Nat.mul_pos (by omega) (by positivity))
    habc (fun _ ↦ Nat.coprime_one_left _) (hpt ▸ hne_poly)
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hJ_ineq
  dsimp only [a, b, c] at hJ_ineq
  set R_joint := radical ((1 * ((q_i - 1) * (q_i ^ 2 + q_i + 1)) * q_i ^ 3) *
    (1 * ((q_j - 1) * (q_j ^ 2 + q_j + 1)) * q_j ^ 3))
  set M := 2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_i * q_j * t_i' * t_j
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) P.hp_prime.pos) hqi_p.pos) hqj_p.pos) hti'_pos) htj_pos
  have hR_le_M : R_joint ≤ M := radical_le_of_primeFactors_dvd hM_pos fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul, one_mul] at hrd
    rcases hrp.dvd_mul.mp hrd with h0 | h1
    · rcases hrp.dvd_mul.mp h0 with h0b | h0c
      · rcases hrp.dvd_mul.mp h0b with hq1 | hphi
        · rw [hqi1] at hq1
          rcases hrp.dvd_mul.mp hq1 with h2 | hh
          · exact dvd_trans h2 ⟨((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_i * q_j * t_i' * t_j, by dsimp [M]; ring⟩
          · exact dvd_trans hh ⟨2 * ((q_j - 1) / 2) * P.p * q_i * q_j * t_i' * t_j, by dsimp [M]; ring⟩
        · rw [← hti_eq, hti'] at hphi
          rcases hrp.dvd_mul.mp hphi with hpv | hqt
          · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) ⟨2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * q_i * q_j * t_i' * t_j, by dsimp [M]; ring⟩
          · rcases hrp.dvd_mul.mp hqt with hqjd | ht'
            · exact dvd_trans hqjd ⟨2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_i * t_i' * t_j, by dsimp [M]; ring⟩
            · exact dvd_trans ht' ⟨2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_i * q_j * t_j, by dsimp [M]; ring⟩
      · exact dvd_trans (hrp.dvd_of_dvd_pow h0c) ⟨2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_j * t_i' * t_j, by dsimp [M]; ring⟩
    · rcases hrp.dvd_mul.mp h1 with h1b | h1c
      · rcases hrp.dvd_mul.mp h1b with hq1 | hphi
        · rw [hqj1] at hq1
          rcases hrp.dvd_mul.mp hq1 with h2 | hh
          · exact dvd_trans h2 ⟨((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_i * q_j * t_i' * t_j, by dsimp [M]; ring⟩
          · exact dvd_trans hh ⟨2 * ((q_i - 1) / 2) * P.p * q_i * q_j * t_i' * t_j, by dsimp [M]; ring⟩
        · rw [← htj_eq] at hphi
          rcases hrp.dvd_mul.mp hphi with hpv | htj
          · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) ⟨2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * q_i * q_j * t_i' * t_j, by dsimp [M]; ring⟩
          · exact dvd_trans htj ⟨2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_i * q_j * t_i', by dsimp [M]; ring⟩
      · exact dvd_trans (hrp.dvd_of_dvd_pow h1c) ⟨2 * ((q_i - 1) / 2) * ((q_j - 1) / 2) * P.p * q_i * t_i' * t_j, by dsimp [M]; ring⟩
  have h2R_lt : 2 * R_joint * P.p ^ (v_i + v_j - 1) < q_i ^ 4 * q_j ^ 3 := by
    have hp_mul : P.p * P.p ^ (v_i + v_j - 1) = P.p ^ v_i * P.p ^ v_j := by
      rw [← pow_succ', show v_i + v_j - 1 + 1 = v_i + v_j by omega, pow_add]
    have hM_eq : 2 * M * P.p ^ (v_i + v_j - 1) =
        ((q_i - 1) * (q_i ^ 2 + q_i + 1)) * ((q_j - 1) * (q_j ^ 2 + q_j + 1)) * q_i := by
      calc 2 * M * P.p ^ (v_i + v_j - 1)
          = (2 * ((q_i - 1) / 2)) * (2 * ((q_j - 1) / 2)) *
              (P.p * P.p ^ (v_i + v_j - 1)) * (q_j * t_i') * t_j * q_i := by dsimp only [M]; ring
        _ = (q_i - 1) * (q_j - 1) * (P.p ^ v_i * P.p ^ v_j) * t_i * t_j * q_i := by
            rw [← hqi1, ← hqj1, hp_mul, ← hti']
        _ = ((q_i - 1) * (P.p ^ v_i * t_i)) * ((q_j - 1) * (P.p ^ v_j * t_j)) * q_i := by ring
        _ = ((q_i - 1) * (q_i ^ 2 + q_i + 1)) * ((q_j - 1) * (q_j ^ 2 + q_j + 1)) * q_i := by rw [hti_eq, htj_eq]
    have hbi_lt : (q_i - 1) * (q_i ^ 2 + q_i + 1) < q_i ^ 3 := by have := habc 0; dsimp [a, b, c] at this; omega
    have hbj_lt : (q_j - 1) * (q_j ^ 2 + q_j + 1) < q_j ^ 3 := by have := habc 1; dsimp [a, b, c] at this; omega
    calc 2 * R_joint * P.p ^ (v_i + v_j - 1)
        ≤ 2 * M * P.p ^ (v_i + v_j - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR_le_M)
      _ = ((q_i - 1) * (q_i ^ 2 + q_i + 1)) * ((q_j - 1) * (q_j ^ 2 + q_j + 1)) * q_i := hM_eq
      _ < q_i ^ 3 * q_j ^ 3 * q_i :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hbi_lt hbj_lt) hqi_p.pos
      _ = q_i ^ 4 * q_j ^ 3 := by ring
  set X : ℝ := (q_i : ℝ) ^ 3 * (q_j : ℝ) ^ 3
  have hX_pos : 0 < X := by positivity
  have hJ_X : X ^ (1 - η) ≤ C * (R_joint : ℝ) := by simpa only [X, Nat.cast_pow] using hJ_ineq
  have hX_split : X = X ^ (1 - η) * X ^ η := by
    rw [← Real.rpow_add hX_pos]; ring_nf; exact (Real.rpow_one X).symm
  have hX_eta : X ^ η = (q_i : ℝ) ^ (3 * η) * (q_j : ℝ) ^ (3 * η) := by
    dsimp only [X]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (q_i : ℝ) 3,
      ← Real.rpow_natCast (q_j : ℝ) 3, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hqi_add : (q_i : ℝ) * (q_i : ℝ) ^ (3 * η) = (q_i : ℝ) ^ (1 + 3 * η) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (q_i : ℝ)]
    rw [← Real.rpow_add (Nat.cast_pos.mpr hqi_p.pos)]
  have h2p_lt : 2 * (P.p : ℝ) ^ (v_i + v_j - 1) < C * (q_i : ℝ) ^ (1 + 3 * η) * (q_j : ℝ) ^ (3 * η) := by
    refine lt_of_mul_lt_mul_right (a := X ^ (1 - η)) ?_ (Real.rpow_pos_of_pos hX_pos (1 - η)).le
    have hR_real : 2 * (R_joint : ℝ) * (P.p : ℝ) ^ (v_i + v_j - 1) < (q_i : ℝ) ^ 4 * (q_j : ℝ) ^ 3 := by
      exact_mod_cast h2R_lt
    calc 2 * (P.p : ℝ) ^ (v_i + v_j - 1) * X ^ (1 - η)
        ≤ 2 * (P.p : ℝ) ^ (v_i + v_j - 1) * (C * (R_joint : ℝ)) := mul_le_mul_of_nonneg_left hJ_X (by positivity)
      _ = C * (2 * (R_joint : ℝ) * (P.p : ℝ) ^ (v_i + v_j - 1)) := by ring
      _ < C * ((q_i : ℝ) ^ 4 * (q_j : ℝ) ^ 3) := mul_lt_mul_of_pos_left hR_real hC
      _ = C * ((q_i : ℝ) * (X ^ (1 - η) * X ^ η)) := by rw [← hX_split]; dsimp only [X]; ring
      _ = C * (((q_i : ℝ) * (q_i : ℝ) ^ (3 * η)) * (q_j : ℝ) ^ (3 * η)) * X ^ (1 - η) := by rw [hX_eta]; ring
      _ = (C * (q_i : ℝ) ^ (1 + 3 * η) * (q_j : ℝ) ^ (3 * η)) * X ^ (1 - η) := by rw [hqi_add]; ring
  have hpos_rhs : 0 < C * (q_i : ℝ) ^ (1 + 3 * η) * (q_j : ℝ) ^ (3 * η) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **Block 4 — Thm 4.3 (`k = 3` Length-2 Cofactor-Graph Path `JRB`, Independent of `|S_p|`)**:
For distinct `q_a, q_b, q_c ∈ eulerPreimagesSqfreeS P` with `q_a ∣ t_{q_b}` and `q_b ∣ t_{q_c}`,
off the fixed `k = 3` exceptional hypersurface `Poly(1 / q_a ^ 3, 1 / q_b ^ 3, 1 / q_c ^ 3) = 0`,
`4 * R_joint * P.p ^ (v_a + v_b + v_c - 1) < q_c * (q_a * q_b * q_c) ^ 3`, giving
`(P.p : ℝ) ^ (v_a + v_b + v_c - 1) < (C / 2) * (q_c : ℝ) * ((q_a * q_b * q_c : ℕ) : ℝ) ^ (3 * η)`. -/
theorem lockB_k3_path_jrb (hJ : JointRadicalBoundStmt) (η : ℝ) (hη : 0 < η) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n) (q_a q_b q_c : ℕ),
        q_a ∈ eulerPreimagesSqfreeS P → q_b ∈ eulerPreimagesSqfreeS P → q_c ∈ eulerPreimagesSqfreeS P →
        q_a ≠ q_b → q_b ≠ q_c → q_a ≠ q_c →
        q_a ∣ lockBCofactor P q_b → q_b ∣ lockBCofactor P q_c →
        MvPolynomial.aeval
          (fun idx : Fin 3 ↦ match idx with
            | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3
            | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
            | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) Poly ≠ 0 →
        let v_a := (q_a ^ 2 + q_a + 1).factorization P.p
        let v_b := (q_b ^ 2 + q_b + 1).factorization P.p
        let v_c := (q_c ^ 2 + q_c + 1).factorization P.p
        (P.p : ℝ) ^ (v_a + v_b + v_c - 1) <
          (C / 2) * (q_c : ℝ) * ((q_a * q_b * q_c : ℕ) : ℝ) ^ (3 * η) := by
  obtain ⟨Poly, C, hPoly, hC, hbound⟩ := hJ 3 η hη
  refine ⟨Poly, C, hPoly, hC, ?_⟩
  intro n hodd P q_a q_b q_c hqa hqb hqc _ _ _ hqa_tb hqb_tc hne_poly v_a v_b v_c
  have hqa_m : q_a ∈ P.m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hqa).1).1
  have hqb_m : q_b ∈ P.m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hqb).1).1
  have hqc_m : q_c ∈ P.m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hqc).1).1
  obtain ⟨hqa_p, hqa_o, hqa3⟩ := odd_prime_of_mem_m_lbtcg hodd P hqa_m
  obtain ⟨hqb_p, hqb_o, hqb3⟩ := odd_prime_of_mem_m_lbtcg hodd P hqb_m
  obtain ⟨hqc_p, hqc_o, hqc3⟩ := odd_prime_of_mem_m_lbtcg hodd P hqc_m
  have hqa1 : q_a - 1 = 2 * ((q_a - 1) / 2) := by obtain ⟨t, ht⟩ := hqa_o; omega
  have hqb1 : q_b - 1 = 2 * ((q_b - 1) / 2) := by obtain ⟨t, ht⟩ := hqb_o; omega
  have hqc1 : q_c - 1 = 2 * ((q_c - 1) / 2) := by obtain ⟨t, ht⟩ := hqc_o; omega
  have hva1 : 1 ≤ v_a := by
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hqa).1).2
    rw [(Finset.mem_filter.mp hqa).2.2, mul_one, sigma_sq_eq_phi3_lbtcg hqa_p] at hd
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hd
  have hvb1 : 1 ≤ v_b := by
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hqb).1).2
    rw [(Finset.mem_filter.mp hqb).2.2, mul_one, sigma_sq_eq_phi3_lbtcg hqb_p] at hd
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hd
  have hvc1 : 1 ≤ v_c := by
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hqc).1).2
    rw [(Finset.mem_filter.mp hqc).2.2, mul_one, sigma_sq_eq_phi3_lbtcg hqc_p] at hd
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hd
  set t_a := lockBCofactor P q_a
  set t_b := lockBCofactor P q_b
  set t_c := lockBCofactor P q_c
  have hta_eq : P.p ^ v_a * t_a = q_a ^ 2 + q_a + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  have htb_eq : P.p ^ v_b * t_b = q_b ^ 2 + q_b + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  have htc_eq : P.p ^ v_c * t_c = q_c ^ 2 + q_c + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ P.p)
  obtain ⟨t_b', htb'⟩ := hqa_tb
  obtain ⟨t_c', htc'⟩ := hqb_tc
  have hta_pos : 0 < t_a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hta_eq; omega
  have htb'_pos : 0 < t_b' := Nat.pos_of_ne_zero fun h0 ↦ by rw [htb', h0, mul_zero, mul_zero] at htb_eq; omega
  have htc'_pos : 0 < t_c' := Nat.pos_of_ne_zero fun h0 ↦ by rw [htc', h0, mul_zero, mul_zero] at htc_eq; omega
  let a : Fin 3 → ℕ := fun _ ↦ 1
  let b : Fin 3 → ℕ := fun idx ↦ match idx with
    | 0 => (q_a - 1) * (q_a ^ 2 + q_a + 1)
    | 1 => (q_b - 1) * (q_b ^ 2 + q_b + 1)
    | 2 => (q_c - 1) * (q_c ^ 2 + q_c + 1)
  let c : Fin 3 → ℕ := fun idx ↦ match idx with
    | 0 => q_a ^ 3
    | 1 => q_b ^ 3
    | 2 => q_c ^ 3
  have habc : ∀ idx, a idx + b idx = c idx := fun idx ↦ by
    fin_cases idx
    · simpa only [a, b, c, sigma_sq_eq_phi3_lbtcg hqa_p] using one_add_pred_mul_sigma_one_prime_pow hqa_p 2
    · simpa only [a, b, c, sigma_sq_eq_phi3_lbtcg hqb_p] using one_add_pred_mul_sigma_one_prime_pow hqb_p 2
    · simpa only [a, b, c, sigma_sq_eq_phi3_lbtcg hqc_p] using one_add_pred_mul_sigma_one_prime_pow hqc_p 2
  have hpt : (fun idx : Fin 3 ↦ (a idx : ℚ) / (c idx : ℚ)) =
      (fun idx : Fin 3 ↦ match idx with
        | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3
        | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
        | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) := by
    funext idx; fin_cases idx <;> simp [a, c]
  have hJ_ineq := hbound a b c (fun _ ↦ Nat.zero_lt_one)
    (fun idx ↦ by fin_cases idx <;> exact Nat.mul_pos (by omega) (by positivity))
    habc (fun _ ↦ Nat.coprime_one_left _) (hpt ▸ hne_poly)
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at hJ_ineq
  dsimp only [a, b, c] at hJ_ineq
  set R_joint := radical ((1 * ((q_a - 1) * (q_a ^ 2 + q_a + 1)) * q_a ^ 3) *
    (1 * ((q_b - 1) * (q_b ^ 2 + q_b + 1)) * q_b ^ 3) *
    (1 * ((q_c - 1) * (q_c ^ 2 + q_c + 1)) * q_c ^ 3))
  set M := 2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) *
    P.p * q_a * q_b * q_c * t_a * t_b' * t_c'
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
    (by omega)) (by omega)) P.hp_prime.pos) hqa_p.pos) hqb_p.pos) hqc_p.pos) hta_pos) htb'_pos) htc'_pos
  have hR_le_M : R_joint ≤ M := radical_le_of_primeFactors_dvd hM_pos fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul, one_mul, one_mul] at hrd
    have h2M : 2 ∣ M := ⟨((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_b * q_c * t_a * t_b' * t_c', by dsimp [M]; ring⟩
    have hpM : P.p ∣ M := ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * q_a * q_b * q_c * t_a * t_b' * t_c', by dsimp [M]; ring⟩
    have hqaM : q_a ∣ M := ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_b * q_c * t_a * t_b' * t_c', by dsimp [M]; ring⟩
    have hqbM : q_b ∣ M := ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_c * t_a * t_b' * t_c', by dsimp [M]; ring⟩
    have hqcM : q_c ∣ M := ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_b * t_a * t_b' * t_c', by dsimp [M]; ring⟩
    rcases hrp.dvd_mul.mp hrd with h01 | h2
    · rcases hrp.dvd_mul.mp h01 with h0 | h1
      · rcases hrp.dvd_mul.mp h0 with h0b | h0c
        · rcases hrp.dvd_mul.mp h0b with hq1 | hphi
          · rw [hqa1] at hq1
            rcases hrp.dvd_mul.mp hq1 with hd2 | hh
            · exact dvd_trans hd2 h2M
            · exact dvd_trans hh ⟨2 * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_b * q_c * t_a * t_b' * t_c', by dsimp [M]; ring⟩
          · rw [← hta_eq] at hphi
            rcases hrp.dvd_mul.mp hphi with hpv | hta
            · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) hpM
            · exact dvd_trans hta ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_b * q_c * t_b' * t_c', by dsimp [M]; ring⟩
        · exact dvd_trans (hrp.dvd_of_dvd_pow h0c) hqaM
      · rcases hrp.dvd_mul.mp h1 with h1b | h1c
        · rcases hrp.dvd_mul.mp h1b with hq1 | hphi
          · rw [hqb1] at hq1
            rcases hrp.dvd_mul.mp hq1 with hd2 | hh
            · exact dvd_trans hd2 h2M
            · exact dvd_trans hh ⟨2 * ((q_a - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_b * q_c * t_a * t_b' * t_c', by dsimp [M]; ring⟩
          · rw [← htb_eq, htb'] at hphi
            rcases hrp.dvd_mul.mp hphi with hpv | hqt
            · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) hpM
            · rcases hrp.dvd_mul.mp hqt with hqad | htb'd
              · exact dvd_trans hqad hqaM
              · exact dvd_trans htb'd ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_b * q_c * t_a * t_c', by dsimp [M]; ring⟩
        · exact dvd_trans (hrp.dvd_of_dvd_pow h1c) hqbM
    · rcases hrp.dvd_mul.mp h2 with h2b | h2c
      · rcases hrp.dvd_mul.mp h2b with hq1 | hphi
        · rw [hqc1] at hq1
          rcases hrp.dvd_mul.mp hq1 with hd2 | hh
          · exact dvd_trans hd2 h2M
          · exact dvd_trans hh ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * P.p * q_a * q_b * q_c * t_a * t_b' * t_c', by dsimp [M]; ring⟩
        · rw [← htc_eq, htc'] at hphi
          rcases hrp.dvd_mul.mp hphi with hpv | hqt
          · exact dvd_trans (hrp.dvd_of_dvd_pow hpv) hpM
          · rcases hrp.dvd_mul.mp hqt with hqbd | htc'd
            · exact dvd_trans hqbd hqbM
            · exact dvd_trans htc'd ⟨2 * ((q_a - 1) / 2) * ((q_b - 1) / 2) * ((q_c - 1) / 2) * P.p * q_a * q_b * q_c * t_a * t_b', by dsimp [M]; ring⟩
      · exact dvd_trans (hrp.dvd_of_dvd_pow h2c) hqcM
  have h4R_lt : 4 * R_joint * P.p ^ (v_a + v_b + v_c - 1) < q_c * (q_a * q_b * q_c) ^ 3 := by
    have hp_mul : P.p * P.p ^ (v_a + v_b + v_c - 1) = P.p ^ v_a * P.p ^ v_b * P.p ^ v_c := by
      rw [← pow_succ', show v_a + v_b + v_c - 1 + 1 = v_a + v_b + v_c by omega, pow_add, pow_add]
    have hM_eq : 4 * M * P.p ^ (v_a + v_b + v_c - 1) =
        ((q_a - 1) * (q_a ^ 2 + q_a + 1)) * ((q_b - 1) * (q_b ^ 2 + q_b + 1)) *
          ((q_c - 1) * (q_c ^ 2 + q_c + 1)) * q_c := by
      calc 4 * M * P.p ^ (v_a + v_b + v_c - 1)
          = (2 * ((q_a - 1) / 2)) * (2 * ((q_b - 1) / 2)) * (2 * ((q_c - 1) / 2)) *
              (P.p * P.p ^ (v_a + v_b + v_c - 1)) * t_a * (q_a * t_b') * (q_b * t_c') * q_c := by dsimp only [M]; ring
        _ = (q_a - 1) * (q_b - 1) * (q_c - 1) * (P.p ^ v_a * P.p ^ v_b * P.p ^ v_c) * t_a * t_b * t_c * q_c := by
            rw [← hqa1, ← hqb1, ← hqc1, hp_mul, ← htb', ← htc']
        _ = ((q_a - 1) * (P.p ^ v_a * t_a)) * ((q_b - 1) * (P.p ^ v_b * t_b)) *
              ((q_c - 1) * (P.p ^ v_c * t_c)) * q_c := by ring
        _ = ((q_a - 1) * (q_a ^ 2 + q_a + 1)) * ((q_b - 1) * (q_b ^ 2 + q_b + 1)) *
              ((q_c - 1) * (q_c ^ 2 + q_c + 1)) * q_c := by rw [hta_eq, htb_eq, htc_eq]
    have hba_lt : (q_a - 1) * (q_a ^ 2 + q_a + 1) < q_a ^ 3 := by have := habc 0; dsimp [a, b, c] at this; omega
    have hbb_lt : (q_b - 1) * (q_b ^ 2 + q_b + 1) < q_b ^ 3 := by have := habc 1; dsimp [a, b, c] at this; omega
    have hbc_lt : (q_c - 1) * (q_c ^ 2 + q_c + 1) < q_c ^ 3 := by have := habc 2; dsimp [a, b, c] at this; omega
    calc 4 * R_joint * P.p ^ (v_a + v_b + v_c - 1)
        ≤ 4 * M * P.p ^ (v_a + v_b + v_c - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hR_le_M)
      _ = ((q_a - 1) * (q_a ^ 2 + q_a + 1)) * ((q_b - 1) * (q_b ^ 2 + q_b + 1)) *
            ((q_c - 1) * (q_c ^ 2 + q_c + 1)) * q_c := hM_eq
      _ < q_a ^ 3 * q_b ^ 3 * q_c ^ 3 * q_c :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hba_lt hbb_lt) hbc_lt) hqc_p.pos
      _ = q_c * (q_a * q_b * q_c) ^ 3 := by ring
  set X : ℝ := ((q_a * q_b * q_c : ℕ) : ℝ) ^ 3
  have hX_pos : 0 < X := by positivity
  have hJ_X : X ^ (1 - η) ≤ C * (R_joint : ℝ) := by
    have hX_eq : ((q_a ^ 3 : ℕ) : ℝ) * ((q_b ^ 3 : ℕ) : ℝ) * ((q_c ^ 3 : ℕ) : ℝ) = X := by
      dsimp only [X]; push_cast; ring
    rwa [← hX_eq]
  have hX_split : X = X ^ (1 - η) * X ^ η := by
    rw [← Real.rpow_add hX_pos]; ring_nf; exact (Real.rpow_one X).symm
  have hX_eta : X ^ η = ((q_a * q_b * q_c : ℕ) : ℝ) ^ (3 * η) := by
    dsimp only [X]
    rw [← Real.rpow_natCast ((q_a * q_b * q_c : ℕ) : ℝ) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have h4p_lt : 4 * (P.p : ℝ) ^ (v_a + v_b + v_c - 1) < C * (q_c : ℝ) * ((q_a * q_b * q_c : ℕ) : ℝ) ^ (3 * η) := by
    refine lt_of_mul_lt_mul_right (a := X ^ (1 - η)) ?_ (Real.rpow_pos_of_pos hX_pos (1 - η)).le
    have hR_real : 4 * (R_joint : ℝ) * (P.p : ℝ) ^ (v_a + v_b + v_c - 1) < (q_c : ℝ) * X := by
      dsimp only [X]; exact_mod_cast h4R_lt
    calc 4 * (P.p : ℝ) ^ (v_a + v_b + v_c - 1) * X ^ (1 - η)
        ≤ 4 * (P.p : ℝ) ^ (v_a + v_b + v_c - 1) * (C * (R_joint : ℝ)) := mul_le_mul_of_nonneg_left hJ_X (by positivity)
      _ = C * (4 * (R_joint : ℝ) * (P.p : ℝ) ^ (v_a + v_b + v_c - 1)) := by ring
      _ < C * ((q_c : ℝ) * X) := mul_lt_mul_of_pos_left hR_real hC
      _ = C * ((q_c : ℝ) * (X ^ (1 - η) * X ^ η)) := by rw [← hX_split]
      _ = (C * (q_c : ℝ) * ((q_a * q_b * q_c : ℕ) : ℝ) ^ (3 * η)) * X ^ (1 - η) := by rw [hX_eta]; ring
  have hpos_rhs : 0 < C * (q_c : ℝ) * ((q_a * q_b * q_c : ℕ) : ℝ) ^ (3 * η) := by positivity
  linarith

/-! ### Block 5 — Anti-Spoof & Small-Digit `p = 1801` Witness Certificate (`100% ℕ`) -/

/-- **Block 5 (Anti-Spoof & Small-Digit `p = 1801` Hensel-Lift Witness Certificate)**:
Certifies Descartes' spoof (`¬ Nat.Prime 22021`, `¬ Nat.Perfect 198585576189`) together with
the prime `p = 1801 ≡ 1 [MOD 12]`, base root `73² + 73 + 1 = 3 * 1801`, and 4-adic lift
`1801 ^ 4 ∣ a_4 ^ 2 + a_4 + 1` at `a_4 = 73 + 147 * 1801 + 441 * 1801 ^ 2 + 1470 * 1801 ^ 3`. -/
theorem descartes_and_p1801_lockB_filter :
    IsSpoofPerfect descartesSpoof ∧
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (22021, 1) ∈ descartesSpoof ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    Nat.Prime 1801 ∧
    1801 % 12 = 1 ∧
    73 ^ 2 + 73 + 1 = 3 * 1801 ∧
    let a_4 : ℕ := 73 + 147 * 1801 + 441 * 1801 ^ 2 + 1470 * 1801 ^ 3
    1801 ^ 4 ∣ a_4 ^ 2 + a_4 + 1 :=
  ⟨descartesSpoof_isSpoofPerfect, by decide, by decide, by norm_num,
   descartesSpoof_true_radical_eq_and_not_perfect.2,
   by norm_num, by decide, by decide, ⟨7011433096293, by norm_num⟩⟩

end Strategy.Proofs
