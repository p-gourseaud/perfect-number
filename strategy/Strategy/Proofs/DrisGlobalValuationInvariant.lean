module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Assumptions.OddPerfect
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LinearForms2Log.OPNApplications

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.BigOmegaLinearBounds
import Strategy.Proofs.CyclotomicValuations
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBProductMiracleAndVoletA
import Strategy.Proofs.LockBTightBounds
import Strategy.Proofs.RadicalRegimeCore

/-!
# Dris Global Valuation Invariant, `LinearForms2Log` / Pasten Coupling, and Tier C Bridge

Formalizes Horizon 3 Front B in pure Mathlib `v4.37.0` + `Strategy.Proofs.*`
(zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` [`IMP-06`],
strictly respecting anti-`IMP-12`):

- **Block 0**: Transparent definitions (`@[expose]`) for the order–LTE decomposition of
  `eulerPreimages P`, `PastenDec2026ABCStmt` (with `3 ≤ c →`), and elementary arithmetic helpers.
- **Block 1**: Exact order–LTE decomposition (`eulerPreimage_order_lte_decomposition`),
  global valuation master inequality (`dris_global_valuation_master_inequality`, Forms (a) & (b)),
  unconditional Dris closures (`dris_unconditional_closures_from_global_valuation`),
  Fermat Euler prime elimination (`fermat_euler_prime_dris_and_tierC`), and minimum-order
  `K = m / rad(m)` bounds (`euler_prime_min_order_K_lower_bound`,
  `resLockBAlpha5_euler_prime_pred_gcd_1155`).
- **Block 2**: Unconditional `q`-adic and `p`-adic 2-logarithm bounds via `LinearForms2Log`
  on every Euler preimage and on `P.v = r ^ e`.
- **Block 3**: Sub-exponential Pasten (Dec 2026) coupling on Lock B and all OPN components.
- **Block 4**: Global `K = m / rad(m)` and Tier C (`rad(n) ^ 2 < n`) bridge via
  `BigOmegaLinearBounds` and `OchemRao2014RadicalEulerPrimeStmt`.
- **Block 5**: Anti-spoof filter on `descartesSpoof` and pure-`ℕ` sharpness witnesses.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open Strategy.Proofs.LinearForms2Log
open scoped sigma

/-! ### Block 0 — Transparent Definitions (`@[expose]`) & Private Helpers -/

/-- Multiplicative order `d_q = ord_p(q)` of `q` modulo the Euler prime `P.p`. -/
@[expose] noncomputable def eulerPreimageOrder {n : ℕ} (P : OddPerfectParams n) (q : ℕ) : ℕ :=
  orderOf (q : ZMod P.p)

/-- Order quotient `r_q = (2 * e_q + 1) / d_q`. -/
@[expose] noncomputable def eulerPreimageOrderQuot {n : ℕ} (P : OddPerfectParams n) (q : ℕ) : ℕ :=
  (2 * P.m.factorization q + 1) / eulerPreimageOrder P q

/-- Base `P.p`-adic valuation `a_q = v_p(σ₁(q ^ (d_q - 1)))` (`0` for Type I, `≥ 1` for Type II). -/
@[expose] noncomputable def eulerPreimageBaseVal {n : ℕ} (P : OddPerfectParams n) (q : ℕ) : ℕ :=
  (σ 1 (q ^ (eulerPreimageOrder P q - 1))).factorization P.p

/-- LTE lift `P.p`-adic valuation `b_q = v_p(r_q)`. -/
@[expose] noncomputable def eulerPreimageLiftVal {n : ℕ} (P : OddPerfectParams n) (q : ℕ) : ℕ :=
  (eulerPreimageOrderQuot P q).factorization P.p

/-- Order-quotient-one preimages `S_p^{(1)} = {q ∈ S_p | r_q = 1}` (necessarily Type II with `b_q = 0`). -/
@[expose] noncomputable def eulerPreimagesOrderOne {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimages P).filter (fun q ↦ eulerPreimageOrderQuot P q = 1)

/-- Surplus preimages `S_p^{(≥3)} = {q ∈ S_p | 3 ≤ r_q}` (all Type I plus Type II with `r_q ≥ 3`). -/
@[expose] noncomputable def eulerPreimagesSurplus {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimages P).filter (fun q ↦ 3 ≤ eulerPreimageOrderQuot P q)

/-- Type I Euler preimages `{q ∈ S_p | d_q = 1}` (equivalently `P.p ∣ q - 1`). -/
@[expose] noncomputable def eulerPreimagesTypeI {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  (eulerPreimages P).filter (fun q ↦ eulerPreimageOrder P q = 1)

/-- Type II surplus preimages with zero lift: `{q ∈ S_p | 3 ≤ d_q ∧ 3 ≤ r_q ∧ b_q = 0}`. -/
@[expose] noncomputable def eulerPreimagesTypeIIRge3NoLift {n : ℕ} (P : OddPerfectParams n) :
    Finset ℕ :=
  (eulerPreimages P).filter (fun q ↦
    3 ≤ eulerPreimageOrder P q ∧ 3 ≤ eulerPreimageOrderQuot P q ∧ eulerPreimageLiftVal P q = 0)

/-- Total LTE lift valuation `b_tot = ∑ q ∈ S_p, b_q`. -/
@[expose] noncomputable def eulerPreimagesLiftSum {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∑ q ∈ eulerPreimages P, eulerPreimageLiftVal P q

/-- Product `K_cof = ∏_{q ∈ S_p^{(1)}} σ₁(q ^ (2 e_q)) / P.p ^ v_q` of `P.p`-free cofactors on `S_p^{(1)}`. -/
@[expose] noncomputable def eulerPreimagesCofactorProd {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∏ q ∈ eulerPreimagesOrderOne P,
    σ 1 (q ^ (2 * P.m.factorization q)) /
      P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p

/-- Product `M_out = ∏_{q ∈ m.primeFactors \ S_p} q ^ e_q` of non-preimage prime powers in `P.m`. -/
@[expose] def nonPreimageMProd {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.m.factorization q

/-- Preimage part `s_in = ∏_{q ∈ S_p} q ^ v_q(P.s)` of the squarefree core `P.s`. -/
@[expose] def preimageSIn {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∏ q ∈ eulerPreimages P, q ^ P.s.factorization q

/-- Preimage part `v_in = ∏_{q ∈ S_p} q ^ v_q(P.v)` of `P.v`. -/
@[expose] def preimageVIn {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∏ q ∈ eulerPreimages P, q ^ P.v.factorization q

/-- Non-preimage part `u_out = ∏_{q ∈ m.primeFactors \ S_p} q ^ v_q(P.u)` of `P.u`. -/
@[expose] def nonPreimageUOut {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.u.factorization q

/-- **Pasten (Dec 2026) sub-exponential *abc* statement** (explicitly excluding `c = 2`,
where `log (log 2) < 0`, per anti-`IMP-12`): for every coprime triple `a + b = c` with
`0 < a`, `0 < b`, `3 ≤ c`, we have `log (log c) ≤ C * log (rad(a b c)) / log (log (rad(a b c)))`. -/
abbrev PastenDec2026ABCStmt (C : ℝ) : Prop :=
  0 < C ∧
  ∀ a b c : ℕ, 0 < a → 0 < b → 3 ≤ c → a + b = c → Nat.Coprime a b →
    Real.log (Real.log (c : ℝ)) ≤
      C * Real.log (radical (a * b * c) : ℝ) / Real.log (Real.log (radical (a * b * c) : ℝ))

private theorem factorization_eq_multiplicity_dgv {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    m.factorization p = multiplicity p m := by
  have hfin : FiniteMultiplicity p m := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hm⟩
  exact le_antisymm
    (hfin.le_multiplicity_of_pow_dvd (Nat.ordProj_dvd m p))
    ((hp.pow_dvd_iff_le_factorization hm.ne').mp (hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl))

private theorem bernoulli_pred_mul_le_pow_sub_one_dgv {p : ℕ} (hp : 1 ≤ p) (b : ℕ) :
    (p - 1) * b ≤ p ^ b - 1 := by
  induction b with
  | zero => simp only [mul_zero, pow_zero, Nat.sub_self, le_refl]
  | succ b ih =>
    have hpow : 1 ≤ p ^ b := Nat.one_le_pow b p hp
    have hpow' : 1 ≤ p ^ (b + 1) := Nat.one_le_pow (b + 1) p hp
    have h1 : (p - 1) * (b + 1) = (p - 1) * b + (p - 1) := by ring
    have h2 : p ^ (b + 1) - 1 = p * (p ^ b - 1) + (p - 1) := by
      zify [hpow, hpow', hp]
      rw [pow_succ']
      ring
    rw [h1, h2]
    have h3 : (p - 1) * b ≤ p * (p ^ b - 1) :=
      le_trans ih (Nat.le_mul_of_pos_left _ hp)
    omega

private theorem two_mul_le_two_pow_pred_dgv {p : ℕ} (hp : 5 ≤ p) :
    2 * p ≤ 2 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 5 + (k + 1) - 1 = (5 + k - 1) + 1 := by omega
    rw [h1, pow_succ']
    omega

private theorem three_mul_le_thirteen_pow_sub_three_dgv {b : ℕ} (hb : 1 ≤ b) :
    3 * b ≤ 13 ^ b - 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ≤ 13 ^ (1 + k) :=
      le_trans (by decide : 3 ≤ 13) (Nat.le_self_pow (by omega) 13)
    have h1 : 13 ^ (1 + (k + 1)) = 13 * 13 ^ (1 + k) := by
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ']
    omega

private theorem m_pos_dgv {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem p_ge_five_dgv {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have := P.hp_prime.two_le; have := P.hp4; omega

private theorem odd_of_dvd_odd_dgv {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_dgv {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem pow_lt_sigma_pp_dgv {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem two_mul_sigma_lt_three_mul_pow_dgv {q k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq k
  have hmul : (q - 1) * (2 * σ 1 (q ^ k)) < (q - 1) * (3 * q ^ k) := by
    have hL : (q - 1) * (2 * σ 1 (q ^ k)) = 2 * (q ^ (k + 1) - 1) := by
      have : (q - 1) * σ 1 (q ^ k) = q ^ (k + 1) - 1 := by omega
      calc
        (q - 1) * (2 * σ 1 (q ^ k)) = 2 * ((q - 1) * σ 1 (q ^ k)) := by ring
        _ = 2 * (q ^ (k + 1) - 1) := by rw [this]
    have hq_pow : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq.pos
    have h2q : 2 * q ≤ 3 * (q - 1) := by omega
    rw [hL]
    calc
      2 * (q ^ (k + 1) - 1) < 2 * q ^ (k + 1) := by omega
      _ = q ^ k * (2 * q) := by rw [pow_succ]; ring
      _ ≤ q ^ k * (3 * (q - 1)) := Nat.mul_le_mul_left _ h2q
      _ = (q - 1) * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem prod_pow_eq_pow_sum_dgv (T : Finset ℕ) (p : ℕ) (f : ℕ → ℕ) :
    (∏ q ∈ T, p ^ f q) = p ^ (∑ q ∈ T, f q) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs, Finset.sum_insert hqs, pow_add, ih]

private theorem sigma_prod_prime_pows_dgv (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) :
    σ 1 (∏ q ∈ S, q ^ f q) = ∏ q ∈ S, σ 1 (q ^ f q) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ArithmeticFunction.isMultiplicative_sigma.map_one
  | @insert q s hqs ih =>
    have hq_pr : q.Prime := hS q (Finset.mem_insert_self q s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (q ^ f q) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact ((Nat.coprime_primes hq_pr (hs_pr r hr)).mpr fun h ↦ hqs (h ▸ hr)).pow _ _
    rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem prod_pow_dvd_of_prime_pow_dvd_dgv {M : ℕ} (T : Finset ℕ) (f : ℕ → ℕ)
    (hT_pr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) :
    (∏ q ∈ T, q ^ f q) ∣ M := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert q s hqs ih =>
    have hq_pr : q.Prime := hT_pr q (Finset.mem_insert_self q s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hT_pr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (q ^ f q) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact ((Nat.coprime_primes hq_pr (hs_pr r hr)).mpr fun h ↦ hqs (h ▸ hr)).pow _ _
    rw [Finset.prod_insert hqs]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q s))
      (ih hs_pr fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))

private theorem prod_factorization_eq_of_dvd_m_dgv {n x : ℕ} (P : OddPerfectParams n)
    (hx_pos : 0 < x) (hx_dvd : x ∣ P.m) :
    ∏ q ∈ P.m.primeFactors, q ^ x.factorization q = x := by
  have hm_ne : P.m ≠ 0 := (m_pos_dgv P).ne'
  have hsub : x.primeFactors ⊆ P.m.primeFactors := Nat.primeFactors_mono hx_dvd hm_ne
  have hprod : ∏ q ∈ x.primeFactors, q ^ x.factorization q = x := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hx_pos.ne'
  conv_rhs => rw [← hprod]
  symm
  refine Finset.prod_subset hsub fun q _ hq_not ↦ ?_
  have h0 : x.factorization q = 0 := by
    by_contra hne
    exact hq_not (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hne)
  rw [h0, pow_zero]

private theorem prod_pow_sub_one_dvd_m_div_rad_dgv {n : ℕ} (P : OddPerfectParams n)
    (T : Finset ℕ) (hT : T ⊆ P.m.primeFactors) :
    (∏ q ∈ T, q ^ (P.m.factorization q - 1)) ∣ P.m / radical P.m := by
  have hm_pos : 0 < P.m := m_pos_dgv P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  refine prod_pow_dvd_of_prime_pow_dvd_dgv T _
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (hT hq)) fun q hq ↦ ?_
  have hqm : q ∈ P.m.primeFactors := hT hq
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hrad_fq : (radical P.m).factorization q = 1 := by
    unfold radical
    rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero]
    have hsum : ∑ r ∈ P.m.primeFactors, r.factorization q =
        ∑ r ∈ P.m.primeFactors, if q = r then 1 else 0 :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
    simp only [hqm, ↓reduceIte]
  have hK_fq : P.m.factorization q = K.factorization q + 1 := by
    rw [← hKm, Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply, hrad_fq]
  exact (hq_pr.pow_dvd_iff_le_factorization hK_pos.ne').mpr (by omega)

/-- Core order–LTE properties for `q ∈ eulerPreimages P` without requiring `Odd n`. -/
private theorem eulerPreimage_order_lte_core_dgv {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P) :
    let e_q := P.m.factorization q
    let d_q := eulerPreimageOrder P q
    let r_q := eulerPreimageOrderQuot P q
    let v_q := (σ 1 (q ^ (2 * e_q))).factorization P.p
    let a_q := eulerPreimageBaseVal P q
    let b_q := eulerPreimageLiftVal P q
    q.Prime ∧ 1 ≤ e_q ∧ 1 ≤ v_q ∧
    1 ≤ d_q ∧ Odd d_q ∧ d_q ∣ P.p - 1 ∧ d_q ∣ 2 * e_q + 1 ∧
    Odd r_q ∧ d_q * r_q = 2 * e_q + 1 ∧
    (d_q = 1 ↔ P.p ∣ q - 1) ∧
    v_q = a_q + b_q ∧
    (d_q = 1 → a_q = 0 ∧ b_q = v_q ∧ 1 ≤ b_q ∧ P.p ^ b_q ∣ 2 * e_q + 1) ∧
    (d_q ≠ 1 → 3 ≤ d_q ∧ 13 ≤ P.p ∧ 1 ≤ a_q) := by
  intro e_q d_q r_q v_q a_q b_q
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hp5 : 5 ≤ P.p := p_ge_five_dgv P
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hp_dvd_σ : P.p ∣ σ 1 (q ^ (2 * e_q)) := (Finset.mem_filter.mp hq).2
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have he1 : 1 ≤ e_q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
  have hσ_pos : 0 < σ 1 (q ^ (2 * e_q)) := sigma_pp_pos_dgv hq_pr (2 * e_q)
  have hv1 : 1 ≤ v_q := (P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp hp_dvd_σ
  have hq_ne_p : q ≠ P.p := by
    intro h
    have hdvd : P.p ∣ P.m := h ▸ Nat.dvd_of_mem_primeFactors hqm
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hp_ndvd_q : ¬ P.p ∣ q := fun hd ↦
    hq_ne_p ((Nat.prime_dvd_prime_iff_eq P.hp_prime hq_pr).mp hd).symm
  have hq_zmod_ne : (q : ZMod P.p) ≠ 0 := by
    intro h0
    exact hp_ndvd_q ((ZMod.natCast_eq_zero_iff q P.p).mp h0)
  have hd_dvd_pm1 : d_q ∣ P.p - 1 := ZMod.orderOf_dvd_card_sub_one hq_zmod_ne
  have hd_pos : 1 ≤ d_q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hd_dvd_pm1
    exact absurd (zero_dvd_iff.mp hd_dvd_pm1) (by omega)
  have hgeom_2e : (q - 1) * σ 1 (q ^ (2 * e_q)) = q ^ (2 * e_q + 1) - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
    omega
  have hp_dvd_q2e1 : P.p ∣ q ^ (2 * e_q + 1) - 1 := by
    rw [← hgeom_2e]
    exact dvd_mul_of_dvd_right hp_dvd_σ (q - 1)
  have hq_pow_one : (q : ZMod P.p) ^ (2 * e_q + 1) = 1 := by
    have h1 : q ^ (2 * e_q + 1) ≡ 1 [MOD P.p] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq_pr.pos)).mpr hp_dvd_q2e1).symm
    have hz := (ZMod.natCast_eq_natCast_iff _ _ P.p).mpr h1
    simpa only [Nat.cast_pow, Nat.cast_one] using hz
  have hd_dvd_2e1 : d_q ∣ 2 * e_q + 1 := orderOf_dvd_of_pow_eq_one hq_pow_one
  have hdr_eq : d_q * r_q = 2 * e_q + 1 := Nat.mul_div_cancel' hd_dvd_2e1
  have h2e1_odd : Odd (2 * e_q + 1) := ⟨e_q, by ring⟩
  have hd_odd : Odd d_q := odd_of_dvd_odd_dgv h2e1_odd hd_dvd_2e1
  have hr_odd : Odd r_q := odd_of_dvd_odd_dgv h2e1_odd ⟨d_q, by rw [← hdr_eq, mul_comm]⟩
  have hr_pos : 0 < r_q := by
    rcases hr_odd with ⟨t, ht⟩; omega
  have hd1_iff : d_q = 1 ↔ P.p ∣ q - 1 := by
    constructor
    · intro hd1
      have hq1 : (q : ZMod P.p) = 1 := by
        have := pow_orderOf_eq_one (q : ZMod P.p)
        change (q : ZMod P.p) ^ d_q = 1 at this
        rwa [hd1, pow_one] at this
      have hmod : q ≡ 1 [MOD P.p] :=
        (ZMod.natCast_eq_natCast_iff q 1 P.p).mp (by simpa only [Nat.cast_one] using hq1)
      exact (Nat.modEq_iff_dvd' hq_pr.one_le).mp hmod.symm
    · intro hp_q1
      have hmod : q ≡ 1 [MOD P.p] := ((Nat.modEq_iff_dvd' hq_pr.one_le).mpr hp_q1).symm
      have hq1 : (q : ZMod P.p) = 1 := by
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff q 1 P.p).mpr hmod
      have h1 : d_q ∣ 1 := orderOf_dvd_of_pow_eq_one (by rw [pow_one]; exact hq1)
      exact Nat.eq_one_of_dvd_one h1
  -- Exact LTE valuation split `v_q = a_q + b_q` via `Padic.log`:
  have hqd_mod : P.p ∣ q ^ d_q - 1 := by
    have h1 : (q : ZMod P.p) ^ d_q = 1 := pow_orderOf_eq_one (q : ZMod P.p)
    have hmod : q ^ d_q ≡ 1 [MOD P.p] :=
      (ZMod.natCast_eq_natCast_iff (q ^ d_q) 1 P.p).mp
        (by simpa only [Nat.cast_pow, Nat.cast_one] using h1)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq_pr.pos)).mp hmod.symm
  have hqd_gt1 : 1 < q ^ d_q := one_lt_pow₀ hq_pr.one_lt (by omega)
  have hlte_raw :=
    lte_multiplicity_pow_sub_one_via_padic_log P.hp_prime (by omega : 2 < P.p) hqd_gt1 hqd_mod hr_pos
  have hpow_mul : (q ^ d_q) ^ r_q - 1 = (q - 1) * σ 1 (q ^ (2 * e_q)) := by
    rw [← pow_mul, hdr_eq, hgeom_2e]
  have hgeom_d : (q - 1) * σ 1 (q ^ (d_q - 1)) = q ^ d_q - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq_pr (d_q - 1)
    rw [Nat.sub_add_cancel hd_pos] at h
    omega
  have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
  have hσd_pos : 0 < σ 1 (q ^ (d_q - 1)) := sigma_pp_pos_dgv hq_pr (d_q - 1)
  have hq2e1_sub_pos : 0 < q ^ (2 * e_q + 1) - 1 := by
    have := Nat.mul_pos hqm1_pos hσ_pos; omega
  have hqd_sub_pos : 0 < q ^ d_q - 1 := by
    have := Nat.mul_pos hqm1_pos hσd_pos; omega
  have hv_eq_ab : v_q = a_q + b_q := by
    have hL : multiplicity P.p ((q ^ d_q) ^ r_q - 1) =
        ((q - 1) * σ 1 (q ^ (2 * e_q))).factorization P.p := by
      rw [hpow_mul, factorization_eq_multiplicity_dgv P.hp_prime (Nat.mul_pos hqm1_pos hσ_pos)]
    have hR1 : multiplicity P.p (q ^ d_q - 1) =
        ((q - 1) * σ 1 (q ^ (d_q - 1))).factorization P.p := by
      rw [← hgeom_d, factorization_eq_multiplicity_dgv P.hp_prime (Nat.mul_pos hqm1_pos hσd_pos)]
    have hR2 : multiplicity P.p r_q = b_q :=
      (factorization_eq_multiplicity_dgv P.hp_prime hr_pos).symm
    rw [hL, hR1, hR2,
      Nat.factorization_mul hqm1_pos.ne' hσ_pos.ne', add_apply,
      Nat.factorization_mul hqm1_pos.ne' hσd_pos.ne', add_apply] at hlte_raw
    change (q - 1).factorization P.p + v_q = (q - 1).factorization P.p + a_q + b_q at hlte_raw
    omega
  have htypeI : d_q = 1 → a_q = 0 ∧ b_q = v_q ∧ 1 ≤ b_q ∧ P.p ^ b_q ∣ 2 * e_q + 1 := by
    intro hd1
    have ha0 : a_q = 0 := by
      dsimp only [a_q, eulerPreimageBaseVal]
      change (σ 1 (q ^ (d_q - 1))).factorization P.p = 0
      rw [hd1, Nat.sub_self, pow_zero, isMultiplicative_sigma.map_one, Nat.factorization_one]
      rfl
    have hbv : b_q = v_q := by omega
    have hr_eq : r_q = 2 * e_q + 1 := by rw [hd1, one_mul] at hdr_eq; exact hdr_eq
    have hdvd_pb : P.p ^ b_q ∣ 2 * e_q + 1 := by
      rw [← hr_eq]
      exact Nat.ordProj_dvd r_q P.p
    exact ⟨ha0, hbv, by omega, hdvd_pb⟩
  have htypeII : d_q ≠ 1 → 3 ≤ d_q ∧ 13 ≤ P.p ∧ 1 ≤ a_q := by
    intro hd_ne1
    have hd3 : 3 ≤ d_q := by rcases hd_odd with ⟨t, ht⟩; omega
    have h4d_dvd : 4 * d_q ∣ P.p - 1 := by
      have h4_dvd : 4 ∣ P.p - 1 := by have := P.hp4; omega
      have hcop4d : Nat.Coprime 4 d_q := by
        have hcop2 : Nat.Coprime 2 d_q := hd_odd.coprime_two_left
        simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using hcop2.pow_left 2
      exact hcop4d.mul_dvd_of_dvd_of_dvd h4_dvd hd_dvd_pm1
    have hp13 : 13 ≤ P.p := by
      have hle : 4 * d_q ≤ P.p - 1 := Nat.le_of_dvd (by omega) h4d_dvd
      omega
    have hp_ndvd_qm1 : ¬ P.p ∣ q - 1 := fun h ↦ hd_ne1 (hd1_iff.mpr h)
    have hp_dvd_σd : P.p ∣ σ 1 (q ^ (d_q - 1)) := by
      rw [← hgeom_d] at hqd_mod
      exact (P.hp_prime.dvd_mul.mp hqd_mod).resolve_left hp_ndvd_qm1
    have ha1 : 1 ≤ a_q := (P.hp_prime.dvd_iff_one_le_factorization hσd_pos.ne').mp hp_dvd_σd
    exact ⟨hd3, hp13, ha1⟩
  exact ⟨hq_pr, he1, hv1, hd_pos, hd_odd, hd_dvd_pm1, hd_dvd_2e1, hr_odd, hdr_eq,
    hd1_iff, hv_eq_ab, htypeI, htypeII⟩

/-! ### Block 1 — Exact Order–LTE Decomposition & Unconditional Dris Closures -/

/-- **Block 1, Thm 1 (`eulerPreimage_order_lte_decomposition`)**:
Exact order–LTE decomposition and Type I / Type II quantitative exponent bounds on every
Euler preimage `q ∈ eulerPreimages P`. -/
theorem eulerPreimage_order_lte_decomposition {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P) :
    let e_q := P.m.factorization q
    let d_q := eulerPreimageOrder P q
    let r_q := eulerPreimageOrderQuot P q
    let v_q := (σ 1 (q ^ (2 * e_q))).factorization P.p
    let a_q := eulerPreimageBaseVal P q
    let b_q := eulerPreimageLiftVal P q
    1 ≤ d_q ∧ Odd d_q ∧ d_q ∣ P.p - 1 ∧ d_q ∣ 2 * e_q + 1 ∧
    Odd r_q ∧ d_q * r_q = 2 * e_q + 1 ∧
    (d_q = 1 ↔ P.p ∣ q - 1) ∧
    v_q = a_q + b_q ∧
    (d_q = 1 →
      2 * P.p + 1 ≤ q ∧
      2 * P.p ^ (P.p * b_q) < q ^ (2 * e_q) ∧
      (2 * P.p + 1) ^ b_q ≤ q ^ (e_q - 1)) ∧
    (d_q ≠ 1 →
      13 ≤ P.p ∧ 1 ≤ a_q ∧
      2 ^ r_q * P.p ^ (r_q * a_q) < 3 * q ^ (2 * e_q) ∧
      (3 ≤ r_q → 2 * P.p ^ (3 * v_q) < q ^ (2 * e_q)) ∧
      (1 ≤ b_q → 2 * P.p ^ (v_q + (P.p - 2) * b_q) < q ^ (2 * e_q))) := by
  intro e_q d_q r_q v_q a_q b_q
  obtain ⟨hq_pr, he1, hv1, hd_pos, hd_odd, hd_dvd_pm1, hd_dvd_2e1, hr_odd, hdr_eq,
    hd1_iff, hv_eq_ab, htypeI_core, htypeII_core⟩ := eulerPreimage_order_lte_core_dgv P hq
  have hp5 : 5 ≤ P.p := p_ge_five_dgv P
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_odd : Odd q := by
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
    exact odd_of_dvd_odd_dgv hodd hq_n
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, ht⟩; omega
  refine ⟨hd_pos, hd_odd, hd_dvd_pm1, hd_dvd_2e1, hr_odd, hdr_eq, hd1_iff, hv_eq_ab, ?_, ?_⟩
  · -- Type I (`d_q = 1`)
    intro hd1
    obtain ⟨_, _, hb1, hpb_dvd⟩ := htypeI_core hd1
    have hp_dvd_qm1 : P.p ∣ q - 1 := hd1_iff.mp hd1
    have h2_dvd_qm1 : 2 ∣ q - 1 := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
    have hcop2p : Nat.Coprime 2 P.p :=
      (Nat.odd_iff.mpr (by have := P.hp4; omega)).coprime_two_left
    have h2p_dvd : 2 * P.p ∣ q - 1 := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd_qm1 hp_dvd_qm1
    have h2p_le : 2 * P.p + 1 ≤ q := by
      have hle := Nat.le_of_dvd (by omega : 0 < q - 1) h2p_dvd
      omega
    have hpb_le : P.p ^ b_q ≤ 2 * e_q + 1 := Nat.le_of_dvd (by omega) hpb_dvd
    have hbern : (P.p - 1) * b_q ≤ P.p ^ b_q - 1 :=
      bernoulli_pred_mul_le_pow_sub_one_dgv P.hp_prime.one_le b_q
    have h2e_ge : (P.p - 1) * b_q ≤ 2 * e_q := by omega
    have h2pow_p : 2 * P.p ≤ 2 ^ (P.p - 1) := two_mul_le_two_pow_pred_dgv hp5
    have h2_le_2b : 2 ≤ 2 ^ b_q := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ b_q := Nat.pow_le_pow_right (by decide) hb1
    have hexp_split : P.p * b_q = b_q + (P.p - 1) * b_q := by
      zify [P.hp_prime.one_le]; ring
    have htypeI_ineq1 : 2 * P.p ^ (P.p * b_q) < q ^ (2 * e_q) := by
      have hstrict : (2 * P.p) ^ ((P.p - 1) * b_q) < (2 * P.p + 1) ^ ((P.p - 1) * b_q) :=
        Nat.pow_lt_pow_left (by omega) (by
          have : 4 ≤ (P.p - 1) * b_q := le_trans (by omega : 4 ≤ (P.p - 1) * 1)
            (Nat.mul_le_mul_left (P.p - 1) hb1)
          omega)
      calc
        2 * P.p ^ (P.p * b_q)
            = (2 * P.p ^ b_q) * P.p ^ ((P.p - 1) * b_q) := by
              rw [hexp_split, pow_add]; ring
        _ ≤ (2 ^ b_q * P.p ^ b_q) * P.p ^ ((P.p - 1) * b_q) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2_le_2b)
        _ = (2 * P.p) ^ b_q * P.p ^ ((P.p - 1) * b_q) := by rw [mul_pow]
        _ ≤ (2 ^ (P.p - 1)) ^ b_q * P.p ^ ((P.p - 1) * b_q) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2pow_p b_q)
        _ = (2 * P.p) ^ ((P.p - 1) * b_q) := by rw [← pow_mul, ← mul_pow]
        _ < (2 * P.p + 1) ^ ((P.p - 1) * b_q) := hstrict
        _ ≤ q ^ ((P.p - 1) * b_q) := Nat.pow_le_pow_left h2p_le _
        _ ≤ q ^ (2 * e_q) := Nat.pow_le_pow_right hq_pr.pos h2e_ge
    have htypeI_ineq2 : (2 * P.p + 1) ^ b_q ≤ q ^ (e_q - 1) := by
      have h4b : 4 * b_q ≤ (P.p - 1) * b_q := Nat.mul_le_mul_right b_q (by omega)
      have hb_le_em1 : b_q ≤ e_q - 1 := by omega
      calc
        (2 * P.p + 1) ^ b_q ≤ q ^ b_q := Nat.pow_le_pow_left h2p_le b_q
        _ ≤ q ^ (e_q - 1) := Nat.pow_le_pow_right hq_pr.pos hb_le_em1
    exact ⟨h2p_le, htypeI_ineq1, htypeI_ineq2⟩
  · -- Type II (`d_q ≠ 1`)
    intro hd_ne1
    obtain ⟨hd3, hp13, ha1⟩ := htypeII_core hd_ne1
    have hr1 : 1 ≤ r_q := by rcases hr_odd with ⟨t, ht⟩; omega
    have hσd_pos : 0 < σ 1 (q ^ (d_q - 1)) := sigma_pp_pos_dgv hq_pr (d_q - 1)
    have hpa_le_σd : P.p ^ a_q ≤ σ 1 (q ^ (d_q - 1)) :=
      Nat.le_of_dvd hσd_pos (Nat.ordProj_dvd _ P.p)
    have h2pa_lt : 2 * P.p ^ a_q < 3 * q ^ (d_q - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 hpa_le_σd)
        (two_mul_sigma_lt_three_mul_pow_dgv hq_pr hq3)
    have hexp_q : (r_q - 1) + r_q * (d_q - 1) = 2 * e_q := by
      have hd1' : 1 ≤ d_q := hd_pos
      have hdr' : d_q * r_q = 2 * e_q + 1 := hdr_eq
      zify [hr1, hd1']
      have : ((d_q : ℤ) * (r_q : ℤ)) = (2 * (e_q : ℤ) + 1) := by exact_mod_cast hdr'
      linarith
    have hmain_II : 2 ^ r_q * P.p ^ (r_q * a_q) < 3 * q ^ (2 * e_q) := by
      have hpow_lt : (2 * P.p ^ a_q) ^ r_q < (3 * q ^ (d_q - 1)) ^ r_q :=
        Nat.pow_lt_pow_left h2pa_lt (by omega)
      have h3pow : 3 ^ r_q = 3 * 3 ^ (r_q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hr1]
      calc
        2 ^ r_q * P.p ^ (r_q * a_q)
            = (2 * P.p ^ a_q) ^ r_q := by rw [mul_pow, ← pow_mul, mul_comm a_q r_q]
        _ < (3 * q ^ (d_q - 1)) ^ r_q := hpow_lt
        _ = 3 ^ r_q * q ^ (r_q * (d_q - 1)) := by
              rw [mul_pow, ← pow_mul, mul_comm (d_q - 1) r_q]
        _ = 3 * (3 ^ (r_q - 1) * q ^ (r_q * (d_q - 1))) := by rw [h3pow]; ring
        _ ≤ 3 * (q ^ (r_q - 1) * q ^ (r_q * (d_q - 1))) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq3 _))
        _ = 3 * q ^ (2 * e_q) := by rw [← pow_add, hexp_q]
    have hv_eq_ab' : v_q = a_q + b_q := hv_eq_ab
    have ha1' : 1 ≤ a_q := ha1
    have hr3_bound : 3 ≤ r_q → 2 * P.p ^ (3 * v_q) < q ^ (2 * e_q) := by
      intro hr3
      have h6_lt_2r : 6 < 2 ^ r_q := by
        calc 6 < 2 ^ 3 := by decide
          _ ≤ 2 ^ r_q := Nat.pow_le_pow_right (by decide) hr3
      have h3v_le_ra : 3 * v_q ≤ r_q * a_q := by
        rcases Nat.eq_zero_or_pos b_q with hb0 | hb1
        · rw [hv_eq_ab', hb0, add_zero]
          exact Nat.mul_le_mul_right a_q hr3
        · have hpb_le_r : P.p ^ b_q ≤ r_q :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r_q P.p)
          have h13b_le : 13 ^ b_q ≤ r_q := le_trans (Nat.pow_le_pow_left hp13 b_q) hpb_le_r
          have h3b_le : 3 * b_q ≤ r_q - 3 :=
            le_trans (three_mul_le_thirteen_pow_sub_three_dgv hb1) (Nat.sub_le_sub_right h13b_le 3)
          have h3a_add : 3 * a_q + (r_q - 3) ≤ r_q * a_q := by
            have h1 : (r_q - 3) * 1 ≤ (r_q - 3) * a_q := Nat.mul_le_mul_left _ ha1'
            zify [hr3] at h1 ⊢
            nlinarith
          have h3v_eq : 3 * v_q = 3 * a_q + 3 * b_q := by rw [hv_eq_ab']; ring
          omega
      have hmul : 3 * (2 * P.p ^ (3 * v_q)) < 3 * q ^ (2 * e_q) := by
        calc
          3 * (2 * P.p ^ (3 * v_q))
              = 6 * P.p ^ (3 * v_q) := by ring
          _ < 2 ^ r_q * P.p ^ (3 * v_q) :=
                Nat.mul_lt_mul_of_pos_right h6_lt_2r (pow_pos P.hp_prime.pos _)
          _ ≤ 2 ^ r_q * P.p ^ (r_q * a_q) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right P.hp_prime.pos h3v_le_ra)
          _ < 3 * q ^ (2 * e_q) := hmain_II
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hb1_bound : 1 ≤ b_q → 2 * P.p ^ (v_q + (P.p - 2) * b_q) < q ^ (2 * e_q) := by
      intro hb1
      have hpb_le_r : P.p ^ b_q ≤ r_q :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r_q P.p)
      have hr13 : 13 ≤ r_q :=
        le_trans hp13 (le_trans (Nat.le_self_pow (by omega) P.p) hpb_le_r)
      have h6_lt_2r : 6 < 2 ^ r_q := by
        calc 6 < 2 ^ 3 := by decide
          _ ≤ 2 ^ r_q := Nat.pow_le_pow_right (by decide) (by omega)
      have hexp_le : v_q + (P.p - 2) * b_q ≤ r_q * a_q := by
        have hbern : (P.p - 1) * b_q ≤ P.p ^ b_q - 1 :=
          bernoulli_pred_mul_le_pow_sub_one_dgv P.hp_prime.one_le b_q
        have hpm1_le : (P.p - 1) * b_q ≤ r_q - 1 :=
          le_trans hbern (Nat.sub_le_sub_right hpb_le_r 1)
        have hsplit : v_q + (P.p - 2) * b_q = a_q + (P.p - 1) * b_q := by
          rw [hv_eq_ab']
          zify [(show 2 ≤ P.p by omega), P.hp_prime.one_le]
          ring
        rw [hsplit]
        have h1 : (r_q - 1) * 1 ≤ (r_q - 1) * a_q := Nat.mul_le_mul_left _ ha1'
        have h2 : a_q + (r_q - 1) ≤ r_q * a_q := by
          zify [hr1] at h1 ⊢
          nlinarith
        omega
      have hmul : 3 * (2 * P.p ^ (v_q + (P.p - 2) * b_q)) < 3 * q ^ (2 * e_q) := by
        calc
          3 * (2 * P.p ^ (v_q + (P.p - 2) * b_q))
              = 6 * P.p ^ (v_q + (P.p - 2) * b_q) := by ring
          _ < 2 ^ r_q * P.p ^ (v_q + (P.p - 2) * b_q) :=
                Nat.mul_lt_mul_of_pos_right h6_lt_2r (pow_pos P.hp_prime.pos _)
          _ ≤ 2 ^ r_q * P.p ^ (r_q * a_q) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right P.hp_prime.pos hexp_le)
          _ < 3 * q ^ (2 * e_q) := hmain_II
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact ⟨hp13, ha1, hmain_II, hr3_bound, hb1_bound⟩

/-- **Block 1, Thm 2 (`dris_global_valuation_master_inequality`)**:
Unconditional global valuation master inequality (Forms (a) and (b)) together with the exact
`ℕ` non-preimage factorization identity `M_out ^ 2 = s_out * u_out ^ 2 * h_out`. -/
theorem dris_global_valuation_master_inequality {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    let E_a := 2 * eulerPreimagesValSum P (eulerPreimagesSurplus P)
    let E_b := (P.p - 2) * eulerPreimagesLiftSum P +
      eulerPreimagesValSum P (eulerPreimagesTypeI P) +
      2 * eulerPreimagesValSum P (eulerPreimagesTypeIIRge3NoLift P)
    let s_out := ∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q
    let v_out := ∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.v.factorization q
    let h_out := s_out * v_out ^ 2
    eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
      2 ^ (eulerPreimagesSurplus P).card * P.p ^ (P.α + E_a) < 2 * P.m ^ 2 ∧
    eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
      2 ^ (eulerPreimagesSurplus P).card * P.p ^ (P.α + E_b) < 2 * P.m ^ 2 ∧
    (nonPreimageMProd P) ^ 2 = s_out * (nonPreimageUOut P) ^ 2 * h_out ∧
    P.s = preimageSIn P * s_out ∧
    P.v = preimageVIn P * v_out ∧
    P.s * P.v ^ 2 = preimageSIn P * (preimageVIn P) ^ 2 * h_out := by
  intro E_a E_b s_out v_out h_out
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hp5 : 5 ≤ P.p := p_ge_five_dgv P
  have hS_sub : eulerPreimages P ⊆ P.m.primeFactors := Finset.filter_subset _ _
  have hσm2_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpα_lt : P.p ^ P.α < σ 1 (P.p ^ P.α) := pow_lt_sigma_pp_dgv P.hp_prime hα1
    have hσm2_pos : 0 < σ 1 (P.m ^ 2) := by
      rw [P.hsigma_m]
      exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos _) P.hs_pos) (pow_pos P.hu_pos 2)
    have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
      calc
        P.p ^ P.α * σ 1 (P.m ^ 2)
            < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hpα_lt hσm2_pos
        _ = (2 * P.s * P.v ^ 2) * (P.p ^ P.α * P.s * P.u ^ 2) := by rw [P.hsigma_p, P.hsigma_m]
        _ = P.p ^ P.α * (2 * P.m ^ 2) := by dsimp only [OddPerfectParams.m]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hm_eq : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hm_pos.ne'
  have hm2_eq : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
    conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hσm2_prod :
      σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [hm2_eq]
    exact sigma_prod_prime_pows_dgv _ _ fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  -- Partition `eulerPreimages P = S_1 ∪ S_≥3`:
  set S1 := eulerPreimagesOrderOne P
  set S3 := eulerPreimagesSurplus P
  set Out := P.m.primeFactors \ eulerPreimages P
  have hdisj13 : Disjoint S1 S3 :=
    Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
  have hunion13 : S1 ∪ S3 = eulerPreimages P := by
    ext q
    simp only [Finset.mem_union, S1, S3, eulerPreimagesOrderOne, eulerPreimagesSurplus,
      Finset.mem_filter]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      have hr_odd := (eulerPreimage_order_lte_decomposition hodd P hq).2.2.2.2.1
      rcases hr_odd with ⟨t, ht⟩
      by_cases ht0 : t = 0
      · left; exact ⟨hq, by omega⟩
      · right; exact ⟨hq, by omega⟩
  have hdisj_out : Disjoint (eulerPreimages P) Out := Finset.disjoint_sdiff
  have hunion_all : eulerPreimages P ∪ Out = P.m.primeFactors := Finset.union_sdiff_of_subset hS_sub
  have hα_split : eulerPreimagesValSum P S1 + eulerPreimagesValSum P S3 = P.α := by
    have htot := (eulerPreimages_sum_factorization_and_card_bounds P).1
    unfold eulerPreimagesValSum
    rw [← Finset.sum_union hdisj13, hunion13]
    exact htot
  -- Non-preimage product bound `M_out ^ 2 ≤ ∏ q ∈ Out, σ₁(q^(2e_q))`:
  have hMout_le : (nonPreimageMProd P) ^ 2 ≤ ∏ q ∈ Out, σ 1 (q ^ (2 * P.m.factorization q)) := by
    unfold nonPreimageMProd
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    rw [← pow_mul, mul_comm]
    exact (pow_lt_sigma_pp_dgv hq_pr (by omega)).le
  -- Order-one exact product identity `K_cof * P.p ^ α_1 = ∏ q ∈ S1, σ₁(q^(2e_q))`:
  have hS1_eq : eulerPreimagesCofactorProd P * P.p ^ eulerPreimagesValSum P S1 =
      ∏ q ∈ S1, σ 1 (q ^ (2 * P.m.factorization q)) := by
    unfold eulerPreimagesCofactorProd eulerPreimagesValSum
    rw [← prod_pow_eq_pow_sum_dgv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    exact Nat.div_mul_cancel (Nat.ordProj_dvd _ P.p)
  -- Helper: from per-element surplus bound `2 * P.p ^ (v_q + Δ q) ≤ σ₁(q^(2e_q))` on `S3`,
  -- deduce the global master inequality with `E = ∑ q ∈ S3, Δ q`:
  have hmaster_of_delta : ∀ Δ : ℕ → ℕ,
      (∀ q ∈ S3, 2 * P.p ^ ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p + Δ q) ≤
        σ 1 (q ^ (2 * P.m.factorization q))) →
      eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
        2 ^ S3.card * P.p ^ (P.α + ∑ q ∈ S3, Δ q) < 2 * P.m ^ 2 := by
    intro Δ hΔ
    have hS3_le : 2 ^ S3.card * P.p ^ (eulerPreimagesValSum P S3 + ∑ q ∈ S3, Δ q) ≤
        ∏ q ∈ S3, σ 1 (q ^ (2 * P.m.factorization q)) := by
      have hprod_lhs : 2 ^ S3.card * P.p ^ (eulerPreimagesValSum P S3 + ∑ q ∈ S3, Δ q) =
          ∏ q ∈ S3, (2 * P.p ^ ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p + Δ q)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, prod_pow_eq_pow_sum_dgv,
          Finset.sum_add_distrib]
        rfl
      rw [hprod_lhs]
      exact Finset.prod_le_prod fun q hq ↦ hΔ q hq
    have hσ_split : σ 1 (P.m ^ 2) =
        (∏ q ∈ S1, σ 1 (q ^ (2 * P.m.factorization q))) *
        (∏ q ∈ S3, σ 1 (q ^ (2 * P.m.factorization q))) *
        (∏ q ∈ Out, σ 1 (q ^ (2 * P.m.factorization q))) := by
      rw [hσm2_prod, ← hunion_all, Finset.prod_union hdisj_out, ← hunion13,
        Finset.prod_union hdisj13]
    have hle_σ : eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
        2 ^ S3.card * P.p ^ (P.α + ∑ q ∈ S3, Δ q) ≤ σ 1 (P.m ^ 2) := by
      rw [hσ_split, ← hS1_eq]
      have hpow_eq : P.p ^ (P.α + ∑ q ∈ S3, Δ q) =
          P.p ^ eulerPreimagesValSum P S1 * P.p ^ (eulerPreimagesValSum P S3 + ∑ q ∈ S3, Δ q) := by
        rw [← pow_add, ← add_assoc, hα_split]
      calc
        eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
            2 ^ S3.card * P.p ^ (P.α + ∑ q ∈ S3, Δ q)
            = (eulerPreimagesCofactorProd P * P.p ^ eulerPreimagesValSum P S1) *
              (2 ^ S3.card * P.p ^ (eulerPreimagesValSum P S3 + ∑ q ∈ S3, Δ q)) *
              (nonPreimageMProd P) ^ 2 := by rw [hpow_eq]; ring
        _ ≤ (eulerPreimagesCofactorProd P * P.p ^ eulerPreimagesValSum P S1) *
              (∏ q ∈ S3, σ 1 (q ^ (2 * P.m.factorization q))) *
              (∏ q ∈ Out, σ 1 (q ^ (2 * P.m.factorization q))) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hS3_le) hMout_le
    exact lt_of_le_of_lt hle_σ hσm2_lt
  -- Form (a): `Δ_a q = 2 * v_q`
  have hFormA : eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
      2 ^ S3.card * P.p ^ (P.α + E_a) < 2 * P.m ^ 2 := by
    have hsum_a : ∑ q ∈ S3, 2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = E_a := by
      rw [← Finset.mul_sum]; rfl
    rw [← hsum_a]
    refine hmaster_of_delta (fun q ↦ 2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ?_
    intro q hq3
    have hq : q ∈ eulerPreimages P := (Finset.mem_filter.mp hq3).1
    have hr3 : 3 ≤ eulerPreimageOrderQuot P q := (Finset.mem_filter.mp hq3).2
    have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have hq2e_le_σ : q ^ (2 * P.m.factorization q) ≤ σ 1 (q ^ (2 * P.m.factorization q)) :=
      (pow_lt_sigma_pp_dgv hq_pr (by omega)).le
    set v_q := (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
    have h3v_eq : v_q + 2 * v_q = 3 * v_q := by ring
    rw [h3v_eq]
    by_cases hd1 : eulerPreimageOrder P q = 1
    · have htypeI := (eulerPreimage_order_lte_core_dgv P hq).2.2.2.2.2.2.2.2.2.2.2.1 hd1
      have hbv : eulerPreimageLiftVal P q = v_q := htypeI.2.1
      have hineq := (hdecomp.2.2.2.2.2.2.2.2.1 hd1).2.1
      have h3v_le : 3 * v_q ≤ P.p * eulerPreimageLiftVal P q := by
        rw [hbv]; exact Nat.mul_le_mul_right v_q (by omega)
      exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right P.hp_prime.pos h3v_le))
        (le_trans hineq.le hq2e_le_σ)
    · have hineq := (hdecomp.2.2.2.2.2.2.2.2.2 hd1).2.2.2.1 hr3
      exact le_trans hineq.le hq2e_le_σ
  -- Form (b): `Δ_b q = (P.p - 2) * b_q + (if d_q = 1 then v_q else if b_q = 0 then 2 * v_q else 0)`
  have hFormB : eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
      2 ^ S3.card * P.p ^ (P.α + E_b) < 2 * P.m ^ 2 := by
    let Δb : ℕ → ℕ := fun q ↦
      (P.p - 2) * eulerPreimageLiftVal P q +
        (if eulerPreimageOrder P q = 1 then (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
         else if eulerPreimageLiftVal P q = 0 then
           2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
         else 0)
    have hsum_b : ∑ q ∈ S3, Δb q = E_b := by
      have h1 : ∑ q ∈ S3, Δb q =
          (P.p - 2) * (∑ q ∈ S3, eulerPreimageLiftVal P q) +
          ∑ q ∈ S3, (if eulerPreimageOrder P q = 1 then
              (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            else if eulerPreimageLiftVal P q = 0 then
              2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            else 0) := by
        dsimp only [Δb]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hlift_eq : ∑ q ∈ S3, eulerPreimageLiftVal P q = eulerPreimagesLiftSum P := by
        unfold eulerPreimagesLiftSum
        rw [← hunion13, Finset.sum_union hdisj13]
        have hzero : ∑ q ∈ S1, eulerPreimageLiftVal P q = 0 := by
          refine Finset.sum_eq_zero fun q hq1 ↦ ?_
          dsimp only [eulerPreimageLiftVal]
          rw [(Finset.mem_filter.mp hq1).2, Nat.factorization_one]
          rfl
        rw [hzero, zero_add]
      have hTI_sub : eulerPreimagesTypeI P ⊆ S3 := by
        intro q hqI
        have hq : q ∈ eulerPreimages P := (Finset.mem_filter.mp hqI).1
        have hd1 : eulerPreimageOrder P q = 1 := (Finset.mem_filter.mp hqI).2
        have hcore := eulerPreimage_order_lte_core_dgv P hq
        have hr_eq : eulerPreimageOrderQuot P q = 2 * P.m.factorization q + 1 := by
          have := hcore.2.2.2.2.2.2.2.2.1; rw [hd1, one_mul] at this; exact this
        exact Finset.mem_filter.mpr ⟨hq, by have := hcore.2.1; omega⟩
      have hTII0_sub : eulerPreimagesTypeIIRge3NoLift P ⊆ S3 := by
        intro q hq0
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq0).1, (Finset.mem_filter.mp hq0).2.2.1⟩
      have hdisj_I_II0 : Disjoint (eulerPreimagesTypeI P) (eulerPreimagesTypeIIRge3NoLift P) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hsum_extra : ∑ q ∈ S3, (if eulerPreimageOrder P q = 1 then
            (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
          else if eulerPreimageLiftVal P q = 0 then
            2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
          else 0) =
          eulerPreimagesValSum P (eulerPreimagesTypeI P) +
          2 * eulerPreimagesValSum P (eulerPreimagesTypeIIRge3NoLift P) := by
        have hsplit : ∑ q ∈ S3, (if eulerPreimageOrder P q = 1 then
              (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            else if eulerPreimageLiftVal P q = 0 then
              2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
            else 0) =
            ∑ q ∈ eulerPreimagesTypeI P ∪ eulerPreimagesTypeIIRge3NoLift P,
              (if eulerPreimageOrder P q = 1 then
                (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
              else if eulerPreimageLiftVal P q = 0 then
                2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
              else 0) := by
          symm
          refine Finset.sum_subset (Finset.union_subset hTI_sub hTII0_sub) fun q hq3 hq_not ↦ ?_
          have hq : q ∈ eulerPreimages P := (Finset.mem_filter.mp hq3).1
          have hr3 : 3 ≤ eulerPreimageOrderQuot P q := (Finset.mem_filter.mp hq3).2
          have hd_ne1 : eulerPreimageOrder P q ≠ 1 := fun hd1 ↦
            hq_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hd1⟩))
          have hd3 : 3 ≤ eulerPreimageOrder P q :=
            ((eulerPreimage_order_lte_core_dgv P hq).2.2.2.2.2.2.2.2.2.2.2.2 hd_ne1).1
          have hb_ne0 : eulerPreimageLiftVal P q ≠ 0 := fun hb0 ↦
            hq_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hd3, hr3, hb0⟩))
          simp only [hd_ne1, hb_ne0, ↓reduceIte]
        rw [hsplit, Finset.sum_union hdisj_I_II0]
        congr 1
        · unfold eulerPreimagesValSum
          refine Finset.sum_congr rfl fun q hqI ↦ ?_
          have hd1 : eulerPreimageOrder P q = 1 := (Finset.mem_filter.mp hqI).2
          simp only [hd1, ↓reduceIte]
        · unfold eulerPreimagesValSum
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq0 ↦ ?_
          obtain ⟨hd3, _, hb0⟩ := (Finset.mem_filter.mp hq0).2
          have hd_ne1 : eulerPreimageOrder P q ≠ 1 := by omega
          simp only [hd_ne1, hb0, ↓reduceIte]
      rw [h1, hlift_eq, hsum_extra, ← add_assoc]
    rw [← hsum_b]
    refine hmaster_of_delta Δb ?_
    intro q hq3
    have hq : q ∈ eulerPreimages P := (Finset.mem_filter.mp hq3).1
    have hr3 : 3 ≤ eulerPreimageOrderQuot P q := (Finset.mem_filter.mp hq3).2
    have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have hq2e_le_σ : q ^ (2 * P.m.factorization q) ≤ σ 1 (q ^ (2 * P.m.factorization q)) :=
      (pow_lt_sigma_pp_dgv hq_pr (by omega)).le
    set v_q := (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
    dsimp only [Δb]
    by_cases hd1 : eulerPreimageOrder P q = 1
    · simp only [hd1, ↓reduceIte]
      have hbv : eulerPreimageLiftVal P q = v_q :=
        ((eulerPreimage_order_lte_core_dgv P hq).2.2.2.2.2.2.2.2.2.2.2.1 hd1).2.1
      have hexp : v_q + ((P.p - 2) * eulerPreimageLiftVal P q + v_q) =
          P.p * eulerPreimageLiftVal P q := by
        rw [hbv]; zify [(show 2 ≤ P.p by omega)]; ring
      rw [hexp]
      exact le_trans (hdecomp.2.2.2.2.2.2.2.2.1 hd1).2.1.le hq2e_le_σ
    · simp only [hd1, ↓reduceIte]
      by_cases hb0 : eulerPreimageLiftVal P q = 0
      · simp only [hb0, mul_zero, zero_add, ↓reduceIte]
        rw [show v_q + 2 * v_q = 3 * v_q by ring]
        exact le_trans ((hdecomp.2.2.2.2.2.2.2.2.2 hd1).2.2.2.1 hr3).le hq2e_le_σ
      · simp only [hb0, add_zero, ↓reduceIte]
        exact le_trans ((hdecomp.2.2.2.2.2.2.2.2.2 hd1).2.2.2.2 (by omega)).le hq2e_le_σ
  -- Exact `ℕ` non-preimage factorization identities:
  have hs_dvd_m : P.s ∣ P.m := ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
  have hu_dvd_m : P.u ∣ P.m := ⟨P.s * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
  have hv_dvd_m : P.v ∣ P.m := ⟨P.s * P.u, by dsimp only [OddPerfectParams.m]; ring⟩
  have hs_eq : P.s = preimageSIn P * s_out := by
    unfold preimageSIn
    dsimp only [s_out]
    rw [← Finset.prod_union hdisj_out, hunion_all]
    exact (prod_factorization_eq_of_dvd_m_dgv P P.hs_pos hs_dvd_m).symm
  have hv_eq : P.v = preimageVIn P * v_out := by
    unfold preimageVIn
    dsimp only [v_out]
    rw [← Finset.prod_union hdisj_out, hunion_all]
    exact (prod_factorization_eq_of_dvd_m_dgv P P.hv_pos hv_dvd_m).symm
  have hMout_eq : nonPreimageMProd P = s_out * nonPreimageUOut P * v_out := by
    unfold nonPreimageMProd nonPreimageUOut
    dsimp only [s_out, v_out]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hfac : P.m.factorization q =
        P.s.factorization q + P.u.factorization q + P.v.factorization q := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne']
      simp only [FunLike.coe_add, Pi.add_apply]
    rw [hfac, pow_add, pow_add]
  have hMout_sq : (nonPreimageMProd P) ^ 2 = s_out * (nonPreimageUOut P) ^ 2 * h_out := by
    rw [hMout_eq]; dsimp only [h_out]; ring
  have hsv2_eq : P.s * P.v ^ 2 = preimageSIn P * (preimageVIn P) ^ 2 * h_out := by
    rw [hs_eq, hv_eq]; dsimp only [h_out]; ring
  exact ⟨hFormA, hFormB, hMout_sq, hs_eq, hv_eq, hsv2_eq⟩

/-- **Block 1, Thm 3 (`dris_unconditional_closures_from_global_valuation`)**:
Unconditional Dris (`P.m < P.p ^ P.α`) closures deduced directly from the global valuation
master inequality. -/
theorem dris_unconditional_closures_from_global_valuation
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) :
    let α_1 := eulerPreimagesValSum P (eulerPreimagesOrderOne P)
    let α_3 := eulerPreimagesValSum P (eulerPreimagesSurplus P)
    let E_a := 2 * α_3
    let E_b := (P.p - 2) * eulerPreimagesLiftSum P +
      eulerPreimagesValSum P (eulerPreimagesTypeI P) +
      2 * eulerPreimagesValSum P (eulerPreimagesTypeIIRge3NoLift P)
    2 * α_3 < P.α ∧
    P.α + 1 ≤ 2 * α_1 ∧
    (eulerPreimagesOrderOne P).Nonempty ∧
    E_b < P.α ∧
    (P.α + 2 ≤ P.p → eulerPreimagesLiftSum P = 0) ∧
    (P.α = 5 → eulerPreimagesLiftSum P = 0 ∧ 9 ≤ preimageSIn P * preimageVIn P) ∧
    eulerPreimagesCofactorProd P * P.s * (nonPreimageUOut P) ^ 2 *
      2 ^ (eulerPreimagesSurplus P).card * P.p ^ E_a < 4 * (preimageSIn P * preimageVIn P) ^ 2 ∧
    eulerPreimagesCofactorProd P * P.s * (nonPreimageUOut P) ^ 2 *
      2 ^ (eulerPreimagesSurplus P).card * P.p ^ E_b < 4 * (preimageSIn P * preimageVIn P) ^ 2 ∧
    4 ^ (eulerPreimagesOrderOne P).card * P.p ^ (P.α + 1) <
      (∏ q ∈ eulerPreimagesOrderOne P, q) ^ ((P.p - 1) / 2) := by
  intro α_1 α_3 E_a E_b
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hmaster := dris_global_valuation_master_inequality hodd P
  dsimp only at hmaster
  obtain ⟨hFA, hFB, hMout_sq, hs_eq, hv_eq, hsv2_eq⟩ := hmaster
  set S1 := eulerPreimagesOrderOne P
  set S3 := eulerPreimagesSurplus P
  have hS_sub : eulerPreimages P ⊆ P.m.primeFactors := Finset.filter_subset _ _
  have hKcof_pos : 1 ≤ eulerPreimagesCofactorProd P := by
    unfold eulerPreimagesCofactorProd
    exact Finset.one_le_prod fun q hq1 ↦ by
      have hq : q ∈ eulerPreimages P := (Finset.mem_filter.mp hq1).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS_sub hq)
      have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) := sigma_pp_pos_dgv hq_pr _
      exact Nat.div_pos (Nat.le_of_dvd hσ_pos (Nat.ordProj_dvd _ P.p)) (pow_pos P.hp_prime.pos _)
  have hMout_pos : 1 ≤ nonPreimageMProd P := by
    unfold nonPreimageMProd
    exact Finset.one_le_prod fun q hq ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos
  have hE_lt_of_master : ∀ E : ℕ, (S3 = ∅ → E = 0) →
      eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
        2 ^ S3.card * P.p ^ (P.α + E) < 2 * P.m ^ 2 → E < P.α := by
    intro E hE0 hM
    rcases S3.eq_empty_or_nonempty with hS3_emp | hS3_ne
    · rw [hE0 hS3_emp]; omega
    · have h2le : 2 ≤ 2 ^ S3.card := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ S3.card := Nat.pow_le_pow_right (by decide) (Finset.card_pos.mpr hS3_ne)
      have h1 : 2 * P.p ^ (P.α + E) ≤
          eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
            2 ^ S3.card * P.p ^ (P.α + E) := by
        have hcoef : 2 ≤ eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 * 2 ^ S3.card := by
          have h11 : 1 ≤ eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 :=
            Nat.mul_pos hKcof_pos (pow_pos hMout_pos 2)
          calc 2 = 1 * 2 := (one_mul 2).symm
            _ ≤ (eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2) * 2 ^ S3.card :=
                Nat.mul_le_mul h11 h2le
        exact Nat.mul_le_mul_right _ hcoef
      have hm2_lt : 2 * P.m ^ 2 < 2 * P.p ^ (2 * P.α) := by
        have hsq : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
        rw [← pow_mul, mul_comm P.α 2] at hsq
        exact Nat.mul_lt_mul_of_pos_left hsq (by decide)
      have hpow_lt : P.p ^ (P.α + E) < P.p ^ (2 * P.α) :=
        Nat.lt_of_mul_lt_mul_left (lt_trans (lt_of_le_of_lt h1 hM) hm2_lt)
      have hexp_lt : P.α + E < 2 * P.α := (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hpow_lt
      omega
  have hEa_lt : 2 * α_3 < P.α := by
    refine hE_lt_of_master E_a (fun hemp ↦ ?_) hFA
    dsimp only [E_a, α_3, eulerPreimagesValSum]
    rw [show eulerPreimagesSurplus P = ∅ from hemp, Finset.sum_empty, mul_zero]
  have hEb_lt : E_b < P.α := by
    refine hE_lt_of_master E_b (fun hemp ↦ ?_) hFB
    have hS3_emp : eulerPreimagesSurplus P = ∅ := hemp
    have hS1_eq_all : S1 = eulerPreimages P := by
      ext q
      simp only [S1, eulerPreimagesOrderOne, Finset.mem_filter]
      constructor
      · exact fun h ↦ h.1
      · intro hq
        have hr_odd := (eulerPreimage_order_lte_decomposition hodd P hq).2.2.2.2.1
        refine ⟨hq, ?_⟩
        by_contra hne1
        have hr3 : 3 ≤ eulerPreimageOrderQuot P q := by rcases hr_odd with ⟨t, ht⟩; omega
        have hmem : q ∈ eulerPreimagesSurplus P := Finset.mem_filter.mpr ⟨hq, hr3⟩
        rw [hS3_emp] at hmem
        exact Finset.notMem_empty q hmem
    have hlift0 : eulerPreimagesLiftSum P = 0 := by
      unfold eulerPreimagesLiftSum
      rw [← hS1_eq_all]
      refine Finset.sum_eq_zero fun q hq1 ↦ ?_
      dsimp only [eulerPreimageLiftVal]
      rw [(Finset.mem_filter.mp hq1).2, Nat.factorization_one]
      rfl
    have hTI_emp : eulerPreimagesTypeI P = ∅ := by
      ext q
      simp only [eulerPreimagesTypeI, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hq hd1
      have hcore := eulerPreimage_order_lte_core_dgv P hq
      have hr_eq : eulerPreimageOrderQuot P q = 2 * P.m.factorization q + 1 := by
        have := hcore.2.2.2.2.2.2.2.2.1; rw [hd1, one_mul] at this; exact this
      have hmem : q ∈ eulerPreimagesSurplus P := Finset.mem_filter.mpr ⟨hq, by have := hcore.2.1; omega⟩
      rw [hS3_emp] at hmem
      exact Finset.notMem_empty q hmem
    have hTII0_emp : eulerPreimagesTypeIIRge3NoLift P = ∅ := by
      ext q
      simp only [eulerPreimagesTypeIIRge3NoLift, Finset.mem_filter, Finset.notMem_empty, iff_false,
        not_and]
      intro hq _ hr3 _
      have hmem : q ∈ eulerPreimagesSurplus P := Finset.mem_filter.mpr ⟨hq, hr3⟩
      rw [hS3_emp] at hmem
      exact Finset.notMem_empty q hmem
    dsimp only [E_b, eulerPreimagesValSum]
    rw [hlift0, hTI_emp, hTII0_emp, Finset.sum_empty]
    omega
  have hα_split : α_1 + α_3 = P.α := by
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
    have hunion13 : S1 ∪ S3 = eulerPreimages P := by
      ext q
      simp only [Finset.mem_union, S1, S3, eulerPreimagesOrderOne, eulerPreimagesSurplus,
        Finset.mem_filter]
      constructor
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      · intro hq
        rcases (eulerPreimage_order_lte_decomposition hodd P hq).2.2.2.2.1 with ⟨t, ht⟩
        by_cases ht0 : t = 0
        · left; exact ⟨hq, by omega⟩
        · right; exact ⟨hq, by omega⟩
    dsimp only [α_1, α_3, eulerPreimagesValSum]
    rw [← Finset.sum_union hdisj13, hunion13]
    exact (eulerPreimages_sum_factorization_and_card_bounds P).1
  have hα1_ge : P.α + 1 ≤ 2 * α_1 := by omega
  have hS1_ne : S1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hα1_0 : α_1 = 0 := by
      dsimp only [α_1, eulerPreimagesValSum]
      rw [show eulerPreimagesOrderOne P = ∅ from hemp, Finset.sum_empty]
    omega
  have hlift_zero : P.α + 2 ≤ P.p → eulerPreimagesLiftSum P = 0 := by
    intro hle
    by_contra hne0
    have h1 : 1 ≤ eulerPreimagesLiftSum P := Nat.pos_of_ne_zero hne0
    have h2 : P.p - 2 ≤ (P.p - 2) * eulerPreimagesLiftSum P := Nat.le_mul_of_pos_right _ h1
    omega
  -- `s_in * v_in` reduction from master inequality:
  have hs_in_pos : 0 < preimageSIn P := by
    unfold preimageSIn
    exact Finset.prod_pos fun q hq ↦ pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hq)).pos _
  have hs_out_pos : 0 < ∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q :=
    Finset.prod_pos fun q hq ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
  have hv_out_pos : 0 < ∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.v.factorization q :=
    Finset.prod_pos fun q hq ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
  have hh_out_pos : 0 < (∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q) *
      (∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.v.factorization q) ^ 2 :=
    Nat.mul_pos hs_out_pos (pow_pos hv_out_pos 2)
  have hsv_of_master : ∀ E : ℕ,
      eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
        2 ^ S3.card * P.p ^ (P.α + E) < 2 * P.m ^ 2 →
      eulerPreimagesCofactorProd P * P.s * (nonPreimageUOut P) ^ 2 *
        2 ^ S3.card * P.p ^ E < 4 * (preimageSIn P * preimageVIn P) ^ 2 := by
    intro E hM
    have hpα_lt_2sv2 : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
      rw [← P.hsigma_p]; exact pow_lt_sigma_pp_dgv P.hp_prime hα1
    have h2m2_lt : 2 * P.m ^ 2 < 4 * (P.s * P.v ^ 2) * P.p ^ P.α := by
      have hm2_lt : P.m ^ 2 < P.p ^ P.α * (2 * P.s * P.v ^ 2) := by
        rw [sq]
        exact Nat.mul_lt_mul'' hm_lt (lt_trans hm_lt hpα_lt_2sv2)
      calc 2 * P.m ^ 2 < 2 * (P.p ^ P.α * (2 * P.s * P.v ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left hm2_lt (by decide)
        _ = 4 * (P.s * P.v ^ 2) * P.p ^ P.α := by ring
    have hstep1 : eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
        2 ^ S3.card * P.p ^ E < 4 * (P.s * P.v ^ 2) := by
      have hmul : (eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
          2 ^ S3.card * P.p ^ E) * P.p ^ P.α < (4 * (P.s * P.v ^ 2)) * P.p ^ P.α := by
        calc
          (eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
              2 ^ S3.card * P.p ^ E) * P.p ^ P.α
              = eulerPreimagesCofactorProd P * (nonPreimageMProd P) ^ 2 *
                2 ^ S3.card * P.p ^ (P.α + E) := by rw [pow_add]; ring
          _ < 2 * P.m ^ 2 := hM
          _ < 4 * (P.s * P.v ^ 2) * P.p ^ P.α := h2m2_lt
      exact Nat.lt_of_mul_lt_mul_right hmul
    rw [hMout_sq, hsv2_eq] at hstep1
    have hstep2 : eulerPreimagesCofactorProd P *
        (∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q) *
        (nonPreimageUOut P) ^ 2 * 2 ^ S3.card * P.p ^ E <
        4 * (preimageSIn P * (preimageVIn P) ^ 2) := by
      have hmul : (eulerPreimagesCofactorProd P *
          (∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q) *
          (nonPreimageUOut P) ^ 2 * 2 ^ S3.card * P.p ^ E) *
          ((∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q) *
            (∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.v.factorization q) ^ 2) <
          (4 * (preimageSIn P * (preimageVIn P) ^ 2)) *
          ((∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q) *
            (∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.v.factorization q) ^ 2) := by
        linarith only [hstep1]
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hmul_sin := Nat.mul_lt_mul_of_pos_left hstep2 hs_in_pos
    have hL : preimageSIn P * (eulerPreimagesCofactorProd P *
        (∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q) *
        (nonPreimageUOut P) ^ 2 * 2 ^ S3.card * P.p ^ E) =
        eulerPreimagesCofactorProd P * P.s * (nonPreimageUOut P) ^ 2 * 2 ^ S3.card * P.p ^ E := by
      set s_out' := ∏ q ∈ P.m.primeFactors \ eulerPreimages P, q ^ P.s.factorization q
      have hs_eq' : P.s = preimageSIn P * s_out' := hs_eq
      rw [hs_eq']; ring
    have hR : preimageSIn P * (4 * (preimageSIn P * (preimageVIn P) ^ 2)) =
        4 * (preimageSIn P * preimageVIn P) ^ 2 := by ring
    rw [hL, hR] at hmul_sin
    exact hmul_sin
  have hsv_A := hsv_of_master E_a hFA
  have hsv_B := hsv_of_master E_b hFB
  -- Specialization `P.α = 5`:
  have hα5_close : P.α = 5 → eulerPreimagesLiftSum P = 0 ∧ 9 ≤ preimageSIn P * preimageVIn P := by
    intro hα5
    have hk3 : 3 ∣ (P.α + 1) / 2 := by rw [hα5]
    have hp13 : 13 ≤ P.p :=
      (alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P (by omega) hk3).2.2.2.2.1
    have hlift0 : eulerPreimagesLiftSum P = 0 := hlift_zero (by omega)
    have h217 : 217 ≤ P.s :=
      ((alpha_ge_five_lock_b_run3_coupling n hodd hperf P (by omega)).2.2.2.2.2.2 hk3).1
    have hu_out_pos : 1 ≤ nonPreimageUOut P := by
      unfold nonPreimageUOut
      exact Finset.one_le_prod fun q hq ↦
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos
    have hPs_lt : P.s < 4 * (preimageSIn P * preimageVIn P) ^ 2 := by
      have hle : P.s ≤ eulerPreimagesCofactorProd P * P.s * (nonPreimageUOut P) ^ 2 *
          2 ^ S3.card * P.p ^ E_a := by
        have h1 : 1 ≤ eulerPreimagesCofactorProd P := hKcof_pos
        have h2 : 1 ≤ (nonPreimageUOut P) ^ 2 := Nat.one_le_pow 2 _ hu_out_pos
        have h3 : 1 ≤ 2 ^ S3.card := Nat.one_le_pow _ _ (by decide)
        have h4 : 1 ≤ P.p ^ E_a := Nat.one_le_pow _ _ P.hp_prime.pos
        have h12 : 1 ≤ eulerPreimagesCofactorProd P * (nonPreimageUOut P) ^ 2 *
            2 ^ S3.card * P.p ^ E_a :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
        calc P.s = P.s * 1 := (mul_one P.s).symm
          _ ≤ P.s * (eulerPreimagesCofactorProd P * (nonPreimageUOut P) ^ 2 *
                2 ^ S3.card * P.p ^ E_a) := Nat.mul_le_mul_left P.s h12
          _ = eulerPreimagesCofactorProd P * P.s * (nonPreimageUOut P) ^ 2 *
                2 ^ S3.card * P.p ^ E_a := by ring
      exact lt_of_le_of_lt hle hsv_A
    have hsv_odd : Odd (preimageSIn P * preimageVIn P) := by
      have hdvd_sv : preimageSIn P * preimageVIn P ∣ P.s * P.v :=
        mul_dvd_mul ⟨_, hs_eq⟩ ⟨_, hv_eq⟩
      have hdvd_m : P.s * P.v ∣ P.m := ⟨P.u, by dsimp only [OddPerfectParams.m]; ring⟩
      have hdvd_n : P.m ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
      exact odd_of_dvd_odd_dgv hodd (dvd_trans hdvd_sv (dvd_trans hdvd_m hdvd_n))
    have hge9 : 9 ≤ preimageSIn P * preimageVIn P := by
      rcases hsv_odd with ⟨t, ht⟩
      have h217' : 217 < 4 * (2 * t + 1) ^ 2 := by rw [← ht]; omega
      rw [ht]
      by_contra hlt
      have ht3 : t ≤ 3 := by omega
      nlinarith only [h217', ht3]
    exact ⟨hlift0, hge9⟩
  -- `S_p^{(1)}` product bound: `4 ^ |S_p^{(1)}| * P.p ^ (P.α + 1) < (∏ q ∈ S_p^{(1)}, q) ^ ((P.p - 1) / 2)`
  have hS1_prod_lt : 4 ^ S1.card * P.p ^ (P.α + 1) < (∏ q ∈ S1, q) ^ ((P.p - 1) / 2) := by
    have hper_q : ∀ q ∈ S1,
        4 * P.p ^ (2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) <
          q ^ ((P.p - 1) / 2) := by
      intro q hq1
      have hq : q ∈ eulerPreimages P := (Finset.mem_filter.mp hq1).1
      have hr1 : eulerPreimageOrderQuot P q = 1 := (Finset.mem_filter.mp hq1).2
      have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq
      have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
      have hq_odd : Odd q := by
        have hq_n : q ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
        exact odd_of_dvd_odd_dgv hodd hq_n
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, ht⟩; omega
      have hd_eq : eulerPreimageOrder P q = 2 * P.m.factorization q + 1 := by
        have := hdecomp.2.2.2.2.2.1; rw [hr1, mul_one] at this; exact this
      have hd_odd : Odd (eulerPreimageOrder P q) := hdecomp.2.1
      have hd_dvd : eulerPreimageOrder P q ∣ P.p - 1 := hdecomp.2.2.1
      have h4d_dvd : 4 * eulerPreimageOrder P q ∣ P.p - 1 := by
        have h4 : 4 ∣ P.p - 1 := by have := P.hp4; omega
        have hcop4d : Nat.Coprime 4 (eulerPreimageOrder P q) := by
          simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using hd_odd.coprime_two_left.pow_left 2
        exact hcop4d.mul_dvd_of_dvd_of_dvd h4 hd_dvd
      have h4d_le : 4 * eulerPreimageOrder P q ≤ P.p - 1 :=
        Nat.le_of_dvd (by have := p_ge_five_dgv P; omega) h4d_dvd
      have h2_2e1_le : 2 * (2 * P.m.factorization q + 1) ≤ (P.p - 1) / 2 := by
        rw [← hd_eq]; omega
      have hσ_pos : 0 < σ 1 (q ^ (2 * P.m.factorization q)) := sigma_pp_pos_dgv hq_pr _
      have hpv_le : P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤
          σ 1 (q ^ (2 * P.m.factorization q)) :=
        Nat.le_of_dvd hσ_pos (Nat.ordProj_dvd _ P.p)
      have h2pv_lt : 2 * P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p <
          q ^ (2 * P.m.factorization q + 1) := by
        have h1 := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * P.m.factorization q)
        have h2le : 2 ≤ q - 1 := by omega
        calc
          2 * P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
              ≤ (q - 1) * σ 1 (q ^ (2 * P.m.factorization q)) := Nat.mul_le_mul h2le hpv_le
          _ < q ^ (2 * P.m.factorization q + 1) := by omega
      have hsq : (2 * P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ^ 2 <
          (q ^ (2 * P.m.factorization q + 1)) ^ 2 :=
        Nat.pow_lt_pow_left h2pv_lt (by decide)
      calc
        4 * P.p ^ (2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
            = (2 * P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm _ 2]; norm_num
        _ < (q ^ (2 * P.m.factorization q + 1)) ^ 2 := hsq
        _ = q ^ (2 * (2 * P.m.factorization q + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ q ^ ((P.p - 1) / 2) := Nat.pow_le_pow_right hq_pr.pos h2_2e1_le
    have hprod_lt : (∏ q ∈ S1,
        (4 * P.p ^ (2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))) <
        ∏ q ∈ S1, q ^ ((P.p - 1) / 2) := by
      obtain ⟨q₀, hq₀⟩ := hS1_ne
      rw [← Finset.mul_prod_erase S1 _ hq₀, ← Finset.mul_prod_erase S1 _ hq₀]
      have hrest_le :
          (∏ q ∈ S1.erase q₀,
            (4 * P.p ^ (2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))) ≤
          ∏ q ∈ S1.erase q₀, q ^ ((P.p - 1) / 2) :=
        Finset.prod_le_prod fun q hq ↦ (hper_q q (Finset.mem_of_mem_erase hq)).le
      have hrest_pos : 0 < ∏ q ∈ S1.erase q₀, q ^ ((P.p - 1) / 2) :=
        Finset.prod_pos fun q hq ↦
          pow_pos (Nat.prime_of_mem_primeFactors (hS_sub (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase hq)).1)).pos _
      calc
        4 * P.p ^ (2 * (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p) *
            ∏ q ∈ S1.erase q₀,
              (4 * P.p ^ (2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))
            ≤ 4 * P.p ^ (2 * (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p) *
              ∏ q ∈ S1.erase q₀, q ^ ((P.p - 1) / 2) := Nat.mul_le_mul_left _ hrest_le
        _ < q₀ ^ ((P.p - 1) / 2) * ∏ q ∈ S1.erase q₀, q ^ ((P.p - 1) / 2) :=
              Nat.mul_lt_mul_of_pos_right (hper_q q₀ hq₀) hrest_pos
    have hL_eq : (∏ q ∈ S1,
        (4 * P.p ^ (2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))) =
        4 ^ S1.card * P.p ^ (2 * α_1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, prod_pow_eq_pow_sum_dgv, ← Finset.mul_sum]
      rfl
    have hR_eq : (∏ q ∈ S1, q ^ ((P.p - 1) / 2)) = (∏ q ∈ S1, q) ^ ((P.p - 1) / 2) :=
      Finset.prod_pow S1 ((P.p - 1) / 2) (fun q ↦ q)
    rw [hL_eq, hR_eq] at hprod_lt
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right P.hp_prime.pos hα1_ge)) hprod_lt
  exact ⟨hEa_lt, hα1_ge, hS1_ne, hEb_lt, hlift_zero, hα5_close, hsv_A, hsv_B, hS1_prod_lt⟩

/-- **Block 1, Thm 4 (`fermat_euler_prime_dris_and_tierC`)**:
Unconditional (NO `P.m < P.p ^ P.α` hypothesis!): if the Euler prime is a Fermat prime
`P.p = 2 ^ k + 1`, then EVERY Euler preimage is Type I, forcing BOTH `P.p ^ P.α < P.m`
(Dris's inequality) AND `4 * P.p * (radical n) ^ 2 < n` (strong Tier C). -/
theorem fermat_euler_prime_dris_and_tierC {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    ∀ k : ℕ, P.p = 2 ^ k + 1 → P.p ^ P.α < P.m ∧ 4 * P.p * (radical n) ^ 2 < n := by
  intro k hpk
  have hS_sub : eulerPreimages P ⊆ P.m.primeFactors := Finset.filter_subset _ _
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hall_typeI : ∀ q ∈ eulerPreimages P,
      eulerPreimageOrder P q = 1 ∧
      eulerPreimageLiftVal P q = (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∧
      (2 * P.p + 1) ^ eulerPreimageLiftVal P q ≤ q ^ (P.m.factorization q - 1) := by
    intro q hq
    have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq
    have hd_odd : Odd (eulerPreimageOrder P q) := hdecomp.2.1
    have hd_dvd : eulerPreimageOrder P q ∣ 2 ^ k := by
      have := hdecomp.2.2.1; rwa [hpk, Nat.add_sub_cancel] at this
    have hcop : Nat.Coprime (eulerPreimageOrder P q) (2 ^ k) :=
      (hd_odd.coprime_two_right).pow_right k
    have hd1 : eulerPreimageOrder P q = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
    have hbv : eulerPreimageLiftVal P q =
        (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p :=
      ((eulerPreimage_order_lte_core_dgv P hq).2.2.2.2.2.2.2.2.2.2.2.1 hd1).2.1
    exact ⟨hd1, hbv, (hdecomp.2.2.2.2.2.2.2.2.1 hd1).2.2⟩
  -- Multiply `(2 * P.p + 1) ^ b_q ≤ q ^ (e_q - 1)` over all `q ∈ S_p`:
  have hpow_le_K : (2 * P.p + 1) ^ P.α ≤ P.m / radical P.m := by
    obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
    have hK_pos : 0 < P.m / radical P.m := by
      have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
      rcases Nat.eq_zero_or_pos (P.m / radical P.m) with h0 | hp
      · rw [h0, zero_mul] at hKm; omega
      · exact hp
    have hsum_b : ∑ q ∈ eulerPreimages P, eulerPreimageLiftVal P q = P.α := by
      rw [← (eulerPreimages_sum_factorization_and_card_bounds P).1]
      exact Finset.sum_congr rfl fun q hq ↦ (hall_typeI q hq).2.1
    have hprod_le : (2 * P.p + 1) ^ P.α ≤ ∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1) := by
      rw [← hsum_b, ← prod_pow_eq_pow_sum_dgv]
      exact Finset.prod_le_prod fun q hq ↦ (hall_typeI q hq).2.2
    exact le_trans hprod_le
      (Nat.le_of_dvd hK_pos (prod_pow_sub_one_dvd_m_div_rad_dgv P (eulerPreimages P) hS_sub))
  -- Deduce `P.p ^ P.α < P.m` and `4 * P.p * (radical n) ^ 2 < n`:
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_le_m : P.m / radical P.m ≤ P.m := Nat.div_le_self P.m (radical P.m)
  have hpα_lt_m : P.p ^ P.α < P.m := by
    have hstrict : P.p ^ P.α < (2 * P.p + 1) ^ P.α :=
      Nat.pow_lt_pow_left (by have := P.hp_prime.pos; omega) (by omega)
    exact lt_of_lt_of_le hstrict (le_trans hpow_le_K hK_le_m)
  have htierC : 4 * P.p * (radical n) ^ 2 < n := by
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have h2p_lt_K : 2 * P.p < P.m / radical P.m := by
      have h1 : 2 * P.p + 1 ≤ (2 * P.p + 1) ^ P.α := Nat.le_self_pow (by omega) _
      omega
    have hsq : 4 * P.p ^ 2 < (P.m / radical P.m) ^ 2 := by
      calc 4 * P.p ^ 2 = (2 * P.p) ^ 2 := by ring
        _ < (P.m / radical P.m) ^ 2 := Nat.pow_lt_pow_left h2p_lt_K (by decide)
    have h4p2_lt_m2 : 4 * P.p ^ 2 * (radical P.m) ^ 2 < P.m ^ 2 := by
      calc
        4 * P.p ^ 2 * (radical P.m) ^ 2
            < (P.m / radical P.m) ^ 2 * (radical P.m) ^ 2 :=
              Nat.mul_lt_mul_of_pos_right hsq (pow_pos hrad_pos 2)
        _ = ((P.m / radical P.m) * radical P.m) ^ 2 := by ring
        _ = P.m ^ 2 := by rw [hKm]
    have hpow_le : P.p ^ 1 ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα1
    calc
      4 * P.p * (radical n) ^ 2
          = P.p ^ 1 * (4 * P.p ^ 2 * (radical P.m) ^ 2) := by rw [hrad_n]; ring
      _ ≤ P.p ^ P.α * (4 * P.p ^ 2 * (radical P.m) ^ 2) := Nat.mul_le_mul_right _ hpow_le
      _ < P.p ^ P.α * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left h4p2_lt_m2 (pow_pos P.hp_prime.pos _)
      _ = n := P.hn_eq.symm
  exact ⟨hpα_lt_m, htierC⟩

/-- **Block 1, Thm 5a (`euler_prime_min_order_K_lower_bound`)**:
General minimum-order bound on `K = P.m / radical P.m` (pure `ℕ`, zero *abc*), specialization to
`P.p % 3 = 2` (`P.p ^ P.α < 2 * K ^ 4`), and the crisp Dris bonus corollary (`K ∣ P.u * P.v`,
`P.m < P.p ^ P.α → K < 2 * P.v ^ 2`, and `P.p % 3 = 2 → P.m < P.p ^ P.α → P.p ^ P.α < 32 * P.v ^ 8`). -/
theorem euler_prime_min_order_K_lower_bound {n : ℕ} (P : OddPerfectParams n) :
    (∀ E : ℕ, 2 ≤ E → 2 * E + 1 ≤ P.p →
      (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ < 2 * E + 1 → ¬ ℓ ∣ P.p - 1) →
      P.p ^ ((E - 1) * P.α) < 2 ^ (E - 1) * (P.m / radical P.m) ^ (2 * E)) ∧
    (P.p % 3 = 2 → P.p ^ P.α < 2 * (P.m / radical P.m) ^ 4) ∧
    (P.m / radical P.m ∣ P.u * P.v) ∧
    (P.m < P.p ^ P.α → P.m / radical P.m < 2 * P.v ^ 2) ∧
    (P.p % 3 = 2 → P.m < P.p ^ P.α → P.p ^ P.α < 32 * P.v ^ 8) := by
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hp5 : 5 ≤ P.p := p_ge_five_dgv P
  have hS_sub : eulerPreimages P ⊆ P.m.primeFactors := Finset.filter_subset _ _
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < P.m / radical P.m := by
    rcases Nat.eq_zero_or_pos (P.m / radical P.m) with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hgen : ∀ E : ℕ, 2 ≤ E → 2 * E + 1 ≤ P.p →
      (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ℓ < 2 * E + 1 → ¬ ℓ ∣ P.p - 1) →
      P.p ^ ((E - 1) * P.α) < 2 ^ (E - 1) * (P.m / radical P.m) ^ (2 * E) := by
    intro E hE2 h2Ep hno_ell
    have hall_geE : ∀ q ∈ eulerPreimages P, E ≤ P.m.factorization q := by
      intro q hq
      have hcore := eulerPreimage_order_lte_core_dgv P hq
      by_cases hd1 : eulerPreimageOrder P q = 1
      · obtain ⟨_, _, hb1, hpb_dvd⟩ := hcore.2.2.2.2.2.2.2.2.2.2.2.1 hd1
        have hp_le : P.p ≤ 2 * P.m.factorization q + 1 :=
          le_trans (Nat.le_self_pow (by omega) P.p) (Nat.le_of_dvd (by omega) hpb_dvd)
        omega
      · have hd3 : 3 ≤ eulerPreimageOrder P q :=
          (hcore.2.2.2.2.2.2.2.2.2.2.2.2 hd1).1
        have hd_odd : Odd (eulerPreimageOrder P q) := hcore.2.2.2.2.1
        have hd_dvd_pm1 : eulerPreimageOrder P q ∣ P.p - 1 := hcore.2.2.2.2.2.1
        have hd_dvd_2e1 : eulerPreimageOrder P q ∣ 2 * P.m.factorization q + 1 :=
          hcore.2.2.2.2.2.2.1
        set ℓ := (eulerPreimageOrder P q).minFac
        have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
        have hℓ_dvd_d : ℓ ∣ eulerPreimageOrder P q := Nat.minFac_dvd _
        have hℓ_odd : Odd ℓ := odd_of_dvd_odd_dgv hd_odd hℓ_dvd_d
        have hℓ3 : 3 ≤ ℓ := by have := hℓ_pr.two_le; rcases hℓ_odd with ⟨t, ht⟩; omega
        have hℓ_dvd_pm1 : ℓ ∣ P.p - 1 := dvd_trans hℓ_dvd_d hd_dvd_pm1
        have hℓ_ge : 2 * E + 1 ≤ ℓ := by
          by_contra hlt
          exact hno_ell ℓ hℓ_pr hℓ3 (by omega) hℓ_dvd_pm1
        have hd_le_2e1 : eulerPreimageOrder P q ≤ 2 * P.m.factorization q + 1 :=
          Nat.le_of_dvd (by omega) hd_dvd_2e1
        have hℓ_le_d : ℓ ≤ eulerPreimageOrder P q := Nat.le_of_dvd (by omega) hℓ_dvd_d
        omega
    have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P) hS_sub).2
    have hval_α : eulerPreimagesValSum P (eulerPreimages P) = P.α :=
      (eulerPreimages_sum_factorization_and_card_bounds P).1
    rw [hval_α] at hmir
    have hpow_lt : (P.p ^ P.α) ^ (E - 1) <
        (2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2) ^ (E - 1) :=
      Nat.pow_lt_pow_left hmir (by omega)
    have hprod_le : ((∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2) ^ (E - 1) ≤
        (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ^ (2 * E) := by
      rw [← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS_sub hq)
      have heE : E ≤ P.m.factorization q := hall_geE q hq
      rw [← pow_mul, ← pow_mul]
      refine Nat.pow_le_pow_right hq_pr.pos ?_
      zify [(show 1 ≤ E by omega), (show 1 ≤ P.m.factorization q by omega)]
      nlinarith
    have hK_ge : (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ≤ P.m / radical P.m :=
      Nat.le_of_dvd hK_pos (prod_pow_sub_one_dvd_m_div_rad_dgv P (eulerPreimages P) hS_sub)
    rw [← pow_mul, mul_comm P.α (E - 1)] at hpow_lt
    calc
      P.p ^ ((E - 1) * P.α)
          < (2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2) ^ (E - 1) := hpow_lt
      _ = 2 ^ (E - 1) * ((∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2) ^ (E - 1) :=
            mul_pow _ _ _
      _ ≤ 2 ^ (E - 1) * (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ^ (2 * E) :=
            Nat.mul_le_mul_left _ hprod_le
      _ ≤ 2 ^ (E - 1) * (P.m / radical P.m) ^ (2 * E) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK_ge (2 * E))
  have hp32 : P.p % 3 = 2 → P.p ^ P.α < 2 * (P.m / radical P.m) ^ 4 := by
    intro hmod3
    have h2 := hgen 2 (le_refl 2) (by omega) fun ℓ hℓ hℓ3 hℓ5 hdvd ↦ by
      have hℓeq : ℓ = 3 := by
        rcases (show ℓ = 3 ∨ ℓ = 4 by omega) with rfl | rfl
        · rfl
        · exact absurd hℓ (by norm_num)
      rw [hℓeq] at hdvd
      rcases hdvd with ⟨t, ht⟩
      omega
    simpa only [show 2 - 1 = 1 by decide, one_mul, pow_one, show 2 * 2 = 4 by decide] using h2
  have hK_dvd_uv : P.m / radical P.m ∣ P.u * P.v := by
    have hs_rad : radical P.s = P.s := by
      have hs_eq : ∏ q ∈ P.s.primeFactors, q ^ P.s.factorization q = P.s := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self P.hs_pos.ne'
      unfold radical
      conv_rhs => rw [← hs_eq]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hge1 : 1 ≤ P.s.factorization q :=
        (hq_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
      have hle1 : P.s.factorization q ≤ 1 := by
        by_contra hgt
        have hsq : q ^ 2 ∣ P.s := (hq_pr.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
        exact hq_pr.not_isUnit (P.hs_squarefree q (by simpa only [sq] using hsq))
      rw [show P.s.factorization q = 1 by omega, pow_one]
    have hs_dvd_radm : P.s ∣ radical P.m := by
      rw [← hs_rad]
      unfold radical
      exact Finset.prod_dvd_prod_of_subset _ _ _
        (Nat.primeFactors_mono ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩ hm_pos.ne')
    rcases hs_dvd_radm with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : P.s * (P.u * P.v) = P.s * (P.m / radical P.m * t) := by
      calc P.s * (P.u * P.v) = P.m := by dsimp only [OddPerfectParams.m]; ring
        _ = (P.m / radical P.m) * radical P.m := hKm.symm
        _ = (P.m / radical P.m) * (P.s * t) := by rw [ht]
        _ = P.s * (P.m / radical P.m * t) := by ring
    exact Nat.eq_of_mul_eq_mul_left P.hs_pos hmul
  have hK_lt_2v2 : P.m < P.p ^ P.α → P.m / radical P.m < 2 * P.v ^ 2 := by
    intro hm_lt
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hu_lt_2v : P.u < 2 * P.v := by
      have hpα_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
        rw [← P.hsigma_p]; exact pow_lt_sigma_pp_dgv P.hp_prime hα1
      have hmul : (P.s * P.v) * P.u < (P.s * P.v) * (2 * P.v) := by
        calc (P.s * P.v) * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
          _ < P.p ^ P.α := hm_lt
          _ < 2 * P.s * P.v ^ 2 := hpα_lt
          _ = (P.s * P.v) * (2 * P.v) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have huv_lt : P.u * P.v < 2 * P.v ^ 2 := by
      calc P.u * P.v < (2 * P.v) * P.v := Nat.mul_lt_mul_of_pos_right hu_lt_2v P.hv_pos
        _ = 2 * P.v ^ 2 := by ring
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos) hK_dvd_uv) huv_lt
  have hp32_dris : P.p % 3 = 2 → P.m < P.p ^ P.α → P.p ^ P.α < 32 * P.v ^ 8 := by
    intro hmod3 hm_lt
    have h1 := hp32 hmod3
    have h2 := hK_lt_2v2 hm_lt
    have hpow : (P.m / radical P.m) ^ 4 < (2 * P.v ^ 2) ^ 4 := Nat.pow_lt_pow_left h2 (by decide)
    calc P.p ^ P.α < 2 * (P.m / radical P.m) ^ 4 := h1
      _ < 2 * (2 * P.v ^ 2) ^ 4 := Nat.mul_lt_mul_of_pos_left hpow (by decide)
      _ = 32 * P.v ^ 8 := by ring
  exact ⟨hgen, hp32, hK_dvd_uv, hK_lt_2v2, hp32_dris⟩

/-- **Block 1, Thm 5b (`resLockBAlpha5_euler_prime_pred_gcd_1155`)**:
In `ResLockBAlpha5`, `gcd(P.p - 1, 1155) > 1`, i.e., `3 ∣ P.p - 1 ∨ 5 ∣ P.p - 1 ∨ 7 ∣ P.p - 1 ∨ 11 ∣ P.p - 1`
(and if `P.p % 3 = 2`, then `5 ∣ P.p - 1 ∨ 7 ∣ P.p - 1 ∨ 11 ∣ P.p - 1`). -/
theorem resLockBAlpha5_euler_prime_pred_gcd_1155 {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) :
    (3 ∣ P.p - 1 ∨ 5 ∣ P.p - 1 ∨ 7 ∣ P.p - 1 ∨ 11 ∣ P.p - 1) ∧
    (P.p % 3 = 2 → 5 ∣ P.p - 1 ∨ 7 ∣ P.p - 1 ∨ 11 ∣ P.p - 1) := by
  obtain ⟨q, hq, he_le5⟩ := hB.halpha5_score.2.2.2.1
  have hp13 : 13 ≤ P.p := hB.hp13
  have hcore := eulerPreimage_order_lte_core_dgv P hq
  have hmain : 3 ∣ P.p - 1 ∨ 5 ∣ P.p - 1 ∨ 7 ∣ P.p - 1 ∨ 11 ∣ P.p - 1 := by
    by_cases hd1 : eulerPreimageOrder P q = 1
    · exfalso
      obtain ⟨_, _, hb1, hpb_dvd⟩ := hcore.2.2.2.2.2.2.2.2.2.2.2.1 hd1
      have hp_le : P.p ≤ 2 * P.m.factorization q + 1 :=
        le_trans (Nat.le_self_pow (by omega) P.p) (Nat.le_of_dvd (by omega) hpb_dvd)
      omega
    · have hd3 : 3 ≤ eulerPreimageOrder P q := (hcore.2.2.2.2.2.2.2.2.2.2.2.2 hd1).1
      have hd_odd : Odd (eulerPreimageOrder P q) := hcore.2.2.2.2.1
      have hd_dvd_pm1 : eulerPreimageOrder P q ∣ P.p - 1 := hcore.2.2.2.2.2.1
      have hd_dvd_2e1 : eulerPreimageOrder P q ∣ 2 * P.m.factorization q + 1 :=
        hcore.2.2.2.2.2.2.1
      set ℓ := (eulerPreimageOrder P q).minFac
      have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
      have hℓ_dvd_d : ℓ ∣ eulerPreimageOrder P q := Nat.minFac_dvd _
      have hℓ_odd : Odd ℓ := odd_of_dvd_odd_dgv hd_odd hℓ_dvd_d
      have hℓ_dvd_pm1 : ℓ ∣ P.p - 1 := dvd_trans hℓ_dvd_d hd_dvd_pm1
      have hℓ_le11 : ℓ ≤ 11 := by
        have h1 : ℓ ≤ eulerPreimageOrder P q := Nat.le_of_dvd (by omega) hℓ_dvd_d
        have h2 : eulerPreimageOrder P q ≤ 2 * P.m.factorization q + 1 :=
          Nat.le_of_dvd (by omega) hd_dvd_2e1
        omega
      have hℓ3 : 3 ≤ ℓ := by have := hℓ_pr.two_le; rcases hℓ_odd with ⟨t, ht⟩; omega
      have hcases : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 ∨ ℓ = 11 := by
        rcases hℓ_odd with ⟨t, ht⟩; omega
      rcases hcases with h | h | h | h | h
      · exact Or.inl (h ▸ hℓ_dvd_pm1)
      · exact Or.inr (Or.inl (h ▸ hℓ_dvd_pm1))
      · exact Or.inr (Or.inr (Or.inl (h ▸ hℓ_dvd_pm1)))
      · exfalso; exact absurd (h ▸ hℓ_pr) (by norm_num)
      · exact Or.inr (Or.inr (Or.inr (h ▸ hℓ_dvd_pm1)))
  refine ⟨hmain, fun hp32 ↦ ?_⟩
  rcases hmain with h3 | hrest
  · exfalso; omega
  · exact hrest

/-! ### Block 2 — Unconditional `LinearForms2Log` Coupling (`q`-adic 2-Log on EVERY `q ∈ S_p`) -/

/-- **Block 2, Thm 6 (`eulerPreimage_qadic_two_log_bound`)**:
Unconditional `q`-adic 2-logarithm upper bound on `2 * e_q + 1` for every Euler preimage
`q ∈ eulerPreimages P`, directly via `padic_pow_dvd_add_bound`. -/
theorem eulerPreimage_qadic_two_log_bound {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P) :
    let e_q := P.m.factorization q
    let v_q := (σ 1 (q ^ (2 * e_q))).factorization P.p
    let k_q := σ 1 (q ^ (2 * e_q)) / P.p ^ v_q
    ((2 * e_q + 1 : ℕ) : ℝ) ≤
      -Real.log (laurentLowerBound q ((q - 1) * k_q) P.p 2 (2 * v_q)) / Real.log (q : ℝ) := by
  intro e_q v_q k_q
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hp_dvd_σ : P.p ∣ σ 1 (q ^ (2 * e_q)) := (Finset.mem_filter.mp hq).2
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have : Fact q.Prime := ⟨hq_pr⟩
  have he1 : 1 ≤ e_q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
  have hσ_pos : 0 < σ 1 (q ^ (2 * e_q)) := sigma_pp_pos_dgv hq_pr (2 * e_q)
  have hv1 : 1 ≤ v_q := (P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp hp_dvd_σ
  have hk_mul : k_q * P.p ^ v_q = σ 1 (q ^ (2 * e_q)) := Nat.div_mul_cancel (Nat.ordProj_dvd _ P.p)
  have hk_pos : 0 < k_q := by
    rcases Nat.eq_zero_or_pos k_q with h0 | hp
    · rw [h0, zero_mul] at hk_mul; omega
    · exact hp
  have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
  have ha1_pos : 0 < (q - 1) * k_q := Nat.mul_pos hqm1_pos hk_pos
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (2 * e_q)) = q ^ (2 * e_q + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
  have hlin : ((q - 1) * k_q) ^ 1 * P.p ^ v_q + 1 ^ v_q * 1 ^ 1 = q ^ (2 * e_q + 1) := by
    rw [pow_one, one_pow, one_pow, mul_one, mul_assoc, hk_mul]
    linarith
  have hdvd : q ^ (2 * e_q + 1) ∣ ((q - 1) * k_q) ^ 1 * P.p ^ v_q + 1 ^ v_q * 1 ^ 1 := by
    rw [hlin]
  have hq_ndvd_a1 : ¬ q ∣ (q - 1) * k_q := by
    intro h
    have h1 : q ∣ (q - 1) * k_q * P.p ^ v_q := dvd_mul_of_dvd_left h _
    have h2 : q ∣ q ^ (2 * e_q + 1) := dvd_pow_self q (by omega)
    rw [← hlin, pow_one, one_pow, one_pow, mul_one] at h2
    exact hq_pr.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
  have hq_ndvd_p : ¬ q ∣ P.p := by
    intro h
    have hqp : q = P.p := (Nat.prime_dvd_prime_iff_eq hq_pr P.hp_prime).mp h
    have hp_dvd_m : P.p ∣ P.m := hqp ▸ Nat.dvd_of_mem_primeFactors hqm
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_dvd_m)
  have hne : ((((q - 1) * k_q : ℕ) : ℚ) / (1 : ℕ)) ^ 1 ≠ (((1 : ℕ) : ℚ) / P.p) ^ v_q := by
    intro h
    have hp_ne : (P.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr P.hp_prime.ne_zero
    have hmul1 : (((q - 1) * k_q : ℕ) : ℚ) * (P.p : ℚ) ^ v_q = 1 := by
      simp only [Nat.cast_one, div_one, pow_one, one_div, inv_pow] at h
      rw [h, inv_mul_cancel₀ (pow_ne_zero _ hp_ne)]
    have hnat : (q - 1) * k_q * P.p ^ v_q = 1 := by exact_mod_cast hmul1
    have hq_pow2 : q ^ (2 * e_q + 1) = 2 := by
      have h' : (q - 1) * k_q * P.p ^ v_q + 1 = q ^ (2 * e_q + 1) := by
        simpa only [pow_one, one_pow, mul_one] using hlin
      omega
    have hq_pow8 : 8 ≤ q ^ (2 * e_q + 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq_pr.two_le 3
        _ ≤ q ^ (2 * e_q + 1) := Nat.pow_le_pow_right hq_pr.pos (by omega)
    omega
  have hbound := padic_pow_dvd_add_bound q ha1_pos (by decide : 0 < 1) (by decide : 0 < 1)
    P.hp_prime.pos (by decide : 0 < 1) hv1 hq_ndvd_a1 hq_pr.not_dvd_one hq_pr.not_dvd_one
    hq_ndvd_p hne hdvd
  have hmax1 : max ((q - 1) * k_q) 1 = (q - 1) * k_q := Nat.max_eq_left ha1_pos
  have hmax2 : max 1 P.p = P.p := Nat.max_eq_right P.hp_prime.pos
  simpa only [hmax1, hmax2, mul_one] using hbound

/-- **Block 2, Thm 7 (`eulerPreimage_nagell_ljunggren_qadic_bound`)**:
Nagell–Ljunggren specialization (`k_q = 1`, i.e., `σ₁(q ^ (2 e_q)) = P.p ^ v_q`). -/
theorem eulerPreimage_nagell_ljunggren_qadic_bound {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ eulerPreimages P)
    (hnl : σ 1 (q ^ (2 * P.m.factorization q)) =
      P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) :
    let e_q := P.m.factorization q
    let v_q := (σ 1 (q ^ (2 * e_q))).factorization P.p
    ((2 * e_q + 1 : ℕ) : ℝ) ≤
      -Real.log (laurentLowerBound q (q - 1) P.p 2 (2 * v_q)) / Real.log (q : ℝ) := by
  have h := eulerPreimage_qadic_two_log_bound P hq
  dsimp only at h ⊢
  have hk1 : σ 1 (q ^ (2 * P.m.factorization q)) /
      P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 := by
    set v := (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
    rw [hnl]
    exact Nat.div_self (pow_pos P.hp_prime.pos v)
  rwa [hk1, mul_one] at h

/-- **Block 2, Thm 8 (`lockB_full_euler_v_prime_pow_padic_bound`)**:
Unconditional `P.p`-adic 2-log bound on `P.α + 1` whenever `P.v = r ^ e` (`0 < r, 0 < e`). -/
theorem lockB_full_euler_v_prime_pow_padic_bound {n r e : ℕ} (P : OddPerfectParams n)
    (hr : 0 < r) (he : 0 < e) (hv : P.v = r ^ e) :
    ((P.α + 1 : ℕ) : ℝ) ≤
      -Real.log (laurentLowerBound P.p (2 * (P.p - 1) * P.s) r 2 (4 * e)) / Real.log (P.p : ℝ) := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have hp5 : 5 ≤ P.p := p_ge_five_dgv P
  have hgeom : 1 + 2 * (P.p - 1) * P.s * P.v ^ 2 = P.p ^ (P.α + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    rw [P.hsigma_p] at h
    linarith
  have hlin : (2 * (P.p - 1) * P.s) ^ 1 * r ^ (2 * e) + 1 ^ (2 * e) * 1 ^ 1 = P.p ^ (P.α + 1) := by
    rw [pow_one, one_pow, one_pow, mul_one]
    rw [hv, ← pow_mul, mul_comm e 2] at hgeom
    linarith
  have hdvd : P.p ^ (P.α + 1) ∣
      (2 * (P.p - 1) * P.s) ^ 1 * r ^ (2 * e) + 1 ^ (2 * e) * 1 ^ 1 := by
    rw [hlin]
  have ha1_pos : 0 < 2 * (P.p - 1) * P.s :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) P.hs_pos
  have hp_a1 : ¬ P.p ∣ 2 * (P.p - 1) * P.s := by
    intro h
    have h1 : P.p ∣ 2 * (P.p - 1) * P.s * r ^ (2 * e) := dvd_mul_of_dvd_left h _
    have h2 : P.p ∣ P.p ^ (P.α + 1) := dvd_pow_self P.p (by omega)
    rw [← hlin, pow_one, one_pow, one_pow, mul_one] at h2
    exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
  have hp_r : ¬ P.p ∣ r := by
    intro h
    have h1 : P.p ∣ 2 * (P.p - 1) * P.s * r ^ (2 * e) :=
      dvd_mul_of_dvd_right (dvd_pow h (by omega)) _
    have h2 : P.p ∣ P.p ^ (P.α + 1) := dvd_pow_self P.p (by omega)
    rw [← hlin, pow_one, one_pow, one_pow, mul_one] at h2
    exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
  have hne : (((2 * (P.p - 1) * P.s : ℕ) : ℚ) / (1 : ℕ)) ^ 1 ≠ (((1 : ℕ) : ℚ) / r) ^ (2 * e) := by
    intro h
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hmul1 : (((2 * (P.p - 1) * P.s : ℕ) : ℚ)) * (r : ℚ) ^ (2 * e) = 1 := by
      simp only [Nat.cast_one, div_one, pow_one, one_div, inv_pow] at h
      rw [h, inv_mul_cancel₀ (pow_ne_zero _ hr_ne)]
    have hnat : 2 * (P.p - 1) * P.s * r ^ (2 * e) = 1 := by exact_mod_cast hmul1
    have hpow2 : P.p ^ (P.α + 1) = 2 := by
      have h' : 2 * (P.p - 1) * P.s * r ^ (2 * e) + 1 = P.p ^ (P.α + 1) := by
        simpa only [pow_one, one_pow, mul_one] using hlin
      omega
    have hpow5 : 5 ≤ P.p ^ (P.α + 1) := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
    omega
  have hbound := padic_pow_dvd_add_bound P.p ha1_pos (by decide : 0 < 1) (by decide : 0 < 1) hr
    (by decide : 0 < 1) (by omega : 0 < 2 * e) hp_a1 P.hp_prime.not_dvd_one
    P.hp_prime.not_dvd_one hp_r hne hdvd
  have hmax1 : max (2 * (P.p - 1) * P.s) 1 = 2 * (P.p - 1) * P.s := Nat.max_eq_left ha1_pos
  have hmax2 : max 1 r = r := Nat.max_eq_right hr
  have h4e : 2 * (2 * e) = 4 * e := by ring
  simpa only [hmax1, hmax2, h4e, mul_one] using hbound

/-- **Block 2, Thm 9 (`dris_global_sum_qadic_two_log_bound`)**:
Global unconditional sum of `q`-adic 2-log bounds over all `q ∈ eulerPreimages P`,
upper-bounding `P.α * log P.p`. -/
theorem dris_global_sum_qadic_two_log_bound {n : ℕ} (P : OddPerfectParams n) :
    (P.α : ℝ) * Real.log (P.p : ℝ) <
      ∑ q ∈ eulerPreimages P,
        (-Real.log (laurentLowerBound q
          ((q - 1) * (σ 1 (q ^ (2 * P.m.factorization q)) /
            P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))
          P.p 2 (2 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))) := by
  have hcard := eulerPreimages_sum_factorization_and_card_bounds P
  have hne : (eulerPreimages P).Nonempty := Finset.card_pos.mp (by omega)
  have hsum_α : (P.α : ℝ) * Real.log (P.p : ℝ) =
      ∑ q ∈ eulerPreimages P,
        (((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p : ℕ) : ℝ) *
          Real.log (P.p : ℝ) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hcard.1]
  rw [hsum_α]
  refine Finset.sum_lt_sum_of_nonempty hne fun q hq ↦ ?_
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  set e_q := P.m.factorization q
  set v_q := (σ 1 (q ^ (2 * e_q))).factorization P.p
  set k_q := σ 1 (q ^ (2 * e_q)) / P.p ^ v_q
  have hσ_pos : 0 < σ 1 (q ^ (2 * e_q)) := sigma_pp_pos_dgv hq_pr (2 * e_q)
  have hpv_lt_qpow : P.p ^ v_q < q ^ (2 * e_q + 1) := by
    have h1 : P.p ^ v_q ≤ σ 1 (q ^ (2 * e_q)) := Nat.le_of_dvd hσ_pos (Nat.ordProj_dvd _ P.p)
    have h2 : 1 + (q - 1) * σ 1 (q ^ (2 * e_q)) = q ^ (2 * e_q + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
    have hqm1 : 1 ≤ q - 1 := by have := hq_pr.two_le; omega
    have h3 : σ 1 (q ^ (2 * e_q)) ≤ (q - 1) * σ 1 (q ^ (2 * e_q)) := Nat.le_mul_of_pos_left _ hqm1
    omega
  have hlog_lt : (v_q : ℝ) * Real.log (P.p : ℝ) < ((2 * e_q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
    have h1 : Real.log ((P.p ^ v_q : ℕ) : ℝ) < Real.log ((q ^ (2 * e_q + 1) : ℕ) : ℝ) :=
      Real.log_lt_log (by exact_mod_cast pow_pos P.hp_prime.pos v_q) (by exact_mod_cast hpv_lt_qpow)
    simpa only [Nat.cast_pow, Real.log_pow] using h1
  have hqadic := eulerPreimage_qadic_two_log_bound P hq
  dsimp only at hqadic
  have hmul_le : ((2 * e_q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      -Real.log (laurentLowerBound q ((q - 1) * k_q) P.p 2 (2 * v_q)) :=
    (le_div_iff₀ hlogq_pos).mp hqadic
  exact lt_of_lt_of_le hlog_lt hmul_le

/-! ### Block 3 — Pasten Dec 2026 Coupling on Lock B & All OPNs -/

/-- Zero-calculus monotonicity of `x ↦ log x / log (log x)` on `[16, ∞)` (since `e^e < 16`). -/
private theorem log_div_log_log_mono_ge_sixteen {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hx_pos : 0 < x := by linarith
  have h16_ge_e : Real.exp 1 ≤ Real.log 16 := by
    have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16_eq, Real.log_pow]
    have hlog2 := Real.log_two_gt_d9
    have hexp1 := Real.exp_one_lt_d9
    norm_num at hlog2 hexp1 ⊢
    linarith
  have hu_ge_e : Real.exp 1 ≤ Real.log x := h16_ge_e.trans (Real.log_le_log (by norm_num) hx)
  have huv : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hu_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hu_ge_e
  have hv_pos : 0 < Real.log y := lt_of_lt_of_le hu_pos huv
  have hlogu_ge1 : 1 ≤ Real.log (Real.log x) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log x) := Real.log_le_log (Real.exp_pos 1) hu_ge_e
  have hlogv_ge1 : 1 ≤ Real.log (Real.log y) :=
    hlogu_ge1.trans (Real.log_le_log hu_pos huv)
  have hlogu_pos : 0 < Real.log (Real.log x) := by linarith
  have hlogv_pos : 0 < Real.log (Real.log y) := by linarith
  have hstep : Real.log (Real.log y / Real.log x) ≤ Real.log y / Real.log x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hstep
  have hdiv_ge1 : 1 ≤ Real.log y / Real.log x := (one_le_div hu_pos).mpr huv
  have hmul_le :
      Real.log (Real.log y) - Real.log (Real.log x) ≤
        (Real.log y / Real.log x - 1) * Real.log (Real.log x) :=
    le_trans hstep (le_mul_of_one_le_right (by linarith) hlogu_ge1)
  have hcross : Real.log x * Real.log (Real.log y) ≤ Real.log y * Real.log (Real.log x) := by
    have hmul_u := mul_le_mul_of_nonneg_left hmul_le hu_pos.le
    have hrew : Real.log x * ((Real.log y / Real.log x - 1) * Real.log (Real.log x)) =
        (Real.log y - Real.log x) * Real.log (Real.log x) := by
      calc
        Real.log x * ((Real.log y / Real.log x - 1) * Real.log (Real.log x))
            = (Real.log x * (Real.log y / Real.log x) - Real.log x) * Real.log (Real.log x) := by ring
        _ = (Real.log y - Real.log x) * Real.log (Real.log x) := by rw [mul_div_cancel₀ _ hu_pos.ne']
    linarith
  exact (div_le_div_iff₀ hlogu_pos hlogv_pos).mpr hcross

private theorem pasten_log_le_of_triple_dgv {C : ℝ} (hP : PastenDec2026ABCStmt C)
    {a b c M : ℕ} (ha : 0 < a) (hb : 0 < b) (hc3 : 3 ≤ c) (hab : a + b = c)
    (hcop : Nat.Coprime a b) (hR16 : 16 ≤ radical (a * b * c)) (hRM : radical (a * b * c) ≤ M) :
    Real.log (c : ℝ) ≤
      Real.exp (C * Real.log (M : ℝ) / Real.log (Real.log (M : ℝ))) := by
  have h1 := hP.2 a b c ha hb hc3 hab hcop
  have hmono := log_div_log_log_mono_ge_sixteen
    (by exact_mod_cast hR16 : (16 : ℝ) ≤ (radical (a * b * c) : ℝ))
    (by exact_mod_cast hRM : (radical (a * b * c) : ℝ) ≤ (M : ℝ))
  have h2 : Real.log (Real.log (c : ℝ)) ≤
      C * Real.log (M : ℝ) / Real.log (Real.log (M : ℝ)) := by
    rw [mul_div_assoc] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_left hmono hP.1.le)
  have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  calc
    Real.log (c : ℝ) = Real.exp (Real.log (Real.log (c : ℝ))) := (Real.exp_log hlogc_pos).symm
    _ ≤ Real.exp (C * Real.log (M : ℝ) / Real.log (Real.log (M : ℝ))) := Real.exp_le_exp.mpr h2

private theorem radical_dvd_of_prime_dvd_dgv {a M : ℕ} (hM : 0 < M)
    (h : ∀ r : ℕ, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr,
        h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  exact dvd_trans hdvd (radical_dvd_self hM.ne').1

private theorem radical_ge_three_primes_dgv {x r₁ r₂ r₃ : ℕ} (hx : 0 < x)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hr₃ : r₃.Prime)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hd₁ : r₁ ∣ x) (hd₂ : r₂ ∣ x) (hd₃ : r₃ ∣ x) :
    r₁ * r₂ * r₃ ≤ radical x := by
  have hsub : ({r₁, r₂, r₃} : Finset ℕ) ⊆ x.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hr₁, hd₁, hx.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr₂, hd₂, hx.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr₃, hd₃, hx.ne'⟩
  have hprod_eq : ∏ r ∈ ({r₁, r₂, r₃} : Finset ℕ), r = r₁ * r₂ * r₃ := by
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.prod_pair h23]
    ring
  have hdvd : r₁ * r₂ * r₃ ∣ radical x := by
    rw [← hprod_eq]; unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact Nat.le_of_dvd (radical_dvd_self hx.ne').2 hdvd

private theorem odd_sigma_odd_len_dgv {q k : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hk : Odd k) :
    Odd (σ 1 (q ^ (k - 1))) := by
  have hk_pos : 1 ≤ k := by rcases hk with ⟨t, ht⟩; omega
  rw [sigma_one_prime_pow hq, Nat.sub_add_cancel hk_pos]
  have hsum_mod : (∑ i ∈ Finset.range k, q ^ i) % 2 = k % 2 := by
    clear hk hk_pos hq
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hqm : q ^ m % 2 = 1 := Nat.odd_iff.mp (hq_odd.pow)
      omega
  exact Nat.odd_iff.mpr (by rw [hsum_mod]; exact Nat.odd_iff.mp hk)

/-- **Block 3, Thm 11a (`pasten_lockB_half_and_euler_alpha_bounds`)**:
Sub-exponential Pasten (Dec 2026) bounds on the Euler half-exponent `k * log P.p` and full
exponent `(P.α + 1) * log P.p` in terms of `2 * radical n`, `2 * P.p * radical (sB * y)`,
and `P.p * radical ((P.p - 1) * sA * x)`. -/
theorem pasten_lockB_half_and_euler_alpha_bounds {C : ℝ} (hP : PastenDec2026ABCStmt C)
    {n : ℕ} (P : OddPerfectParams n) :
    let k := (P.α + 1) / 2
    ((k : ℝ) * Real.log (P.p : ℝ) <
      Real.exp (C * Real.log ((2 * radical n : ℕ) : ℝ) /
        Real.log (Real.log ((2 * radical n : ℕ) : ℝ)))) ∧
    (((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ) <
      2 * Real.exp (C * Real.log ((2 * radical n : ℕ) : ℝ) /
        Real.log (Real.log ((2 * radical n : ℕ) : ℝ)))) ∧
    (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
      (k : ℝ) * Real.log (P.p : ℝ) <
        Real.exp (C * Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ) /
          Real.log (Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ)))) ∧
    (5 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
      (k : ℝ) * Real.log (P.p : ℝ) ≤
        Real.exp (C * Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ) /
          Real.log (Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ)))) := by
  intro k
  have hp5 : 5 ≤ P.p := p_ge_five_dgv P
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hk_odd : Odd k := ⟨P.α / 4, by have := P.hα4; omega⟩
  have hk1 : 1 ≤ k := by rcases hk_odd with ⟨t, ht⟩; omega
  have h2k_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hpk_ge5 : 5 ≤ P.p ^ k := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
  -- `16 ≤ radical (1 * P.p ^ k * (P.p ^ k + 1))`
  have hpk_mod4 : P.p ^ k % 4 = 1 := by
    have h1 : P.p ≡ 1 [MOD 4] := P.hp4
    have h2 : P.p ^ k ≡ 1 ^ k [MOD 4] := h1.pow k
    rw [one_pow, Nat.ModEq] at h2
    simpa only [Nat.one_mod] using h2
  have hhalf_odd : Odd ((P.p ^ k + 1) / 2) := by
    refine ⟨(P.p ^ k - 1) / 4, ?_⟩; omega
  have hhalf_ge3 : 3 ≤ (P.p ^ k + 1) / 2 := by omega
  have hR_pk1_ge16 : 16 ≤ radical (1 * P.p ^ k * (P.p ^ k + 1)) := by
    set r := ((P.p ^ k + 1) / 2).minFac
    have hr_pr : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd_half : r ∣ (P.p ^ k + 1) / 2 := Nat.minFac_dvd _
    have hr_odd : Odd r := odd_of_dvd_odd_dgv hhalf_odd hr_dvd_half
    have hr3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨t, ht⟩; omega
    have h2_dvd : 2 ∣ P.p ^ k + 1 := by omega
    have hr_dvd_pk1 : r ∣ P.p ^ k + 1 :=
      dvd_trans hr_dvd_half ⟨2, by rw [mul_comm, Nat.mul_div_cancel' h2_dvd]⟩
    have hr_ne_p : r ≠ P.p := by
      intro h
      rw [h] at hr_dvd_pk1
      exact P.hp_prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self P.p (by omega))).mp hr_dvd_pk1)
    have hge := radical_ge_three_primes_dgv
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos k)) (by omega))
      Nat.prime_two P.hp_prime hr_pr (by omega) (by omega) hr_ne_p.symm
      (dvd_mul_of_dvd_right h2_dvd _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self P.p (by omega)) 1) _)
      (dvd_mul_of_dvd_right hr_dvd_pk1 _)
    have : 30 ≤ 2 * P.p * r := by nlinarith
    omega
  have hpk_log_lt : (k : ℝ) * Real.log (P.p : ℝ) < Real.log ((P.p ^ k + 1 : ℕ) : ℝ) := by
    have h1 : Real.log ((P.p ^ k : ℕ) : ℝ) < Real.log ((P.p ^ k + 1 : ℕ) : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self (P.p ^ k))
    simpa only [Nat.cast_pow, Real.log_pow] using h1
  -- Divisibility `P.p ^ k + 1 ∣ σ 1 (P.p ^ P.α) = 2 * P.s * P.v ^ 2`
  have hpk1_dvd_σ : P.p ^ k + 1 ∣ 2 * P.s * P.v ^ 2 := by
    rw [← P.hsigma_p]
    have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    have h2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    rw [Nat.sub_add_cancel hk1] at h2
    have hfac : (P.p - 1) * σ 1 (P.p ^ P.α) = (P.p - 1) * (σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1)) := by
      have hsq : P.p ^ (P.α + 1) - 1 = (P.p ^ k - 1) * (P.p ^ k + 1) := by
        have hp2k : P.p ^ (P.α + 1) = (P.p ^ k) ^ 2 := by rw [← h2k_eq, mul_comm, pow_mul]
        have h1le : 1 ≤ P.p ^ k := Nat.one_le_pow k P.p P.hp_prime.pos
        have h1le2 : 1 ≤ (P.p ^ k) ^ 2 := Nat.one_le_pow 2 _ h1le
        rw [hp2k]
        zify [h1le, h1le2]
        ring
      have hL : (P.p - 1) * σ 1 (P.p ^ P.α) = P.p ^ (P.α + 1) - 1 := by omega
      have hR : (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k - 1 := by omega
      rw [hL, hsq, ← hR]; ring
    exact ⟨σ 1 (P.p ^ (k - 1)), by rw [mul_comm]; exact Nat.eq_of_mul_eq_mul_left (by omega) hfac⟩
  have hR_le_2radn : radical (1 * P.p ^ k * (P.p ^ k + 1)) ≤ 2 * radical n := by
    have hrad_n_pos : 0 < 2 * radical n := by
      have hne : n ≠ 0 := by
        rw [P.hn_eq]
        exact (Nat.mul_pos (pow_pos P.hp_prime.pos _) (pow_pos (m_pos_dgv P) 2)).ne'
      exact Nat.mul_pos (by decide) (radical_dvd_self hne).2
    refine Nat.le_of_dvd hrad_n_pos (radical_dvd_of_prime_dvd_dgv hrad_n_pos fun r hr hdvd ↦ ?_)
    have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    rw [one_mul] at hdvd
    rcases hr.dvd_mul.mp hdvd with hpk | hpk1
    · have hrp : r = P.p := (Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hpk)
      rw [hrp, hrad_eq]; exact ⟨2 * radical P.m, by ring⟩
    · have hr_2sv2 : r ∣ 2 * P.s * P.v ^ 2 := dvd_trans hpk1 hpk1_dvd_σ
      rcases hr.dvd_mul.mp hr_2sv2 with h2s | hv2
      · rcases hr.dvd_mul.mp h2s with h2 | hs
        · exact dvd_mul_of_dvd_left h2 _
        · have hrm : r ∣ P.m := dvd_trans hs ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
          have hr_radm : r ∣ radical P.m := by
            unfold radical
            exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr, hrm, (m_pos_dgv P).ne'⟩)
          rw [hrad_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr_radm P.p) 2
      · have hrm : r ∣ P.m :=
          dvd_trans (hr.dvd_of_dvd_pow hv2) ⟨P.s * P.u, by dsimp only [OddPerfectParams.m]; ring⟩
        have hr_radm : r ∣ radical P.m := by
          unfold radical
          exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hr, hrm, (m_pos_dgv P).ne'⟩)
        rw [hrad_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr_radm P.p) 2
  have hbound_radn : (k : ℝ) * Real.log (P.p : ℝ) <
      Real.exp (C * Real.log ((2 * radical n : ℕ) : ℝ) /
        Real.log (Real.log ((2 * radical n : ℕ) : ℝ))) :=
    lt_of_lt_of_le hpk_log_lt (pasten_log_le_of_triple_dgv hP (by decide) (pow_pos P.hp_prime.pos k)
      (by omega) (add_comm 1 (P.p ^ k)) (Nat.coprime_one_left _) hR_pk1_ge16 hR_le_2radn)
  have hbound_α : ((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ) <
      2 * Real.exp (C * Real.log ((2 * radical n : ℕ) : ℝ) /
        Real.log (Real.log ((2 * radical n : ℕ) : ℝ))) := by
    have hcast : ((P.α + 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast h2k_eq.symm
    rw [hcast, mul_assoc]
    linarith
  have hbound_sB : ∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
      (k : ℝ) * Real.log (P.p : ℝ) <
        Real.exp (C * Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ) /
          Real.log (Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ))) := by
    intro sB y hsB hy hB_eq
    have hM_pos : 0 < 2 * P.p * radical (sB * y) :=
      Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos)
        (radical_dvd_self (Nat.mul_pos hsB hy).ne').2
    have hR_le : radical (1 * P.p ^ k * (P.p ^ k + 1)) ≤ 2 * P.p * radical (sB * y) := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_dgv hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul, hB_eq] at hdvd
      rcases hr.dvd_mul.mp hdvd with hpk | h2sy
      · have hrp : r = P.p := (Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hpk)
        rw [hrp]; exact ⟨2 * radical (sB * y), by ring⟩
      · rcases hr.dvd_mul.mp h2sy with h2s | hy2
        · rcases hr.dvd_mul.mp h2s with h2 | hs
          · exact ⟨P.p * radical (sB * y), by rw [show 2 * P.p * radical (sB * y) = 2 * (P.p * radical (sB * y)) by ring]; exact congrArg (· * _) ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2).symm⟩
          · have hr_rad : r ∣ radical (sB * y) := by
              unfold radical
              exact Finset.dvd_prod_of_mem _
                (Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_left hs y, (Nat.mul_pos hsB hy).ne'⟩)
            exact dvd_mul_of_dvd_right hr_rad _
        · have hr_rad : r ∣ radical (sB * y) := by
            unfold radical
            exact Finset.dvd_prod_of_mem _
              (Nat.mem_primeFactors.mpr
                ⟨hr, dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hy2) sB, (Nat.mul_pos hsB hy).ne'⟩)
          exact dvd_mul_of_dvd_right hr_rad _
    exact lt_of_lt_of_le hpk_log_lt
      (pasten_log_le_of_triple_dgv hP (by decide) (pow_pos P.hp_prime.pos k)
        (by omega) (add_comm 1 (P.p ^ k)) (Nat.coprime_one_left _) hR_pk1_ge16 hR_le)
  have hbound_sA : 5 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
      (k : ℝ) * Real.log (P.p : ℝ) ≤
        Real.exp (C * Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ) /
          Real.log (Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ))) := by
    intro hα5 sA x hsA hx hA_eq
    have hk3 : 3 ≤ k := by omega
    have hgeom : 1 + (P.p - 1) * (sA * x ^ 2) = P.p ^ k := by
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      rw [Nat.sub_add_cancel hk1, hA_eq] at h
      exact h
    have hσ_odd : Odd (sA * x ^ 2) := hA_eq ▸ odd_sigma_odd_len_dgv P.hp_prime hp_odd hk_odd
    have hσ_ge31 : 31 ≤ sA * x ^ 2 := by
      rw [← hA_eq, sigma_one_prime_pow P.hp_prime, Nat.sub_add_cancel hk1]
      have hsub : Finset.range 3 ⊆ Finset.range k := Finset.range_mono hk3
      have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ P.p ^ i) hsub
      have h3 : ∑ i ∈ Finset.range 3, P.p ^ i = 1 + P.p + P.p ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have hp2 : 25 ≤ P.p ^ 2 := by nlinarith
      omega
    have hR16_A : 16 ≤ radical (1 * ((P.p - 1) * (sA * x ^ 2)) * P.p ^ k) := by
      set r := (sA * x ^ 2).minFac
      have hr_pr : r.Prime := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ sA * x ^ 2 := Nat.minFac_dvd _
      have hr_odd : Odd r := odd_of_dvd_odd_dgv hσ_odd hr_dvd
      have hr3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨t, ht⟩; omega
      have hr_ne_p : r ≠ P.p := by
        intro h
        rw [h] at hr_dvd
        have h1 : P.p ∣ (P.p - 1) * (sA * x ^ 2) := dvd_mul_of_dvd_right hr_dvd _
        have h2 : P.p ∣ P.p ^ k := dvd_pow_self P.p (by omega)
        rw [← hgeom] at h2
        exact P.hp_prime.not_dvd_one ((Nat.dvd_add_left h1).mp h2)
      have h2_dvd : 2 ∣ P.p - 1 := by have := P.hp4; omega
      have hprod_pos : 0 < 1 * ((P.p - 1) * (sA * x ^ 2)) * P.p ^ k :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
          (pow_pos P.hp_prime.pos k)
      have hge := radical_ge_three_primes_dgv hprod_pos
        Nat.prime_two P.hp_prime hr_pr (by omega) (by omega) hr_ne_p.symm
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2_dvd _) 1) _)
        (dvd_mul_of_dvd_right (dvd_pow_self P.p (by omega)) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr_dvd _) 1) _)
      have : 30 ≤ 2 * P.p * r := by nlinarith
      omega
    have hM_pos : 0 < P.p * radical ((P.p - 1) * sA * x) :=
      Nat.mul_pos P.hp_prime.pos
        (radical_dvd_self (Nat.mul_pos (Nat.mul_pos (by omega) hsA) hx).ne').2
    have hR_le_A : radical (1 * ((P.p - 1) * (sA * x ^ 2)) * P.p ^ k) ≤
        P.p * radical ((P.p - 1) * sA * x) := by
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_dgv hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul] at hdvd
      have hne_ax : (P.p - 1) * sA * x ≠ 0 := (Nat.mul_pos (Nat.mul_pos (by omega) hsA) hx).ne'
      rcases hr.dvd_mul.mp hdvd with hleft | hpk
      · rcases hr.dvd_mul.mp hleft with hpm1 | hsx2
        · have hr_rad : r ∣ radical ((P.p - 1) * sA * x) := by
            unfold radical
            exact Finset.dvd_prod_of_mem _
              (Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpm1 sA) x, hne_ax⟩)
          exact dvd_mul_of_dvd_right hr_rad P.p
        · rcases hr.dvd_mul.mp hsx2 with hs | hx2
          · have hr_rad : r ∣ radical ((P.p - 1) * sA * x) := by
              unfold radical
              exact Finset.dvd_prod_of_mem _
                (Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) x, hne_ax⟩)
            exact dvd_mul_of_dvd_right hr_rad P.p
          · have hr_rad : r ∣ radical ((P.p - 1) * sA * x) := by
              unfold radical
              exact Finset.dvd_prod_of_mem _
                (Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hx2) _, hne_ax⟩)
            exact dvd_mul_of_dvd_right hr_rad P.p
      · have hrp : r = P.p := (Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hpk)
        rw [hrp]; exact dvd_mul_right P.p _
    have hlog_eq : Real.log ((P.p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (P.p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    rw [← hlog_eq]
    exact pasten_log_le_of_triple_dgv hP (by decide) (Nat.mul_pos (by omega) (by omega))
      (by omega) hgeom (Nat.coprime_one_left _) hR16_A hR_le_A
  exact ⟨hbound_radn, hbound_α, hbound_sB, hbound_sA⟩

/-- **Block 3, Thm 11b (`pasten_resLockBNot3_bounds`)**:
Specialization of `pasten_lockB_half_and_euler_alpha_bounds` to `ResLockBNot3`. -/
theorem pasten_resLockBNot3_bounds {C : ℝ} (hP : PastenDec2026ABCStmt C)
    {a b R S n : ℕ} {P : OddPerfectParams n} (hB : ResLockBNot3 a b R S n P) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      (k : ℝ) * Real.log (P.p : ℝ) <
        Real.exp (C * Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ) /
          Real.log (Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ))) ∧
      (k : ℝ) * Real.log (P.p : ℝ) ≤
        Real.exp (C * Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ) /
          Real.log (Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ))) ∧
      ((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ) <
        2 * Real.exp (C * Real.log ((2 * radical n : ℕ) : ℝ) /
          Real.log (Real.log ((2 * radical n : ℕ) : ℝ))) := by
  obtain ⟨sA, sB, x, y, hsA, hsB, hx, hy, _, _, hσA, hσB, _⟩ := hB.hhalf
  have hmain := pasten_lockB_half_and_euler_alpha_bounds hP P
  exact ⟨sA, sB, x, y, hsA, hsB, hx, hy,
    hmain.2.2.1 sB y hsB hy hσB,
    hmain.2.2.2 (by have := hB.hα9; omega) sA x hsA hx hσA,
    hmain.2.1⟩

/-- **Block 3, Thm 11c (`pasten_resLockBAlphaGe17_bounds`)**:
Specialization of `pasten_lockB_half_and_euler_alpha_bounds` to `ResLockBAlphaGe17`. -/
theorem pasten_resLockBAlphaGe17_bounds {C : ℝ} (hP : PastenDec2026ABCStmt C)
    {a b R S n : ℕ} {P : OddPerfectParams n} (hB : ResLockBAlphaGe17 a b R S n P) :
    let k := (P.α + 1) / 2
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      (k : ℝ) * Real.log (P.p : ℝ) <
        Real.exp (C * Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ) /
          Real.log (Real.log ((2 * P.p * radical (sB * y) : ℕ) : ℝ))) ∧
      (k : ℝ) * Real.log (P.p : ℝ) ≤
        Real.exp (C * Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ) /
          Real.log (Real.log ((P.p * radical ((P.p - 1) * sA * x) : ℕ) : ℝ))) ∧
      ((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ) <
        2 * Real.exp (C * Real.log ((2 * radical n : ℕ) : ℝ) /
          Real.log (Real.log ((2 * radical n : ℕ) : ℝ))) := by
  obtain ⟨_, _, _, _, _, _, sA, sB, x, y,
    _, _, _, _, _, _, hsA, hsB, hx, hy,
    _, _, _, _, _, _, _, _, hσA, hσB, _⟩ := hB.hthree
  have hmain := pasten_lockB_half_and_euler_alpha_bounds hP P
  exact ⟨sA, sB, x, y, hsA, hsB, hx, hy,
    hmain.2.2.1 sB y hsB hy hσB,
    hmain.2.2.2 (by have := hB.hα17; omega) sA x hsA hx hσA,
    hmain.2.1⟩

/-- **Block 3, Thm 12 (`pasten_all_opn_component_and_preimage_bounds`)**:
Sub-exponential Pasten (Dec 2026) bounds on EVERY prime component `q ∈ P.m.primeFactors` and
EVERY Euler preimage `q ∈ eulerPreimages P`, together with the global preimage sum bound. -/
theorem pasten_all_opn_component_and_preimage_bounds {C : ℝ} (hP : PastenDec2026ABCStmt C)
    {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    (∀ q ∈ P.m.primeFactors,
      let e_q := P.m.factorization q
      ((2 * e_q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        Real.exp (C * Real.log ((q * radical ((q - 1) * σ 1 (q ^ (2 * e_q))) : ℕ) : ℝ) /
          Real.log (Real.log ((q * radical ((q - 1) * σ 1 (q ^ (2 * e_q))) : ℕ) : ℝ))) ∧
      ((2 * e_q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        Real.exp (C * Real.log ((radical (q - 1) * radical n : ℕ) : ℝ) /
          Real.log (Real.log ((radical (q - 1) * radical n : ℕ) : ℝ)))) ∧
    (∀ q ∈ eulerPreimages P,
      let e_q := P.m.factorization q
      let v_q := (σ 1 (q ^ (2 * e_q))).factorization P.p
      let k_q := σ 1 (q ^ (2 * e_q)) / P.p ^ v_q
      (v_q : ℝ) * Real.log (P.p : ℝ) <
        Real.exp (C * Real.log ((q * P.p * radical ((q - 1) * k_q) : ℕ) : ℝ) /
          Real.log (Real.log ((q * P.p * radical ((q - 1) * k_q) : ℕ) : ℝ)))) ∧
    (P.α : ℝ) * Real.log (P.p : ℝ) <
      ∑ q ∈ eulerPreimages P,
        Real.exp (C * Real.log ((q * P.p * radical ((q - 1) *
          (σ 1 (q ^ (2 * P.m.factorization q)) /
            P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)) : ℕ) : ℝ) /
          Real.log (Real.log ((q * P.p * radical ((q - 1) *
            (σ 1 (q ^ (2 * P.m.factorization q)) /
              P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)) : ℕ) : ℝ))) := by
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hn_pos : 0 < n := by
    rw [P.hn_eq]; exact Nat.mul_pos (pow_pos P.hp_prime.pos _) (pow_pos hm_pos 2)
  have hradn_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hcomp_R16 : ∀ q ∈ P.m.primeFactors,
      let e_q := P.m.factorization q
      16 ≤ radical (1 * ((q - 1) * σ 1 (q ^ (2 * e_q))) * q ^ (2 * e_q + 1)) := by
    intro q hqm e_q
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hq_odd : Odd q := by
      have hqn : q ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
      exact odd_of_dvd_odd_dgv hodd hqn
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, ht⟩; omega
    have he1 : 1 ≤ e_q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have hσ_odd : Odd (σ 1 (q ^ (2 * e_q))) := by
      have h := odd_sigma_odd_len_dgv hq_pr hq_odd (⟨e_q, by ring⟩ : Odd (2 * e_q + 1))
      simpa only [Nat.add_sub_cancel] using h
    have hσ_ge13 : 13 ≤ σ 1 (q ^ (2 * e_q)) := by
      rw [sigma_one_prime_pow hq_pr]
      have hsub : Finset.range 3 ⊆ Finset.range (2 * e_q + 1) := Finset.range_mono (by omega)
      have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) hsub
      have h3 : ∑ i ∈ Finset.range 3, q ^ i = 1 + q + q ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have hq2 : 9 ≤ q ^ 2 := by nlinarith
      omega
    set r := (σ 1 (q ^ (2 * e_q))).minFac
    have hr_pr : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd : r ∣ σ 1 (q ^ (2 * e_q)) := Nat.minFac_dvd _
    have hr_odd : Odd r := odd_of_dvd_odd_dgv hσ_odd hr_dvd
    have hr3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨t, ht⟩; omega
    have hr_ne_q : r ≠ q := by
      intro h
      rw [h] at hr_dvd
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
      have h1 : q ∣ (q - 1) * σ 1 (q ^ (2 * e_q)) := dvd_mul_of_dvd_right hr_dvd _
      have h2 : q ∣ q ^ (2 * e_q + 1) := dvd_pow_self q (by omega)
      rw [← hgeom] at h2
      exact hq_pr.not_dvd_one ((Nat.dvd_add_left h1).mp h2)
    have h2_dvd : 2 ∣ q - 1 := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
    have hprod_pos : 0 < 1 * ((q - 1) * σ 1 (q ^ (2 * e_q))) * q ^ (2 * e_q + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
        (pow_pos hq_pr.pos _)
    have hge := radical_ge_three_primes_dgv hprod_pos
      Nat.prime_two hq_pr hr_pr (by omega) (by omega) hr_ne_q.symm
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2_dvd _) 1) _)
      (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr_dvd _) 1) _)
    have hqr15 : 15 ≤ q * r := by
      by_cases hqeq3 : q = 3
      · have hr5 : 5 ≤ r := by rcases hr_odd with ⟨t, ht⟩; omega
        nlinarith
      · have hq5 : 5 ≤ q := by rcases hq_odd with ⟨t, ht⟩; omega
        nlinarith
    have h2qr : 2 * q * r = 2 * (q * r) := by ring
    omega
  have hpart1 : ∀ q ∈ P.m.primeFactors,
      let e_q := P.m.factorization q
      ((2 * e_q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        Real.exp (C * Real.log ((q * radical ((q - 1) * σ 1 (q ^ (2 * e_q))) : ℕ) : ℝ) /
          Real.log (Real.log ((q * radical ((q - 1) * σ 1 (q ^ (2 * e_q))) : ℕ) : ℝ))) ∧
      ((2 * e_q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        Real.exp (C * Real.log ((radical (q - 1) * radical n : ℕ) : ℝ) /
          Real.log (Real.log ((radical (q - 1) * radical n : ℕ) : ℝ))) := by
    intro q hqm e_q
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ e_q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have hσ_pos : 0 < σ 1 (q ^ (2 * e_q)) := sigma_pp_pos_dgv hq_pr (2 * e_q)
    have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
    have hgeom : 1 + (q - 1) * σ 1 (q ^ (2 * e_q)) = q ^ (2 * e_q + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
    have hc3 : 3 ≤ q ^ (2 * e_q + 1) := by
      calc 3 ≤ 2 ^ 3 := by decide
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq_pr.two_le 3
        _ ≤ q ^ (2 * e_q + 1) := Nat.pow_le_pow_right hq_pr.pos (by omega)
    have hlog_eq : Real.log ((q ^ (2 * e_q + 1) : ℕ) : ℝ) =
        ((2 * e_q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hR16 := hcomp_R16 q hqm
    have hR_le_1 : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e_q))) * q ^ (2 * e_q + 1)) ≤
        q * radical ((q - 1) * σ 1 (q ^ (2 * e_q))) := by
      have hM_pos : 0 < q * radical ((q - 1) * σ 1 (q ^ (2 * e_q))) :=
        Nat.mul_pos hq_pr.pos (radical_dvd_self (Nat.mul_pos hqm1_pos hσ_pos).ne').2
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_dgv hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hleft | hqpow
      · unfold radical
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Nat.mem_primeFactors.mpr ⟨hr, hleft, (Nat.mul_pos hqm1_pos hσ_pos).ne'⟩)) q
      · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp (hr.dvd_of_dvd_pow hqpow)
        rw [hrq]; exact dvd_mul_right q _
    have hR_le_2 : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e_q))) * q ^ (2 * e_q + 1)) ≤
        radical (q - 1) * radical n := by
      have hM_pos : 0 < radical (q - 1) * radical n :=
        Nat.mul_pos (radical_dvd_self hqm1_pos.ne').2 (radical_dvd_self hn_pos.ne').2
      have hσ_dvd_n : σ 1 (q ^ (2 * e_q)) ∣ n := by
        have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
          rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hm_pos.ne'
        have hm2_eq : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
          conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
        have hσm2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [hm2_eq]
          exact sigma_prod_prime_pows_dgv _ _ fun r hr ↦ Nat.prime_of_mem_primeFactors hr
        have hd1 : σ 1 (q ^ (2 * e_q)) ∣ σ 1 (P.m ^ 2) := by
          rw [hσm2]
          exact Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (2 * P.m.factorization r))) hqm
        have hd2 : σ 1 (P.m ^ 2) ∣ n := by
          rw [P.hsigma_m]; conv_rhs => rw [P.hn_eq]
          exact ⟨P.s * P.v ^ 2, by ring⟩
        exact dvd_trans hd1 hd2
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_dgv hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hleft | hqpow
      · rcases hr.dvd_mul.mp hleft with hqm1 | hσq
        · unfold radical
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _
            (Nat.mem_primeFactors.mpr ⟨hr, hqm1, hqm1_pos.ne'⟩)) _
        · unfold radical
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
            (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hσq hσ_dvd_n, hn_pos.ne'⟩)) _
      · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp (hr.dvd_of_dvd_pow hqpow)
        have hqn : q ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
        rw [hrq]; unfold radical
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Nat.mem_primeFactors.mpr ⟨hq_pr, hqn, hn_pos.ne'⟩)) _
    rw [← hlog_eq]
    exact ⟨pasten_log_le_of_triple_dgv hP (by decide) (Nat.mul_pos hqm1_pos hσ_pos) hc3 hgeom
        (Nat.coprime_one_left _) hR16 hR_le_1,
      pasten_log_le_of_triple_dgv hP (by decide) (Nat.mul_pos hqm1_pos hσ_pos) hc3 hgeom
        (Nat.coprime_one_left _) hR16 hR_le_2⟩
  have hpart2 : ∀ q ∈ eulerPreimages P,
      let e_q := P.m.factorization q
      let v_q := (σ 1 (q ^ (2 * e_q))).factorization P.p
      let k_q := σ 1 (q ^ (2 * e_q)) / P.p ^ v_q
      (v_q : ℝ) * Real.log (P.p : ℝ) <
        Real.exp (C * Real.log ((q * P.p * radical ((q - 1) * k_q) : ℕ) : ℝ) /
          Real.log (Real.log ((q * P.p * radical ((q - 1) * k_q) : ℕ) : ℝ))) := by
    intro q hq e_q v_q k_q
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hσ_pos : 0 < σ 1 (q ^ (2 * e_q)) := sigma_pp_pos_dgv hq_pr (2 * e_q)
    have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
    have hk_mul : k_q * P.p ^ v_q = σ 1 (q ^ (2 * e_q)) := Nat.div_mul_cancel (Nat.ordProj_dvd _ P.p)
    have hk_pos : 0 < k_q := by
      rcases Nat.eq_zero_or_pos k_q with h0 | hp
      · rw [h0, zero_mul] at hk_mul; omega
      · exact hp
    have hgeom : 1 + (q - 1) * σ 1 (q ^ (2 * e_q)) = q ^ (2 * e_q + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
    have he1 : 1 ≤ e_q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have hc3 : 3 ≤ q ^ (2 * e_q + 1) := by
      calc 3 ≤ 2 ^ 3 := by decide
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq_pr.two_le 3
        _ ≤ q ^ (2 * e_q + 1) := Nat.pow_le_pow_right hq_pr.pos (by omega)
    have hpv_lt : P.p ^ v_q < q ^ (2 * e_q + 1) := by
      have h1 : P.p ^ v_q ≤ σ 1 (q ^ (2 * e_q)) := Nat.le_of_dvd hσ_pos (Nat.ordProj_dvd _ P.p)
      have h2 : σ 1 (q ^ (2 * e_q)) ≤ (q - 1) * σ 1 (q ^ (2 * e_q)) :=
        Nat.le_mul_of_pos_left _ hqm1_pos
      omega
    have hlog_lt : (v_q : ℝ) * Real.log (P.p : ℝ) < Real.log ((q ^ (2 * e_q + 1) : ℕ) : ℝ) := by
      have h1 : Real.log ((P.p ^ v_q : ℕ) : ℝ) < Real.log ((q ^ (2 * e_q + 1) : ℕ) : ℝ) :=
        Real.log_lt_log (by exact_mod_cast pow_pos P.hp_prime.pos v_q) (by exact_mod_cast hpv_lt)
      simpa only [Nat.cast_pow, Real.log_pow] using h1
    have hR16 := hcomp_R16 q hqm
    have hR_le : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e_q))) * q ^ (2 * e_q + 1)) ≤
        q * P.p * radical ((q - 1) * k_q) := by
      have hM_pos : 0 < q * P.p * radical ((q - 1) * k_q) :=
        Nat.mul_pos (Nat.mul_pos hq_pr.pos P.hp_prime.pos)
          (radical_dvd_self (Nat.mul_pos hqm1_pos hk_pos).ne').2
      refine Nat.le_of_dvd hM_pos (radical_dvd_of_prime_dvd_dgv hM_pos fun r hr hdvd ↦ ?_)
      rw [one_mul, ← hk_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hleft | hqpow
      · rcases hr.dvd_mul.mp hleft with hqm1 | hk_p
        · unfold radical
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
            (Nat.mem_primeFactors.mpr
              ⟨hr, dvd_mul_of_dvd_left hqm1 k_q, (Nat.mul_pos hqm1_pos hk_pos).ne'⟩)) _
        · rcases hr.dvd_mul.mp hk_p with hk_d | hp_d
          · unfold radical
            exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
              (Nat.mem_primeFactors.mpr
                ⟨hr, dvd_mul_of_dvd_right hk_d (q - 1), (Nat.mul_pos hqm1_pos hk_pos).ne'⟩)) _
          · have hrp : r = P.p := (Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hp_d)
            rw [hrp]; exact ⟨q * radical ((q - 1) * k_q), by ring⟩
      · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_pr).mp (hr.dvd_of_dvd_pow hqpow)
        rw [hrq]; exact ⟨P.p * radical ((q - 1) * k_q), by ring⟩
    exact lt_of_lt_of_le hlog_lt
      (pasten_log_le_of_triple_dgv hP (by decide) (Nat.mul_pos hqm1_pos hσ_pos) hc3 hgeom
        (Nat.coprime_one_left _) hR16 hR_le)
  have hpart3 : (P.α : ℝ) * Real.log (P.p : ℝ) <
      ∑ q ∈ eulerPreimages P,
        Real.exp (C * Real.log ((q * P.p * radical ((q - 1) *
          (σ 1 (q ^ (2 * P.m.factorization q)) /
            P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)) : ℕ) : ℝ) /
          Real.log (Real.log ((q * P.p * radical ((q - 1) *
            (σ 1 (q ^ (2 * P.m.factorization q)) /
              P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)) : ℕ) : ℝ))) := by
    have hcard := eulerPreimages_sum_factorization_and_card_bounds P
    have hne : (eulerPreimages P).Nonempty := Finset.card_pos.mp (by omega)
    have hsum_α : (P.α : ℝ) * Real.log (P.p : ℝ) =
        ∑ q ∈ eulerPreimages P,
          (((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p : ℕ) : ℝ) *
            Real.log (P.p : ℝ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hcard.1]
    rw [hsum_α]
    exact Finset.sum_lt_sum_of_nonempty hne fun q hq ↦ hpart2 q hq
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Block 4 — Global `K = m / rad(m)` & Tier C (`rad(n)^2 < n`) Bridge + `OchemRao2014` -/

private theorem bigOmega_mul_dgv {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prime_pow_dgv {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_prod_primes_dgv (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    bigOmega (∏ q ∈ S, q) = S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    unfold bigOmega
    simp only [Nat.primeFactorsList_one, List.length_nil]
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hs q hq).pos).ne'
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has,
      bigOmega_mul_dgv ha.ne_zero hs_ne,
      show bigOmega a = 1 by simpa only [pow_one] using bigOmega_prime_pow_dgv ha 1,
      ih hs, add_comm]

private theorem pow_length_le_prod_dgv (p₁ : ℕ) :
    ∀ L : List ℕ, (∀ q ∈ L, p₁ ≤ q) → p₁ ^ L.length ≤ L.prod
  | [], _ => by simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
  | q :: qs, h => by
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h q List.mem_cons_self)
      (pow_length_le_prod_dgv p₁ qs fun r hr ↦ h r (List.mem_cons_of_mem q hr))

/-- **Block 4, Thm 13 (`radical_sq_lt_iff_alpha_one_p_lt_K_sq`)**:
Exact Tier C criterion: `(radical n) ^ 2 < n ↔ (P.α = 1 → P.p < (P.m / radical P.m) ^ 2)`. -/
theorem radical_sq_lt_iff_alpha_one_p_lt_K_sq {n : ℕ} (P : OddPerfectParams n) :
    (radical n) ^ 2 < n ↔ (P.α = 1 → P.p < (P.m / radical P.m) ^ 2) := by
  have hm_pos : 0 < P.m := m_pos_dgv P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hrad_sq : (radical n) ^ 2 = P.p * (P.p * (radical P.m) ^ 2) := by rw [hrad_n]; ring
  have hn_eq : n = (P.p ^ (P.α - 1) * K ^ 2) * (P.p * (radical P.m) ^ 2) := by
    have hpow : P.p ^ (P.α - 1) * P.p = P.p ^ P.α := by
      rw [← pow_succ, Nat.sub_add_cancel hα1]
    calc
      n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ = (P.p ^ (P.α - 1) * P.p) * (K * radical P.m) ^ 2 := by rw [hpow, hKm]
      _ = (P.p ^ (P.α - 1) * K ^ 2) * (P.p * (radical P.m) ^ 2) := by ring
  have hcommon_pos : 0 < P.p * (radical P.m) ^ 2 := Nat.mul_pos P.hp_prime.pos (pow_pos hrad_pos 2)
  have hiff : (radical n) ^ 2 < n ↔ P.p < P.p ^ (P.α - 1) * K ^ 2 := by
    conv_lhs => rw [hrad_sq]; rhs; rw [hn_eq]
    exact ⟨fun h ↦ Nat.lt_of_mul_lt_mul_right h, fun h ↦ Nat.mul_lt_mul_of_pos_right h hcommon_pos⟩
  rw [hiff]
  constructor
  · intro h hα_eq
    simpa only [hα_eq, Nat.sub_self, pow_zero, one_mul] using h
  · intro h
    by_cases hα_eq : P.α = 1
    · simpa only [hα_eq, Nat.sub_self, pow_zero, one_mul] using h hα_eq
    · have hα5 : 5 ≤ P.α := by have := P.hα4; omega
      have hp_lt_pow : P.p < P.p ^ (P.α - 1) := by
        calc P.p = P.p ^ 1 := (pow_one P.p).symm
          _ < P.p ^ (P.α - 1) := Nat.pow_lt_pow_right P.hp_prime.one_lt (by omega)
      exact lt_of_lt_of_le hp_lt_pow (Nat.le_mul_of_pos_right _ (pow_pos hK_pos 2))

/-- **Block 4, Thm 14 (`alpha_one_order_quotient_tierC_collapse`)**:
At `P.α = 1`, any Euler preimage `q₀` with `d₀ < 2 * e₀ + 1` (i.e. `r₀ ≥ 3`) collapses Tier C
with explicit margin `24 * (radical n) ^ 2 < n` (sharpened to `4 * P.p * (radical n) ^ 2 < n`
for `d₀ = 1` and `54 * (radical n) ^ 2 < n` for `3 ≤ d₀`). -/
theorem alpha_one_order_quotient_tierC_collapse {n q₀ : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ eulerPreimages P)
    (hd_lt : eulerPreimageOrder P q₀ < 2 * P.m.factorization q₀ + 1) :
    24 * (radical n) ^ 2 < n ∧
    (eulerPreimageOrder P q₀ = 1 → 4 * P.p * (radical n) ^ 2 < n) ∧
    (3 ≤ eulerPreimageOrder P q₀ → 54 * (radical n) ^ 2 < n) := by
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hp5 : 5 ≤ P.p := p_ge_five_dgv P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hscale : ∀ C : ℕ, C * P.p < K ^ 2 → C * (radical n) ^ 2 < n := by
    intro C hC
    have hmul := Nat.mul_lt_mul_of_pos_right hC (Nat.mul_pos P.hp_prime.pos (pow_pos hrad_pos 2))
    have hL : C * P.p * (P.p * (radical P.m) ^ 2) = C * (radical n) ^ 2 := by rw [hrad_n]; ring
    have hR : K ^ 2 * (P.p * (radical P.m) ^ 2) = n := by
      calc K ^ 2 * (P.p * (radical P.m) ^ 2)
          = P.p ^ 1 * (K * radical P.m) ^ 2 := by ring
        _ = P.p ^ P.α * P.m ^ 2 := by rw [hα1, hKm]
        _ = n := P.hn_eq.symm
    rwa [hL, hR] at hmul
  have hqm : q₀ ∈ P.m.primeFactors := (Finset.mem_filter.mp hq₀).1
  have hq_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_odd : Odd q₀ := by
    have hqn : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
    exact odd_of_dvd_odd_dgv hodd hqn
  have hq3 : 3 ≤ q₀ := by have := hq_pr.two_le; rcases hq_odd with ⟨t, ht⟩; omega
  have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq₀
  have hcore := eulerPreimage_order_lte_core_dgv P hq₀
  set e₀ := P.m.factorization q₀
  set d₀ := eulerPreimageOrder P q₀
  set r₀ := eulerPreimageOrderQuot P q₀
  set v₀ := (σ 1 (q₀ ^ (2 * e₀))).factorization P.p
  have hv0_le1 : v₀ ≤ 1 := by
    have hsum := (eulerPreimages_sum_factorization_and_card_bounds P).1
    have hle : v₀ ≤ ∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p :=
      Finset.single_le_sum
        (f := fun q ↦ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
        (fun _ _ ↦ Nat.zero_le _) hq₀
    omega
  have hv0_eq1 : v₀ = 1 := by have := hcore.2.2.1; omega
  have hr0_ge3 : 3 ≤ r₀ := by
    have hdr : d₀ * r₀ = 2 * e₀ + 1 := hdecomp.2.2.2.2.2.1
    have hrodd : Odd r₀ := hdecomp.2.2.2.2.1
    rcases hrodd with ⟨t, ht⟩
    by_contra hlt
    have hr1 : r₀ = 1 := by omega
    rw [hr1, mul_one] at hdr
    omega
  have hqe_le_K : q₀ ^ (e₀ - 1) ≤ K := by
    have hdvd := prod_pow_sub_one_dvd_m_div_rad_dgv P {q₀} (Finset.singleton_subset_iff.mpr hqm)
    rw [Finset.prod_singleton] at hdvd
    exact Nat.le_of_dvd hK_pos hdvd
  have htypeI : d₀ = 1 → 4 * P.p * (radical n) ^ 2 < n ∧ 24 * (radical n) ^ 2 < n := by
    intro hd1
    have hb1 : eulerPreimageLiftVal P q₀ = 1 := by
      have := (hcore.2.2.2.2.2.2.2.2.2.2.2.1 hd1).2.1
      change eulerPreimageLiftVal P q₀ = v₀ at this
      omega
    have h2p1_le_K : 2 * P.p + 1 ≤ K := by
      have h := (hdecomp.2.2.2.2.2.2.2.2.1 hd1).2.2
      rw [hb1, pow_one] at h
      exact le_trans h hqe_le_K
    have hsq : (2 * P.p + 1) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left h2p1_le_K 2
    have h4p : (4 * P.p) * P.p < K ^ 2 := by nlinarith
    have h24 : 24 * P.p < K ^ 2 := by nlinarith
    exact ⟨hscale (4 * P.p) h4p, hscale 24 h24⟩
  have htypeII : 3 ≤ d₀ → 54 * (radical n) ^ 2 < n := by
    intro hd3
    have hd_ne1 : d₀ ≠ 1 := by omega
    have ha1 : 1 ≤ eulerPreimageBaseVal P q₀ := (hdecomp.2.2.2.2.2.2.2.2.2 hd_ne1).2.1
    have hσd_pos : 0 < σ 1 (q₀ ^ (d₀ - 1)) := sigma_pp_pos_dgv hq_pr (d₀ - 1)
    have hp_le_σd : P.p ≤ σ 1 (q₀ ^ (d₀ - 1)) :=
      le_trans (Nat.le_self_pow (Nat.ne_of_gt ha1) P.p)
        (Nat.le_of_dvd hσd_pos (Nat.ordProj_dvd _ P.p))
    have h2p_lt : 2 * P.p < 3 * q₀ ^ (d₀ - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le_σd)
        (two_mul_sigma_lt_three_mul_pow_dgv hq_pr hq3)
    have h81 : 81 ≤ q₀ ^ 4 := by
      calc 81 = 3 ^ 4 := by decide
        _ ≤ q₀ ^ 4 := Nat.pow_le_pow_left hq3 4
    have hexp : d₀ + 3 ≤ 2 * (e₀ - 1) := by
      have hdr : d₀ * r₀ = 2 * e₀ + 1 := hdecomp.2.2.2.2.2.1
      have h3d : 3 * d₀ ≤ 2 * e₀ + 1 := by
        rw [← hdr, mul_comm d₀ r₀]
        exact Nat.mul_le_mul_right d₀ hr0_ge3
      omega
    have h54 : 54 * P.p < K ^ 2 := by
      calc
        54 * P.p = 27 * (2 * P.p) := by ring
        _ < 27 * (3 * q₀ ^ (d₀ - 1)) := Nat.mul_lt_mul_of_pos_left h2p_lt (by decide)
        _ = 81 * q₀ ^ (d₀ - 1) := by ring
        _ ≤ q₀ ^ 4 * q₀ ^ (d₀ - 1) := Nat.mul_le_mul_right _ h81
        _ = q₀ ^ (4 + (d₀ - 1)) := (pow_add q₀ 4 (d₀ - 1)).symm
        _ = q₀ ^ (d₀ + 3) := by congr 1; omega
        _ ≤ q₀ ^ (2 * (e₀ - 1)) := Nat.pow_le_pow_right hq_pr.pos hexp
        _ = (q₀ ^ (e₀ - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ K ^ 2 := Nat.pow_le_pow_left hqe_le_K 2
    exact hscale 54 h54
  refine ⟨?_, fun hd1 ↦ (htypeI hd1).1, htypeII⟩
  by_cases hd1 : d₀ = 1
  · exact (htypeI hd1).2
  · have hd3 : 3 ≤ d₀ := (hcore.2.2.2.2.2.2.2.2.2.2.2.2 hd1).1
    have h54 := htypeII hd3
    have hrad_pos_n : 0 < (radical n) ^ 2 := by
      rw [hrad_n]; exact pow_pos (Nat.mul_pos P.hp_prime.pos hrad_pos) 2
    omega

/-- **Block 4, Thm 15 (`radical_sq_lt_of_bigOmega_linear_bounds`)**:
Direct bridge from our unconditional `51/19` and `78/29` (`3 ∤ n`) linear `Ω(n)/ω(n)` bounds
(`BigOmegaLinearBounds`) to `K = P.m / radical P.m` and Tier C `(radical n) ^ 2 < n`. -/
theorem radical_sq_lt_of_bigOmega_linear_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (p₁ : ℕ) (hp₁ : ∀ q ∈ P.m.primeFactors, p₁ ≤ q) :
    let K := P.m / radical P.m
    (P.α = 1 →
      13 * omega n ≤ 77 + 38 * bigOmega K ∧
      p₁ ^ (13 * omega n) ≤ p₁ ^ 77 * K ^ 38) ∧
    (P.p ^ 19 * p₁ ^ 77 < p₁ ^ (13 * omega n) → (radical n) ^ 2 < n) ∧
    (¬ (3 ∣ n) →
      (P.α = 1 →
        20 * omega n ≤ 40 + 58 * bigOmega K ∧
        p₁ ^ (20 * omega n) ≤ p₁ ^ 40 * K ^ 58) ∧
      (P.p ^ 29 * p₁ ^ 40 < p₁ ^ (20 * omega n) → (radical n) ^ 2 < n)) := by
  intro K
  have hm_pos : 0 < P.m := m_pos_dgv P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hbig_rad : bigOmega (radical P.m) = omega P.m :=
    bigOmega_prod_primes_dgv P.m.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hbig_n : bigOmega n = P.α + 2 * omega P.m + 2 * bigOmega K := by
    have hm_big : bigOmega P.m = bigOmega K + omega P.m := by
      conv_lhs => rw [← hKm]
      rw [bigOmega_mul_dgv hK_pos.ne' hrad_pos.ne', hbig_rad]
    have hm2_big : bigOmega (P.m ^ 2) = 2 * bigOmega P.m := by
      rw [sq, bigOmega_mul_dgv hm_pos.ne' hm_pos.ne']; ring
    conv_lhs => rw [P.hn_eq]
    rw [bigOmega_mul_dgv (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      bigOmega_prime_pow_dgv P.hp_prime P.α, hm2_big, hm_big]
    ring
  have hp1_pow_le_K : p₁ ^ bigOmega K ≤ K := by
    unfold bigOmega
    calc
      p₁ ^ K.primeFactorsList.length ≤ K.primeFactorsList.prod :=
        pow_length_le_prod_dgv p₁ K.primeFactorsList fun q hq ↦
          hp₁ q (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactorsList hq,
              dvd_trans (Nat.dvd_of_mem_primeFactorsList hq) ⟨radical P.m, hKm.symm⟩, hm_pos.ne'⟩)
      _ = K := Nat.prod_primeFactorsList hK_pos.ne'
  have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
  have hpart1 : P.α = 1 →
      13 * omega n ≤ 77 + 38 * bigOmega K ∧
      p₁ ^ (13 * omega n) ≤ p₁ ^ 77 * K ^ 38 := by
    intro hα1
    have hlin : 13 * omega n ≤ 77 + 38 * bigOmega K := by omega
    refine ⟨hlin, ?_⟩
    rcases Nat.eq_zero_or_pos p₁ with rfl | hp1_pos
    · have hne : 13 * omega n ≠ 0 := by omega
      rw [zero_pow hne]; exact Nat.zero_le _
    · calc
        p₁ ^ (13 * omega n) ≤ p₁ ^ (77 + 38 * bigOmega K) := Nat.pow_le_pow_right hp1_pos hlin
        _ = p₁ ^ 77 * (p₁ ^ bigOmega K) ^ 38 := by rw [pow_add, ← pow_mul, mul_comm 38]
        _ ≤ p₁ ^ 77 * K ^ 38 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_pow_le_K 38)
  have hpart2 : P.p ^ 19 * p₁ ^ 77 < p₁ ^ (13 * omega n) → (radical n) ^ 2 < n := by
    intro hlt
    rw [radical_sq_lt_iff_alpha_one_p_lt_K_sq P]
    intro hα1
    have hp1_pos : 0 < p₁ := by
      rcases Nat.eq_zero_or_pos p₁ with rfl | hp
      · exfalso; rw [zero_pow (by omega : 13 * omega n ≠ 0)] at hlt; omega
      · exact hp
    have hpow := (hpart1 hα1).2
    have hmul : P.p ^ 19 * p₁ ^ 77 < (K ^ 2) ^ 19 * p₁ ^ 77 := by
      calc P.p ^ 19 * p₁ ^ 77 < p₁ ^ (13 * omega n) := hlt
        _ ≤ p₁ ^ 77 * K ^ 38 := hpow
        _ = (K ^ 2) ^ 19 * p₁ ^ 77 := by rw [← pow_mul]; ring
    have h19 : P.p ^ 19 < (K ^ 2) ^ 19 := Nat.lt_of_mul_lt_mul_right hmul
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 19) h19
  have hpart3 : ¬ (3 ∣ n) →
      (P.α = 1 →
        20 * omega n ≤ 40 + 58 * bigOmega K ∧
        p₁ ^ (20 * omega n) ≤ p₁ ^ 40 * K ^ 58) ∧
      (P.p ^ 29 * p₁ ^ 40 < p₁ ^ (20 * omega n) → (radical n) ^ 2 < n) := by
    intro h3
    have h78 := odd_perfect_not_three_dvd_bigOmega_ge_78_29 n hodd hperf h3
    have h3a : P.α = 1 →
        20 * omega n ≤ 40 + 58 * bigOmega K ∧
        p₁ ^ (20 * omega n) ≤ p₁ ^ 40 * K ^ 58 := by
      intro hα1
      have hlin : 20 * omega n ≤ 40 + 58 * bigOmega K := by omega
      refine ⟨hlin, ?_⟩
      rcases Nat.eq_zero_or_pos p₁ with rfl | hp1_pos
      · have hne : 20 * omega n ≠ 0 := by omega
        rw [zero_pow hne]; exact Nat.zero_le _
      · calc
          p₁ ^ (20 * omega n) ≤ p₁ ^ (40 + 58 * bigOmega K) := Nat.pow_le_pow_right hp1_pos hlin
          _ = p₁ ^ 40 * (p₁ ^ bigOmega K) ^ 58 := by rw [pow_add, ← pow_mul, mul_comm 58]
          _ ≤ p₁ ^ 40 * K ^ 58 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_pow_le_K 58)
    refine ⟨h3a, fun hlt ↦ ?_⟩
    rw [radical_sq_lt_iff_alpha_one_p_lt_K_sq P]
    intro hα1
    have hp1_pos : 0 < p₁ := by
      rcases Nat.eq_zero_or_pos p₁ with rfl | hp
      · exfalso; rw [zero_pow (by omega : 20 * omega n ≠ 0)] at hlt; omega
      · exact hp
    have hpow := (h3a hα1).2
    have hmul : P.p ^ 29 * p₁ ^ 40 < (K ^ 2) ^ 29 * p₁ ^ 40 := by
      calc P.p ^ 29 * p₁ ^ 40 < p₁ ^ (20 * omega n) := hlt
        _ ≤ p₁ ^ 40 * K ^ 58 := hpow
        _ = (K ^ 2) ^ 29 * p₁ ^ 40 := by rw [← pow_mul]; ring
    have h29 : P.p ^ 29 < (K ^ 2) ^ 29 := Nat.lt_of_mul_lt_mul_right hmul
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 29) h29
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Block 4, Thm 16 (`radical_sq_lt_of_ochem_rao_2014_and_corridor`)**:
Under `Assumptions.OchemRao2014RadicalEulerPrimeStmt`, every OPN with `P.p ≤ 10 ^ 60` satisfies
Tier C `(radical n) ^ 2 < n`, and any hypothetical Tier C counterexample is forced into the full
contrapositive corridor (combining `OchemRao2014`, `fermat_euler_prime_dris_and_tierC`,
`alpha_one_order_quotient_tierC_collapse`, `euler_prime_min_order_K_lower_bound`, and
`radical_sq_lt_of_bigOmega_linear_bounds`). -/
theorem radical_sq_lt_of_ochem_rao_2014_and_corridor
    (hOR : Assumptions.OchemRao2014RadicalEulerPrimeStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (P.p ≤ 10 ^ 60 → (radical n) ^ 2 < n) ∧
    (¬ ((radical n) ^ 2 < n) →
      n < (radical n) ^ 2 ∧
      P.α = 1 ∧
      10 ^ 60 < P.p ∧
      15 ≤ P.m / radical P.m ∧
      (P.m / radical P.m) ^ 2 < P.p ∧
      (∀ k : ℕ, P.p ≠ 2 ^ k + 1) ∧
      (eulerPreimages P).card = 1 ∧
      (∀ q₀ ∈ eulerPreimages P,
        eulerPreimageOrder P q₀ = 2 * P.m.factorization q₀ + 1 ∧
        eulerPreimageOrderQuot P q₀ = 1 ∧
        (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p = 1) ∧
      (P.p % 3 = 2 → P.p < 2 * (P.m / radical P.m) ^ 4) ∧
      (∀ p₁ : ℕ, (∀ q ∈ P.m.primeFactors, p₁ ≤ q) →
        p₁ ^ (13 * omega n) ≤ P.p ^ 19 * p₁ ^ 77 ∧
        (¬ (3 ∣ n) → p₁ ^ (20 * omega n) ≤ P.p ^ 29 * p₁ ^ 40))) := by
  have hm_pos : 0 < P.m := m_pos_dgv P
  have hrad_n_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hp_ndvd_m : ¬ P.p ∣ P.m := P.hp_prime.coprime_iff_not_dvd.mp P.hcop
  have hn_ne_radsq : n ≠ (radical n) ^ 2 := by
    intro heq
    have hL : n.factorization P.p = P.α := by
      rw [show n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p from
        congrArg (fun x ↦ x.factorization P.p) P.hn_eq]
      rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m, mul_zero, add_zero]
    have hrad_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    have hp_ndvd_radm : ¬ P.p ∣ radical P.m := fun h ↦
      hp_ndvd_m (dvd_trans h (radical_dvd_self hm_pos.ne').1)
    have hR : ((radical n) ^ 2).factorization P.p = 2 := by
      rw [hrad_n_eq, Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_mul P.hp_prime.ne_zero hrad_pos.ne', add_apply,
        P.hp_prime.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_radm, add_zero, mul_one]
    have hfac := congrArg (fun x ↦ x.factorization P.p) heq
    rw [hL, hR] at hfac
    have := P.hα4
    omega
  have hcorridor : ¬ ((radical n) ^ 2 < n) →
      n < (radical n) ^ 2 ∧
      P.α = 1 ∧
      10 ^ 60 < P.p ∧
      15 ≤ P.m / radical P.m ∧
      (P.m / radical P.m) ^ 2 < P.p ∧
      (∀ k : ℕ, P.p ≠ 2 ^ k + 1) ∧
      (eulerPreimages P).card = 1 ∧
      (∀ q₀ ∈ eulerPreimages P,
        eulerPreimageOrder P q₀ = 2 * P.m.factorization q₀ + 1 ∧
        eulerPreimageOrderQuot P q₀ = 1 ∧
        (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p = 1) ∧
      (P.p % 3 = 2 → P.p < 2 * (P.m / radical P.m) ^ 4) ∧
      (∀ p₁ : ℕ, (∀ q ∈ P.m.primeFactors, p₁ ≤ q) →
        p₁ ^ (13 * omega n) ≤ P.p ^ 19 * p₁ ^ 77 ∧
        (¬ (3 ∣ n) → p₁ ^ (20 * omega n) ≤ P.p ^ 29 * p₁ ^ 40)) := by
    intro hnot
    have hn_lt : n < (radical n) ^ 2 := by omega
    have hα1 : P.α = 1 := by
      by_contra hne
      exact hnot ((radical_sq_lt_iff_alpha_one_p_lt_K_sq P).mpr (fun h ↦ absurd h hne))
    have hK2_le_p : (P.m / radical P.m) ^ 2 ≤ P.p := by
      by_contra hlt
      exact hnot ((radical_sq_lt_iff_alpha_one_p_lt_K_sq P).mpr (fun _ ↦ Nat.lt_of_not_ge hlt))
    have hK2_lt_p : (P.m / radical P.m) ^ 2 < P.p := by
      refine lt_of_le_of_ne hK2_le_p fun heq ↦ ?_
      set K := P.m / radical P.m
      have hK_dvd_p : K ∣ P.p := ⟨K, by rw [← sq, heq]⟩
      rcases P.hp_prime.eq_one_or_self_of_dvd K hK_dvd_p with hK1 | hKp
      · rw [hK1, one_pow] at heq; exact P.hp_prime.ne_one heq.symm
      · rw [hKp] at heq
        have hp2 := P.hp_prime.two_le
        nlinarith
    have hp_gt : 10 ^ 60 < P.p := by
      obtain ⟨p', α', m', hp'_pr, hcop', _, hα'4, hn_eq', hp'_gt⟩ := hOR n hodd hperf hn_lt
      have hm'_ne : m' ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide), mul_zero] at hn_eq'
        exact hperf.2.ne' hn_eq'
      have hp'_ndvd_m' : ¬ p' ∣ m' := hp'_pr.coprime_iff_not_dvd.mp hcop'
      have hfac_p' : n.factorization p' = α' := by
        rw [hn_eq',
          Nat.factorization_mul (pow_ne_zero α' hp'_pr.ne_zero) (pow_ne_zero 2 hm'_ne),
          add_apply, hp'_pr.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hp'_ndvd_m', mul_zero, add_zero]
      have hp'_eq : p' = P.p := by
        by_contra hne
        have hfac_even : n.factorization p' = 2 * P.m.factorization p' := by
          conv_lhs => rw [P.hn_eq]
          rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
            add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hne, zero_add,
            Nat.factorization_pow, smul_apply, smul_eq_mul]
        omega
      rwa [← hp'_eq]
    have hK_ge15 : 15 ≤ P.m / radical P.m := by
      obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
      have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
      have h15 := (radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).1
      have h15' : 15 * radical P.m ≤ (P.m / radical P.m) * radical P.m := le_trans h15 hKm.symm.le
      exact Nat.le_of_mul_le_mul_right h15' hrad_pos
    have hno_fermat : ∀ k : ℕ, P.p ≠ 2 ^ k + 1 := by
      intro k hpk
      have htier := (fermat_euler_prime_dris_and_tierC hodd P k hpk).2
      have hrad_pos : 0 < (radical n) ^ 2 := pow_pos (radical_dvd_self hperf.2.ne').2 2
      have h1 : (radical n) ^ 2 ≤ 4 * P.p * (radical n) ^ 2 :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) P.hp_prime.pos)
      exact hnot (lt_of_le_of_lt h1 htier)
    have hcard_eq1 : (eulerPreimages P).card = 1 := by
      have hc := eulerPreimages_sum_factorization_and_card_bounds P
      omega
    have hpre_exact : ∀ q₀ ∈ eulerPreimages P,
        eulerPreimageOrder P q₀ = 2 * P.m.factorization q₀ + 1 ∧
        eulerPreimageOrderQuot P q₀ = 1 ∧
        (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p = 1 := by
      intro q₀ hq₀
      have hcore := eulerPreimage_order_lte_core_dgv P hq₀
      have hd_le : eulerPreimageOrder P q₀ ≤ 2 * P.m.factorization q₀ + 1 :=
        Nat.le_of_dvd (by omega) hcore.2.2.2.2.2.2.1
      have hd_eq : eulerPreimageOrder P q₀ = 2 * P.m.factorization q₀ + 1 := by
        by_contra hne
        have hcol := (alpha_one_order_quotient_tierC_collapse hodd P hα1 hq₀ (by omega)).1
        have h1 : (radical n) ^ 2 ≤ 24 * (radical n) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
        exact hnot (lt_of_le_of_lt h1 hcol)
      have hr_eq : eulerPreimageOrderQuot P q₀ = 1 := by
        unfold eulerPreimageOrderQuot
        rw [hd_eq, Nat.div_self (by omega)]
      have hv_le1 : (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p ≤ 1 := by
        have hsum := (eulerPreimages_sum_factorization_and_card_bounds P).1
        have hle := Finset.single_le_sum
          (f := fun q ↦ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
          (fun _ _ ↦ Nat.zero_le _) hq₀
        omega
      have hv_eq1 : (σ 1 (q₀ ^ (2 * P.m.factorization q₀))).factorization P.p = 1 := by
        have := hcore.2.2.1; omega
      exact ⟨hd_eq, hr_eq, hv_eq1⟩
    have hp32_bd : P.p % 3 = 2 → P.p < 2 * (P.m / radical P.m) ^ 4 := by
      intro hp32
      have h := (euler_prime_min_order_K_lower_bound P).2.1 hp32
      rwa [hα1, pow_one] at h
    have hbig_bd : ∀ p₁ : ℕ, (∀ q ∈ P.m.primeFactors, p₁ ≤ q) →
        p₁ ^ (13 * omega n) ≤ P.p ^ 19 * p₁ ^ 77 ∧
        (¬ (3 ∣ n) → p₁ ^ (20 * omega n) ≤ P.p ^ 29 * p₁ ^ 40) := by
      intro p₁ hp₁
      have hlin := radical_sq_lt_of_bigOmega_linear_bounds hodd hperf P p₁ hp₁
      refine ⟨by by_contra hlt; exact hnot (hlin.2.1 (Nat.lt_of_not_ge hlt)), fun h3 ↦ ?_⟩
      by_contra hlt
      exact hnot ((hlin.2.2 h3).2 (Nat.lt_of_not_ge hlt))
    exact ⟨hn_lt, hα1, hp_gt, hK_ge15, hK2_lt_p, hno_fermat, hcard_eq1, hpre_exact, hp32_bd, hbig_bd⟩
  refine ⟨fun hp_le ↦ ?_, hcorridor⟩
  by_contra hnot
  have hgt := (hcorridor hnot).2.2.1
  omega

/-! ### Block 5 — Anti-Spoof Filter & Sharpness Witnesses (pure `ℕ`) -/

private theorem primeFactors_prime_pow_dgv {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    exact (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_pow_self q hk, pow_ne_zero k hp.ne_zero⟩

/-- **Block 5, Thm 17 (`descartesSpoof_and_global_valuation_filter`)**:
Complete pure-`ℕ` anti-spoof filter on Descartes' spoof `198585576189` (fake `S_{22021} = ∅`,
`3003 < 22021`, `198585576189 < 3480477 ^ 2 = (radical 198585576189) ^ 2`) together with all
5 sharpness witnesses (`3^8 > 2 * 13^3`, `27^2 > 54 * 13`, `11^4 > 2 * 5^5`, `gcd(52, 1155) = 1`,
and `3^4 + 3^3 + 3^2 + 3 + 1 = 11^2`). -/
theorem descartesSpoof_and_global_valuation_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    22021 = 19 ^ 2 * 61 ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    3 * 7 * 11 * 13 = 3003 ∧
    3003 < 22021 ∧
    radical 198585576189 = 3480477 ∧
    198585576189 < 3480477 ^ 2 ∧
    2 * 13 ^ 3 < 3 ^ 8 ∧
    54 * 13 < 27 ^ 2 ∧
    2 * 5 ^ 5 < 11 ^ 4 ∧
    (Nat.gcd (53 - 1) 1155 = 1 ∧ Nat.Prime 53 ∧ 53 % 4 = 1) ∧
    3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 := by
  have hfake_empty : ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2)) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [sigma_one_prime_pow (by decide : Nat.Prime 3)]; decide
    · rw [sigma_one_prime_pow (by decide : Nat.Prime 7)]; decide
    · rw [sigma_one_prime_pow (by decide : Nat.Prime 11)]; decide
    · rw [sigma_one_prime_pow (by decide : Nat.Prime 13)]; decide
  have hrad_descartes : radical 198585576189 = 3480477 := by
    have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 ^ 1 := by
      norm_num
    unfold radical
    rw [hfact,
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      primeFactors_prime_pow_dgv (by decide : Nat.Prime 3) (by decide),
      primeFactors_prime_pow_dgv (by decide : Nat.Prime 7) (by decide),
      primeFactors_prime_pow_dgv (by decide : Nat.Prime 11) (by decide),
      primeFactors_prime_pow_dgv (by decide : Nat.Prime 13) (by decide),
      primeFactors_prime_pow_dgv (by decide : Nat.Prime 19) (by decide),
      primeFactors_prime_pow_dgv (by decide : Nat.Prime 61) (by decide)]
    decide
  exact ⟨descartesSpoof_isSpoofPerfect, by decide, by decide, by norm_num, hfake_empty,
    by decide, by decide, hrad_descartes, by decide, by decide, by decide, by decide,
    ⟨by decide, by norm_num, by decide⟩, by decide⟩

end Strategy.Proofs
