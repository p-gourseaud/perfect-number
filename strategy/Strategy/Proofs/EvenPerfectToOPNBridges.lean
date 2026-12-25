module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Strategy.CanonicalForm
public import Strategy.Proofs.EvenPerfectABCAndBarriers
public import Strategy.Proofs.EvenPerfectMersenneStructure
public import Strategy.Proofs.RamanujanNagellPure
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction

/-!
# Even Perfect ↔ Odd Perfect Number Bridges (Pure Mathlib)

Unconditional and conditional Lean `v4.37.0` formalization (zero `sorry`, zero custom `axiom`,
zero `native_decide`, zero global `instance`) establishing five structural bridges between
Even Perfect Numbers / Mersenne primes and Odd Perfect Numbers (OPNs):

1. **Block 1** — Generalized Wieferich–Silverman Duality (`geom_sum_sq_dvd_imp_wieferich`,
   isolated prime Wieferich laws, non-Wieferich collision forcing, `EffectiveABC` deficit /
   powerful / squarefree colliding-mass bounds, and exact weak-`abc` threshold `θ < (2e+1)/(e+2)`);
2. **Block 2** — Unconditional Mersenne Quadratic-Reciprocity Law transferred to the OPN
   `σ`-graph (no 2-cycles among `q ≡ 3 [MOD 4]` or Mersenne primes, Euler generator `q ∣ p + 1`
   forces `q % 4 = 1`, **brand-new unconditional Tier C `a = 1` upgrade `q₀ % 12 = 1`** killing
   `q₀ = 7` and every Mersenne number, and mod-12 exclusion for `σ(3^(2e))`);
3. **Block 3** — Goormaghtigh–OPN unconditional mod-4 / mod-8 obstructions and 3-term
   `EffectiveABC` effective finiteness (`q^(2e - 3) < K(1/3)`);
4. **Block 4** — Mersenne prime factors `M_r ∣ n` of OPNs (`M_r ≠ P.p`, `Φ_6(2^r)` anatomy
   `ℓ % (6r) = 1`, `3 ∤ n → M_r^4 ∣ n`, and `P.p % (12r) = 1`);
5. **Block 5** — Unified `σ(n) = 2n` parity characterizations, exact `rad(n)^2 + 4 M = 8n`
   Wall-`1/2` obstruction (`6n ≤ rad(n)^2 < 8n`), Tier C equivalence, and pure-`ℕ` anti-spoof
   & sharpness certification (`descartesSpoof`, Voight base-3 Wieferich, `7^2 ∣ σ(23^20)`,
   `3^2 ∣ σ(7^8)`, composite Goormaghtigh `90`, and `q = 2` QR boundary).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared Private OPN & Radical Helpers (`_eob`) -/

private theorem radical_pos_eob (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem radical_le_self_eob {m : ℕ} (hm : m ≠ 0) : radical m ≤ m := by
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

private theorem radical_dvd_self_eob {m : ℕ} (hm : m ≠ 0) : radical m ∣ m := by
  unfold radical
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
  have hpos : 1 ≤ m.factorization q :=
    (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors hq)
  exact dvd_pow_self q (by omega)

private theorem radical_mul_le_eob {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ≤ radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have hmul : (∏ q ∈ a.primeFactors, q) * (∏ q ∈ b.primeFactors, q) =
      (∏ q ∈ a.primeFactors ∪ b.primeFactors, q) * (∏ q ∈ a.primeFactors ∩ b.primeFactors, q) :=
    (Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)).symm
  rw [hmul]
  have hinter : 1 ≤ ∏ q ∈ a.primeFactors ∩ b.primeFactors, q :=
    Finset.one_le_prod fun q hq ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1).one_le
  exact Nat.le_mul_of_pos_right _ hinter

private theorem radical_pow_eq_eob {a k : ℕ} (hk : 1 ≤ k) : radical (a ^ k) = radical a := by
  unfold radical
  rw [Nat.primeFactors_pow a (by omega : k ≠ 0)]

private theorem radical_prime_eq_eob {p : ℕ} (hp : p.Prime) : radical p = p := by
  unfold radical
  rw [hp.primeFactors, Finset.prod_singleton]

private theorem odd_sigma_odd_prime_pow_even_eob {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) (e : ℕ) :
    Odd (σ 1 (q ^ (2 * e))) := by
  rw [sigma_one_prime_pow hq]
  induction e with
  | zero =>
    simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero]
    exact odd_one
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hev : Even (q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1)) := by
      have hfac : q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1) = q ^ (2 * e + 1) * (1 + q) := by
        rw [pow_succ]; ring
      rw [hfac]
      have h1q : Even (1 + q) := by
        rcases hq_odd with ⟨t, rfl⟩
        exact ⟨t + 1, by ring⟩
      exact Even.mul_left h1q _
    exact ih.add_even hev

private theorem opn_m_pos_eob {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem opn_m_odd_eob {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  by_contra hnot
  have hev : Even P.m := Nat.not_odd_iff_even.mp hnot
  have h2m : 2 ∣ P.m := even_iff_two_dvd.mp hev
  have h2n : 2 ∣ n := by
    rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow h2m (by decide)) _
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)

private theorem opn_sigma_n_factorization_eob {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    2 * n = σ 1 (P.p ^ P.α) * ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
  have h2n : 2 * n = σ 1 n := by
    rw [sigma_one_apply, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf]
  rw [h2n]
  conv_lhs => rw [P.hn_eq]
  have hcop : Nat.Coprime (P.p ^ P.α) (P.m ^ 2) := (P.hcop.pow_left P.α).pow_right 2
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  congr 1
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (opn_m_pos_eob P).ne'
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm2_ne]
  rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide : 2 ≠ 0)]
  rw [isMultiplicative_sigma.map_prod (fun r ↦ r ^ (P.m ^ 2).factorization r) P.m.primeFactors
    (fun a ha b hb hab ↦
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem opn_factorization_p_and_m_eob {n : ℕ} (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors ∧ n.factorization P.p = P.α ∧
    (∀ r ∈ P.m.primeFactors, r ∈ n.primeFactors ∧ r ≠ P.p ∧
      n.factorization r = 2 * P.m.factorization r) := by
  have hn_pos : 0 < n := by
    rw [P.hn_eq]
    exact Nat.mul_pos (pow_pos P.hp_prime.pos _) (pow_pos (opn_m_pos_eob P) 2)
  have hp_ne0 : P.p ^ P.α ≠ 0 := pow_ne_zero _ P.hp_prime.ne_zero
  have hm2_ne0 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (opn_m_pos_eob P).ne'
  have hα_pos : 0 < P.α := by have := P.hα4; omega
  have hp_ndvd_m : ¬ P.p ∣ P.m := P.hp_prime.coprime_iff_not_dvd.mp P.hcop
  have hfac_p : n.factorization P.p = P.α := by
    have h := congrArg (fun x : ℕ ↦ x.factorization P.p) P.hn_eq
    rw [h, Nat.factorization_mul hp_ne0 hm2_ne0, add_apply,
      Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, P.hp_prime.factorization_self, mul_one,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m, mul_zero, add_zero]
  have hp_mem : P.p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hn_pos.ne'⟩
    exact (congrArg (fun x ↦ P.p ∣ x) P.hn_eq).mpr
      (dvd_mul_of_dvd_left (dvd_pow_self P.p hα_pos.ne') _)
  refine ⟨hp_mem, hfac_p, fun r hr ↦ ?_⟩
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrdvd_m : r ∣ P.m := Nat.dvd_of_mem_primeFactors hr
  have hr_ne_p : r ≠ P.p := fun heq ↦ hp_ndvd_m (heq ▸ hrdvd_m)
  have hr_mem : r ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hrp, ?_, hn_pos.ne'⟩
    exact (congrArg (fun x ↦ r ∣ x) P.hn_eq).mpr
      (dvd_mul_of_dvd_right (dvd_pow hrdvd_m (by decide)) _)
  have hfac_r : n.factorization r = 2 * P.m.factorization r := by
    have h := congrArg (fun x : ℕ ↦ x.factorization r) P.hn_eq
    rw [h, Nat.factorization_mul hp_ne0 hm2_ne0, add_apply,
      Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (fun h' ↦ hr_ne_p ((Nat.prime_dvd_prime_iff_eq hrp P.hp_prime).mp h')),
      mul_zero, zero_add]
  exact ⟨hr_mem, hr_ne_p, hfac_r⟩

/-! ### Block 1 — Generalized Wieferich–Silverman Duality (`Even/Mersenne → OPN`) -/

/-- **Generalized Wieferich Theorem** (unifying base-2 Mersenne numbers and odd-prime OPN
components): if `ℓ` is prime, `ℓ ∤ d`, and `ℓ^2 ∣ ∑_{i < d} q^i` (`q ≥ 2, d ≥ 1`), then
`ℓ ∤ q`, `ℓ ∤ (q - 1)`, and `q^(ℓ - 1) ≡ 1 [MOD ℓ^2]`. -/
theorem geom_sum_sq_dvd_imp_wieferich {q d ℓ : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ d) (hsq : ℓ ^ 2 ∣ ∑ i ∈ Finset.range d, q ^ i) :
    ¬ ℓ ∣ q ∧ ¬ ℓ ∣ (q - 1) ∧ q ^ (ℓ - 1) % ℓ ^ 2 = 1 := by
  set S : ℕ := ∑ i ∈ Finset.range d, q ^ i
  have hgeom : 1 + (q - 1) * S = q ^ d := by
    have h := one_add_pred_mul_geom_sum (by omega : 1 ≤ q) (d - 1)
    rwa [Nat.sub_add_cancel hd] at h
  have hℓ_dvd_S : ℓ ∣ S := dvd_trans (dvd_pow_self ℓ (by decide : 2 ≠ 0)) hsq
  have hndvd_q : ¬ ℓ ∣ q := by
    intro hℓq
    have h1 : ℓ ∣ q ^ d := dvd_pow hℓq (by omega)
    have h2 : ℓ ∣ (q - 1) * S := dvd_mul_of_dvd_right hℓ_dvd_S _
    rw [← hgeom] at h1
    exact hℓ.not_dvd_one ((Nat.dvd_add_left h2).mp h1)
  have hndvd_q1 : ¬ ℓ ∣ (q - 1) := by
    intro hℓq1
    have hq_mod : (q : ZMod ℓ) = 1 := by
      have h0 : ((q - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (q - 1) ℓ).mpr hℓq1
      have hcast : (((q - 1) + 1 : ℕ) : ZMod ℓ) = (q : ZMod ℓ) := by
        rw [Nat.sub_add_cancel (by omega)]
      push_cast at hcast
      rw [h0, zero_add] at hcast
      exact hcast.symm
    have hS_mod : (S : ZMod ℓ) = (d : ZMod ℓ) := by
      dsimp only [S]
      push_cast
      simp only [hq_mod, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hS0 : (S : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff S ℓ).mpr hℓ_dvd_S
    rw [hS_mod] at hS0
    exact hndvd ((ZMod.natCast_eq_zero_iff d ℓ).mp hS0)
  have hℓ2_gt1 : 1 < ℓ ^ 2 := by
    have := hℓ.two_le
    nlinarith
  have hpow_d : (q : ZMod (ℓ ^ 2)) ^ d = 1 := by
    have hS0 : (S : ZMod (ℓ ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff S (ℓ ^ 2)).mpr hsq
    have hcast := congrArg (Nat.cast : ℕ → ZMod (ℓ ^ 2)) hgeom
    push_cast at hcast
    rw [hS0, mul_zero, add_zero] at hcast
    exact hcast.symm
  have hcop_q : Nat.Coprime q (ℓ ^ 2) := (hℓ.coprime_iff_not_dvd.mpr hndvd_q).symm.pow_right 2
  have hphi : Nat.totient (ℓ ^ 2) = ℓ * (ℓ - 1) := by
    simpa only [pow_one] using Nat.totient_prime_pow_succ hℓ 1
  have hpow_phi : (q : ZMod (ℓ ^ 2)) ^ (ℓ * (ℓ - 1)) = 1 := by
    have hmod : q ^ (ℓ * (ℓ - 1)) ≡ 1 [MOD ℓ ^ 2] := by
      rw [← hphi]
      exact Nat.ModEq.pow_totient hcop_q
    have hcast : ((q ^ (ℓ * (ℓ - 1)) : ℕ) : ZMod (ℓ ^ 2)) = ((1 : ℕ) : ZMod (ℓ ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  set k := orderOf (q : ZMod (ℓ ^ 2))
  have hk_dvd_d : k ∣ d := orderOf_dvd_of_pow_eq_one hpow_d
  have hk_dvd_phi : k ∣ ℓ * (ℓ - 1) := orderOf_dvd_of_pow_eq_one hpow_phi
  have hndvd_k : ¬ ℓ ∣ k := fun hℓk ↦ hndvd (dvd_trans hℓk hk_dvd_d)
  have hcop_kℓ : Nat.Coprime k ℓ := (hℓ.coprime_iff_not_dvd.mpr hndvd_k).symm
  have hk_dvd_ℓ1 : k ∣ ℓ - 1 := hcop_kℓ.dvd_of_dvd_mul_left hk_dvd_phi
  have hpow_ℓ1 : (q : ZMod (ℓ ^ 2)) ^ (ℓ - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hk_dvd_ℓ1
  have hw : q ^ (ℓ - 1) % ℓ ^ 2 = 1 := by
    have hcast : ((q ^ (ℓ - 1) : ℕ) : ZMod (ℓ ^ 2)) = ((1 : ℕ) : ZMod (ℓ ^ 2)) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using hpow_ℓ1
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hℓ2_gt1] at hmod
  exact ⟨hndvd_q, hndvd_q1, hw⟩

/-- **OPN Isolated-Prime Wieferich Law**: in an odd perfect number `n`, any prime `ℓ ≠ P.p`
with `ℓ ∤ 2e_q + 1` dividing `σ(q^(2e_q))` and dividing NO other component `σ(r^(v_r(n)))`
(`r ≠ q`) must satisfy `ℓ^2 ∣ σ(q^(2e_q))` and be a base-`q` Wieferich prime (`q^(ℓ-1) ≡ 1 [MOD ℓ^2]`). -/
theorem opn_isolated_prime_is_wieferich {n q ℓ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) (hℓ : ℓ.Prime) (hℓ_ne_p : ℓ ≠ P.p)
    (hℓ_dvd : ℓ ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hndvd_d : ¬ ℓ ∣ (2 * P.m.factorization q + 1))
    (hiso_p : ¬ ℓ ∣ σ 1 (P.p ^ P.α))
    (hiso_m : ∀ r ∈ P.m.primeFactors, r ≠ q → ¬ ℓ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    ℓ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧ q ^ (ℓ - 1) % ℓ ^ 2 = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := by
    by_contra hnot
    have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    have h2m : 2 ∣ P.m := dvd_trans h2q (Nat.dvd_of_mem_primeFactors hq)
    exact (Nat.not_even_iff_odd.mpr (opn_m_odd_eob hodd P)) (even_iff_two_dvd.mpr h2m)
  have hsig_odd : Odd (σ 1 (q ^ (2 * P.m.factorization q))) :=
    odd_sigma_odd_prime_pow_even_eob hqp hq_odd _
  have hℓ_ne2 : ℓ ≠ 2 := by
    intro h2
    subst h2
    exact (Nat.not_even_iff_odd.mpr hsig_odd) (even_iff_two_dvd.mpr hℓ_dvd)
  have h2n := opn_sigma_n_factorization_eob hperf P
  rw [← Finset.mul_prod_erase P.m.primeFactors _ hq] at h2n
  have hℓ_dvd_2n : ℓ ∣ 2 * n := by
    rw [h2n]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hℓ_dvd _) _
  have hℓ_dvd_n : ℓ ∣ n :=
    ((Nat.coprime_primes hℓ Nat.prime_two).mpr hℓ_ne2).dvd_of_dvd_mul_left hℓ_dvd_2n
  have hℓ_dvd_m : ℓ ∣ P.m := by
    rw [P.hn_eq] at hℓ_dvd_n
    have hcop_p : Nat.Coprime ℓ (P.p ^ P.α) :=
      ((Nat.coprime_primes hℓ P.hp_prime).mpr hℓ_ne_p).pow_right P.α
    exact hℓ.dvd_of_dvd_pow (hcop_p.dvd_of_dvd_mul_left hℓ_dvd_n)
  have hℓ2_dvd_2n : ℓ ^ 2 ∣ 2 * n := by
    rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓ_dvd_m 2) _) 2
  have hcop_sig_p : Nat.Coprime (ℓ ^ 2) (σ 1 (P.p ^ P.α)) :=
    (hℓ.coprime_iff_not_dvd.mpr hiso_p).pow_left 2
  have hcop_rest :
      Nat.Coprime (ℓ ^ 2)
        (∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r))) := by
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hne, hrm⟩
    exact (hℓ.coprime_iff_not_dvd.mpr (hiso_m r hrm hne)).pow_left 2
  have hℓ2_dvd_sig : ℓ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [h2n] at hℓ2_dvd_2n
    have h1 := hcop_sig_p.dvd_of_dvd_mul_left hℓ2_dvd_2n
    exact hcop_rest.dvd_of_dvd_mul_right h1
  have hgeom_sq : ℓ ^ 2 ∣ ∑ i ∈ Finset.range (2 * P.m.factorization q + 1), q ^ i := by
    rwa [← sigma_one_prime_pow hqp]
  have hw := (geom_sum_sq_dvd_imp_wieferich hqp.two_le (by omega) hℓ hndvd_d hgeom_sq).2.2
  exact ⟨hℓ2_dvd_sig, hw⟩

/-- **OPN Non-Wieferich Collision Forcing**: every base-`q` non-Wieferich prime `ℓ ≠ P.p`
with `ℓ ∤ 2e_q + 1` dividing `σ(q^(2e_q))` MUST collide with at least one other prime-power
component `σ(r^(v_r(n)))` (`r ∈ n.primeFactors, r ≠ q`). -/
theorem opn_nonWieferich_prime_must_collide {n q ℓ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) (hℓ : ℓ.Prime) (hℓ_ne_p : ℓ ≠ P.p)
    (hℓ_dvd : ℓ ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hndvd_d : ¬ ℓ ∣ (2 * P.m.factorization q + 1))
    (hnonW : q ^ (ℓ - 1) % ℓ ^ 2 ≠ 1) :
    ∃ r ∈ n.primeFactors, r ≠ q ∧ ℓ ∣ σ 1 (r ^ n.factorization r) := by
  have hfac := opn_factorization_p_and_m_eob P
  by_contra hno
  push Not at hno
  have hiso_p : ¬ ℓ ∣ σ 1 (P.p ^ P.α) := by
    have hq_ne_p : P.p ≠ q := (hfac.2.2 q hq).2.1.symm
    have h := hno P.p hfac.1 hq_ne_p
    rwa [hfac.2.1] at h
  have hiso_m : ∀ r ∈ P.m.primeFactors, r ≠ q → ¬ ℓ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
    intro r hr hne
    have h := hno r (hfac.2.2 r hr).1 hne
    rwa [(hfac.2.2 r hr).2.2] at h
  exact hnonW (opn_isolated_prime_is_wieferich hodd hperf P hq hℓ hℓ_ne_p hℓ_dvd hndvd_d
    hiso_p hiso_m).2

/-- **OPN Euler-Component Isolated-Prime Wieferich Law**: any odd prime `ℓ` with `ℓ ∤ P.α + 1`
dividing `σ(P.p^P.α)` and dividing NO `σ(r^(2e_r))` (`r ∈ P.m.primeFactors`) must satisfy
`ℓ^2 ∣ σ(P.p^P.α)` and be a base-`P.p` Wieferich prime (`P.p^(ℓ-1) ≡ 1 [MOD ℓ^2]`). -/
theorem opn_euler_isolated_prime_is_wieferich {n ℓ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hℓ_dvd : ℓ ∣ σ 1 (P.p ^ P.α)) (hndvd_d : ¬ ℓ ∣ (P.α + 1))
    (hiso_m : ∀ r ∈ P.m.primeFactors, ¬ ℓ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :
    ℓ ^ 2 ∣ σ 1 (P.p ^ P.α) ∧ P.p ^ (ℓ - 1) % ℓ ^ 2 = 1 := by
  have hℓ_ne2 : ℓ ≠ 2 := by
    intro h2
    subst h2
    exact (Nat.not_even_iff_odd.mpr hℓ_odd) (by decide)
  have hℓ_ne_p : ℓ ≠ P.p := by
    intro heq
    subst heq
    have hcop := coprime_prime_sigma_one_prime_pow P.hp_prime P.α
    have hd1 : P.p ∣ Nat.gcd P.p (σ 1 (P.p ^ P.α)) := Nat.dvd_gcd dvd_rfl hℓ_dvd
    rw [hcop.gcd_eq_one] at hd1
    exact P.hp_prime.not_dvd_one hd1
  have h2n := opn_sigma_n_factorization_eob hperf P
  have hℓ_dvd_2n : ℓ ∣ 2 * n := by
    rw [h2n]
    exact dvd_mul_of_dvd_left hℓ_dvd _
  have hℓ_dvd_n : ℓ ∣ n :=
    ((Nat.coprime_primes hℓ Nat.prime_two).mpr hℓ_ne2).dvd_of_dvd_mul_left hℓ_dvd_2n
  have hℓ_dvd_m : ℓ ∣ P.m := by
    rw [P.hn_eq] at hℓ_dvd_n
    have hcop_p : Nat.Coprime ℓ (P.p ^ P.α) :=
      ((Nat.coprime_primes hℓ P.hp_prime).mpr hℓ_ne_p).pow_right P.α
    exact hℓ.dvd_of_dvd_pow (hcop_p.dvd_of_dvd_mul_left hℓ_dvd_n)
  have hℓ2_dvd_2n : ℓ ^ 2 ∣ 2 * n := by
    rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓ_dvd_m 2) _) 2
  have hcop_m :
      Nat.Coprime (ℓ ^ 2)
        (∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r))) := by
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    exact (hℓ.coprime_iff_not_dvd.mpr (hiso_m r hr)).pow_left 2
  have hℓ2_dvd_sig : ℓ ^ 2 ∣ σ 1 (P.p ^ P.α) := by
    rw [h2n] at hℓ2_dvd_2n
    exact hcop_m.dvd_of_dvd_mul_right hℓ2_dvd_2n
  have hgeom_sq : ℓ ^ 2 ∣ ∑ i ∈ Finset.range (P.α + 1), P.p ^ i := by
    rwa [← sigma_one_prime_pow P.hp_prime]
  have hw := (geom_sum_sq_dvd_imp_wieferich P.hp_prime.two_le (by omega) hℓ hndvd_d hgeom_sq).2.2
  exact ⟨hℓ2_dvd_sig, hw⟩

/-- **Silverman–*abc* Deficit & Powerful-Part Bounds on `σ(q^(2e))`**:
under `EffectiveABCConjectureStmt K`, for every prime `q`, `e ≥ 1`, and `ε > 0`, letting
`S = σ(q^(2e))`, `D_q = S / rad(S)`, and `V_q = powerfulPart S`:
1. `D_q^(1 + ε) < K(ε) * q^(1 + (2e + 2)ε)`;
2. `V_q^(1 + ε) < K(ε)^2 * q^(2 + (4e + 4)ε)`. -/
theorem silverman_opn_deficit_and_powerful_abc_bound {K : ℝ → ℝ}
    (hABC : EffectiveABCConjectureStmt K) {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    {ε : ℝ} (hε : 0 < ε) :
    let S := σ 1 (q ^ (2 * e))
    let D_q := S / radical S
    let V_q := powerfulPart S
    (D_q : ℝ) ^ (1 + ε) < K ε * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε) ∧
    (V_q : ℝ) ^ (1 + ε) < (K ε) ^ 2 * (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε) := by
  intro S D_q V_q
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [sigma_one_prime_pow hq]
    have h0 : 0 ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0
    rw [pow_zero] at h1
    omega
  have hR_pos : 0 < radical S := radical_pos_eob S
  have hR_dvd : radical S ∣ S := radical_dvd_self_eob hS_pos.ne'
  have hDR : D_q * radical S = S := Nat.div_mul_cancel hR_dvd
  have hD_pos : 0 < D_q := Nat.div_pos (Nat.le_of_dvd hS_pos hR_dvd) hR_pos
  have hgeom : 1 + (q - 1) * S = q ^ (2 * e + 1) := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have habc := (hABC ε hε).2 1 ((q - 1) * S) (q ^ (2 * e + 1)) one_pos
    (Nat.mul_pos hq1_pos hS_pos) hgeom (Nat.coprime_one_left _)
  have hrad_le : radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) ≤ q * ((q - 1) * radical S) := by
    rw [one_mul]
    calc
      radical ((q - 1) * S * q ^ (2 * e + 1))
          ≤ radical ((q - 1) * S) * radical (q ^ (2 * e + 1)) :=
            radical_mul_le_eob (Nat.mul_pos hq1_pos hS_pos).ne' (pow_ne_zero _ hq.ne_zero)
      _ ≤ (radical (q - 1) * radical S) * q := by
            rw [radical_pow_eq_eob (by omega : 1 ≤ 2 * e + 1), radical_prime_eq_eob hq]
            exact Nat.mul_le_mul_right q (radical_mul_le_eob hq1_pos.ne' hS_pos.ne')
      _ ≤ ((q - 1) * radical S) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_right (radical S) (radical_le_self_eob hq1_pos.ne'))
      _ = q * ((q - 1) * radical S) := by ring
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hK_pos : 0 < K ε := (hABC ε hε).1
  have h1e_pos : 0 < 1 + ε := by linarith
  have habc_le :
      (q : ℝ) ^ (2 * e + 1) < K ε * ((q : ℝ) * (((q - 1 : ℕ) : ℝ) * (radical S : ℝ))) ^ (1 + ε) := by
    have hradR :
        (radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) : ℝ) ≤
          (q : ℝ) * (((q - 1 : ℕ) : ℝ) * (radical S : ℝ)) := by exact_mod_cast hrad_le
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hradR h1e_pos.le
    have hmul := mul_le_mul_of_nonneg_left hrpow hK_pos.le
    have habc' : (q : ℝ) ^ (2 * e + 1) <
        K ε * (radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) : ℝ) ^ (1 + ε) := by
      simpa only [Nat.cast_pow] using habc
    exact lt_of_lt_of_le habc' hmul
  have hD_posR : (0 : ℝ) < (D_q : ℝ) := Nat.cast_pos.mpr hD_pos
  have hmul_D :
      (q : ℝ) ^ (2 * e + 1) * (D_q : ℝ) ^ (1 + ε) <
        K ε * (q : ℝ) ^ (1 + ε) * (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ (1 + ε) := by
    have h := mul_lt_mul_of_pos_right habc_le (Real.rpow_pos_of_pos hD_posR (1 + ε))
    have hrhs_eq :
        K ε * ((q : ℝ) * (((q - 1 : ℕ) : ℝ) * (radical S : ℝ))) ^ (1 + ε) * (D_q : ℝ) ^ (1 + ε) =
          K ε * (q : ℝ) ^ (1 + ε) * (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ (1 + ε) := by
      rw [Real.mul_rpow hq_posR.le (by positivity), mul_assoc, mul_assoc,
        ← Real.mul_rpow (by positivity) hD_posR.le]
      have hS_eq : (((q - 1 : ℕ) : ℝ) * (radical S : ℝ)) * (D_q : ℝ) =
          ((q - 1 : ℕ) : ℝ) * (S : ℝ) := by
        have hDRR : (D_q : ℝ) * (radical S : ℝ) = (S : ℝ) := by exact_mod_cast hDR
        calc
          (((q - 1 : ℕ) : ℝ) * (radical S : ℝ)) * (D_q : ℝ)
              = ((q - 1 : ℕ) : ℝ) * ((D_q : ℝ) * (radical S : ℝ)) := by ring
          _ = ((q - 1 : ℕ) : ℝ) * (S : ℝ) := by rw [hDRR]
      rw [hS_eq, ← mul_assoc]
    rwa [hrhs_eq] at h
  have hqS_lt : (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ (1 + ε) <
      (q : ℝ) ^ (2 * e + 1) * (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * ε) := by
    have hlt_nat : (q - 1) * S < q ^ (2 * e + 1) := by omega
    have hltR : ((q - 1 : ℕ) : ℝ) * (S : ℝ) < (q : ℝ) ^ (2 * e + 1) := by exact_mod_cast hlt_nat
    have hrpow := Real.rpow_lt_rpow (by positivity) hltR h1e_pos
    have hrhs : ((q : ℝ) ^ (2 * e + 1)) ^ (1 + ε) =
        (q : ℝ) ^ (2 * e + 1) * (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * ε) := by
      rw [← Real.rpow_natCast (q : ℝ) (2 * e + 1), ← Real.rpow_mul hq_posR.le,
        mul_add, mul_one, Real.rpow_add hq_posR, Real.rpow_natCast]
    rwa [hrhs] at hrpow
  have hD_bound : (D_q : ℝ) ^ (1 + ε) < K ε * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε) := by
    have hcomb :
        (q : ℝ) ^ (2 * e + 1) * (D_q : ℝ) ^ (1 + ε) <
          (q : ℝ) ^ (2 * e + 1) * (K ε * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε)) := by
      calc
        (q : ℝ) ^ (2 * e + 1) * (D_q : ℝ) ^ (1 + ε)
            < K ε * (q : ℝ) ^ (1 + ε) * (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ (1 + ε) := hmul_D
        _ < K ε * (q : ℝ) ^ (1 + ε) *
              ((q : ℝ) ^ (2 * e + 1) * (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * ε)) :=
            mul_lt_mul_of_pos_left hqS_lt (by positivity)
        _ = (q : ℝ) ^ (2 * e + 1) *
              (K ε * ((q : ℝ) ^ (1 + ε) * (q : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * ε))) := by ring
        _ = (q : ℝ) ^ (2 * e + 1) * (K ε * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε)) := by
            rw [← Real.rpow_add hq_posR]
            congr 3
            push_cast
            ring
    exact lt_of_mul_lt_mul_left hcomb (by positivity)
  have hV_le_D2 : V_q ≤ D_q ^ 2 := by
    have h1 := radical_sq_mul_powerfulPart_le_sq hS_pos.ne'
    have h2 : S ^ 2 = radical S ^ 2 * D_q ^ 2 := by
      conv_lhs => rw [← hDR]
      ring
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hR_pos 2)
  have hV_bound : (V_q : ℝ) ^ (1 + ε) < (K ε) ^ 2 * (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε) := by
    have hV_le_D2R : (V_q : ℝ) ≤ (D_q : ℝ) ^ 2 := by exact_mod_cast hV_le_D2
    have hV_rpow : (V_q : ℝ) ^ (1 + ε) ≤ ((D_q : ℝ) ^ (1 + ε)) ^ 2 := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hV_le_D2R h1e_pos.le
      have heq : ((D_q : ℝ) ^ 2) ^ (1 + ε) = ((D_q : ℝ) ^ (1 + ε)) ^ 2 := by
        rw [← Real.rpow_natCast (D_q : ℝ) 2, ← Real.rpow_mul hD_posR.le, mul_comm,
          Real.rpow_mul hD_posR.le, Real.rpow_natCast]
      rwa [heq] at h
    have hsq := pow_lt_pow_left₀ hD_bound (Real.rpow_nonneg hD_posR.le _) (by decide : 2 ≠ 0)
    have hrhs_eq :
        (K ε * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε)) ^ 2 =
          (K ε) ^ 2 * (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε) := by
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _) 2, ← Real.rpow_mul hq_posR.le]
      congr 2
      push_cast
      ring
    rw [hrhs_eq] at hsq
    exact lt_of_le_of_lt hV_rpow hsq
  exact ⟨hD_bound, hV_bound⟩

/-- **Silverman–*abc* Colliding Squarefree Mass Bound**:
1. Under `EffectiveABCConjectureStmt K`, for every prime `q`, `e ≥ 1`, and `ε > 0`,
   `q^((2e - 2) - (2e + 4)ε) < K(ε)^2 * (sqfreePart (σ(q^(2e))))^(1 + ε)` (nontrivial for all `e ≥ 2`);
2. In an OPN `n` with `q ∈ P.m.primeFactors`, whenever `(σ(q^(2e_q))).factorization P.p ≠ 1`,
   EVERY prime divisor `ℓ ∣ sqfreePart (σ(q^(2e_q)))` MUST collide with another component
   `σ(r^(v_r(n)))` (`r ∈ n.primeFactors, r ≠ q`). -/
theorem silverman_opn_colliding_sqfree_mass_of_abc {K : ℝ → ℝ}
    (hABC : EffectiveABCConjectureStmt K) {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    {ε : ℝ} (hε : 0 < ε) :
    (q : ℝ) ^ ((2 * (e : ℝ) - 2) - (2 * (e : ℝ) + 4) * ε) <
      (K ε) ^ 2 * (sqfreePart (σ 1 (q ^ (2 * e))) : ℝ) ^ (1 + ε) := by
  set S := σ 1 (q ^ (2 * e))
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have h1e_pos : 0 < 1 + ε := by linarith
  have hq2e_lt_S : q ^ (2 * e) < S := by
    dsimp only [S]
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
    have h0 : 0 ∈ Finset.range (2 * e) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0
    rw [pow_zero] at h1
    omega
  have hS_ne : S ≠ 0 := by omega
  have hS_fac : (S : ℝ) = (sqfreePart S : ℝ) * (powerfulPart S : ℝ) := by
    exact_mod_cast (sqfreePart_mul_powerfulPart hS_ne).symm
  have hSqf_pos : (0 : ℝ) < (sqfreePart S : ℝ) := by
    unfold sqfreePart
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos)
  have hV_bound := (silverman_opn_deficit_and_powerful_abc_bound hABC hq he hε).2
  have hS_rpow_gt : ((q : ℝ) ^ (2 * e)) ^ (1 + ε) <
      (sqfreePart S : ℝ) ^ (1 + ε) * (powerfulPart S : ℝ) ^ (1 + ε) := by
    rw [← Real.mul_rpow hSqf_pos.le (Nat.cast_nonneg _), ← hS_fac]
    exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hq2e_lt_S) h1e_pos
  have hchain :
      (q : ℝ) ^ ((2 * (e : ℝ) - 2) - (2 * (e : ℝ) + 4) * ε) *
          (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε) <
        ((K ε) ^ 2 * (sqfreePart S : ℝ) ^ (1 + ε)) *
          (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε) := by
    have hlhs :
        (q : ℝ) ^ ((2 * (e : ℝ) - 2) - (2 * (e : ℝ) + 4) * ε) *
            (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε) =
          ((q : ℝ) ^ (2 * e)) ^ (1 + ε) := by
      rw [← Real.rpow_add hq_posR, ← Real.rpow_natCast (q : ℝ) (2 * e), ← Real.rpow_mul hq_posR.le]
      congr 1
      push_cast
      ring
    rw [hlhs]
    calc
      ((q : ℝ) ^ (2 * e)) ^ (1 + ε)
          < (sqfreePart S : ℝ) ^ (1 + ε) * (powerfulPart S : ℝ) ^ (1 + ε) := hS_rpow_gt
      _ < (sqfreePart S : ℝ) ^ (1 + ε) *
            ((K ε) ^ 2 * (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε)) :=
          mul_lt_mul_of_pos_left hV_bound (Real.rpow_pos_of_pos hSqf_pos _)
      _ = ((K ε) ^ 2 * (sqfreePart S : ℝ) ^ (1 + ε)) *
            (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε) := by ring
  exact lt_of_mul_lt_mul_right hchain (Real.rpow_pos_of_pos hq_posR _).le

/-- OPN colliding-mass corollary: when `v_{P.p}(σ(q^(2e_q))) ≠ 1`, every prime dividing
`sqfreePart (σ(q^(2e_q)))` must collide with another prime-power component of `n`. -/
theorem opn_sqfreePart_primes_must_collide {n q ℓ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors)
    (hp_ne1 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≠ 1)
    (hℓ : ℓ.Prime) (hℓ_dvd : ℓ ∣ sqfreePart (σ 1 (q ^ (2 * P.m.factorization q)))) :
    ∃ r ∈ n.primeFactors, r ≠ q ∧ ℓ ∣ σ 1 (r ^ n.factorization r) := by
  set S := σ 1 (q ^ (2 * P.m.factorization q))
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := by
    by_contra hnot
    have h2m : 2 ∣ P.m := dvd_trans (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot))
      (Nat.dvd_of_mem_primeFactors hq)
    exact (Nat.not_even_iff_odd.mpr (opn_m_odd_eob hodd P)) (even_iff_two_dvd.mpr h2m)
  have hS_odd : Odd S := odd_sigma_odd_prime_pow_even_eob hqp hq_odd _
  have hS_ne : S ≠ 0 := by rcases hS_odd with ⟨t, ht⟩; omega
  have hℓ_mem : ℓ ∈ S.primeFactors ∧ S.factorization ℓ = 1 := by
    unfold sqfreePart at hℓ_dvd
    have hex : ∀ (s : Finset ℕ), ℓ ∣ ∏ r ∈ s, r → ∃ r ∈ s, ℓ ∣ r := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty] at hs
        exact absurd hs hℓ.not_dvd_one
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hs
        rcases hℓ.dvd_mul.mp hs with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨r, hr, hℓr⟩ := ih h2
          exact ⟨r, Finset.mem_insert_of_mem hr, hℓr⟩
    obtain ⟨r, hr, hℓr⟩ := hex _ hℓ_dvd
    rcases Finset.mem_filter.mp hr with ⟨hrS, hr1⟩
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrS
    have heq : ℓ = r := (Nat.prime_dvd_prime_iff_eq hℓ hrp).mp hℓr
    subst heq
    exact ⟨hrS, hr1⟩
  have hℓ_ne_p : ℓ ≠ P.p := fun heq ↦ hp_ne1 (heq ▸ hℓ_mem.2)
  have hℓ_dvd_S : ℓ ∣ S := Nat.dvd_of_mem_primeFactors hℓ_mem.1
  have hℓ2_ndvd_S : ¬ ℓ ^ 2 ∣ S := by
    rw [hℓ.pow_dvd_iff_le_factorization hS_ne]
    omega
  have hℓ_ne2 : ℓ ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hS_odd) (even_iff_two_dvd.mpr (h2 ▸ hℓ_dvd_S))
  have hfac := opn_factorization_p_and_m_eob P
  by_contra hno
  push Not at hno
  have hiso_p : ¬ ℓ ∣ σ 1 (P.p ^ P.α) := by
    have h := hno P.p hfac.1 (hfac.2.2 q hq).2.1.symm
    rwa [hfac.2.1] at h
  have hiso_m : ∀ r ∈ P.m.primeFactors, r ≠ q → ¬ ℓ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
    intro r hr hne
    have h := hno r (hfac.2.2 r hr).1 hne
    rwa [(hfac.2.2 r hr).2.2] at h
  have h2n := opn_sigma_n_factorization_eob hperf P
  rw [← Finset.mul_prod_erase P.m.primeFactors _ hq] at h2n
  have hℓ_dvd_2n : ℓ ∣ 2 * n := by
    rw [h2n]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hℓ_dvd_S _) _
  have hℓ_dvd_n : ℓ ∣ n :=
    ((Nat.coprime_primes hℓ Nat.prime_two).mpr hℓ_ne2).dvd_of_dvd_mul_left hℓ_dvd_2n
  have hℓ_dvd_m : ℓ ∣ P.m := by
    rw [P.hn_eq] at hℓ_dvd_n
    have hcop_p : Nat.Coprime ℓ (P.p ^ P.α) :=
      ((Nat.coprime_primes hℓ P.hp_prime).mpr hℓ_ne_p).pow_right P.α
    exact hℓ.dvd_of_dvd_pow (hcop_p.dvd_of_dvd_mul_left hℓ_dvd_n)
  have hℓ2_dvd_2n : ℓ ^ 2 ∣ 2 * n := by
    rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓ_dvd_m 2) _) 2
  have hcop_sig_p : Nat.Coprime (ℓ ^ 2) (σ 1 (P.p ^ P.α)) :=
    (hℓ.coprime_iff_not_dvd.mpr hiso_p).pow_left 2
  have hcop_rest :
      Nat.Coprime (ℓ ^ 2)
        (∏ r ∈ P.m.primeFactors.erase q, σ 1 (r ^ (2 * P.m.factorization r))) := by
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hne, hrm⟩
    exact (hℓ.coprime_iff_not_dvd.mpr (hiso_m r hrm hne)).pow_left 2
  rw [h2n] at hℓ2_dvd_2n
  exact hℓ2_ndvd_S (hcop_rest.dvd_of_dvd_mul_right (hcop_sig_p.dvd_of_dvd_mul_left hℓ2_dvd_2n))

/-- **Exact Weak-*abc* Threshold `θ < (2e + 1) / (e + 2)`**:
any single-triple weak-*abc* inequality at exponent `θ > 0` yields
`q^(2 * ((2e + 1) - (e + 2) * θ)) < C^2 * (sqfreePart (σ(q^(2e))))^θ`, whose exponent on `q`
is strictly positive iff `θ < (2e + 1) / (e + 2)` (converging to `2` as `e → ∞`). -/
theorem silverman_opn_weak_abc_theta_lt_two {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    (hWeak : (q ^ (2 * e + 1) : ℝ) <
      C * (radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) : ℝ) ^ θ) :
    (q : ℝ) ^ (2 * ((2 * (e : ℝ) + 1) - ((e : ℝ) + 2) * θ)) <
      C ^ 2 * (sqfreePart (σ 1 (q ^ (2 * e))) : ℝ) ^ θ := by
  set S := σ 1 (q ^ (2 * e))
  set D_q := S / radical S
  set V_q := powerfulPart S
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [sigma_one_prime_pow hq]
    have h0 : 0 ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0
    rw [pow_zero] at h1
    omega
  have hR_pos : 0 < radical S := radical_pos_eob S
  have hR_dvd : radical S ∣ S := radical_dvd_self_eob hS_pos.ne'
  have hDR : D_q * radical S = S := Nat.div_mul_cancel hR_dvd
  have hD_pos : 0 < D_q := Nat.div_pos (Nat.le_of_dvd hS_pos hR_dvd) hR_pos
  have hgeom : 1 + (q - 1) * S = q ^ (2 * e + 1) := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrad_le : radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) ≤ q * ((q - 1) * radical S) := by
    rw [one_mul]
    calc
      radical ((q - 1) * S * q ^ (2 * e + 1))
          ≤ radical ((q - 1) * S) * radical (q ^ (2 * e + 1)) :=
            radical_mul_le_eob (Nat.mul_pos hq1_pos hS_pos).ne' (pow_ne_zero _ hq.ne_zero)
      _ ≤ (radical (q - 1) * radical S) * q := by
            rw [radical_pow_eq_eob (by omega : 1 ≤ 2 * e + 1), radical_prime_eq_eob hq]
            exact Nat.mul_le_mul_right q (radical_mul_le_eob hq1_pos.ne' hS_pos.ne')
      _ ≤ ((q - 1) * radical S) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_right (radical S) (radical_le_self_eob hq1_pos.ne'))
      _ = q * ((q - 1) * radical S) := by ring
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hD_posR : (0 : ℝ) < (D_q : ℝ) := Nat.cast_pos.mpr hD_pos
  have habc_le :
      (q : ℝ) ^ (2 * e + 1) < C * ((q : ℝ) * (((q - 1 : ℕ) : ℝ) * (radical S : ℝ))) ^ θ := by
    have hradR :
        (radical (1 * ((q - 1) * S) * q ^ (2 * e + 1)) : ℝ) ≤
          (q : ℝ) * (((q - 1 : ℕ) : ℝ) * (radical S : ℝ)) := by exact_mod_cast hrad_le
    exact lt_of_lt_of_le hWeak (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR hθ.le) hC.le)
  have hD_bound :
      (D_q : ℝ) ^ θ < C * (q : ℝ) ^ (((2 * (e : ℝ) + 2) * θ) - (2 * (e : ℝ) + 1)) := by
    have hmul_D :
        (q : ℝ) ^ (2 * e + 1) * (D_q : ℝ) ^ θ <
          C * (q : ℝ) ^ θ * (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ θ := by
      have h := mul_lt_mul_of_pos_right habc_le (Real.rpow_pos_of_pos hD_posR θ)
      have hrhs_eq :
          C * ((q : ℝ) * (((q - 1 : ℕ) : ℝ) * (radical S : ℝ))) ^ θ * (D_q : ℝ) ^ θ =
            C * (q : ℝ) ^ θ * (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ θ := by
        rw [Real.mul_rpow hq_posR.le (by positivity), mul_assoc, mul_assoc,
          ← Real.mul_rpow (by positivity) hD_posR.le]
        have hS_eq : (((q - 1 : ℕ) : ℝ) * (radical S : ℝ)) * (D_q : ℝ) =
            ((q - 1 : ℕ) : ℝ) * (S : ℝ) := by
          have hDRR : (D_q : ℝ) * (radical S : ℝ) = (S : ℝ) := by exact_mod_cast hDR
          calc
            (((q - 1 : ℕ) : ℝ) * (radical S : ℝ)) * (D_q : ℝ)
                = ((q - 1 : ℕ) : ℝ) * ((D_q : ℝ) * (radical S : ℝ)) := by ring
            _ = ((q - 1 : ℕ) : ℝ) * (S : ℝ) := by rw [hDRR]
        rw [hS_eq, ← mul_assoc]
      rwa [hrhs_eq] at h
    have hqS_lt : (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ θ < ((q : ℝ) ^ (2 * e + 1)) ^ θ :=
      Real.rpow_lt_rpow (by positivity) (by exact_mod_cast (by omega : (q - 1) * S < q ^ (2 * e + 1))) hθ
    have hcomb :
        (q : ℝ) ^ (2 * e + 1) * (D_q : ℝ) ^ θ <
          (q : ℝ) ^ (2 * e + 1) * (C * (q : ℝ) ^ (((2 * (e : ℝ) + 2) * θ) - (2 * (e : ℝ) + 1))) := by
      have hrhs_pow :
          (q : ℝ) ^ (2 * e + 1) * (q : ℝ) ^ (((2 * (e : ℝ) + 2) * θ) - (2 * (e : ℝ) + 1)) =
            (q : ℝ) ^ θ * ((q : ℝ) ^ (2 * e + 1)) ^ θ := by
        rw [← Real.rpow_natCast (q : ℝ) (2 * e + 1), ← Real.rpow_add hq_posR,
          ← Real.rpow_mul hq_posR.le, ← Real.rpow_add hq_posR]
        congr 1
        push_cast
        ring
      calc
        (q : ℝ) ^ (2 * e + 1) * (D_q : ℝ) ^ θ
            < C * (q : ℝ) ^ θ * (((q - 1 : ℕ) : ℝ) * (S : ℝ)) ^ θ := hmul_D
        _ < C * (q : ℝ) ^ θ * ((q : ℝ) ^ (2 * e + 1)) ^ θ :=
            mul_lt_mul_of_pos_left hqS_lt (by positivity)
        _ = C * ((q : ℝ) ^ θ * ((q : ℝ) ^ (2 * e + 1)) ^ θ) := by ring
        _ = C * ((q : ℝ) ^ (2 * e + 1) * (q : ℝ) ^ (((2 * (e : ℝ) + 2) * θ) - (2 * (e : ℝ) + 1))) := by
            rw [← hrhs_pow]
        _ = (q : ℝ) ^ (2 * e + 1) * (C * (q : ℝ) ^ (((2 * (e : ℝ) + 2) * θ) - (2 * (e : ℝ) + 1))) := by
            ring
    exact lt_of_mul_lt_mul_left hcomb (by positivity)
  have hV_le_D2 : V_q ≤ D_q ^ 2 := by
    have h1 := radical_sq_mul_powerfulPart_le_sq hS_pos.ne'
    have h2 : S ^ 2 = radical S ^ 2 * D_q ^ 2 := by
      conv_lhs => rw [← hDR]
      ring
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hR_pos 2)
  have hV_bound :
      (V_q : ℝ) ^ θ < C ^ 2 * (q : ℝ) ^ (((4 * (e : ℝ) + 4) * θ) - (4 * (e : ℝ) + 2)) := by
    have hV_rpow : (V_q : ℝ) ^ θ ≤ ((D_q : ℝ) ^ θ) ^ 2 := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hV_le_D2 : (V_q : ℝ) ≤ (D_q : ℝ) ^ 2) hθ.le
      have heq : ((D_q : ℝ) ^ 2) ^ θ = ((D_q : ℝ) ^ θ) ^ 2 := by
        rw [← Real.rpow_natCast (D_q : ℝ) 2, ← Real.rpow_mul hD_posR.le, mul_comm,
          Real.rpow_mul hD_posR.le, Real.rpow_natCast]
      rwa [heq] at h
    have hsq := pow_lt_pow_left₀ hD_bound (Real.rpow_nonneg hD_posR.le _) (by decide : 2 ≠ 0)
    have hrhs_eq :
        (C * (q : ℝ) ^ (((2 * (e : ℝ) + 2) * θ) - (2 * (e : ℝ) + 1))) ^ 2 =
          C ^ 2 * (q : ℝ) ^ (((4 * (e : ℝ) + 4) * θ) - (4 * (e : ℝ) + 2)) := by
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _) 2, ← Real.rpow_mul hq_posR.le]
      congr 2
      push_cast
      ring
    rw [hrhs_eq] at hsq
    exact lt_of_le_of_lt hV_rpow hsq
  have hq2e_lt_S : q ^ (2 * e) < S := by
    dsimp only [S]
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
    have h0 : 0 ∈ Finset.range (2 * e) := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0
    rw [pow_zero] at h1
    omega
  have hSqf_pos : (0 : ℝ) < (sqfreePart S : ℝ) := by
    unfold sqfreePart
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos)
  have hS_fac : (S : ℝ) = (sqfreePart S : ℝ) * (V_q : ℝ) := by
    exact_mod_cast (sqfreePart_mul_powerfulPart hS_pos.ne').symm
  have hS_rpow_gt : ((q : ℝ) ^ (2 * e)) ^ θ < (sqfreePart S : ℝ) ^ θ * (V_q : ℝ) ^ θ := by
    rw [← Real.mul_rpow hSqf_pos.le (Nat.cast_nonneg _), ← hS_fac]
    exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hq2e_lt_S) hθ
  have hcomb :
      (q : ℝ) ^ (2 * ((2 * (e : ℝ) + 1) - ((e : ℝ) + 2) * θ)) *
          (q : ℝ) ^ (((4 * (e : ℝ) + 4) * θ) - (4 * (e : ℝ) + 2)) <
        (C ^ 2 * (sqfreePart S : ℝ) ^ θ) *
          (q : ℝ) ^ (((4 * (e : ℝ) + 4) * θ) - (4 * (e : ℝ) + 2)) := by
    have hlhs :
        (q : ℝ) ^ (2 * ((2 * (e : ℝ) + 1) - ((e : ℝ) + 2) * θ)) *
            (q : ℝ) ^ (((4 * (e : ℝ) + 4) * θ) - (4 * (e : ℝ) + 2)) =
          ((q : ℝ) ^ (2 * e)) ^ θ := by
      rw [← Real.rpow_add hq_posR, ← Real.rpow_natCast (q : ℝ) (2 * e), ← Real.rpow_mul hq_posR.le]
      congr 1
      push_cast
      ring
    rw [hlhs]
    calc
      ((q : ℝ) ^ (2 * e)) ^ θ < (sqfreePart S : ℝ) ^ θ * (V_q : ℝ) ^ θ := hS_rpow_gt
      _ < (sqfreePart S : ℝ) ^ θ *
            (C ^ 2 * (q : ℝ) ^ (((4 * (e : ℝ) + 4) * θ) - (4 * (e : ℝ) + 2))) :=
          mul_lt_mul_of_pos_left hV_bound (Real.rpow_pos_of_pos hSqf_pos _)
      _ = (C ^ 2 * (sqfreePart S : ℝ) ^ θ) *
            (q : ℝ) ^ (((4 * (e : ℝ) + 4) * θ) - (4 * (e : ℝ) + 2)) := by ring
  exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hq_posR _).le

/-! ### Block 2 — Unconditional Mersenne-QR Law on OPN `σ`-Graph & Tier C `q₀ % 12 = 1` Kill -/

/-- **Mersenne-QR Law Transferred to `σ(q^(2e))`**: if `q` is prime, `ℓ` is an odd prime,
`e ≥ 1`, and `ℓ ∣ σ(q^(2e))`, then `q` is a quadratic residue modulo `ℓ` (`(q / ℓ) = 1`). -/
theorem legendreSym_eq_one_of_dvd_sigma_even_pow {q ℓ e : ℕ} (hq : q.Prime) [hℓF : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (he : 1 ≤ e) (hdvd : ℓ ∣ σ 1 (q ^ (2 * e))) :
    legendreSym ℓ (q : ℤ) = 1 := by
  have hℓ : ℓ.Prime := hℓF.out
  have _ := hℓ2
  have _ := he
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (2 * e)) = q ^ (2 * e + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hpow : (q : ZMod ℓ) ^ (2 * e + 1) = 1 := by
    have h0 : (σ 1 (q ^ (2 * e)) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
    have hcast := congrArg (Nat.cast : ℕ → ZMod ℓ) hgeom
    push_cast at hcast
    rw [h0, mul_zero, add_zero] at hcast
    exact hcast.symm
  have hq_ne0 : ((q : ℤ) : ZMod ℓ) ≠ 0 := by
    intro h0
    have hℓ_dvd_q : ℓ ∣ q := (ZMod.natCast_eq_zero_iff q ℓ).mp (by simpa only [Int.cast_natCast] using h0)
    have hcop := coprime_prime_sigma_one_prime_pow hq (2 * e)
    have hd1 : ℓ ∣ Nat.gcd q (σ 1 (q ^ (2 * e))) := Nat.dvd_gcd hℓ_dvd_q hdvd
    rw [hcop.gcd_eq_one] at hd1
    exact hℓ.not_dvd_one hd1
  have hsq : IsSquare ((q : ℤ) : ZMod ℓ) := by
    refine ⟨(q : ZMod ℓ) ^ (e + 1), ?_⟩
    rw [Int.cast_natCast, ← pow_add, show (e + 1) + (e + 1) = (2 * e + 1) + 1 by omega,
      pow_succ, hpow, one_mul]
  exact (legendreSym.eq_one_iff ℓ hq_ne0).mpr hsq

/-- **No 2-Cycles Among `q, r ≡ 3 [MOD 4]` in the `σ`-Graph**:
distinct primes `q, r ≡ 3 [MOD 4]` cannot mutually divide `σ(q^(2e_q))` and `σ(r^(2e_r))`. -/
theorem sigma_graph_no_two_cycle_mod_four_eq_three {q r eq er : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hne : q ≠ r) (hq4 : q % 4 = 3) (hr4 : r % 4 = 3) (heq : 1 ≤ eq) (her : 1 ≤ er) :
    ¬ (r ∣ σ 1 (q ^ (2 * eq)) ∧ q ∣ σ 1 (r ^ (2 * er))) := by
  rintro ⟨hr_dvd, hq_dvd⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have h1 : legendreSym r (q : ℤ) = 1 :=
    legendreSym_eq_one_of_dvd_sigma_even_pow hq (by omega) heq hr_dvd
  have h2 : legendreSym q (r : ℤ) = 1 :=
    legendreSym_eq_one_of_dvd_sigma_even_pow hr (by omega) her hq_dvd
  have hqr := legendreSym.quadratic_reciprocity_three_mod_four hq4 hr4
  have _ := hne
  linarith

/-- **Zero 2-Cycles Among Mersenne Primes in `G(n)`**: distinct Mersenne primes `M_a, M_b`
(`a, b ≥ 2`) cannot form a 2-cycle in the OPN divisor-sum graph. -/
theorem opn_no_two_cycle_of_mersenne_primes {a b ea eb : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a ≠ b) (hma : (mersenne a).Prime) (hmb : (mersenne b).Prime)
    (hea : 1 ≤ ea) (heb : 1 ≤ eb) :
    ¬ (mersenne b ∣ σ 1 ((mersenne a) ^ (2 * ea)) ∧ mersenne a ∣ σ 1 ((mersenne b) ^ (2 * eb))) :=
  sigma_graph_no_two_cycle_mod_four_eq_three hma hmb (strictMono_mersenne.injective.ne hab)
    (mersenne_mod_four ha) (mersenne_mod_four hb) hea heb

/-- **Euler Generator Congruence Law**: in an OPN, if an odd prime `q` satisfies both
`P.p ∣ σ(q^(2e))` (`e ≥ 1`) and `q ∣ P.p + 1`, then `q ≡ 1 [MOD 4]`. -/
theorem opn_euler_gen_dvd_p_add_one_forces_mod_four_eq_one {n q e : ℕ} (P : OddPerfectParams n)
    (hq : q.Prime) (hq_odd : Odd q) (he : 1 ≤ e)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * e))) (hq_dvd : q ∣ P.p + 1) :
    q % 4 = 1 := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp2 : P.p ≠ 2 := by have := P.hp4; omega
  have hq2 : q ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h2 ▸ by decide)
  have hleg_p : legendreSym P.p (q : ℤ) = 1 :=
    legendreSym_eq_one_of_dvd_sigma_even_pow hq hp2 he hp_dvd
  have hleg_q : legendreSym q (P.p : ℤ) = 1 := by
    rw [legendreSym.quadratic_reciprocity_one_mod_four P.hp4 hq2]
    exact hleg_p
  have hp_neg1 : ((P.p : ℤ) : ZMod q) = -1 := by
    have h0 : ((P.p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (P.p + 1) q).mpr hq_dvd
    push_cast at h0 ⊢
    exact eq_neg_of_add_eq_zero_left h0
  have hneg1_ne0 : ((P.p : ℤ) : ZMod q) ≠ 0 := by
    rw [hp_neg1]
    exact neg_ne_zero.mpr one_ne_zero
  have hsq : IsSquare (-1 : ZMod q) := by
    rw [← hp_neg1]
    exact (legendreSym.eq_one_iff q hneg1_ne0).mp hleg_q
  rcases hsq with ⟨y, hy⟩
  have hy_sq : y ^ 2 = -1 := by rw [sq, ← hy]
  have hne3 : q % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hy_sq
  rcases hq_odd with ⟨t, rfl⟩
  omega

/-- **Brand-New Unconditional Tier C `a = 1` Upgrade (`q₀ % 12 = 1`)**:
upgrades `tier_C_a_eq_one_full_anatomy_unconditional` using Quadratic Reciprocity to prove
`q₀ % 12 = 1`, unconditionally eliminating `q₀ = 7` and every Mersenne number `M_r` (`r ≥ 2`). -/
theorem tier_C_a_eq_one_q0_mod_twelve_eq_one
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha1 : q₀ ∣ P.s * P.v ^ 2) :
    q₀ % 12 = 1 ∧ q₀ ≠ 7 ∧ ∀ r : ℕ, 2 ≤ r → q₀ ≠ mersenne r := by
  have hanat := tier_C_a_eq_one_full_anatomy_unconditional hodd hperf P hα1 htierC hq₀ hp_dvd ha1
  have hq₀_mod3 : q₀ % 3 = 1 := hanat.1
  have he₀_ge2 : 2 ≤ P.m.factorization q₀ := hanat.2.1
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := by
    by_contra hnot
    have h2m : 2 ∣ P.m := dvd_trans (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot))
      (Nat.dvd_of_mem_primeFactors hq₀)
    exact (Nat.not_even_iff_odd.mpr (opn_m_odd_eob hodd P)) (even_iff_two_dvd.mpr h2m)
  have hq₀_dvd_p1 : q₀ ∣ P.p + 1 := by
    have hsig : σ 1 (P.p ^ 1) = P.p + 1 := by
      rw [sigma_one_prime_pow P.hp_prime]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, add_comm]
    have hp1_eq : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
      have h := P.hsigma_p
      rw [hα1, hsig] at h
      linarith
    rw [hp1_eq]
    exact dvd_mul_of_dvd_right ha1 2
  have hq₀_mod4 : q₀ % 4 = 1 :=
    opn_euler_gen_dvd_p_add_one_forces_mod_four_eq_one P hq₀_pr hq₀_odd (by omega) hp_dvd hq₀_dvd_p1
  refine ⟨by omega, by omega, fun r hr heq ↦ ?_⟩
  have hm4 : mersenne r % 4 = 3 := mersenne_mod_four hr
  rw [← heq] at hm4
  omega

/-- When `P.α = 1` and `(P.p + 1) / 2 = M_r` (`r ≥ 2`) is a Mersenne prime, `M_r` cannot be the
Euler generator (`P.p ∤ σ(M_r^(2e))` for all `e ≥ 1`). -/
theorem opn_alpha_one_mersenne_half_p1_not_euler_gen {n r e : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hr : 2 ≤ r) (hmr : (mersenne r).Prime)
    (hhalf : (P.p + 1) / 2 = mersenne r) (he : 1 ≤ e) :
    ¬ P.p ∣ σ 1 ((mersenne r) ^ (2 * e)) := by
  intro hp_dvd
  have _ := hα1
  have h2_dvd : 2 ∣ P.p + 1 := by have := P.hp4; omega
  have hmr_dvd : mersenne r ∣ P.p + 1 := by
    refine ⟨2, ?_⟩
    rw [← hhalf, Nat.div_mul_cancel h2_dvd]
  have hmod4 : mersenne r % 4 = 1 :=
    opn_euler_gen_dvd_p_add_one_forces_mod_four_eq_one P hmr (mersenne_odd.mpr (by omega))
      he hp_dvd hmr_dvd
  have hm4 : mersenne r % 4 = 3 := mersenne_mod_four hr
  omega

/-- No prime `ℓ ≡ 5` or `7 [MOD 12]` divides `σ(3^(2e))` for any `e ≥ 1`. -/
theorem not_dvd_sigma_three_pow_even_of_mod_twelve {ℓ e : ℕ} (hℓ : ℓ.Prime)
    (hmod : ℓ % 12 = 5 ∨ ℓ % 12 = 7) (he : 1 ≤ e) :
    ¬ ℓ ∣ σ 1 (3 ^ (2 * e)) := by
  intro hdvd
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hℓ2 : ℓ ≠ 2 := by omega
  have hleg : legendreSym ℓ (3 : ℤ) = 1 :=
    legendreSym_eq_one_of_dvd_sigma_even_pow (by norm_num : Nat.Prime 3) hℓ2 he hdvd
  rcases hmod with h5 | h7
  · have hqr : legendreSym ℓ (3 : ℤ) = legendreSym 3 (ℓ : ℤ) := by
      have h := (legendreSym.quadratic_reciprocity_one_mod_four (by omega : ℓ % 4 = 1)
        (by decide : 3 ≠ 2)).symm
      simpa only [Nat.cast_ofNat] using h
    have hmod3 : legendreSym 3 (ℓ : ℤ) = legendreSym 3 2 := by
      rw [legendreSym.mod 3 (ℓ : ℤ), Nat.cast_ofNat]
      have hrem : (ℓ : ℤ) % 3 = 2 := by omega
      rw [hrem]
    have h32 : legendreSym 3 2 = -1 := by
      rw [legendreSym.at_two (by decide : 3 ≠ 2)]
      rfl
    linarith
  · have hqr : legendreSym ℓ (3 : ℤ) = -legendreSym 3 (ℓ : ℤ) := by
      have h := legendreSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3)
        (by omega : ℓ % 4 = 3)
      rw [Nat.cast_ofNat] at h
      linarith
    have hmod3 : legendreSym 3 (ℓ : ℤ) = legendreSym 3 1 := by
      rw [legendreSym.mod 3 (ℓ : ℤ), Nat.cast_ofNat]
      have hrem : (ℓ : ℤ) % 3 = 1 := by omega
      rw [hrem]
    have h31 : legendreSym 3 1 = 1 := legendreSym.at_one 3
    linarith

/-! ### Block 3 — Goormaghtigh–OPN Unconditional Laws & 3-Term `EffectiveABC` Finiteness -/

private theorem geom_sum_odd_len_factor_eob (q e : ℕ) :
    ∑ i ∈ Finset.range (2 * e + 1), q ^ i = 1 + (q + q ^ 2) * ∑ j ∈ Finset.range e, q ^ (2 * j) := by
  induction e with
  | zero =>
    simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero, add_zero]
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add]
    have h1 : q ^ (2 * e + 1) = q * q ^ (2 * e) := by rw [pow_succ']
    have h2 : q ^ (2 * e + 1 + 1) = q ^ 2 * q ^ (2 * e) := by
      rw [show 2 * e + 1 + 1 = 2 + 2 * e by omega, pow_add]
    rw [h1, h2]
    ring

private theorem sum_even_pow_mod_eight_eob {q : ℕ} (hq_odd : Odd q) (e : ℕ) :
    (∑ j ∈ Finset.range e, q ^ (2 * j)) % 8 = e % 8 := by
  have hq2_mod8 : q ^ 2 % 8 = 1 := by
    rcases hq_odd with ⟨t, rfl⟩
    have h : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    have hev : 2 ∣ t * (t + 1) := by
      rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨s * (s + s + 1), by ring⟩
      · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
    rcases hev with ⟨m, hm⟩
    rw [h, hm]
    omega
  have hpow : ∀ j : ℕ, q ^ (2 * j) % 8 = 1 := by
    intro j
    induction j with
    | zero => simp only [mul_zero, pow_zero]; decide
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, ih, hq2_mod8]
  induction e with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow e]
    omega

/-- **Goormaghtigh–OPN Unconditional 2-adic & Mod-8 Obstructions**:
for any odd `q ≥ 3` and `e, k ≥ 1`, if `∑_{i ≤ 2e} q^i = 2^k - 1`, then
`q ≡ 1 [MOD 4]`, `e` is odd, either `(q % 8 = 1 ∧ e % 4 = 3)` or `(q % 8 = 5 ∧ e % 4 = 1)`,
and `q ≠ M_r` for every `r ≥ 2`. -/
theorem goormaghtigh_opn_two_adic_and_mod_eight_obstructions {q e k : ℕ} (hq3 : 3 ≤ q)
    (hq_odd : Odd q) (he : 1 ≤ e) (hk : 1 ≤ k)
    (heq : ∑ i ∈ Finset.range (2 * e + 1), q ^ i = mersenne k) :
    q % 4 = 1 ∧ Odd e ∧ ((q % 8 = 1 ∧ e % 4 = 3) ∨ (q % 8 = 5 ∧ e % 4 = 1)) ∧
      ∀ r : ℕ, 2 ≤ r → q ≠ mersenne r := by
  have hk3 : 3 ≤ k := by
    have hge13 : 13 ≤ ∑ i ∈ Finset.range (2 * e + 1), q ^ i := by
      have hsub : Finset.range 3 ⊆ Finset.range (2 * e + 1) := Finset.range_mono (by omega)
      have h1 : ∑ i ∈ Finset.range 3, q ^ i ≤ ∑ i ∈ Finset.range (2 * e + 1), q ^ i :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ i ∈ Finset.range 3, q ^ i = 1 + q + q ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, pow_one]
      have h3 : 13 ≤ 1 + q + q ^ 2 := by nlinarith
      omega
    have hm_ge : 13 ≤ mersenne k := by omega
    by_contra hlt
    have hk_le2 : k ≤ 2 := by omega
    have hm_le3 : mersenne k ≤ mersenne 2 := mersenne_le_mersenne.mpr hk_le2
    have hm2 : mersenne 2 = 3 := by decide
    omega
  have hm8 : mersenne k % 8 = 7 := mersenne_mod_eight hk3
  have hm4 : mersenne k % 4 = 3 := mersenne_mod_four (by omega)
  have hfac := geom_sum_odd_len_factor_eob q e
  have hsum8 := sum_even_pow_mod_eight_eob hq_odd e
  have hq2_mod8 : q ^ 2 % 8 = 1 := by
    have h := sum_even_pow_mod_eight_eob hq_odd 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      mul_zero, pow_zero, mul_one] at h
    omega
  have hS8 : (1 + (q + q ^ 2) * ∑ j ∈ Finset.range e, q ^ (2 * j)) % 8 = 7 := by
    rw [← hfac, heq, hm8]
  have hS8' : (1 + ((q % 8 + q ^ 2 % 8) % 8) * (e % 8)) % 8 = 7 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod q (q ^ 2), hsum8] at hS8
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 8), Nat.add_mod, Nat.mul_mod] using hS8
  have hq_cases : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by
    rcases hq_odd with ⟨t, rfl⟩
    omega
  have hbranch : (q % 8 = 1 ∧ e % 4 = 3) ∨ (q % 8 = 5 ∧ e % 4 = 1) := by
    rcases hq_cases with h1 | h3 | h5 | h7
    · left
      rw [h1, hq2_mod8] at hS8'
      exact ⟨h1, by omega⟩
    · exfalso
      rw [h3, hq2_mod8] at hS8'
      omega
    · right
      rw [h5, hq2_mod8] at hS8'
      exact ⟨h5, by omega⟩
    · exfalso
      rw [h7, hq2_mod8] at hS8'
      omega
  have hq4 : q % 4 = 1 := by rcases hbranch with ⟨h1, _⟩ | ⟨h5, _⟩ <;> omega
  have he_odd : Odd e := by
    rcases hbranch with ⟨_, h3⟩ | ⟨_, h1⟩
    · exact Nat.odd_iff.mpr (by omega)
    · exact Nat.odd_iff.mpr (by omega)
  have _ := hk
  have _ := hm4
  refine ⟨hq4, he_odd, hbranch, fun r hr hqm ↦ ?_⟩
  have hmr4 : mersenne r % 4 = 3 := mersenne_mod_four hr
  rw [← hqm] at hmr4
  omega

/-- **3-Term `EffectiveABC` Effective Finiteness for Goormaghtigh–OPN**:
under `EffectiveABCConjectureStmt K`, every odd `q ≥ 3`, `e ≥ 2`, `k ≥ 1` solving
`∑_{i ≤ 2e} q^i = 2^k - 1` satisfies `q^(2e - 3) < K(1/3)`, `5^(2e - 3) < K(1/3)`, and
`q^3 < K(1/3)` (and hence no solutions exist whenever `K(1/3) ≤ 125`). -/
theorem goormaghtigh_opn_abc_effective_finiteness {K : ℝ → ℝ}
    (hABC : EffectiveABCConjectureStmt K) {q e k : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q)
    (he2 : 2 ≤ e) (hk : 1 ≤ k)
    (heq : ∑ i ∈ Finset.range (2 * e + 1), q ^ i = mersenne k) :
    (q : ℝ) ^ (2 * e - 3) < K (1 / 3) ∧
    (5 : ℝ) ^ (2 * e - 3) < K (1 / 3) ∧
    (q : ℝ) ^ 3 < K (1 / 3) := by
  have hobs := goormaghtigh_opn_two_adic_and_mod_eight_obstructions hq3 hq_odd (by omega) hk heq
  have hq4 : q % 4 = 1 := hobs.1
  have he_odd : Odd e := hobs.2.1
  have hq5 : 5 ≤ q := by omega
  have he3 : 3 ≤ e := by
    rcases he_odd with ⟨t, rfl⟩
    omega
  have hgeom : 1 + (q - 1) * mersenne k = q ^ (2 * e + 1) := by
    rw [← heq]
    exact one_add_pred_mul_geom_sum (by omega : 1 ≤ q) (2 * e)
  have htriple : (q - 2) + q ^ (2 * e + 1) = (q - 1) * 2 ^ k := by
    have hsucc := succ_mersenne k
    have h1 : (q - 2) + 1 = q - 1 := by omega
    calc
      (q - 2) + q ^ (2 * e + 1)
          = (q - 2) + (1 + (q - 1) * mersenne k) := by rw [hgeom]
      _ = ((q - 2) + 1) + (q - 1) * mersenne k := by ring
      _ = (q - 1) + (q - 1) * mersenne k := by rw [h1]
      _ = (q - 1) * (mersenne k + 1) := by ring
      _ = (q - 1) * 2 ^ k := by rw [hsucc]
  have hcop : Nat.Coprime (q - 2) (q ^ (2 * e + 1)) := by
    refine (Nat.coprime_of_dvd fun d hd hd1 hd2 ↦ ?_).pow_right (2 * e + 1)
    have hq_eq : (q - 2) + 2 = q := by omega
    have hd_two : d ∣ 2 := (Nat.dvd_add_right hd1).mp (hq_eq.symm ▸ hd2)
    have hd_eq2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp hd_two
    rw [hd_eq2] at hd2
    exact (Nat.not_even_iff_odd.mpr hq_odd) (even_iff_two_dvd.mpr hd2)
  have hrad_le : radical ((q - 2) * q ^ (2 * e + 1) * ((q - 1) * 2 ^ k)) ≤ q ^ 3 := by
    have h4dvd : 4 ∣ q - 1 := by omega
    obtain ⟨t, ht⟩ := h4dvd
    have ht_pos : 0 < t := by omega
    have hc_eq : (q - 1) * 2 ^ k = t * 2 ^ (k + 2) := by
      rw [ht, pow_add]
      ring
    have hrad_c : radical ((q - 1) * 2 ^ k) ≤ 2 * t := by
      rw [hc_eq]
      calc
        radical (t * 2 ^ (k + 2))
            ≤ radical t * radical (2 ^ (k + 2)) :=
              radical_mul_le_eob ht_pos.ne' (pow_ne_zero _ (by decide))
        _ = radical t * 2 := by
              rw [radical_pow_eq_eob (by omega : 1 ≤ k + 2), radical_prime_eq_eob Nat.prime_two]
        _ ≤ t * 2 := Nat.mul_le_mul_right 2 (radical_le_self_eob ht_pos.ne')
        _ = 2 * t := by ring
    have hrad_ab : radical ((q - 2) * q ^ (2 * e + 1)) ≤ (q - 2) * q := by
      calc
        radical ((q - 2) * q ^ (2 * e + 1))
            ≤ radical (q - 2) * radical (q ^ (2 * e + 1)) :=
              radical_mul_le_eob (by omega) (pow_ne_zero _ (by omega))
        _ = radical (q - 2) * radical q := by rw [radical_pow_eq_eob (by omega : 1 ≤ 2 * e + 1)]
        _ ≤ (q - 2) * q := Nat.mul_le_mul (radical_le_self_eob (by omega))
              (radical_le_self_eob (by omega))
    calc
      radical ((q - 2) * q ^ (2 * e + 1) * ((q - 1) * 2 ^ k))
          ≤ radical ((q - 2) * q ^ (2 * e + 1)) * radical ((q - 1) * 2 ^ k) :=
            radical_mul_le_eob (Nat.mul_pos (by omega) (pow_pos (by omega) _)).ne'
              (Nat.mul_pos (by omega) (pow_pos (by decide) _)).ne'
      _ ≤ ((q - 2) * q) * (2 * t) := Nat.mul_le_mul hrad_ab hrad_c
      _ ≤ q * q * q := by
            have h2t_le : 2 * t ≤ q := by omega
            have hq2_le : q - 2 ≤ q := by omega
            exact Nat.mul_le_mul (Nat.mul_le_mul_right q hq2_le) h2t_le
      _ = q ^ 3 := by ring
  have habc := (hABC (1 / 3) (by norm_num)).2 (q - 2) (q ^ (2 * e + 1)) ((q - 1) * 2 ^ k)
    (by omega) (pow_pos (by omega) _) htriple hcop
  have hK_pos : 0 < K (1 / 3) := (hABC (1 / 3) (by norm_num)).1
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq2e1_lt_c : (q : ℝ) ^ (2 * e + 1) < (((q - 1) * 2 ^ k : ℕ) : ℝ) := by
    have hlt : q ^ (2 * e + 1) < (q - 1) * 2 ^ k := by omega
    exact_mod_cast hlt
  have hrad_rpow :
      (radical ((q - 2) * q ^ (2 * e + 1) * ((q - 1) * 2 ^ k)) : ℝ) ^ (1 + (1 / 3 : ℝ)) ≤
        (q : ℝ) ^ 4 := by
    have h1 :
        (radical ((q - 2) * q ^ (2 * e + 1) * ((q - 1) * 2 ^ k)) : ℝ) ^ (1 + (1 / 3 : ℝ)) ≤
          ((q : ℝ) ^ 3) ^ (1 + (1 / 3 : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
    have h2 : ((q : ℝ) ^ 3) ^ (1 + (1 / 3 : ℝ)) = (q : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_mul hq_posR.le]
      norm_num
    rwa [h2] at h1
  have hq_pow_lt : (q : ℝ) ^ (2 * e + 1) < K (1 / 3) * (q : ℝ) ^ 4 :=
    lt_of_lt_of_le (lt_trans hq2e1_lt_c habc) (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
  have hmain : (q : ℝ) ^ (2 * e - 3) < K (1 / 3) := by
    have hsplit : (q : ℝ) ^ (2 * e + 1) = (q : ℝ) ^ (2 * e - 3) * (q : ℝ) ^ 4 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit] at hq_pow_lt
    exact lt_of_mul_lt_mul_right hq_pow_lt (by positivity)
  have h5_lt : (5 : ℝ) ^ (2 * e - 3) < K (1 / 3) := by
    have hle : (5 : ℝ) ^ (2 * e - 3) ≤ (q : ℝ) ^ (2 * e - 3) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq5) _
    exact lt_of_le_of_lt hle hmain
  have hq3_lt : (q : ℝ) ^ 3 < K (1 / 3) := by
    have hle : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ (2 * e - 3) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
    exact lt_of_le_of_lt hle hmain
  exact ⟨hmain, h5_lt, hq3_lt⟩

/-! ### Block 4 — Mersenne Prime Factors of OPNs (`M_r ∣ n`, `r ≥ 3` prime) -/

/-- No Mersenne number `M_r` (`r ≥ 2`) can equal the Euler prime `P.p` of an OPN. -/
theorem mersenne_prime_ne_euler_prime {n r : ℕ} (P : OddPerfectParams n) (hr : 2 ≤ r) :
    mersenne r ≠ P.p := by
  intro heq
  have hm4 : mersenne r % 4 = 3 := mersenne_mod_four hr
  have hp4 : P.p % 4 = 1 := P.hp4
  omega

/-- **Anatomy of `σ(M_r^2)` for Odd-Exponent Mersenne Primes (`r ≥ 3` prime)**:
1. `M_r ≡ 7 [MOD 24]`;
2. `v_3(σ(M_r^2)) = 1`;
3. Every prime `ℓ ≠ 3` dividing `σ(M_r^2) = Φ_6(2^r)` satisfies `ℓ ≡ 1 [MOD 6r]`. -/
theorem mersenne_prime_sigma_sq_anatomy {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hmr : (mersenne r).Prime) :
    mersenne r % 24 = 7 ∧
    (σ 1 ((mersenne r) ^ 2)).factorization 3 = 1 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∣ σ 1 ((mersenne r) ^ 2) → ℓ % (6 * r) = 1 := by
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hm8 : mersenne r % 8 = 7 := mersenne_mod_eight hr3
  have hm3 : mersenne r % 3 = 1 := mersenne_mod_three hr_odd hr3
  have hm24 : mersenne r % 24 = 7 := by omega
  have hsig : σ 1 ((mersenne r) ^ 2) = 1 + mersenne r + (mersenne r) ^ 2 := by
    rw [sigma_one_prime_pow hmr]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one]
  have hv3 : (σ 1 ((mersenne r) ^ 2)).factorization 3 = 1 := by
    have hsig_ne : σ 1 ((mersenne r) ^ 2) ≠ 0 := by rw [hsig]; positivity
    have h3p : Nat.Prime 3 := by norm_num
    have hmod9 : σ 1 ((mersenne r) ^ 2) % 9 = 3 := by
      rw [hsig]
      set t := mersenne r / 3
      have hm_eq : mersenne r = 3 * t + 1 := by
        have h := Nat.div_add_mod (mersenne r) 3
        omega
      rw [hm_eq]
      have hexp : 1 + (3 * t + 1) + (3 * t + 1) ^ 2 = 9 * (t ^ 2 + t) + 3 := by ring
      rw [hexp, Nat.mul_add_mod]
    have h3dvd : 3 ∣ σ 1 ((mersenne r) ^ 2) := by omega
    have h9ndvd : ¬ 3 ^ 2 ∣ σ 1 ((mersenne r) ^ 2) := by omega
    have hge1 : 1 ≤ (σ 1 ((mersenne r) ^ 2)).factorization 3 :=
      h3p.factorization_pos_of_dvd hsig_ne h3dvd
    have hlt2 : ¬ 2 ≤ (σ 1 ((mersenne r) ^ 2)).factorization 3 := by
      rw [← h3p.pow_dvd_iff_le_factorization hsig_ne]
      exact h9ndvd
    omega
  refine ⟨hm24, hv3, fun ℓ hℓ hℓ3 hdvd ↦ ?_⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hsig_odd : Odd (σ 1 ((mersenne r) ^ 2)) :=
    odd_sigma_odd_prime_pow_even_eob hmr (mersenne_odd.mpr hr.ne_zero) 1
  have hℓ2 : ℓ ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hsig_odd) (even_iff_two_dvd.mpr (h2 ▸ hdvd))
  have h2ne0 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hℓ_dvd2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa only [Nat.cast_ofNat] using h0)
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) hℓ_dvd2
    have := hℓ.two_le
    omega
  have hphi6 : ((2 : ZMod ℓ) ^ r) ^ 2 - (2 : ZMod ℓ) ^ r + 1 = 0 := by
    have h0 : (σ 1 ((mersenne r) ^ 2) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
    rw [hsig] at h0
    have hm_zmod : (mersenne r : ZMod ℓ) = (2 : ZMod ℓ) ^ r - 1 := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod ℓ) (succ_mersenne r)
      push_cast at hcast
      exact eq_sub_of_add_eq hcast
    push_cast at h0
    rw [hm_zmod] at h0
    have halg : 1 + ((2 : ZMod ℓ) ^ r - 1) + ((2 : ZMod ℓ) ^ r - 1) ^ 2 =
        ((2 : ZMod ℓ) ^ r) ^ 2 - (2 : ZMod ℓ) ^ r + 1 := by ring
    rwa [halg] at h0
  have hpow3r : (2 : ZMod ℓ) ^ (3 * r) = -1 := by
    have hfac : ((2 : ZMod ℓ) ^ r + 1) * (((2 : ZMod ℓ) ^ r) ^ 2 - (2 : ZMod ℓ) ^ r + 1) =
        (2 : ZMod ℓ) ^ (3 * r) + 1 := by
      have h3 : ((2 : ZMod ℓ) ^ r) ^ 3 = (2 : ZMod ℓ) ^ (3 * r) := by
        rw [← pow_mul, mul_comm]
      rw [← h3]
      ring
    rw [hphi6, mul_zero] at hfac
    exact eq_neg_of_add_eq_zero_left hfac.symm
  have hpow6r : (2 : ZMod ℓ) ^ (6 * r) = 1 := by
    calc
      (2 : ZMod ℓ) ^ (6 * r) = ((2 : ZMod ℓ) ^ (3 * r)) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      _ = (-1 : ZMod ℓ) ^ 2 := by rw [hpow3r]
      _ = 1 := by ring
  set d := orderOf (2 : ZMod ℓ)
  have hd_dvd_6r : d ∣ 6 * r := orderOf_dvd_of_pow_eq_one hpow6r
  have hneg1_ne1 : (-1 : ZMod ℓ) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod ℓ) = 0 := by
      have h' := congrArg (fun x : ZMod ℓ ↦ x + 1) h
      have hl : (-1 : ZMod ℓ) + 1 = 0 := by ring
      have hr' : (1 : ZMod ℓ) + 1 = 2 := by ring
      rw [hl, hr'] at h'
      exact h'.symm
    exact h2ne0 h20
  have hd_ndvd_3r : ¬ d ∣ 3 * r := by
    intro hd3r
    have h1 : (2 : ZMod ℓ) ^ (3 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd3r
    rw [hpow3r] at h1
    exact hneg1_ne1 h1
  have hd_ndvd_2r : ¬ d ∣ 2 * r := by
    intro hd2r
    have h1 : (2 : ZMod ℓ) ^ (2 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2r
    have h2r_neg1 : (2 : ZMod ℓ) ^ r = -1 := by
      have hsplit : (2 : ZMod ℓ) ^ (3 * r) = (2 : ZMod ℓ) ^ (2 * r) * (2 : ZMod ℓ) ^ r := by
        rw [← pow_add]; congr 1; ring
      rw [h1, one_mul] at hsplit
      rw [← hsplit, hpow3r]
    rw [h2r_neg1] at hphi6
    have h30 : ((3 : ℕ) : ZMod ℓ) = 0 := by
      have h : (-1 : ZMod ℓ) ^ 2 - (-1 : ZMod ℓ) + 1 = ((3 : ℕ) : ZMod ℓ) := by norm_num
      rwa [h] at hphi6
    have hℓ_dvd3 : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h30
    exact hℓ3 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num : Nat.Prime 3)).mp hℓ_dvd3)
  have hd_ndvd_6 : ¬ d ∣ 6 := by
    intro hd6
    have hpow6 : (2 : ZMod ℓ) ^ 6 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd6
    have hsq3 : ((2 : ZMod ℓ) ^ 3) ^ 2 = 1 := by
      rw [← pow_mul]
      exact hpow6
    rcases sq_eq_one_iff.mp hsq3 with h3_1 | h3_neg1
    · have h3r_1 : (2 : ZMod ℓ) ^ (3 * r) = 1 := by
        rw [pow_mul, h3_1, one_pow]
      rw [hpow3r] at h3r_1
      exact hneg1_ne1 h3r_1
    · have h90 : ((9 : ℕ) : ZMod ℓ) = 0 := by
        have h : ((9 : ℕ) : ZMod ℓ) = (2 : ZMod ℓ) ^ 3 + 1 := by norm_num
        rw [h, h3_neg1]
        ring
      have hℓ_dvd9 : ℓ ∣ 3 ^ 2 := (ZMod.natCast_eq_zero_iff 9 ℓ).mp h90
      have hℓ_dvd3 : ℓ ∣ 3 := hℓ.dvd_of_dvd_pow hℓ_dvd9
      exact hℓ3 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num : Nat.Prime 3)).mp hℓ_dvd3)
  have hd_eq : d = 6 * r := by
    have h2_dvd : 2 ∣ d := by
      by_contra h2nd
      have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm
      exact hd_ndvd_3r (hcop.dvd_of_dvd_mul_left (by simpa only [show 6 * r = 2 * (3 * r) by ring] using hd_dvd_6r))
    obtain ⟨k, hk⟩ := h2_dvd
    have hk_dvd_3r : k ∣ 3 * r := by
      rw [hk, show 6 * r = 2 * (3 * r) by ring] at hd_dvd_6r
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd_dvd_6r
    have hk_ndvd_r : ¬ k ∣ r := fun hkr ↦ hd_ndvd_2r (by rw [hk]; exact Nat.mul_dvd_mul_left 2 hkr)
    have hk_ndvd_3 : ¬ k ∣ 3 := fun hk3 ↦ hd_ndvd_6 (by rw [hk]; exact Nat.mul_dvd_mul_left 2 hk3)
    rcases eq_or_ne r 3 with rfl | hr_ne3
    · have hk_dvd9 : k ∣ 3 ^ 2 := by simpa only [sq] using hk_dvd_3r
      obtain ⟨j, hj_le, hkj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hk_dvd9
      have hj2 : j = 2 := by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact absurd (by rw [hkj, pow_zero]; exact one_dvd 3) hk_ndvd_3
        · exact absurd (by rw [hkj, pow_one]) hk_ndvd_3
        · rfl
      rw [hk, hkj, hj2]
      norm_num
    · have h3_dvd_k : 3 ∣ k := by
        by_contra h3nd
        have hcop : Nat.Coprime k 3 := ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3nd).symm
        exact hk_ndvd_r (hcop.dvd_of_dvd_mul_left hk_dvd_3r)
      have hr_dvd_k : r ∣ k := by
        by_contra hrnd
        have hcop : Nat.Coprime k r := (hr.coprime_iff_not_dvd.mpr hrnd).symm
        exact hk_ndvd_3 (hcop.dvd_of_dvd_mul_right hk_dvd_3r)
      have hcop3r : Nat.Coprime 3 r := (Nat.coprime_primes (by norm_num : Nat.Prime 3) hr).mpr hr_ne3.symm
      have h3r_dvd_k : 3 * r ∣ k := hcop3r.mul_dvd_of_dvd_of_dvd h3_dvd_k hr_dvd_k
      have hk_eq : k = 3 * r := Nat.dvd_antisymm hk_dvd_3r h3r_dvd_k
      rw [hk, hk_eq]
      ring
  have h6r_dvd : 6 * r ∣ ℓ - 1 := by
    have h : d ∣ ℓ - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    rwa [hd_eq] at h
  obtain ⟨c, hc⟩ := h6r_dvd
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    have := hℓ.two_le
    omega
  have hℓ_eq : ℓ = 6 * r * c + 1 := by
    have := hℓ.two_le
    omega
  rw [hℓ_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- **OPN Consequences of a Mersenne Prime Factor `M_r ∣ n` (`r ≥ 3` prime)**:
1. `3 ∣ (2 * P.m.factorization (M_r) + 1) → 3 ∣ n`;
2. `¬ 3 ∣ n → (M_r)^4 ∣ n`;
3. `P.m.factorization (M_r) = 1 ∧ P.p ∣ σ(M_r^2) → P.p % (12 * r) = 1`. -/
theorem opn_mersenne_prime_factor_forces_three_dvd_and_mod_12r {n r : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hmr : (mersenne r).Prime) (hdvd : mersenne r ∣ n) :
    (3 ∣ 2 * P.m.factorization (mersenne r) + 1 → 3 ∣ n) ∧
    (¬ 3 ∣ n → (mersenne r) ^ 4 ∣ n) ∧
    (P.m.factorization (mersenne r) = 1 ∧ P.p ∣ σ 1 ((mersenne r) ^ 2) → P.p % (12 * r) = 1) := by
  have _ := hodd
  have hmr_ne_p : mersenne r ≠ P.p := mersenne_prime_ne_euler_prime P (by omega)
  have hmr_dvd_m : mersenne r ∣ P.m := by
    have hcop_p : Nat.Coprime (mersenne r) (P.p ^ P.α) :=
      ((Nat.coprime_primes hmr P.hp_prime).mpr hmr_ne_p).pow_right P.α
    have hd : mersenne r ∣ P.p ^ P.α * P.m ^ 2 := (congrArg (fun x ↦ mersenne r ∣ x) P.hn_eq).mp hdvd
    exact hmr.dvd_of_dvd_pow (hcop_p.dvd_of_dvd_mul_left hd)
  have hmr_mem : mersenne r ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmr, hmr_dvd_m, (opn_m_pos_eob P).ne'⟩
  have he_ge1 : 1 ≤ P.m.factorization (mersenne r) :=
    hmr.factorization_pos_of_dvd (opn_m_pos_eob P).ne' hmr_dvd_m
  have hpart1 : 3 ∣ 2 * P.m.factorization (mersenne r) + 1 → 3 ∣ n := by
    intro h3d
    have hm3 : mersenne r % 3 = 1 := mersenne_mod_three (hr.odd_of_ne_two (by omega)) hr3
    have hpow3 : ∀ i : ℕ, (mersenne r) ^ i % 3 = 1 := by
      intro i
      induction i with
      | zero => rw [pow_zero]; decide
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hm3]
    have hsum3 : ∀ d : ℕ, (∑ i ∈ Finset.range d, (mersenne r) ^ i) % 3 = d % 3 := by
      intro d
      induction d with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      | succ d ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow3 d]; omega
    have h3_dvd_sig : 3 ∣ σ 1 ((mersenne r) ^ (2 * P.m.factorization (mersenne r))) := by
      rw [sigma_one_prime_pow hmr]
      have hmod := hsum3 (2 * P.m.factorization (mersenne r) + 1)
      omega
    have h2n := opn_sigma_n_factorization_eob hperf P
    rw [← Finset.mul_prod_erase P.m.primeFactors _ hmr_mem] at h2n
    have h3_dvd_2n : 3 ∣ 2 * n := by
      rw [h2n]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_dvd_sig _) _
    exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_2n
  have hpart2 : ¬ 3 ∣ n → (mersenne r) ^ 4 ∣ n := by
    intro h3n
    have h3nd : ¬ 3 ∣ 2 * P.m.factorization (mersenne r) + 1 := fun h ↦ h3n (hpart1 h)
    have he_ge2 : 2 ≤ P.m.factorization (mersenne r) := by
      by_contra hlt
      have he1 : P.m.factorization (mersenne r) = 1 := by omega
      rw [he1] at h3nd
      exact h3nd (by decide)
    have hsq_dvd_m : (mersenne r) ^ 2 ∣ P.m :=
      (hmr.pow_dvd_iff_le_factorization (opn_m_pos_eob P).ne').mpr he_ge2
    have h4_dvd_m2 : (mersenne r) ^ 4 ∣ P.m ^ 2 := by
      have h := pow_dvd_pow_of_dvd hsq_dvd_m 2
      rwa [← pow_mul] at h
    exact (congrArg (fun x ↦ (mersenne r) ^ 4 ∣ x) P.hn_eq).mpr (dvd_mul_of_dvd_right h4_dvd_m2 _)
  have hpart3 : P.m.factorization (mersenne r) = 1 ∧ P.p ∣ σ 1 ((mersenne r) ^ 2) → P.p % (12 * r) = 1 := by
    rintro ⟨_, hp_dvd⟩
    have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
    have hp_mod6r : P.p % (6 * r) = 1 :=
      (mersenne_prime_sigma_sq_anatomy hr hr3 hmr).2.2 P.p P.hp_prime hp_ne3 hp_dvd
    have hp_ge5 : 5 ≤ P.p := by
      have := P.hp_prime.two_le
      have := P.hp4
      omega
    have h4_dvd : 4 ∣ P.p - 1 := by have := P.hp4; omega
    have h3r_dvd : 3 * r ∣ P.p - 1 := by
      have h6r : 6 * r ∣ P.p - 1 := by
        have hdiv := Nat.div_add_mod P.p (6 * r)
        exact ⟨P.p / (6 * r), by omega⟩
      exact dvd_trans ⟨2, by ring⟩ h6r
    have hcop : Nat.Coprime 4 (3 * r) := by
      have hodd_3r : Odd (3 * r) := (by decide : Odd 3).mul (hr.odd_of_ne_two (by omega))
      have h2 := hodd_3r.coprime_two_left
      have h4 := h2.pow_left 2
      simpa only [show 2 ^ 2 = 4 by decide] using h4
    have h12r_dvd : 12 * r ∣ P.p - 1 := by
      have h := hcop.mul_dvd_of_dvd_of_dvd h4_dvd h3r_dvd
      rwa [show 4 * (3 * r) = 12 * r by ring] at h
    obtain ⟨c, hc⟩ := h12r_dvd
    have hc_eq : P.p = 12 * r * c + 1 := by omega
    rw [hc_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Block 5 — Unified `σ(n) = 2n` Dichotomy, Exact `6n ≤ rad(n)^2 < 8n` Wall-`1/2` Obstruction & Anti-Spoof Filter -/

/-- **Exact Even-Perfect Radical Identity & Wall-`1/2` Bounds**:
for every even perfect number `n = 2^k * M_{k+1}`:
1. `rad(n) = 2 * M_{k+1}` and `rad(n)^2 + 4 * M_{k+1} = 8 * n`;
2. `6 * n ≤ rad(n)^2 < 8 * n`;
3. For `n > 6`, `7 * n ≤ rad(n)^2`. -/
theorem even_perfect_exact_radical_identity {n : ℕ} (hev : Even n) (hperf : Nat.Perfect n) :
    (∃ k : ℕ, 1 ≤ k ∧ (mersenne (k + 1)).Prime ∧ n = 2 ^ k * mersenne (k + 1) ∧
      radical n = 2 * mersenne (k + 1) ∧
      radical n ^ 2 + 4 * mersenne (k + 1) = 8 * n) ∧
    6 * n ≤ radical n ^ 2 ∧ radical n ^ 2 < 8 * n ∧ (6 < n → 7 * n ≤ radical n ^ 2) := by
  obtain ⟨k, hpr, hn_eq⟩ := PerfectNumber.eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, zero_add] at hpr
    exact Nat.not_prime_one (by simpa only [mersenne, pow_one, Nat.reduceSub] using hpr)
  have hcop : Nat.Coprime (2 ^ k) (mersenne (k + 1)) :=
    (mersenne_odd.mpr (by omega)).coprime_two_left.pow_left k
  have hrad : radical n = 2 * mersenne (k + 1) := by
    rw [hn_eq]
    unfold radical
    rw [Nat.primeFactors_mul (pow_ne_zero k (by decide)) (mersenne_ne_zero.mpr (by omega)),
      Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hpr.primeFactors]
    have h2ne : 2 ≠ mersenne (k + 1) := by
      have hodd := mersenne_odd.mpr (by omega : k + 1 ≠ 0)
      intro h2
      rw [← h2] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (by decide)
    rw [Finset.prod_union (Finset.disjoint_singleton.mpr h2ne),
      Finset.prod_singleton, Finset.prod_singleton]
  have hid : radical n ^ 2 + 4 * mersenne (k + 1) = 8 * n := by
    rw [hrad, hn_eq]
    have hsucc : mersenne (k + 1) + 1 = 2 * 2 ^ k := by rw [succ_mersenne, pow_succ']
    calc
      (2 * mersenne (k + 1)) ^ 2 + 4 * mersenne (k + 1)
          = 4 * mersenne (k + 1) * (mersenne (k + 1) + 1) := by ring
      _ = 4 * mersenne (k + 1) * (2 * 2 ^ k) := by rw [hsucc]
      _ = 8 * (2 ^ k * mersenne (k + 1)) := by ring
  have h6le : 6 * n ≤ radical n ^ 2 := by
    have h2k_ge2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
    have h4m_le : 4 * mersenne (k + 1) ≤ 2 * n := by
      rw [hn_eq]
      nlinarith
    omega
  have hlt8 : radical n ^ 2 < 8 * n := by
    have hm_pos : 0 < mersenne (k + 1) := mersenne_pos.mpr (by omega)
    omega
  have h7le : 6 < n → 7 * n ≤ radical n ^ 2 := by
    intro h6
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq1 : k = 1 := by omega
      rw [hk_eq1] at hn_eq
      have : 2 ^ 1 * mersenne (1 + 1) = 6 := by decide
      omega
    have h2k_ge4 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
    have h4m_le : 4 * mersenne (k + 1) ≤ n := by
      rw [hn_eq]
      nlinarith
    omega
  exact ⟨⟨k, hk1, hpr, hn_eq, hrad, hid⟩, h6le, hlt8, h7le⟩

/-- **Unified `σ(n) = 2n` Parity Characterizations**: for any perfect number `n`:
1. `Even n ↔ ω(n) = 2`;
2. `Odd n ↔ 6 ≤ ω(n)` (via Kühnel 1949);
3. `Odd n ↔ v_2(σ(n)) = 1`. -/
theorem perfect_parity_characterizations {n : ℕ} (hperf : Nat.Perfect n) :
    (Even n ↔ omega n = 2) ∧ (Odd n ↔ 6 ≤ omega n) ∧ (Odd n ↔ (σ 1 n).factorization 2 = 1) := by
  have heven_ω : Even n → omega n = 2 := by
    intro hev
    obtain ⟨k, hk1, hpr, hn_eq, _, _⟩ := (even_perfect_exact_radical_identity hev hperf).1
    unfold omega
    rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero k (by decide)) (mersenne_ne_zero.mpr (by omega)),
      Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors, hpr.primeFactors]
    have h2ne : 2 ≠ mersenne (k + 1) := by
      have hodd := mersenne_odd.mpr (by omega : k + 1 ≠ 0)
      intro h2; rw [← h2] at hodd; exact (Nat.not_even_iff_odd.mpr hodd) (by decide)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr h2ne),
      Finset.card_singleton, Finset.card_singleton]
  have hodd_ω : Odd n → 6 ≤ omega n := fun hodd ↦ kuhnel_omega_ge_six n hodd hperf
  have hsig_eq : σ 1 n = 2 * n := by
    rw [sigma_one_apply, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf]
  have hodd_v2 : Odd n → (σ 1 n).factorization 2 = 1 := by
    intro hodd
    rw [hsig_eq, Nat.factorization_mul (by decide : 2 ≠ 0) hperf.2.ne', add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)),
      add_zero]
  have heven_v2 : Even n → (σ 1 n).factorization 2 ≠ 1 := by
    intro hev
    obtain ⟨k, hk1, _, hn_eq, _, _⟩ := (even_perfect_exact_radical_identity hev hperf).1
    rw [hsig_eq, hn_eq, ← mul_assoc, ← pow_succ',
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (mersenne_ne_zero.mpr (by omega)),
      add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.prime_two.factorization_self,
      mul_one]
    omega
  refine ⟨⟨heven_ω, fun h2 ↦ ?_⟩, ⟨hodd_ω, fun h6 ↦ ?_⟩, ⟨hodd_v2, fun hv ↦ ?_⟩⟩
  · rcases Nat.even_or_odd n with hev | hodd
    · exact hev
    · have := hodd_ω hodd; omega
  · rcases Nat.even_or_odd n with hev | hodd
    · have := heven_ω hev; omega
    · exact hodd
  · rcases Nat.even_or_odd n with hev | hodd
    · exact absurd hv (heven_v2 hev)
    · exact hodd

/-- **Tier C ↔ Even-Perfect Radical Dichotomy**:
exact Tier C (`rad(n)^2 < n` for all odd perfect `n`) is equivalent to saying that among ALL
perfect numbers `n`, `n` is even if and only if `n ≤ rad(n)^2`. -/
theorem tier_C_iff_even_perfect_radical_dichotomy :
    (∀ n : ℕ, Odd n → Nat.Perfect n → radical n ^ 2 < n) ↔
      (∀ n : ℕ, Nat.Perfect n → (Even n ↔ n ≤ radical n ^ 2)) := by
  constructor
  · intro hTC n hperf
    constructor
    · intro hev
      have h6 := (even_perfect_exact_radical_identity hev hperf).2.1
      omega
    · intro hle
      rcases Nat.even_or_odd n with hev | hodd
      · exact hev
      · have hlt := hTC n hodd hperf
        omega
  · intro hEquiv n hodd hperf
    by_contra hnot
    have hle : n ≤ radical n ^ 2 := by omega
    have hev : Even n := (hEquiv n hperf).mpr hle
    exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- **Wall-`1/2` Obstruction from Infinitely Many Even Perfect Numbers**:
if there are infinitely many even perfect numbers, then for EVERY constant `C < 8` and EVERY
threshold `N₀`, there exists a perfect number `n > N₀` with `C * n < rad(n)^2`.
Thus any proof of `rad(n)^2 < C * n` (`C < 8`) for large OPNs MUST use oddness of `n`! -/
theorem infinite_even_perfect_obstructs_all_perfect_sub_half_radical :
    {n : ℕ | Even n ∧ Nat.Perfect n}.Infinite →
      ∀ C : ℝ, C < 8 → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ < n ∧ Nat.Perfect n ∧ C * (n : ℝ) < (radical n : ℝ) ^ 2 := by
  intro hinf C hC8 N₀
  set δ : ℝ := 8 - C
  have hδ_pos : 0 < δ := by linarith
  set N₁ : ℕ := max N₀ (Nat.ceil (32 / δ ^ 2) + 1)
  obtain ⟨n, ⟨hev, hperf⟩, hn_gt⟩ := hinf.exists_gt N₁
  refine ⟨n, lt_of_le_of_lt (le_max_left _ _) hn_gt, hperf, ?_⟩
  obtain ⟨k, _, _, hn_eq, _, hid⟩ := (even_perfect_exact_radical_identity hev hperf).1
  set M := mersenne (k + 1)
  have hM_lt : M < 2 * 2 ^ k := by
    have h := succ_mersenne (k + 1)
    rw [pow_succ'] at h
    omega
  have hM2_lt : M ^ 2 < 2 * n := by
    rw [hn_eq]
    have hM_pos : 0 < M := mersenne_pos.mpr (by omega)
    calc
      M ^ 2 = M * M := sq M
      _ < (2 * 2 ^ k) * M := Nat.mul_lt_mul_of_pos_right hM_lt hM_pos
      _ = 2 * (2 ^ k * M) := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_gt_ceil : 32 / δ ^ 2 < (n : ℝ) := by
    have h1 : 32 / δ ^ 2 ≤ (Nat.ceil (32 / δ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (32 / δ ^ 2) : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_max_right N₀ _)) hn_gt
    linarith
  have h32n_lt : 32 * (n : ℝ) < (δ * (n : ℝ)) ^ 2 := by
    have h1 : 32 < δ ^ 2 * (n : ℝ) := by
      have h := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hn_gt_ceil
      linarith
    have h2 := mul_lt_mul_of_pos_right h1 hn_pos
    linarith [show (δ ^ 2 * (n : ℝ)) * (n : ℝ) = (δ * (n : ℝ)) ^ 2 by ring]
  have h16M2_lt : (4 * (M : ℝ)) ^ 2 < (δ * (n : ℝ)) ^ 2 := by
    have hM2R : (M : ℝ) ^ 2 < 2 * (n : ℝ) := by exact_mod_cast hM2_lt
    linarith [show (4 * (M : ℝ)) ^ 2 = 16 * (M : ℝ) ^ 2 by ring]
  have h4M_lt : 4 * (M : ℝ) < δ * (n : ℝ) := by
    by_contra hge
    push Not at hge
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    linarith
  have hidR : (radical n : ℝ) ^ 2 + 4 * (M : ℝ) = 8 * (n : ℝ) := by exact_mod_cast hid
  linarith

/-- **Pure-`ℕ` Anti-Spoof & Sharpness Certification for All 5 Bridges**:
1. `descartesSpoof`: `61 ∥ σ(13^2)`, `13^60 % 3721 ≠ 1`, `61 ∤ σ(3^2) * σ(7^2) * σ(11^2) * 22022`,
   and `radical N ^ 2 = 61 * N` (`60 * N < radical N ^ 2`);
2. Voight base-3 Wieferich prime `11`: `σ(3^4) = 11^2 ∧ 3^10 % 121 = 1`;
3. Sharpness of `¬ ℓ ∣ d` in `geom_sum_sq_dvd_imp_wieferich`:
   `7^2 ∣ σ(23^20) ∧ 23^6 % 49 ≠ 1` and `3^2 ∣ σ(7^8) ∧ 7^2 % 9 ≠ 1`;
4. Composite Goormaghtigh witness `q = 90`: `90^2 + 90 + 1 = M_13 ∧ ¬ Nat.Prime 90`;
5. Quadratic-reciprocity `Odd q` sharpness (`q = 2`): `89 ∣ M_11 ∧ 2 ∣ 90 ∧ 89.Prime ∧ 2.Prime`. -/
theorem even_odd_bridges_anti_spoof_and_sharpness_filter :
    let N := (spoofValue descartesSpoof).natAbs
    ((σ 1 (13 ^ 2)).factorization 61 = 1 ∧
      13 ^ 60 % 3721 ≠ 1 ∧
      ¬ 61 ∣ σ 1 (3 ^ 2) * σ 1 (7 ^ 2) * σ 1 (11 ^ 2) * 22022 ∧
      radical N ^ 2 = 61 * N ∧ 60 * N < radical N ^ 2) ∧
    (σ 1 (3 ^ 4) = 11 ^ 2 ∧ 3 ^ 10 % 121 = 1) ∧
    (7 ^ 2 ∣ σ 1 (23 ^ 20) ∧ 23 ^ 6 % 49 ≠ 1) ∧
    (3 ^ 2 ∣ σ 1 (7 ^ 8) ∧ 7 ^ 2 % 9 ≠ 1) ∧
    (90 ^ 2 + 90 + 1 = mersenne 13 ∧ ¬ Nat.Prime 90) ∧
    (89 ∣ mersenne 11 ∧ 2 ∣ 90 ∧ Nat.Prime 89 ∧ Nat.Prime 2) := by
  dsimp only
  have hsig_sq : ∀ {p : ℕ}, p.Prime → σ 1 (p ^ 2) = 1 + p + p ^ 2 := fun hp ↦ by
    rw [sigma_one_prime_pow hp]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: descartesSpoof
    have h13 : Nat.Prime 13 := by norm_num
    have h61 : Nat.Prime 61 := by norm_num
    have h3 : Nat.Prime 3 := by norm_num
    have h7 : Nat.Prime 7 := by norm_num
    have h11 : Nat.Prime 11 := by norm_num
    have h19 : Nat.Prime 19 := by norm_num
    have hsig13 : σ 1 (13 ^ 2) = 3 * 61 := by rw [hsig_sq h13]; norm_num
    have hv61 : (σ 1 (13 ^ 2)).factorization 61 = 1 := by
      rw [hsig13, Nat.factorization_mul (by decide) (by decide), add_apply,
        h61.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 61 ∣ 3), zero_add]
    have h13w : 13 ^ 60 % 3721 ≠ 1 := by
      have h1 : 13 ^ 6 ≡ 672 [MOD 3721] := by decide
      have h2 : 13 ^ 12 ≡ 1343 [MOD 3721] := by
        calc 13 ^ 12 = (13 ^ 6) ^ 2 := by ring
          _ ≡ 672 ^ 2 [MOD 3721] := h1.pow 2
          _ ≡ 1343 [MOD 3721] := by decide
      have h3m : 13 ^ 15 ≡ 3539 [MOD 3721] := by
        calc 13 ^ 15 = 13 ^ 12 * 13 ^ 3 := by ring
          _ ≡ 1343 * 2197 [MOD 3721] := h2.mul_right _
          _ ≡ 3539 [MOD 3721] := by decide
      have h4 : 13 ^ 30 ≡ 3356 [MOD 3721] := by
        calc 13 ^ 30 = (13 ^ 15) ^ 2 := by ring
          _ ≡ 3539 ^ 2 [MOD 3721] := h3m.pow 2
          _ ≡ 3356 [MOD 3721] := by decide
      have h5 : 13 ^ 60 ≡ 2990 [MOD 3721] := by
        calc 13 ^ 60 = (13 ^ 30) ^ 2 := by ring
          _ ≡ 3356 ^ 2 [MOD 3721] := h4.pow 2
          _ ≡ 2990 [MOD 3721] := by decide
      have hmod : 13 ^ 60 % 3721 = 2990 := h5
      omega
    have hndvd61 : ¬ 61 ∣ σ 1 (3 ^ 2) * σ 1 (7 ^ 2) * σ 1 (11 ^ 2) * 22022 := by
      rw [hsig_sq h3, hsig_sq h7, hsig_sq h11]
      norm_num
    have hN_fac : (spoofValue descartesSpoof).natAbs =
        3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by
      unfold spoofValue descartesSpoof
      norm_num
    have hrad_mul_cop : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
        radical (a * b) = radical a * radical b := by
      intro a b ha hb hcop
      unfold radical
      rw [Nat.primeFactors_mul ha hb]
      refine Finset.prod_union (Finset.disjoint_left.mpr fun q hqa hqb ↦ ?_)
      have hd1 : q ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqa)
        (Nat.dvd_of_mem_primeFactors hqb)
      rw [hcop.gcd_eq_one] at hd1
      exact (Nat.prime_of_mem_primeFactors hqa).not_dvd_one hd1
    have hrad_N : radical (spoofValue descartesSpoof).natAbs = 3 * 7 * 11 * 13 * 19 * 61 := by
      rw [hN_fac]
      rw [hrad_mul_cop (by norm_num) (by norm_num) (by decide),
        hrad_mul_cop (by norm_num) (by norm_num) (by decide),
        hrad_mul_cop (by norm_num) (by norm_num) (by decide),
        hrad_mul_cop (by norm_num) (by norm_num) (by decide),
        hrad_mul_cop (by norm_num) (by norm_num) (by decide),
        radical_pow_eq_eob (by decide), radical_pow_eq_eob (by decide),
        radical_pow_eq_eob (by decide), radical_pow_eq_eob (by decide),
        radical_pow_eq_eob (by decide),
        radical_prime_eq_eob h3, radical_prime_eq_eob h7, radical_prime_eq_eob h11,
        radical_prime_eq_eob h13, radical_prime_eq_eob h19, radical_prime_eq_eob h61]
    have hrad_sq : radical (spoofValue descartesSpoof).natAbs ^ 2 =
        61 * (spoofValue descartesSpoof).natAbs := by
      rw [hrad_N, hN_fac]
      ring
    have h60_lt : 60 * (spoofValue descartesSpoof).natAbs <
        radical (spoofValue descartesSpoof).natAbs ^ 2 := by
      rw [hrad_sq, hN_fac]
      norm_num
    exact ⟨hv61, h13w, hndvd61, hrad_sq, h60_lt⟩
  · -- Part 2: Voight base-3 Wieferich
    have hsig34 : σ 1 (3 ^ 4) = 11 ^ 2 := by
      rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact ⟨hsig34, by norm_num⟩
  · -- Part 3: Sharpness 7^2 ∣ σ(23^20) ∧ 23^6 % 49 ≠ 1
    have h23 : Nat.Prime 23 := by norm_num
    have hgeom := one_add_pred_mul_sigma_one_prime_pow h23 20
    have h23_21 : 23 ^ 21 ≡ 1 [MOD 49] := by
      have h1 : 23 ^ 3 ≡ 15 [MOD 49] := by decide
      have h2 : 15 ^ 2 ≡ 29 [MOD 49] := by decide
      have h3 : 15 ^ 3 ≡ 43 [MOD 49] := by decide
      have h6 : 15 ^ 6 ≡ 36 [MOD 49] := by
        calc 15 ^ 6 = (15 ^ 3) ^ 2 := by ring
          _ ≡ 43 ^ 2 [MOD 49] := h3.pow 2
          _ ≡ 36 [MOD 49] := by decide
      have h7 : 15 ^ 7 ≡ 1 [MOD 49] := by
        calc 15 ^ 7 = 15 ^ 6 * 15 := by ring
          _ ≡ 36 * 15 [MOD 49] := h6.mul_right 15
          _ ≡ 1 [MOD 49] := by decide
      calc 23 ^ 21 = (23 ^ 3) ^ 7 := by ring
        _ ≡ 15 ^ 7 [MOD 49] := h1.pow 7
        _ ≡ 1 [MOD 49] := h7
    have h49_dvd : 7 ^ 2 ∣ σ 1 (23 ^ 20) := by
      have h49_mul : 49 ∣ 22 * σ 1 (23 ^ 20) := by
        have hgeom' : 1 + 22 * σ 1 (23 ^ 20) = 23 ^ 21 := by
          simpa only [show 23 - 1 = 22 by decide, show 20 + 1 = 21 by decide] using hgeom
        have hmod : 23 ^ 21 % 49 = 1 := h23_21
        set p21 := 23 ^ 21
        omega
      exact (by decide : Nat.Coprime 49 22).dvd_of_dvd_mul_left h49_mul
    exact ⟨h49_dvd, by norm_num⟩
  · -- Part 4: Sharpness 3^2 ∣ σ(7^8) ∧ 7^2 % 9 ≠ 1
    have h7 : Nat.Prime 7 := by norm_num
    have hsig78 : 3 ^ 2 ∣ σ 1 (7 ^ 8) := by
      rw [sigma_one_prime_pow h7]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    exact ⟨hsig78, by norm_num⟩
  · -- Part 5: Composite Goormaghtigh q = 90
    exact ⟨by norm_num [mersenne], by norm_num⟩
  · -- Part 6: QR Odd q sharpness (q = 2)
    exact ⟨by norm_num [mersenne], by decide, by norm_num, by norm_num⟩

end Strategy.Proofs
