module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.GrandAttackSynthesis
public import Strategy.Proofs.RadicalRegimeWorldRecordSub43
public import Strategy.Proofs.DengFiveSixthsBound
public import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
public import Strategy.Proofs.LockCZeroPolyDeepClosure
public import Strategy.Proofs.LockBDrisDeepClosure
public import Strategy.Proofs.OneRestrainedKillAndOchemZelinsky
public import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction
public import Strategy.Proofs.Voie5NuclearBakerOchemImpossibilities
import Mathlib.Tactic.Positivity

/-!
# Solstice Attack Synthesis — `SolsticeAttackSynthesis` (Parts O, P & Q)

Top-level convergence module strictly above `GrandAttackSynthesis` (zero circular imports,
zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`, zero `native_decide`, zero new global
`instance` [`IMP-06`], strictly anti-`IMP-12`) uniting all **8 newly proved pure-Mathlib `v4.37.0`
Solstice Attack modules** (together with the 5 upgraded `RadicalRegime` `37/62` branch modules):

1. `RadicalRegimeWorldRecordSub43`: **Zero-hypothesis unconditional global radical world record
   `37/62`** (`(radical n) ^ 62 < n ^ 37` for all OPNs & all perfect `n > 8128`, exact universal
   constant `2 ^ 65`), `37/62` Top-`k`/Top-4 records, `25/62` radical deficit & Tier C pinch,
   **Deng `5/6` × `37/62` first unconditional sub-`1/2` radical-by-`ω` world record**
   (`(radical n) ^ 2 < 2 ^ (4 ^ omega n)`), and `37/62` Wall-1 general-`η < 25 / 99` &
   `SmoothnessSafeUniformJRBStmt` upgrades;
2. `DengFiveSixthsBound`: **100% unconditional formalization of Haowen Deng's Dec 2026 `5/6`
   world record** (`441 * n ^ 6 < 2 ^ (5 * 4 ^ omega n)`, `21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * omega n - 1))`,
   two-component coupled estimate, Taylor `7/8` & Nielsen domination, and sharp `ω`-amplification
   ladder);
3. `TopPrimeZeroPolyE0TwoAndResidual`: Unconditional `4/13` & `6/13` (`e₀ = 1`), parity elimination
   `q ^ 2 < 54 * t ^ 4`, second-prime `2/11` world record (`P₂ ^ 11 < 1000 * n ^ 2`), `e₀ = 2`
   unconditional sub-cubic atlas, **0-`Poly` `EffectiveABC` global sub-cubic bounds `8/25 + δ` and
   `33/103`**, general Granville `Φ₅(q) + g`, `4/13 + δ` & `9/29` residual isolation, and
   0-`Poly` top-two `8/17`;
4. `LockCZeroPolyDeepClosure`: General Granville `σ(q^(2e)) + g` Belyi–`abc`, pure-`ℕ` Sector-2
   mutual `Φ₃` impossibility & `q₀² - q₀ - 1 = q₂^(2k) → False`, **0-`Poly` total closure of
   `Lock C` (`ω(d) = 3`) for `g = 1` and bounded `g ≤ G₀`**, `H1` fixed-`e` bounded-`g` atlas,
   and `MinimalVojtaBelyiDim2Stmt` closure of `ω(d) = 3, e₀ = 3, q₀ = q_max`;
5. `LockBDrisDeepClosure`: Pure-`ℕ` reciprocal `Φ₃` Vieta jumping & cyclotomic order `d ∈ {5, 7, 9}`
   pair jumps, **0-`Poly` total annihilation of `ResLockBAlpha5` `|S_p| = 4` (`n < K(1/96)^209`)**
   and `|S_p| = 5` collapse (`n ≥ K(1/96)^692 ⇒ ∃ q ∈ S_p, 2 ≤ e_q`), general-`α` Vieta
   valuation-cap halving, exact Vojta-box characterizations, and Baker/Ochem–Rao/prime-power `10^62`
   direct impossibilities;
6. `OneRestrainedKillAndOchemZelinsky`: **100% unconditional impossibility of `1`-restrained Dris
   narrow band (`P.p < P.m`)**, `5 ∤ σ(3^(2e))`, `v₃ = 8 ∧ p = 757 → False`, composite-`σ` Tier C
   & repunit failure anatomy, unconditional `3 ∈ S_p` Lock B `e₃ < 3^(3α+2)` (`e₃ ≤ 35` at `α = 5`)
   & fixed-`α` finiteness, Ochem–Zelinsky `3 ∉ S_p` (`α ≤ 21`) & `ω ≥ 21`, `JRB` fixed-`α`
   finiteness, and massive Ochem–Zelinsky `EffectiveABC` / closed-form `BakerExplicitABC` kills;
7. `TierCCorridorCrushAndNoOpnReduction`: Unconditional Tier C corridor crush (`q₀ % 3 = 2, e₀ ≥ 2`
   killed, `e₀ = 1 ⇒ q₀ ∤ h`, `a = 1` full anatomy + `3 K'² < q₀`, `q₀ = 3` repunit pinch,
   `v_{q₀}(σ(M₂²)) ≤ 4`, rational `Φ_{r₀}(X) + 1` squarefree, multi-layer Lock B factorial-root
   obstruction), Ochem–Rao `e₀ = 2, a = 1` explosion (`3^80 < q₀ ∧ 10^102 < p`), `JRB` bounded-`e₀`
   explosion, and Wall-1 `SelfContainedOddProductABCStmt` / `SmoothnessSafeUniformJRBStmt` global
   conditional `no_odd_perfect` reductions + anti-`IMP-12` calibration safeguards;
8. `Voie5NuclearBakerOchemImpossibilities`: Six certified Baker prime-product bounds
   (`BPF(1/2,1/2) ≤ 2` through `BPF(1/6,1/4) ≤ 31·10^26`), direct `→ False` impossibilities
   across Dris (`10^62` alone), `D₀/V₀` split (all `a ≥ 0` and `a = 0`), Lock B `α ∈ {5, 9, 13, 17}`,
   `3 ∤ n` Tier C (all `q₀`, `ω ≤ 87`), canonical `s = 1, g = 1`, zero-`abc` small-`(q₀, e₀)` /
   `15 ∤ n` parabolic bounds, `C = 1` sub-cubic top prime, and `ERH`/Super-Norton Tier C.

In addition, this module establishes the **cross-front Crown Jewel**
`one_restrained_resLockBAlpha5_total_zero_poly_crown_jewel` coupling `LockBDrisDeepClosure`,
`OneRestrainedKillAndOchemZelinsky`, and `DengFiveSixthsBound`: under ordinary
`EffectiveABCConjectureStmt K` ALONE (zero `Poly`, zero `JRB`, zero `|S_p|`/`P.s` restrictions),
every `1`-restrained OPN in `ResLockBAlpha5` is explicitly bounded (`441 * n ^ 6 < 2 ^ (5 * 4 ^ 101)`
or `(n : ℝ) < K (1 / 96) ^ 692`, hence FINITE), and under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ v₃(n)`)
any `K (1 / 96) ≤ 10 ^ 726878612` yields `False` directly!

Note: The 4 new companion `TauCeti v4.37.0` lab modules (`OvernightLab.Track3.KRestrainedBoundedValFinite`,
`OvernightLab.Track2.PlattEffectiveSuperNorton`, `OvernightLab.Track2.BrunTitchmarshEffectiveOPN`,
`OvernightLab.Track3.PastenArakelovOPNBridge`) are verified independently inside
`overnight/tauceti_lab/` so the root repository remains 100% pure Mathlib `v4.37.0`.

- **Crown Jewel (`one_restrained_resLockBAlpha5_total_zero_poly_crown_jewel`)**: Cross-front
  0-`Poly` total finiteness & Ochem–Zelinsky direct annihilation of `1`-restrained `ResLockBAlpha5`.
- **Part O (`odd_perfect_solstice_unconditional_master`)**: Every new 100% unconditional theorem.
- **Part P (`odd_perfect_solstice_conditional_master`)**: Every new conditional theorem & direct
  `→ False` impossibility (explicit hypotheses, zero global `axiom`, anti-`IMP-12`).
- **Part Q (`descartesSpoof_solstice_master_filter`)**: Unified pure-`ℕ` anti-*spoof* & sharpness
  certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Cross-Front Crown Jewel — `1`-Restrained `ResLockBAlpha5` Total 0-`Poly` Closure -/

private theorem one_restrained_unique_ge_two_exp_eq_three_sol
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) {q : ℕ} (hq : q ∈ P.m.primeFactors)
    (he2 : 2 ≤ P.m.factorization q) :
    q = 3 := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1r
  have hfac_n : ∀ r ∈ P.m.primeFactors, n.factorization r = 2 * P.m.factorization r := by
    intro r hr
    have hr_nep : r ≠ P.p := fun h ↦
      (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (h ▸ Nat.dvd_of_mem_primeFactors hr)
    have h1 := congrArg (fun x ↦ x.factorization r) P.hn_eq
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, P.hp_prime.factorization, Finsupp.single_eq_of_ne hr_nep,
      mul_zero, zero_add] at h1
    exact h1
  have h3_in_filt : 3 ∈ n.primeFactors.filter
      (fun r ↦ Even (n.factorization r) ∧ 4 ≤ n.factorization r) := by
    refine Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hn0).mpr
      ⟨Nat.prime_three, dvd_trans (dvd_pow_self 3 (by decide : 4 ≠ 0)) h34⟩, ?_, ?_⟩
    · have h3_nep : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
      have h3_dvd_m : 3 ∣ P.m := by
        have h3_dvd_n : 3 ∣ P.p ^ P.α * P.m ^ 2 := P.hn_eq ▸ dvd_trans (dvd_pow_self 3 (by decide)) h34
        have hcop3 : Nat.Coprime 3 (P.p ^ P.α) :=
          ((Nat.coprime_primes Nat.prime_three P.hp_prime).mpr h3_nep).pow_right P.α
        exact Nat.prime_three.dvd_of_dvd_pow (hcop3.dvd_of_dvd_mul_left h3_dvd_n)
      have h3m : 3 ∈ P.m.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨Nat.prime_three, h3_dvd_m⟩
      rw [hfac_n 3 h3m]
      exact even_two_mul _
    · exact (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h34
  have hq_in_filt : q ∈ n.primeFactors.filter
      (fun r ↦ Even (n.factorization r) ∧ 4 ≤ n.factorization r) := by
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide : 2 ≠ 0)) _
    refine Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hq_pr, hq_dvd_n⟩, ?_, ?_⟩
    · rw [hfac_n q hq]; exact even_two_mul _
    · rw [hfac_n q hq]; omega
  exact Finset.card_le_one.mp h1r q hq_in_filt 3 h3_in_filt

private theorem deng_bound_of_omega_le_sol {n k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hω : omega n ≤ k) : 441 * n ^ 6 < 2 ^ (5 * 4 ^ k) :=
  lt_of_lt_of_le (deng_five_sixths_sharp_bound hodd hperf).2.1
    (pow_le_pow_right₀ (by decide : 1 ≤ 2)
      (Nat.mul_le_mul_left 5 (pow_le_pow_right₀ (by decide : 1 ≤ 4) hω)))

private theorem finite_of_deng_or_real_lt_sol {P : ℕ → Prop} (k : ℕ) (R : ℝ)
    (hP : ∀ n, P n → (0 < n ∧ (441 * n ^ 6 < 2 ^ (5 * 4 ^ k) ∨ (n : ℝ) < R))) :
    {n : ℕ | P n}.Finite := by
  refine (Set.finite_lt_nat (2 ^ (5 * 4 ^ k) + (Nat.ceil R + 1))).subset fun n hn ↦ ?_
  obtain ⟨hn_pos, hD | hR⟩ := hP n hn
  · have hn_le : n ≤ 441 * n ^ 6 := by
      calc n = 1 * n ^ 1 := by ring
        _ ≤ 441 * n ^ 6 := Nat.mul_le_mul (by decide)
            (Nat.pow_le_pow_right hn_pos (by decide))
    exact lt_of_le_of_lt hn_le (lt_of_lt_of_le hD (Nat.le_add_right _ _))
  · have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hn_lt_r : (n : ℝ) < (Nat.ceil R + 1 : ℕ) := by push_cast; linarith
    have hn_lt : n < Nat.ceil R + 1 := by exact_mod_cast hn_lt_r
    exact lt_of_lt_of_le hn_lt (Nat.le_add_left _ _)

/-- **[Cross-Front Crown Jewel — Total 0-`Poly` Finiteness & Ochem–Zelinsky Direct Annihilation
of `1`-Restrained `ResLockBAlpha5`]**:
Couples `LockBDrisDeepClosure.resLockBAlpha5_card5_collapse_zero_poly`,
`OneRestrainedKillAndOchemZelinsky.one_restrained_lock_b_three_in_Sp_e3_bound_unconditional`,
`OneRestrainedKillAndOchemZelinsky.one_restrained_lock_b_three_not_in_Sp_of_ochem_zelinsky`,
`OneRestrainedCompleteAttack.one_restrained_factorial_lower_and_ochem_zelinsky`, and
`DengFiveSixthsBound.deng_five_sixths_sharp_bound`:
1. Under ordinary `EffectiveABCConjectureStmt K` ALONE (zero `Poly`, zero `JRB`, zero `|S_p|`/`P.s`
   assumptions), every `1`-restrained OPN in `ResLockBAlpha5 a b R S n P` satisfies
   `441 * n ^ 6 < 2 ^ (5 * 4 ^ 101) ∨ (n : ℝ) < K (1 / 96) ^ 692`, so the set of all such OPNs
   is **FINITE**;
2. Under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ n.factorization 3`), ANY `K (1 / 96) ≤ 10 ^ 726878612`
   yields `False` directly (zero `Poly`, zero `|S_p|`/`P.s` assumptions)! -/
theorem one_restrained_resLockBAlpha5_total_zero_poly_crown_jewel
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (a b R S : ℕ) :
    (∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
      ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P →
      441 * n ^ 6 < 2 ^ (5 * 4 ^ 101) ∨ (n : ℝ) < K (1 / 96) ^ 692) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧
      ∃ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P}.Finite ∧
    (K (1 / 96) ≤ (10 : ℝ) ^ 726878612 →
      ∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
        23 * 10 ^ 9 ≤ n.factorization 3 →
        ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P → False) := by
  have hmain : ∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
      ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P →
      441 * n ^ 6 < 2 ^ (5 * 4 ^ 101) ∨ (n : ℝ) < K (1 / 96) ^ 692 := by
    intro n hodd hperf h1r P hB
    by_cases hlt : (n : ℝ) < K (1 / 96) ^ 692
    · exact Or.inr hlt
    · left
      push Not at hlt
      obtain ⟨_, ⟨q, hq_ep, hqe2⟩, _, _, _⟩ :=
        resLockBAlpha5_card5_collapse_zero_poly K hABC hodd hperf P hB hlt
      have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_ep).1
      have hp_dvd_q : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := (Finset.mem_filter.mp hq_ep).2
      have hq3 : q = 3 := one_restrained_unique_ge_two_exp_eq_three_sol hodd hperf h1r P hq_m hqe2
      subst hq3
      have hm_lt : P.m < P.p ^ P.α := hB.hα5.symm ▸ hB.hm_lt
      have he3_le : P.m.factorization 3 ≤ 35 :=
        (one_restrained_lock_b_three_in_Sp_e3_bound_unconditional hodd hperf h1r P hm_lt hp_dvd_q).2
          hB.hα5
      have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
      have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 := by
        have h3_nep : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
        have h1 := congrArg (fun x ↦ x.factorization 3) P.hn_eq
        rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
          add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, P.hp_prime.factorization, Finsupp.single_eq_of_ne h3_nep,
          mul_zero, zero_add] at h1
        exact h1
      have hv3_le70 : n.factorization 3 ≤ 70 := by omega
      have hω_le : omega n ≤ 101 := by
        have h := (one_restrained_bounded_v3_alpha_explicit_nielsen_and_oz_omega_21.1
          70 5 n hodd hperf h1r P hv3_le70 (le_of_eq hB.hα5)).1
        exact le_trans h (by decide)
      exact deng_bound_of_omega_le_sol hodd hperf hω_le
  refine ⟨hmain, ?_, ?_⟩
  · exact finite_of_deng_or_real_lt_sol 101 (K (1 / 96) ^ 692)
      (fun n ⟨hodd, hperf, h1r, P, hB⟩ ↦ ⟨hperf.2, hmain n hodd hperf h1r P hB⟩)
  · intro hK_le n hodd hperf h1r hOZ P hB
    have hK_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
    have h503 : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) :=
      ((one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1r).2.2 hOZ).1
    have hK692 : K (1 / 96) ^ 692 ≤ (10 : ℝ) ^ (726878612 * 692 : ℕ) := by
      have hpow := pow_le_pow_left₀ hK_pos.le hK_le 692
      rwa [← pow_mul] at hpow
    have hpow_lt : (10 : ℝ) ^ (726878612 * 692 : ℕ) < (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by norm_num)
    have hn_ge : K (1 / 96) ^ 692 ≤ (n : ℝ) := le_of_lt (lt_trans (lt_of_le_of_lt hK692 hpow_lt) h503)
    obtain ⟨_, ⟨q, hq_ep, hqe2⟩, _, _, _⟩ :=
      resLockBAlpha5_card5_collapse_zero_poly K hABC hodd hperf P hB hn_ge
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_ep).1
    have hp_dvd_q : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := (Finset.mem_filter.mp hq_ep).2
    have hq3 : q = 3 := one_restrained_unique_ge_two_exp_eq_three_sol hodd hperf h1r P hq_m hqe2
    subst hq3
    have hm_lt : P.m < P.p ^ P.α := hB.hα5.symm ▸ hB.hm_lt
    have hα21 : P.α ≤ 21 := by have := hB.hα5; omega
    exact one_restrained_lock_b_three_not_in_Sp_of_ochem_zelinsky hodd hperf h1r hOZ P
      hα21 hm_lt hp_dvd_q

/-! ### Part O — Solstice Attack Unconditional Master Synthesis (`@[expose]` Fronts O1–O6) -/

/-- **Front O1 (Unconditional Global Radical `37/62`, Top-`k`/4, `25/62` Deficit & Deng × `37/62`
First Sub-`1/2` Radical-by-`ω` World Record)**. -/
@[expose] def SolsticeUncondRadical37Stmt : Prop :=
  (∀ n : ℕ, Odd n → Nat.Perfect n → (radical n) ^ 62 < n ^ 37) ∧
  (∀ n : ℕ, Nat.Perfect n → 8128 < n → (radical n) ^ 62 < n ^ 37) ∧
  (∀ n : ℕ, Nat.Perfect n → (radical n) ^ 62 < 2 ^ 65 * n ^ 37) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n →
    2 * (radical n) ^ 72 < n ^ 43 ∧
    10 * (radical n) ^ 82 < n ^ 49 ∧
    10 * (radical n) ^ 92 < n ^ 55 ∧
    10 ^ 3 * (radical n) ^ 122 < n ^ 73 ∧
    (radical n) ^ 5 < n ^ 3) ∧
  (∀ n k : ℕ, Odd n → Nat.Perfect n →
    (∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i) ^ 62 < n ^ 37 ∧
    15 ^ 62 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
      nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 62 < n ^ 37) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n →
    n ^ 25 < (n / radical n) ^ 62 ∧
    (∀ P : OddPerfectParams n, n ≤ (radical n) ^ 2 →
      n ^ 31 ≤ (radical n) ^ 62 ∧
      (radical n) ^ 62 < n ^ 37 ∧
      P.p ^ 25 < (P.m / radical P.m) ^ 62 * P.m ^ 12)) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n →
    441 ^ 37 * (radical n) ^ 372 < 2 ^ (185 * 4 ^ omega n) ∧
    21 ^ 37 * (radical n) ^ 186 < 2 ^ (185 * 2 ^ (2 * omega n - 1)) ∧
    (radical n) ^ 2 < 2 ^ (4 ^ omega n))

/-- **Front O2 (Unconditional Deng Dec 2026 `5/6` World Record, Two-Component Estimate & `ω`-Ladder)**. -/
@[expose] def SolsticeUncondDengStmt : Prop :=
  (∀ {n M p q a e : ℕ}, Odd n → Nat.Perfect n →
    p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ e →
    Nat.Coprime M (p ^ a) → Nat.Coprime M (q ^ e) → n = M * p ^ a * q ^ e →
    (p ^ (a + 1) * q ^ (e + 1)) ^ 3 < 512 * (σ 1 M * p * q) ^ 7 ∧
    n ^ 3 * (p * q) ^ 6 < 512 * (σ 1 M * p * q) ^ 10 ∧
    21 * n ^ 3 < (M * p * q) ^ 10) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n →
    21 * n ^ 3 < 2 ^ (5 * 2 ^ (2 * omega n - 1)) ∧
    441 * n ^ 6 < 2 ^ (5 * 4 ^ omega n) ∧
    n ^ 6 < 2 ^ (5 * 4 ^ omega n) ∧
    n ^ 8 < 2 ^ (7 * 4 ^ omega n) ∧
    n < 2 ^ (4 ^ omega n)) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 300 < n → 6 ≤ omega n) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 1028 < n → 7 ≤ omega n) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ (503 * 10 ^ 9) < n → 21 ≤ omega n) ∧
  (∀ k n : ℕ, Odd n → Nat.Perfect n → omega n ≤ k → n ^ 6 < 2 ^ (5 * 4 ^ k))

/-- **Front O3 (Unconditional Top-Prime `4/13`, `6/13`, Parity Elimination, `P₂¹¹ < 1000 n²`, `e₀ = 2` Atlas)**. -/
@[expose] def SolsticeUncondTopPrimeStmt : Prop :=
  (∀ {n q : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
    P.α = 1 → q ∈ P.m.primeFactors → P.m.factorization q = 1 → P.p ∣ q ^ 2 + q + 1 →
    (q < P.p → q ^ 2 < 54 * (σ 1 ((P.m / q) ^ 2) / q ^ 2) ^ 4) ∧
    P.p ^ 13 < 6561 * n ^ 4 ∧
    (nthLargestPrimeFactor n 1) ^ 13 < 6561 * n ^ 4 ∧
    (P.p * q) ^ 26 < 2 ^ 13 * 3 ^ 11 * n ^ 12 ∧
    (P.p * q) ^ 13 < 38095 * n ^ 6 ∧
    (q < P.p → ((q ^ 2 + q + 1) / P.p) ^ 4 * P.p ^ 8 * q ^ 10 < 864 * n ^ 4) ∧
    (q % 3 = 2 → 3 ^ 5 * (radical n) ^ 52 < 10 ^ 13 * n ^ 30)) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n → (nthLargestPrimeFactor n 2) ^ 11 < 1000 * n ^ 2) ∧
  (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
    P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
    P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 →
    let f := ((P.p + 1) / 2).factorization q₀
    let m' := P.m / q₀ ^ 2
    let t := σ 1 (m' ^ 2) / q₀ ^ 4
    let g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
    f ≤ 1 ∧
    (f = 1 → P.p ^ 10 < (2 * n) ^ 3) ∧
    (f = 0 → g ^ 2 * t * P.p ^ 3 < 3 * n ∧
      (q₀ ∣ t → 2 * P.p ^ 13 < 243 * n ^ 4) ∧
      (¬ (q₀ ∣ t) →
        (∀ r ∈ m'.primeFactors, q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) →
          m'.factorization r = 1) →
        2 * P.p ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8)))

/-- **Front O4 (Unconditional `1`-Restrained Dris Kill, `v₃ = 8 ∧ p = 757`, Repunit Anatomy &
`3 ∈ S_p` Fixed-`α` Lock B Finiteness)**. -/
@[expose] def SolsticeUncondOneRestrainedStmt : Prop :=
  (∀ {n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n →
    ∀ P : OddPerfectParams n, P.α = 1 → P.p < P.m ∧ ¬ (P.m < P.p)) ∧
  (∀ e : ℕ, ¬ (5 ∣ σ 1 (3 ^ (2 * e)))) ∧
  (∀ {n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n →
    ∀ P : OddPerfectParams n, P.α = 1 → n.factorization 3 = 8 → P.p = 757 → False) ∧
  (∀ {n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n →
    ∀ P : OddPerfectParams n, P.p ∣ σ 1 (3 ^ n.factorization 3) →
    (¬ (σ 1 (3 ^ n.factorization 3)).Prime → (radical n) ^ 2 < n) ∧
    (n ≤ (radical n) ^ 2 →
      let e₃ := P.m.factorization 3
      let L := 2 * e₃ + 1
      P.α = 1 ∧ 7 ≤ L ∧ L.Prime ∧
      2 * P.p + 1 = 3 ^ L ∧
      4 * (P.s * P.v ^ 2) = 3 ^ L + 1 ∧
      (∀ q ∈ (P.s * P.v ^ 2).primeFactors, q % (2 * L) = 1 ∧ q % 3 = 1) ∧
      13 * n < (radical n) ^ 2 ∧ 2 * (radical n) ^ 2 < 27 * n)) ∧
  (∀ {n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n →
    ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
    P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
    P.m.factorization 3 < 3 ^ (3 * P.α + 2) ∧ (P.α = 5 → P.m.factorization 3 ≤ 35)) ∧
  (∀ {n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n → ∀ P : OddPerfectParams n,
    (P.α = 5 →
      ∃ s₀ s₁ s₂ v₀ v₁ v₂ : ℕ,
        (P.p + 1) / 2 = s₀ * v₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * v₁ ^ 2 ∧
        (P.p ^ 2 + P.p + 1) / 3 = s₂ * v₂ ^ 2 ∧
        3 * s₀ * s₁ * s₂ = P.s ∧ v₀ * v₁ * v₂ = P.v ∧
        Squarefree (P.s * P.v)) ∧
    (P.m < P.p ^ P.α →
      3 ^ (P.m.factorization 3 - (P.α + 1).factorization 3) <
        2 * (P.v / 3 ^ (P.v.factorization 3)))) ∧
  (∀ V A n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
    ∀ P : OddPerfectParams n, n.factorization 3 ≤ V → P.α ≤ A →
      omega n ≤ (4 * V + 4 * A + 5) / 3 ∧ n < 2 ^ (4 ^ ((4 * V + 4 * A + 5) / 3))) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
    23 * 10 ^ 9 ≤ n.factorization 3 → 21 ≤ omega n) ∧
  (∀ A : ℕ, {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧
    ∃ P : OddPerfectParams n, P.α = A ∧ P.m < P.p ^ P.α ∧
      P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))}.Finite)

/-- **Front O5 (Unconditional Crushed Tier C Corridor, `Φ_{r₀}(X) + 1` Squarefree & Multi-Layer
Lock B Factorial-Root Obstruction)**. -/
@[expose] def SolsticeUncondTierCCrushStmt : Prop :=
  (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
    P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
    (q₀ % 3 = 2 → 2 ≤ P.m.factorization q₀ → (radical n) ^ 2 < n) ∧
    (P.m.factorization q₀ = 1 → ¬ (q₀ ∣ P.s * P.v ^ 2)) ∧
    (n ≤ (radical n) ^ 2 →
      (q₀ ∣ P.s * P.v ^ 2 →
        let e₀ := P.m.factorization q₀
        let r₀ := 2 * e₀ + 1
        let g := eulerGeneratorCofactor P q₀
        let K' := nonGeneratorExcess P q₀
        q₀ % 3 = 1 ∧ 2 ≤ e₀ ∧ e₀ ≠ 4 ∧ r₀.Prime ∧
        (∃ m : ℕ, Even m ∧ 4 ≤ m ∧ g = m * q₀ - 1 ∧
          g ∣ ∑ i ∈ Finset.range r₀, m ^ i ∧
          (∃ h' : ℕ, 0 < h' ∧ P.s * P.v ^ 2 = q₀ * h' ∧ ¬ q₀ ∣ h' ∧
            q₀ ^ (2 * e₀) + (m * (q₀ - 1) - 1) = 2 * (q₀ - 1) * g * h' ∧
            Nat.Coprime (q₀ ^ (2 * e₀)) (m * (q₀ - 1) - 1))) ∧
        3 * K' ^ 2 < q₀) ∧
      (let e₀ := P.m.factorization q₀
       let r₀ := 2 * e₀ + 1
       let M₂ := ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
         r ^ (P.m.factorization r)
       (σ 1 (M₂ ^ 2)).factorization q₀ ≤ 4 ∧
       ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) ∧
       ((q₀ = 3 ∧ IsOneRestrained n ∧ nonGeneratorExcess P 3 = 1 ∧ 6 ≤ e₀ ∧ r₀.Prime ∧
           eulerGeneratorCofactor P 3 = 1 ∧ 2 * P.p = 3 ^ r₀ - 1 ∧
           4 * (P.s * P.v ^ 2) = 3 ^ r₀ + 1) ∨
         (q₀ % 3 = 1 ∧
           (¬ (q₀ ∣ P.s * P.v ^ 2) ∨
             (2 ≤ e₀ ∧ e₀ ≠ 4 ∧ r₀.Prime ∧ 3 * (nonGeneratorExcess P q₀) ^ 2 < q₀))) ∨
         (q₀ % 3 = 2 ∧ e₀ = 1 ∧ ¬ (q₀ ∣ P.s * P.v ^ 2)))))) ∧
  (∀ {r₀ : ℕ}, r₀.Prime → 5 ≤ r₀ →
    Squarefree ((∑ i ∈ Finset.range r₀, (Polynomial.X : Polynomial ℚ) ^ i) + 1)) ∧
  (∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
    let S₁ := P.m.primeFactors.filter (fun q ↦ P.m.factorization q = 1 ∧ P.p ∣ q ^ 2 + q + 1)
    let v_fn := fun q ↦ (q ^ 2 + q + 1).factorization P.p
    let Vpos := (S₁.image v_fn).filter (fun v ↦ 1 ≤ v)
    let r := fun v : ℕ ↦ (S₁.filter (fun q ↦ v_fn q = v)).card
    4 ^ S₁.card * (∏ v ∈ Vpos, ((r v - 2) / 2).factorial ^ 4) *
        P.p ^ (2 * ∑ v ∈ Vpos, v * r v) <
      16 ^ Vpos.card * P.m ^ 2 * P.p ^ (2 * ∑ v ∈ Vpos, v))

/-- **Front O6 (Pure-`ℕ` Lock B/C Vieta & Cyclotomic Jumps, Vojta-Box Characterizations &
Six Baker Prime-Product Certificates)**. -/
@[expose] def SolsticeUncondLockBCBakerCertStmt : Prop :=
  (∀ {p q : ℕ}, 1 ≤ p → 1 ≤ q → Nat.Coprime p q → p ∣ q ^ 2 + q + 1 →
    (q ∣ p ^ 2 + p + 1 →
      p ^ 2 + q ^ 2 + p + q + 1 = 5 * p * q ∧
      (2 ≤ p → q < 5 * p) ∧ (2 ≤ q → p < 5 * q)) ∧
    (q ∣ p ^ 2 - p + 1 →
      p ^ 2 + q ^ 2 - p + q + 1 = 3 * p * q ∧
      (2 ≤ p → q < 3 * p) ∧ (2 ≤ q → p < 3 * q))) ∧
  (∀ {p q₁ q₂ : ℕ}, p.Prime → q₁.Prime → q₂.Prime →
    Odd p → Odd q₁ → Odd q₂ → q₁ ≠ q₂ → p ≠ q₁ → p ≠ q₂ →
    (orderOf (q₁ : ZMod p) = 5 → orderOf (q₂ : ZMod p) = 5 → p ^ 3 < 2 * (q₁ * q₂) ^ 4) ∧
    (orderOf (q₁ : ZMod p) = 7 → orderOf (q₂ : ZMod p) = 7 → p ^ 3 < 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3) ∧
    (orderOf (q₁ : ZMod p) = 9 → orderOf (q₂ : ZMod p) = 9 → p ^ 9 < 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8)) ∧
  ((∀ η : ℝ, InVojtaBox η 18 0 18 ↔ η ≤ 1 / 9) ∧
    (∀ η : ℝ, InVojtaBox η 18 0 19 ↔ η ≤ 1 / 18) ∧
    InVojtaBox (1 / 12 : ℝ) 18 0 18 ∧
    ¬ InVojtaBox (1 / 8 : ℝ) 18 0 18 ∧
    ¬ InVojtaBox (1 / 12 : ℝ) 18 0 19 ∧
    InVojtaBox (1 / 18 : ℝ) 18 0 19) ∧
  (∀ {q₀ q_b q₃ u a₀ b : ℕ}, q₀.Prime → q_b.Prime → q₃.Prime →
    Odd q₀ → q₀ < q_b → q_b < q₃ → 1 ≤ a₀ → (b = 1 ∨ b = 2) →
    q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃ → q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b ^ b → False) ∧
  (∀ {q₀ q₂ k : ℕ}, 5 ≤ q₀ → 3 ≤ q₂ → 1 ≤ k → q₀ ^ 2 - q₀ - 1 = q₂ ^ (2 * k) → False) ∧
  (bakerPrimeProdFactor (1 / 2) (1 / 2) ≤ 2 ∧
    bakerPrimeProdFactor (1 / 3) (1 / 2) ≤ 6 ∧
    bakerPrimeProdFactor (1 / 3) (1 / 3) ≤ 33 ∧
    bakerPrimeProdFactor (1 / 6) (1 / 2) ≤ 811 ∧
    bakerPrimeProdFactor (1 / 6) (2 / 5) ≤ 85000 ∧
    bakerPrimeProdFactor (1 / 6) (1 / 4) ≤ 31 * (10 : ℝ) ^ 26)

/-- **[Part O — Solstice Attack Unconditional Master Synthesis (`0 abc`, `0 JRB`, `0 Baker`, `0 GRH`)]**:
Consolidates every new 100% unconditional theorem proved across all 8 pure-Mathlib `v4.37.0`
Solstice Attack modules (`SolsticeUncondRadical37Stmt` through `SolsticeUncondLockBCBakerCertStmt`). -/
theorem odd_perfect_solstice_unconditional_master :
    SolsticeUncondRadical37Stmt ∧
    SolsticeUncondDengStmt ∧
    SolsticeUncondTopPrimeStmt ∧
    SolsticeUncondOneRestrainedStmt ∧
    SolsticeUncondTierCCrushStmt ∧
    SolsticeUncondLockBCBakerCertStmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨odd_perfect_radical_pow_62_lt_pow_37,
      perfect_radical_pow_62_lt_pow_37_of_gt_8128,
      perfect_radical_pow_62_lt_two_pow_65_mul_pow_37,
      fun n hodd hperf ↦ (odd_perfect_radical_37_62_unconditional_domination_and_ochem_rao n hodd hperf).1,
      fun n k hodd hperf ↦
        ⟨(odd_perfect_top_k_and_top_four_prod_pow_62_lt n k hodd hperf).1,
         (odd_perfect_top_k_and_top_four_prod_pow_62_lt n k hodd hperf).2.1⟩,
      odd_perfect_radical_deficit_25_62_and_tier_C_pinch,
      odd_perfect_radical_deng_sub_half_omega_record⟩
  · exact ⟨fun hodd hperf hp hq hpq ha he hMp hMq hneq ↦
        deng_two_component_estimate hodd hperf hp hq hpq ha he hMp hMq hneq,
      fun n hodd hperf ↦
        ⟨(deng_five_sixths_sharp_bound hodd hperf).1,
         (deng_five_sixths_sharp_bound hodd hperf).2.1,
         (deng_five_sixths_sharp_bound hodd hperf).2.2,
         (taylor_seven_eighths_and_nielsen_of_deng hodd hperf).1,
         (taylor_seven_eighths_and_nielsen_of_deng hodd hperf).2⟩,
      deng_five_sixths_omega_amplifications.1,
      deng_five_sixths_omega_amplifications.2.1,
      deng_five_sixths_omega_amplifications.2.2.2.2.1,
      deng_five_sixths_omega_amplifications.2.2.2.2.2⟩
  · exact ⟨fun hodd hperf P hα1 hq he1 hp_dvd ↦ by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
          alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths hodd hperf P hα1 hq he1 hp_dvd
        exact ⟨fun hlt ↦ parity_elimination_q_sq_lt_54_t_pow_four hodd hperf P hα1 hq he1 hp_dvd hlt,
          h1, h2, h3, h4, h5, h6⟩,
      odd_perfect_second_prime_pow_eleven_lt,
      fun hodd hperf P hα1 hq₀ he2 hp_dvd ↦
        alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hq₀ he2 hp_dvd⟩
  · exact ⟨fun hodd hperf h1r P hα1 ↦
        ⟨one_restrained_alpha_one_euler_prime_lt_m hodd hperf h1r P hα1,
         one_restrained_dris_narrow_band_impossible_unconditional hodd hperf h1r P hα1⟩,
      not_five_dvd_sigma_three_pow_even,
      fun hodd hperf h1r P hα1 hv3 hp757 ↦
        one_restrained_v3_eight_p_757_impossible_unconditional hodd hperf h1r P hα1 hv3 hp757,
      fun hodd hperf h1r P hp_dvd ↦
        ⟨fun hcomp ↦
          one_restrained_q0_three_tier_C_of_composite_sigma_unconditional hodd hperf h1r P hp_dvd hcomp,
         fun hfail ↦
          one_restrained_q0_three_tier_C_failure_repunit_anatomy hodd hperf h1r P hp_dvd hfail⟩,
      fun hodd hperf h1r P hm_lt hp_dvd ↦
        one_restrained_lock_b_three_in_Sp_e3_bound_unconditional hodd hperf h1r P hm_lt hp_dvd,
      fun hodd hperf h1r P ↦
        one_restrained_alpha_five_coprime_splitting_and_lock_b_v_lb hodd hperf h1r P,
      one_restrained_bounded_v3_alpha_explicit_nielsen_and_oz_omega_21.1,
      one_restrained_bounded_v3_alpha_explicit_nielsen_and_oz_omega_21.2,
      one_restrained_lock_b_three_in_Sp_fixed_alpha_finite_unconditional⟩
  · exact ⟨fun hodd hperf P hα1 hq₀ hp_dvd ↦
        ⟨fun hmod2 he0 ↦
          tier_C_q0_mod3_eq2_e0_ge_two_unconditional hodd hperf P hα1 hq₀ hp_dvd hmod2 he0,
         fun he1 ↦
          tier_C_e0_one_not_q0_dvd_h_unconditional hodd hperf P hα1 hq₀ he1 (by simpa only [he1] using hp_dvd),
         fun htierC ↦
          ⟨fun ha1 ↦
            tier_C_a_eq_one_full_anatomy_unconditional hodd hperf P hα1 htierC hq₀ hp_dvd ha1,
           tier_C_crushed_corridor_unconditional_synthesis hodd hperf P hα1 htierC hq₀ hp_dvd⟩⟩,
      fun hr₀ h5 ↦ phi_odd_prime_add_one_squarefree_rat hr₀ h5,
      fun hodd hperf P ↦ odd_perfect_multi_layer_lockB_factorial_root_obstruction hodd hperf P⟩
  · exact ⟨fun hp hq hcop hdvd ↦ reciprocal_phi3_vieta_jumping_pure_nat hp hq hcop hdvd,
      fun hp hq₁ hq₂ hop ho₁ ho₂ hne hp1 hp2 ↦
        cyclotomic_order_d_pair_jumps_pure_nat hp hq₁ hq₂ hop ho₁ ho₂ hne hp1 hp2,
      conics_C3_C5_exact_vojta_excess_and_not_in_box,
      fun hq₀ hqb hq₃ ho h1 h2 ha hb he1 he2 ↦
        lock_c_sector2_eb1_e31_mutual_phi3_impossible_pure_nat hq₀ hqb hq₃ ho h1 h2 ha hb he1 he2,
      fun hq₀ hq₂ hk heq ↦
        lock_c_e0_three_qmax_q0_dvd_v_even_pow_impossible_unconditional hq₀ hq₂ hk heq,
      ⟨baker_prime_prod_half_half_cert, baker_prime_prod_third_half_cert,
       baker_prime_prod_third_third_cert, baker_prime_prod_sixth_half_cert,
       baker_prime_prod_sixth_twofifths_cert, baker_prime_prod_sixth_quarter_cert⟩⟩

/-! ### Part P — Solstice Attack Conditional Master Synthesis (`@[expose]` Fronts P1–P6) -/

/-- **Front P1 (0-`Poly` `EffectiveABC`: Global Top-Prime, General Granville, Lock C Total Closure,
Lock B `|S_p| ∈ {4, 5}` & `1`-Restrained Crown Jewel)**. -/
@[expose] def SolsticeCondEffectiveABCStmt : Prop :=
  ∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
    ((∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 25 + δ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((33 : ℝ) / 103)) ∧
      (∀ G₀ : ℕ, 1 ≤ G₀ → ∀ δ : ℝ, 0 < δ →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) ∨
          (∃ P : OddPerfectParams n,
            nthLargestPrimeFactor n 1 = P.p ∧ P.α = 1 ∧
            ∀ q₀ ∈ P.m.primeFactors,
              P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
              P.m.factorization q₀ = 2 ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧
              (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧
              ((P.p + 1) / 2).factorization q₀ = 0 ∧
              G₀ < (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p ∧
              ((q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p) ^ 8 < P.p)) ∧
      (∀ G₀ : ℕ, 1 ≤ G₀ →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 29) ∨
          (∃ P : OddPerfectParams n,
            nthLargestPrimeFactor n 1 = P.p ∧ P.α = 1 ∧
            ∀ q₀ ∈ P.m.primeFactors,
              P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
              P.m.factorization q₀ = 2 ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧
              (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧
              ((P.p + 1) / 2).factorization q₀ = 0 ∧
              G₀ < (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p ∧
              ((q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p) ^ 9 < P.p)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
        ((nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 : ℕ) : ℝ) ≤
          C * (n : ℝ) ^ ((8 : ℝ) / 17))) ∧
    ((∀ e g : ℕ, 1 ≤ e → 1 ≤ g → ∀ δ : ℝ, 0 < δ →
        ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 3 ≤ q →
          (q : ℝ) ^ (2 * (e : ℝ) - δ) <
            C * (radical ((q - 1) * ((∑ i ∈ Finset.range (2 * e + 1), q ^ i) + g)) : ℝ) ∧
          (q : ℝ) ^ (2 * (e : ℝ) - 1 - δ) <
            C * (radical ((∑ i ∈ Finset.range (2 * e + 1), q ^ i) + g) : ℝ)) ∧
      (∀ R K_d M : ℕ, ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3G1 R K_d M n P q₀ → omega P.index = 3 → n < B) ∧
      (∀ R K_d M G₀ : ℕ, ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3GGt1 R K_d M n P q₀ → omega P.index = 3 →
          eulerGeneratorCofactor P q₀ ≤ G₀ → n < B) ∧
      (∀ e G₀ : ℕ, 2 ≤ e → 1 ≤ G₀ → ∀ δ : ℝ, 0 < δ →
        ∃ A : ℝ, 0 < A ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n →
          ∀ (P : OddPerfectParams n), P.α = 1 →
          q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e →
          P.p ∣ σ 1 (q₀ ^ (2 * e)) → eulerGeneratorCofactor P q₀ ≤ G₀ →
          (radical n : ℝ) ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ) ∧
          (P.p : ℝ) ≤ A * (n : ℝ) ^ ((e : ℝ) / (4 * (e : ℝ) - 1) + δ))) ∧
    ((∀ {a b R S n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        ResLockBAlpha5 a b R S n P → (eulerPreimages P).card = 4 →
        (n : ℝ) < K (1 / 96) ^ 209) ∧
      (∀ {a b R S n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        ResLockBAlpha5 a b R S n P → K (1 / 96) ^ 692 ≤ (n : ℝ) →
        (eulerPreimages P).card = 5 ∧
        (∃ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q) ∧
        1 ≤ (eulerPreimagesSqfreeS P).card ∧ (eulerPreimagesSqfreeS P).card ≤ 3 ∧
        (eulerPreimagesPureU P).card ≤ 1) ∧
      (∀ {a b R S n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        ResLockBAlphaGe17 a b R S n P →
        let r := (P.α + 1) / 6
        let Q := P.p ^ r
        ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v →
          (q ∣ Q ^ 2 + Q + 1 → (q ^ 2 + q + 1).factorization P.p ≤ r) ∧
          (q ∣ Q ^ 2 - Q + 1 →
            (q ^ 2 + q + 1).factorization P.p ≤ r - 1 ∨
            (P.p : ℝ) ^ 7 < 2 ^ 26 * K (1 / 12) ^ 24)) ∧
      (∀ a b R S : ℕ,
        (∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
          ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P →
          441 * n ^ 6 < 2 ^ (5 * 4 ^ 101) ∨ (n : ℝ) < K (1 / 96) ^ 692) ∧
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧
          ∃ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P}.Finite ∧
        (K (1 / 96) ≤ (10 : ℝ) ^ 726878612 →
          ∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
            23 * 10 ^ 9 ≤ n.factorization 3 →
            ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P → False)))

/-- **Front P2 (Wall-1 Global `no_odd_perfect` Reductions & Smoothness-Safe Uniform `JRB` `37/62`)**. -/
@[expose] def SolsticeCondWall1Stmt : Prop :=
  (∀ {η C₀ : ℝ}, 0 < η → η < 25 / 99 →
    SelfContainedOddProductABCStmt η C₀ →
    (∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ ((25 - 99 * η) / 62 : ℝ) < C₀) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite) ∧
  (∀ {C₀ : ℝ}, SelfContainedOddProductABCStmt (1 / 10) C₀ →
    (∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ 151 < C₀ ^ 620) ∧
    (C₀ ≤ (10 : ℝ) ^ 535 → OchemRaoUpdatedLowerBoundStmt →
      ∀ n : ℕ, Odd n → Nat.Perfect n → False) ∧
    (C₀ ≤ (10 : ℝ) ^ 122504838709 →
      ∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
        23 * 10 ^ 9 ≤ n.factorization 3 → False)) ∧
  (∀ {C₁ ε : ℝ}, SmoothnessSafeUniformJRBStmt C₁ ε →
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      Real.log (n : ℝ) < (620 / 151 : ℝ) * C₁ * (omega n : ℝ) ^ (2 + ε))

/-- **Front P3 (`JointRadicalBound` & `MinimalVojtaBelyiDim2Stmt` Closures)**. -/
@[expose] def SolsticeCondJRBVojtaStmt : Prop :=
  (JointRadicalBoundStmt →
    (∀ E₀ W : ℕ, 1 ≤ E₀ → 1 ≤ W →
      ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (N₀ : ℕ),
        (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
        ∀ (n : ℕ), Odd n → Nat.Perfect n → N₀ < n → ∀ (P : OddPerfectParams n),
          n ≤ (radical n) ^ 2 →
          (∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            P.m.factorization q₀ ≤ E₀) →
          (W < omega n ∧
            ((13 * (W : ℝ)) / 38 - 3 < (bigOmega (P.m / radical P.m) : ℝ)) ∧
            ∃ q₀ ∈ P.m.primeFactors,
              P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
              (3 : ℝ) ^ ((13 * (W : ℝ)) / 38 - (E₀ : ℝ) - 2) < (nonGeneratorExcess P q₀ : ℝ) ∧
              (nonGeneratorExcess P q₀ : ℝ) < (q₀ : ℝ) ∧
              (3 : ℝ) ^ ((13 * (W : ℝ)) / 19 - 2 * (E₀ : ℝ) - 4) < (P.p : ℝ)) ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0) ∧
    (∀ A : ℕ,
      ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B : ℕ),
        (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧
          ∃ P : OddPerfectParams n, P.α = A ∧ P.m < P.p ^ P.α ∧
            ¬ (∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
              ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
                (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
                MvPolynomial.aeval
                  (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                    (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                  (Poly r) = 0)}.Finite ∧
        ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n →
          ∀ (P : OddPerfectParams n), P.α = A → P.m < P.p ^ P.α →
            n < B ∨
            ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
              ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
                (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
                MvPolynomial.aeval
                  (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                    (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                  (Poly r) = 0)) ∧
  (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K → MinimalVojtaBelyiDim2Stmt →
    ∀ R K_d M : ℕ,
      ∃ (B : ℕ) (curves : Finset (MvPolynomial (Fin 2) ℚ)),
        (∀ F ∈ curves, F ≠ 0) ∧
        ∀ (n : ℕ), Odd n → Nat.Perfect n →
          ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3GGt1 R K_d M n P q₀ →
          omega P.index = 3 → P.m.factorization q₀ = 3 →
          (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
          B ≤ n →
          ∃ (a b c : Fin 2 → ℕ), ∃ F ∈ curves,
            (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) ∧
            MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) F = 0)

/-- **Front P4 (Zero-`abc` Literature-Only Amplifications & Kills: Ochem–Rao, Nielsen, Ochem–Zelinsky)**. -/
@[expose] def SolsticeCondZeroAbcLitStmt : Prop :=
  (OchemRaoUpdatedLowerBoundStmt → ∀ n : ℕ, Odd n → Nat.Perfect n →
    10 ^ 70 * (radical n) ^ 72 < n ^ 43 ∧
    10 ^ 141 * (radical n) ^ 82 < n ^ 49 ∧
    10 ^ 212 * (radical n) ^ 92 < n ^ 55 ∧
    10 ^ 425 * (radical n) ^ 122 < n ^ 73 ∧
    10 ^ 567 * (radical n) ^ 18 < n ^ 11 ∧
    10 ^ 532 * (radical n) ^ 13 < n ^ 8 ∧
    10 ^ 496 * (radical n) ^ 8 < n ^ 5) ∧
  (OchemRaoLowerBoundStmt → ∀ n : ℕ, Odd n → Nat.Perfect n → 7 ≤ omega n) ∧
  (NielsenOmegaGeTenStmt → ∀ n : ℕ, Odd n → Nat.Perfect n →
    692835 ^ 62 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
      nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 62 < n ^ 37) ∧
  (OchemRaoUpdatedLowerBoundStmt → ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n →
    ∀ P : OddPerfectParams n, P.α = 1 → n ≤ (radical n) ^ 2 →
    q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
    P.p ∣ σ 1 (q₀ ^ 4) → q₀ ∣ P.s * P.v ^ 2 →
    3 ^ 80 < q₀ ∧ 10 ^ 102 < P.p) ∧
  (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
    P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
    let e₀ := P.m.factorization q₀
    (OchemRao2014RadicalEulerPrimeStmt → n < (radical n) ^ 2 →
      ((q₀ = 3 ∧ e₀ ≤ 62) ∨ (q₀ = 5 ∧ e₀ ≤ 42) ∨ (q₀ = 7 ∧ e₀ ≤ 35) ∨
       (e₀ = 2 ∧ q₀ ≤ 265 * 10 ^ 12) ∨ (e₀ = 3 ∧ q₀ ≤ 887 * 10 ^ 7)) → False) ∧
    (OchemRaoUpdatedLowerBoundStmt → ¬ 3 ∣ n → ¬ 5 ∣ n → n ≤ (radical n) ^ 2 →
      (2 ≤ e₀ → e₀ ≤ 27 → 186 * 10 ^ 89 < P.p) ∧
      (3 ≤ e₀ → e₀ ≤ 26 → 676 * 10 ^ 129 < P.p))) ∧
  (∀ {n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n →
    23 * 10 ^ 9 ≤ n.factorization 3 → ∀ P : OddPerfectParams n,
    P.α ≤ 21 → P.m < P.p ^ P.α → ¬ (P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))))

/-- **Front P5 (Voie 5 Nuclear `BakerExplicitABC` & `EffectiveABC` Direct Impossibilities)**. -/
@[expose] def SolsticeCondVoie5NuclearStmt : Prop :=
  (∀ {C : ℝ}, 0 < C → C ≤ 100 →
    (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
    ∀ {n : ℕ}, Odd n → Nat.Perfect n →
    (∃ r ∈ n.primeFactors, 10 ^ 62 < r ^ (n.factorization r)) →
    ∀ P : OddPerfectParams n, P.α = 1 → P.m < P.p → False) ∧
  (∀ {C : ℝ}, 0 < C → C ≤ 6 / 5 →
    (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
    OchemRaoUpdatedLowerBoundStmt →
    ∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 → P.p < P.m →
    let W := omega n
    let k_d := omega P.index
    let R₀ := radical P.index
    ((W ≤ 10 ∧ k_d = 2 ∧ R₀ ≤ 100) ∨
     (W ≤ 10 ∧ k_d = 3 ∧ R₀ ≤ 1000) ∨
     (W ≤ 13 ∧ k_d = 12 ∧ R₀ ≤ 10 ^ 16 ∧ P.m.primeFactors ⊆ P.index.primeFactors) ∨
     ((∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ ¬ (q₀ ∣ P.s * P.v ^ 2)) ∧
      ((W ≤ 10 ∧ k_d = 2 ∧ R₀ ≤ 10 ^ 5) ∨ (W ≤ 10 ∧ k_d = 3 ∧ R₀ ≤ 10 ^ 6) ∨
       (W ≤ 10 ∧ k_d = 4 ∧ R₀ ≤ 10 ^ 7) ∨ (W ≤ 11 ∧ k_d = 4 ∧ R₀ ≤ 10 ^ 5) ∨
       (W ≤ 12 ∧ k_d = 3 ∧ R₀ ≤ 500) ∨ (W ≤ 13 ∧ k_d = 2 ∧ R₀ ≤ 85) ∨
       (W ≤ 15 ∧ k_d = 14 ∧ R₀ ≤ 10 ^ 20 ∧ P.m.primeFactors ⊆ P.index.primeFactors)))) → False) ∧
  (∀ {C : ℝ}, 0 < C →
    (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
    OchemRaoUpdatedLowerBoundStmt →
    ∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
    ((P.α = 9 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 51) ∨ (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 37) ∨
       (C ≤ 10 ^ 7 ∧ P.s ^ 2 ≤ P.p))) ∨
     (P.α = 13 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 116) ∨ (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 102) ∨
       (C ≤ 10 ^ 2 ∧ P.s ≤ P.p ^ 2) ∨ (C ≤ 10 ^ 42 ∧ P.s ≤ P.p))) ∨
     (P.α = 17 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 150) ∨ (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 136) ∨
       (C ≤ 10 ^ 15 ∧ P.s ≤ P.p ^ 3)))) → False) ∧
  (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K → OchemRaoUpdatedLowerBoundStmt →
    (∀ {a b R S n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlpha5 a b R S n P → (eulerPreimages P).card = 4 →
      K (1 / 96) ≤ 10 ^ 10 → False) ∧
    (∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 5 → P.m < P.p ^ 5 →
      ((K (1 / 48) ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 219) ∨
       (K (1 / 24) ≤ 10 ^ 20 ∧ P.s ≤ 10 ^ 147) ∨
       (K (1 / 24) ≤ 10 ^ 50 ∧ P.s ≤ 10 ^ 61) ∨
       (K (1 / 12) ≤ 10 ^ 20 ∧ P.s ≤ 10 ^ 68) ∨
       (K (1 / 24) ≤ 10 ^ 20 ∧ P.s ≤ P.p) ∨
       (K (1 / 48) ≤ 10 ^ 34 ∧ P.s ≤ P.p) ∨
       (K (1 / 48) ≤ 10 ^ 22 ∧ P.s ^ 4 ≤ P.p ^ 5)) → False) ∧
    (∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      5 ≤ P.α → P.m < P.p ^ P.α → P.p % 3 = 2 →
      ((17 ≤ P.α ∧ (K (1 / 6) ≤ 10 ^ 34 ∨ K (1 / 12) ≤ 10 ^ 87 ∨ K (1 / 24) ≤ 10 ^ 113)) ∨
       (13 ≤ P.α ∧ (K (1 / 6) ≤ 10 ^ 16 ∨ K (1 / 24) ≤ 10 ^ 99)) ∨
       (9 ≤ P.α ∧ (K (1 / 12) ≤ 10 ^ 42 ∨ K (1 / 24) ≤ 10 ^ 72)) ∨
       (K (1 / 48) ≤ 10 ^ 19 ∨ K (1 / 192) ≤ 10 ^ 32)) → False)) ∧
  (OchemRaoUpdatedLowerBoundStmt → ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ¬ 3 ∣ n →
    ∀ P : OddPerfectParams n, P.α = 1 → n ≤ (radical n) ^ 2 →
    q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
    let e₀ := P.m.factorization q₀
    (∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      ((17 ≤ e₀ ∧ C ≤ 480) ∨ (18 ≤ e₀ ∧ C ≤ 10 ^ 11) ∨ (20 ≤ e₀ ∧ C ≤ 10 ^ 27) ∨
       (23 ≤ e₀ ∧ C ≤ 10 ^ 45) ∨ (29 ≤ e₀ ∧ C ≤ 10 ^ 71) ∨
       (15 ≤ e₀ ∧ C ≤ 3) ∨ (16 ≤ e₀ ∧ C ≤ 10 ^ 11) ∨ (18 ≤ e₀ ∧ C ≤ 10 ^ 29) ∨
       (C ≤ 6 / 5 ∧ ((30 ≤ e₀ ∧ omega n ≤ 14) ∨ (35 ≤ e₀ ∧ omega n ≤ 29) ∨
         (40 ≤ e₀ ∧ omega n ≤ 40) ∨ (60 ≤ e₀ ∧ omega n ≤ 66) ∨
         (100 ≤ e₀ ∧ omega n ≤ 87)))) → False) ∧
    (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
      ((6 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 24) ∨ (7 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 64) ∨
       (8 ≤ e₀ ∧ (K (1 / 6) ≤ 10 ^ 26 ∨ K (1 / 24) ≤ 10 ^ 94)) ∨
       (9 ≤ e₀ ∧ K (1 / 6) ≤ 10 ^ 53) ∨ (12 ≤ e₀ ∧ K (1 / 3) ≤ 10 ^ 27) ∨
       (15 ≤ e₀ ∧ K (1 / 3) ≤ 10 ^ 67) ∨ (18 ≤ e₀ ∧ K (1 / 2) ≤ 10 ^ 18)) → False)) ∧
  (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
    P.α = 1 → P.s = 1 → q₀ ∈ P.m.primeFactors → P.p = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
    let e₀ := P.m.factorization q₀
    (OchemRao2014RadicalEulerPrimeStmt → n < (radical n) ^ 2 →
      (∀ C : ℝ, 0 < C →
        (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
        ((16 ≤ e₀ ∧ C ≤ 12) ∨ (26 ≤ e₀ ∧ C ≤ 4000) ∨ (40 ≤ e₀ ∧ C ≤ 10 ^ 5)) → False) ∧
      (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
        ((6 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 18) ∨ (10 ≤ e₀ ∧ K (1 / 6) ≤ 10 ^ 17)) → False)) ∧
    (¬ 3 ∣ n → n ≤ (radical n) ^ 2 → OchemRaoUpdatedLowerBoundStmt →
      (∀ C : ℝ, 0 < C →
        (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
        ((8 ≤ e₀ ∧ C ≤ 10 ^ 12) ∨ (9 ≤ e₀ ∧ C ≤ 10 ^ 28) ∨
         (11 ≤ e₀ ∧ C ≤ 10 ^ 52) ∨ (7 ≤ e₀ ∧ C ≤ 10 ^ 9)) → False) ∧
      (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
        ((3 ≤ e₀ ∧ (K (1 / 24) ≤ 10 ^ 63 ∨ K (1 / 12) ≤ 10 ^ 42)) ∨
         (4 ≤ e₀ ∧ K (1 / 6) ≤ 10 ^ 57)) → False))) ∧
  (OchemRaoUpdatedLowerBoundStmt → ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n →
    ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
    P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
    let e₀ := P.m.factorization q₀
    let P₁ := nthLargestPrimeFactor n 1
    (∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      ((10 ≤ e₀ ∧ n ^ 33 ≤ P₁ ^ 100 ∧ C ≤ 10 ^ 29) ∨
       (15 ≤ e₀ ∧ n ^ 8 ≤ P₁ ^ 25 ∧ C ≤ 10 ^ 19) ∨
       (q₀ ≤ 10 ^ 28 ∧ n ^ 8 ≤ P₁ ^ 25 ∧ C ≤ 6 / 5) ∨
       (q₀ = 7 ∧ ((n ^ 8 ≤ P₁ ^ 25 ∧ C ≤ 10 ^ 98) ∨
                  (n ^ 31 ≤ P₁ ^ 100 ∧ C ≤ 10 ^ 43) ∨
                  (n ^ 3 ≤ P₁ ^ 10 ∧ C ≤ 10 ^ 5))) ∨
       (q₀ ≤ 380 ∧ n ^ 3 ≤ P₁ ^ 10 ∧ C ≤ 6 / 5) ∨
       (q₀ % 3 = 2 ∧ ((4 ≤ e₀ ∧ n ^ 8 ≤ P.p ^ 25 ∧ C ≤ 10 ^ 38) ∨
                      (7 ≤ e₀ ∧ n ^ 3 ≤ P.p ^ 10 ∧ C ≤ 10 ^ 73)))) → False) ∧
    (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
      ((3 ≤ e₀ ∧ n ^ 33 ≤ P₁ ^ 100 ∧ K (1 / 20) ≤ 10 ^ 42) ∨
       (4 ≤ e₀ ∧ n ^ 8 ≤ P₁ ^ 25 ∧ K (1 / 20) ≤ 10 ^ 54)) → False)) ∧
  ((∀ {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ}, ExplicitGRHSuperNortonBridgeStmt P_grh →
     ∀ {c C A D β : ℝ}, 0 < c → 0 < C → 0 < A → 0 < D → β < 2 →
     ∀ (M : ℕ), 1 ≤ M → ExplicitGRHThetaAPStmt c →
     (∀ ε : ℝ, 0 < ε → ∀ a b c' : ℕ, 0 < a → 0 < b → a + b = c' → Nat.Coprime a b →
       (c' : ℝ) < C * ε ^ (-(omega (a * b * c') : ℤ)) * (radical (a * b * c') : ℝ) ^ (1 + ε)) →
     ∀ {n : ℕ}, Odd n → Nat.Perfect n →
     max (⌊2 * C⌋₊ + 1) (P_grh c (⌈D * (M : ℝ)⌉₊ + 2) β A) ≤ n.minFac →
     (omega n : ℝ) ≤ (n.minFac : ℝ) ^ A →
     (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D →
     ((n.primeFactors.filter fun q ↦
       M < omega (σ 1 (q ^ (n.factorization q)))).card : ℝ) ≤ (n.minFac : ℝ) ^ β → False) ∧
    (SuperNortonHighExpCountStmt → ∀ {C_ω D : ℝ}, 0 < C_ω → 0 < D →
      ∃ P₀ : ℕ, ∀ {n : ℕ}, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        (omega n : ℝ) ≤ C_ω * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D →
        n ≤ (radical n) ^ 2 → False))

/-- **Front P6 (`1`-Restrained + Ochem–Zelinsky Direct Impossibilities under `EffectiveABC` & Baker)**. -/
@[expose] def SolsticeCondOneRestrainedOZStmt : Prop :=
  (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
    ∀ {a b R S n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n →
    23 * 10 ^ 9 ≤ n.factorization 3 → ∀ P : OddPerfectParams n,
    ResLockBAlpha5 a b R S n P →
    (((∃ q ∈ eulerPreimages P, 3 ≤ eulerPreimageOrderQuot P q) ∧
        (K (1 / 96) ≤ 10 ^ 14845486110 ∨ K (1 / 24) ≤ 10 ^ 9081944444 ∨
         K (1 / 12) ≤ 10 ^ 1397222222)) ∨
      ((eulerPreimages P).card ≤ 3 ∧ K (1 / 96) ≤ 10 ^ 7397058823) ∨
      ((eulerPreimages P).card = 4 ∧
        (∃ q ∈ eulerPreimages P,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∧
          q ∣ P.u ∧ P.m.factorization q = 1) ∧
        K (1 / 96) ≤ 10 ^ 6706666666) ∨
      (5 ≤ 2 * eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
          eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ∧
        K (1 / 96) ≤ 10 ^ 6367088607) ∨
      (K (1 / 96) ≤ 10 ^ 2406698564 ∧
        (eulerPreimages P).card = 4 ∧
        ¬ (∃ q₁ ∈ eulerPreimages P, q₁ ∣ P.u ∧
          (P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) ∧
          ∀ q ∈ (eulerPreimages P).erase q₁, q ∈ eulerPreimagesSqfreeS P))) → False) ∧
  (∀ C : ℝ, 0 < C →
    (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
    ∀ {n : ℕ}, Odd n → Nat.Perfect n → IsOneRestrained n →
    23 * 10 ^ 9 ≤ n.factorization 3 → ∀ P : OddPerfectParams n,
    ((P.α = 5 ∧ P.m < P.p ^ 5 ∧
      ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 7738440644) ∨
       (P.s ≤ 10 ^ 1000 ∧ C ≤ 10 ^ 5029985769) ∨
       (P.s ^ 3 ≤ P.p ∧ C ≤ 10 ^ 5588627953) ∨
       (P.s ^ 5 ≤ P.p ^ 2 ∧ C ≤ 10 ^ 4191405731) ∨
       (P.s ^ 2 ≤ P.p ∧ C ≤ 10 ^ 2095572397) ∨
       (P.s ^ 9 ≤ P.p ^ 5 ∧ C ≤ 10 ^ 931220545))) ∨
     (P.m < P.p ^ P.α ∧ (
       (P.α = 9 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 6209876533) ∨
       (P.α = 13 ∧ P.s ≤ P.p ∧ C ≤ 10 ^ 6448717941) ∨
       (P.α = 17 ∧ P.s ≤ P.p ^ 2 ∧ C ≤ 10 ^ 7397058816) ∨
       (P.α = 21 ∧ P.s ≤ P.p ^ 3 ∧ C ≤ 10 ^ 7984126977) ∨
       (P.α = 41 ∧ P.s ≤ P.p ^ 8 ∧ C ≤ 10 ^ 9201219505) ∨
       (13 ≤ P.α ∧ P.s ≤ 10 ^ (20 * 10 ^ 9) ∧ C ≤ 10 ^ 9) ∨
       (17 ≤ P.α ∧ P.s ≤ 10 ^ (28 * 10 ^ 9) ∧ C ≤ 10 ^ 9))) ∨
     (P.p ∣ σ 1 (3 ^ (n.factorization 3)) ∧ n ≤ (radical n) ^ 2 ∧ (
       (C ≤ 6 / 5 ∧ P.s ≤ 10 ^ (723 * 10 ^ 7)) ∨
       (P.s ≤ 10 ^ 8 ∧ C ≤ 10 ^ (434 * 10 ^ 7)) ∨
       (P.s = 1 ∧ C ≤ 10 ^ (273 * 10 ^ 7))))) → False)

/-- **[Part P — Solstice Attack Conditional Master Synthesis (Explicit Hypotheses, Zero Global Axioms)]**:
Consolidates every new conditional theorem and direct `→ False` impossibility proved across all
8 pure-Mathlib `v4.37.0` Solstice Attack modules (`SolsticeCondEffectiveABCStmt` through
`SolsticeCondOneRestrainedOZStmt`). -/
theorem odd_perfect_solstice_conditional_master :
    SolsticeCondEffectiveABCStmt ∧
    SolsticeCondWall1Stmt ∧
    SolsticeCondJRBVojtaStmt ∧
    SolsticeCondZeroAbcLitStmt ∧
    SolsticeCondVoie5NuclearStmt ∧
    SolsticeCondOneRestrainedOZStmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hABC
    exact ⟨⟨fun δ hδ ↦ odd_perfect_largest_prime_sub_cubic_global_zero_poly K hABC δ hδ,
        odd_perfect_largest_prime_33_103_global_zero_poly K hABC,
        fun G₀ hG₀ δ hδ ↦ top_prime_four_thirteenths_zero_poly_residual_isolation K hABC G₀ hG₀ δ hδ,
        fun G₀ hG₀ ↦ top_prime_nine_twentyninths_zero_poly_residual_isolation K hABC G₀ hG₀,
        odd_perfect_top_two_primes_prod_eight_seventeenths_zero_poly K hABC⟩,
      ⟨fun e g he hg δ hδ ↦ granville_rad_sigma_add_const_of_effective_abc K hABC e g he hg δ hδ,
        fun R K_d M ↦ lock_c_omega_three_g1_total_zero_poly_closure K hABC R K_d M,
        fun R K_d M G₀ ↦ lock_c_omega_three_bounded_g_total_zero_poly_closure K hABC R K_d M G₀,
        fun e G₀ he hG₀ δ hδ ↦
          odd_perfect_h1_fixed_e_bounded_g_radical_and_top_prime_atlas_zero_poly K hABC e G₀ he hG₀ δ hδ⟩,
      ⟨fun hodd hperf P hB hcard4 ↦
          resLockBAlpha5_card4_total_annihilation_zero_poly K hABC hodd hperf P hB hcard4,
        fun hodd hperf P hB hnge ↦
          resLockBAlpha5_card5_collapse_zero_poly K hABC hodd hperf P hB hnge,
        fun hodd hperf P hB ↦
          lock_b_general_alpha_vieta_val_cap_halving K hABC hodd hperf P hB,
        fun a b R S ↦ one_restrained_resLockBAlpha5_total_zero_poly_crown_jewel K hABC a b R S⟩⟩
  · exact odd_perfect_wall1_37_62_general_eta_and_smoothness_safe_upgrade
  · exact ⟨fun hJ ↦
        ⟨fun E₀ W hE₀ hW ↦ jrb_tier_C_bounded_e0_omega_q0_p_explosion hJ E₀ W hE₀ hW,
         fun A ↦ one_restrained_lock_b_fixed_alpha_finite_of_jrb hJ A⟩,
      fun K hABC hMV2 R K_d M ↦
        lock_c_omega_three_e0_three_qmax_dim2_vojta_closure K hABC hMV2 R K_d M⟩
  · exact ⟨fun hORu n hodd hperf ↦
        (odd_perfect_radical_37_62_unconditional_domination_and_ochem_rao n hodd hperf).2 hORu,
      deng_five_sixths_omega_amplifications.2.2.1,
      fun hN n hodd hperf ↦
        (odd_perfect_top_k_and_top_four_prod_pow_62_lt n 4 hodd hperf).2.2 hN,
      fun hORu {_ _} hodd hperf P hα1 htierC hq₀ he2 hp_dvd ha1 ↦
        tier_C_e0_two_a_eq_one_ochem_rao_explosion hORu hodd hperf P hα1 htierC hq₀ he2 hp_dvd ha1,
      fun {_ _} hodd hperf P hα1 hq₀ hp_dvd ↦
        zero_abc_small_q0_e0_and_fifteen_not_dvd_parabolic hodd hperf P hα1 hq₀ hp_dvd,
      fun {_} hodd hperf h1r hOZ P hα21 hm_lt ↦
        one_restrained_lock_b_three_not_in_Sp_of_ochem_zelinsky hodd hperf h1r hOZ P hα21 hm_lt⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun {_} hC hC100 hBaker {_} hodd hperf hPP62 P hα1 hm_lt ↦
        dris_narrow_band_baker_prime_power_62_impossible hC hC100 hBaker hodd hperf hPP62 P hα1 hm_lt
    · exact fun {_} hC hCle hBaker hORu {_} hodd hperf P hα1 hp_lt ↦
        direct_baker_D0_V0_split_all_a_impossible hC hCle hBaker hORu hodd hperf P hα1 hp_lt
    · exact fun {_} hC hBaker hORu {_} hodd hperf P hm_lt ↦
        lock_b_alpha_ge_nine_baker_nuclear_impossible hC hBaker hORu hodd hperf P hm_lt
    · exact fun K hABC hORu ↦
        ⟨fun {_ _ _ _ _} hodd hperf P hB hcard4 hK ↦
          resLockBAlpha5_card4_impossible_of_ochem_rao_zero_poly K hABC hORu hK hodd hperf P hB hcard4,
         fun {_} hodd hperf P hα5 hm_lt ↦
          lock_b_alpha_five_three_factor_miracle_impossible K hABC hORu hodd hperf P hα5 hm_lt,
         fun {_} hodd hperf P hα5 hm_lt hp32 ↦
          lock_b_p_mod3_eq2_parametric_N_impossible K hABC hORu hodd hperf P hα5 hm_lt hp32⟩
    · exact fun hORu {_ _} hodd hperf h3 P hα1 htierC hq₀ hp_dvd ↦
        ⟨fun C hC hBaker hcases ↦ by
          rcases hcases with h1 | h2 | h3' | h4 | h5 | h6 | h7 | h8 | ⟨hC65, hω⟩
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker (Or.inl h1)
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker (Or.inr (Or.inl h2))
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker (Or.inr (Or.inr (Or.inl h3')))
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
          · exact (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
              htierC hq₀ hp_dvd).1 C hC hBaker
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8)))))))
          · exact not_three_dvd_q0_mod3_eq1_direct_baker_omega_le_87_impossible hC hC65 hBaker
              hORu hodd hperf h3 P hα1 htierC hq₀ hp_dvd hω,
         (not_three_dvd_all_q0_tier_C_baker_and_abc_impossible hORu hodd hperf h3 P hα1
           htierC hq₀ hp_dvd).2⟩
    · exact fun {_ _} hodd hperf P hα1 hs1 hq₀ hp_eq ↦
        canonical_s_one_g_one_tier_C_impossible hodd hperf P hα1 hs1 hq₀ hp_eq
    · exact fun hORu {_ _} hodd hperf P hα1 hq₀ hp_dvd ↦
        sub_cubic_top_prime_constant_one_baker_and_abc_impossible hORu hodd hperf P hα1 hq₀ hp_dvd
    · exact erh_baker_spread_degree_and_super_norton_tier_C_impossible
  · exact ⟨fun K hABC {_ _ _ _ _} hodd hperf h1r hOZ P hB hcase ↦
        one_restrained_alpha_five_lock_b_oz_effective_abc_impossible K hABC hodd hperf h1r hOZ P hB hcase,
      fun C hC hBaker {_} hodd hperf h1r hOZ P hcase ↦ by
        rcases hcase with ⟨hα5, hm_lt, h5⟩ | h9 | hrep
        · exact one_restrained_alpha_five_lock_b_oz_baker_closed_form_impossible C hC hBaker
            hodd hperf h1r hOZ P hα5 hm_lt h5
        · exact one_restrained_lock_b_alpha_ge9_and_tier_C_oz_baker_impossible C hC hBaker
            hodd hperf h1r hOZ P (Or.inl h9)
        · exact one_restrained_lock_b_alpha_ge9_and_tier_C_oz_baker_impossible C hC hBaker
            hodd hperf h1r hOZ P (Or.inr hrep)⟩

/-! ### Part Q — Solstice Attack Unified Anti-*Spoof* & Sharpness Filter -/

/-- **[Part Q — Solstice Attack Unified Anti-*Spoof* & Sharpness Filter (`100% ℕ`)]**:
Symbolically certifies on Descartes' odd spoof (`198585576189 = 22021 * 3003^2 = 3^2·7^2·11^2·13^2·19^2·61`,
`F = 22021 * 3003`, `rad = 3480477`, `IsOneRestrained`, `¬ (3^4 ∣ N)`), exact `37/62` even-perfect
sharpness witnesses (`n ∈ {6, 28, 496, 8128, 33550336}`), Deng `5/6` constant sharpness (`21`),
Top-Prime (`4/13`, `2/11`), Lock B Vieta & Lock C repunit witnesses, Wall-1 anti-`IMP-12`
Mersenne/odd-`819` calibration safeguards, and the 210-prime `BPF(1/6, 1/4)` certificate that
every Solstice Attack theorem is non-vacuous and genuinely separates OPNs from spoofs (`IMP-02`). -/
theorem descartesSpoof_solstice_master_filter :
    -- (1) 37/62 Descartes anti-spoof & exact even-perfect sharpness witnesses (6, 28, 496, 8128, 33550336)
    ((let N : ℕ := 198585576189
      let F : ℕ := 22021 * 3003
      ¬ Nat.Perfect N ∧
      10 ^ 66 * N ^ 37 < F ^ 62 ∧ F ^ 62 ≤ 10 ^ 67 * N ^ 37 ∧
      10 ^ 12 * (radical N) ^ 62 < N ^ 37 ∧ N ^ 37 ≤ 10 ^ 13 * (radical N) ^ 62) ∧
      ((Nat.Perfect 6 ∧ 2 ^ 64 * 6 ^ 37 ≤ (radical 6) ^ 62 ∧ (radical 6) ^ 62 < 2 ^ 65 * 6 ^ 37) ∧
       (Nat.Perfect 28 ∧ 28 ^ 37 ≤ (radical 28) ^ 62) ∧
       (Nat.Perfect 496 ∧ 496 ^ 37 ≤ (radical 496) ^ 62) ∧
       (Nat.Perfect 8128 ∧ 8128 ^ 37 ≤ (radical 8128) ^ 62) ∧
       (Nat.Perfect 33550336 ∧ (radical 33550336) ^ 62 < 33550336 ^ 37))) ∧
    -- (2) Deng 5/6, Top-Prime (4/13, 2/11), Lock C & Lock B Vieta spoof/witness certificates
    ((let N : ℕ := 198585576189
      22021 = 19 ^ 2 * 61 ∧
      21 * 512 * 1024 ≤ 15 ^ 6 ∧ 15 ^ 6 < 22 * 512 * 1024 ∧
      441 * N ^ 6 < 2 ^ (5 * 4 ^ 5) ∧
      (nthLargestPrimeFactor N 1) ^ 13 < 6561 * N ^ 4 ∧
      (nthLargestPrimeFactor N 2) ^ 11 < 1000 * N ^ 2) ∧
      (3 ^ 6 + 3 ^ 5 + 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 + 1 = 1094 ∧
       3 ^ 2 + 13 ^ 2 + 3 + 13 + 1 = 5 * 3 * 13 ∧
       3 ^ 2 + 7 ^ 2 - 3 + 7 + 1 = 3 * 3 * 7)) ∧
    -- (3) 1-Restrained spoof separation, Wall-1 anti-IMP-12 Mersenne/819 safeguards & 210-prime Baker BPF cert
    ((let N : ℕ := 198585576189
      IsOneRestrained N ∧ ¬ (3 ^ 4 ∣ N) ∧ σ 1 (3 ^ 8) = 13 * 757 ∧
      (Nat.Prime 73 ∧ 73 % 12 = 1 ∧ 17 % 4 = 1 ∧ 9 ∣ 17 + 1)) ∧
      ((∀ p : ℕ, 3 ≤ p → (2 ^ p - 1).Prime →
          let M : ℕ := 2 ^ p - 1
          ((1 : ℚ) / (M : ℚ) ^ 2) * (1 - 1 / (2 : ℚ) ^ p) ^ 2 - (1 / (2 : ℚ) ^ p) ^ 2 = 0 ∧
          (radical (2 ^ p * M * (M - 1))) ^ 3 < (2 ^ p * M ^ 2) ^ 2) ∧
        (Odd 819 ∧ radical (σ 1 819) ∣ 2 * 819 ∧ 4 ∣ σ 1 819) ∧
        ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
          ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs)) ∧
      (6 ^ 840 < (31 * 10 ^ 26) ^ 4 * (((Finset.Icc 1 1296).filter Nat.Prime).prod id))) :=
  ⟨⟨descartesSpoof_37_62_anti_spoof_filter, perfect_radical_37_62_sharpness_witnesses⟩,
   ⟨⟨descartesSpoof_deng_five_sixths_filter.2.1,
     descartesSpoof_deng_five_sixths_filter.2.2.1,
     descartesSpoof_deng_five_sixths_filter.2.2.2.1,
     descartesSpoof_deng_five_sixths_filter.2.2.2.2,
     descartesSpoof_top_prime_e0_two_filter.2.2.1,
     descartesSpoof_top_prime_e0_two_filter.2.2.2⟩,
    ⟨descartesSpoof_lockC_deep_closure_filter.2.2,
     descartesSpoof_lockB_dris_deep_filter.2.2.1,
     descartesSpoof_lockB_dris_deep_filter.2.2.2⟩⟩,
   ⟨⟨descartesSpoof_one_restrained_kill_filter.2.1,
     descartesSpoof_one_restrained_kill_filter.2.2.1,
     descartesSpoof_one_restrained_kill_filter.2.2.2.2.1,
     descartesSpoof_one_restrained_kill_filter.2.2.2.2.2⟩,
    wall1_anti_imp12_safeguards_and_descartes_filter,
    descartesSpoof_voie5_nuclear_filter.2⟩⟩

end Strategy.Proofs
