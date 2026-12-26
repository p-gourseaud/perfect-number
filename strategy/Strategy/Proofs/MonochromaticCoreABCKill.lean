module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
import Assumptions.Proofs.AcquaahKonyagin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CyclotomicInDegreeBarrier
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.ExplicitMertensNortonAndMod3Quartic
import Strategy.Proofs.PrimePowerCyclotomicConservation
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.UniformAndBoundedExpFiniteness

/-!
# Monochromatic Core Suppression & Local `abc` Two-Thirds Escape Wall

Formalizes the unconditional monochromatic-edge barriers and multi-level `ℓ`-avalanche together
with their couplings to `Assumptions.EffectiveABCConjectureStmt K` alone (ZERO `JRB`, ZERO `Poly`,
ZERO `GRH`, ZERO `sorry`, ZERO `axiom`, ZERO new global `instance`):

1. **Unconditional monochromatic edge kills**:
   - `opn_no_monochromatic_edge_of_not_prime_dvd_succ`
   - `opn_no_monochromatic_edge_of_minFac_gt`
2. **Multi-level `ℓ`-avalanche on `monoHitSet`**:
   - `opn_monochromatic_hit_ell_avalanche_multi_level`
3. **Local `abc` two-thirds exponent wall & monochromatic core cardinality / escape**:
   - `opn_local_exponent_two_thirds_of_abc` (using `Y_ℓ := max ℓ (P₁(σ(ℓ^{v_ℓ(n)})))`)
   - `opn_monochromatic_core_card_and_escape_of_abc`
4. **Abundancy vanishing, Dickson finiteness, and fourth-root sub-`log 2` band**:
   - `opn_monochromatic_upper_half_abundancy_vanish_and_finite_of_abc`
   - `opn_monochromatic_fourth_root_band_sub_log2_of_abc`
5. **Anti-spoof filter**:
   - `monochromatic_core_abc_antispoof_filter` (Descartes & Voight `-127`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-- Monochromatic hit set at exponent `2 * e`: prime factors `r ∣ P.m` with `v_r(n) = 2 * e`
that divide `σ 1 (q ^ (2 * e))` for some `q ∈ P.m.primeFactors`. -/
@[expose] noncomputable def monoHitSet (n e : ℕ) (P : OddPerfectParams n) : Finset ℕ :=
  P.m.primeFactors.filter fun r ↦
    n.factorization r = 2 * e ∧ ∃ q ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * e))

/-! ### Block 1 — Unconditional Monochromatic Edge Barriers & Multi-Level `ℓ`-Avalanche -/

private theorem params_m_sub_n_mc {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    P.m.primeFactors ⊆ n.primeFactors := by
  intro r hr
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, ?_, hperf.2.ne'⟩
  conv_rhs => rw [P.hn_eq]
  exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr) (by decide)) _

private theorem exists_prime_dvd_sigma_of_dvd_sigma_mc {q r L : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hL : 1 ≤ L) (hndvd : ¬ r ∣ L)
    (hdvd : r ∣ σ 1 (q ^ (L - 1))) :
    ∃ ℓ ∈ L.primeFactors, ℓ ∣ r - 1 ∧ ℓ ∣ σ 1 (r ^ (L - 1)) := by
  have hne1 : Nat.gcd (r - 1) L ≠ 1 := fun hgcd ↦
    (Finset.singleton_nonempty q).ne_empty ((cyclotomic_in_degree_max_lower_bound hr hL hndvd
      (S := {q}) (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ⟨hq, hdvd⟩)).1 hgcd)
  obtain ⟨ℓ, hℓp, hℓg⟩ := Nat.exists_prime_and_dvd hne1
  have hℓr : ℓ ∣ r - 1 := hℓg.trans (Nat.gcd_dvd_left _ _)
  have hℓL : ℓ ∣ L := hℓg.trans (Nat.gcd_dvd_right _ _)
  have hr1 : (r : ZMod ℓ) = 1 := by
    have hsub : ((r - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓr
    rw [Nat.cast_sub hr.one_le, Nat.cast_one, sub_eq_zero] at hsub
    exact hsub
  have hσ_dvd : ℓ ∣ σ 1 (r ^ (L - 1)) := by
    rw [sigma_one_prime_pow hr, Nat.sub_add_cancel hL, ← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_sum, Nat.cast_pow, hr1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff L ℓ).mpr hℓL
  exact ⟨ℓ, Nat.mem_primeFactors.mpr ⟨hℓp, hℓL, by omega⟩, hℓr, hσ_dvd⟩

private theorem odd_prime_dvd_n_of_dvd_two_mul_mc {n ℓ : ℕ}
    (hℓp : ℓ.Prime) (hℓ_odd : Odd ℓ) (hdvd : ℓ ∣ 2 * n) : ℓ ∣ n :=
  ((Nat.coprime_primes hℓp Nat.prime_two).mpr fun h ↦ by
    rw [h] at hℓ_odd; exact (Nat.not_odd_iff_even.mpr even_two) hℓ_odd).dvd_of_dvd_mul_left hdvd

private theorem odd_of_mem_primeFactors_odd_mc {L ℓ : ℕ} (hL_odd : Odd L)
    (hℓ : ℓ ∈ L.primeFactors) : Odd ℓ := by
  rcases (Nat.prime_of_mem_primeFactors hℓ).eq_two_or_odd with rfl | hm
  · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hℓ))
      (Nat.not_even_iff_odd.mpr hL_odd)
  · exact Nat.odd_iff.mpr hm

/-- **Monochromatic Edge Elimination**: for an odd perfect number `n` with canonical parameters `P`
and `1 ≤ e`, if no prime factor `ℓ ∣ 2 * e + 1` divides `n`, then there is ZERO monochromatic
`σ`-edge `r ∣ σ 1 (q ^ (2 * e))` between primes `q, r ∈ P.m.primeFactors` of exponent `2 * e`. -/
theorem opn_no_monochromatic_edge_of_not_prime_dvd_succ {n e : ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (he : 1 ≤ e)
    (hndvd : ∀ ℓ ∈ (2 * e + 1).primeFactors, ¬ ℓ ∣ n) :
    ∀ q ∈ P.m.primeFactors, ∀ r ∈ P.m.primeFactors,
      n.factorization q = 2 * e → n.factorization r = 2 * e → ¬ r ∣ σ 1 (q ^ (2 * e)) := by
  intro q hq r hr _hqe hre hqr
  have hsub := params_m_sub_n_mc hperf P
  have hqn := hsub hq; have hrn := hsub hr
  have hqp := Nat.prime_of_mem_primeFactors hqn
  have hrp := Nat.prime_of_mem_primeFactors hrn
  have hr_ndvd : ¬ r ∣ 2 * e + 1 := fun hd ↦
    hndvd r (Nat.mem_primeFactors.mpr ⟨hrp, hd, by omega⟩) (Nat.dvd_of_mem_primeFactors hrn)
  obtain ⟨ℓ, hℓm, _, hℓσ⟩ := exists_prime_dvd_sigma_of_dvd_sigma_mc hqp hrp (by omega) hr_ndvd
    (by simpa only [Nat.add_sub_cancel] using hqr)
  rw [Nat.add_sub_cancel] at hℓσ
  have hσ_eq : ∏ x ∈ n.primeFactors, σ 1 (x ^ n.factorization x) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hperf.2.ne', sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hℓ_2n : ℓ ∣ 2 * n := by
    rw [← hσ_eq]
    exact (by rwa [hre] : ℓ ∣ σ 1 (r ^ n.factorization r)).trans
      (Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hrn)
  have hℓp := Nat.prime_of_mem_primeFactors hℓm
  have hℓ_odd : Odd ℓ := odd_of_mem_primeFactors_odd_mc ⟨e, by ring⟩ hℓm
  exact hndvd ℓ hℓm (odd_prime_dvd_n_of_dvd_two_mul_mc hℓp hℓ_odd hℓ_2n)

/-- **MinFac Monochromatic Edge Kill**: whenever `2 * e + 1 < n.minFac` (`1 ≤ e`), no prime
dividing `2 * e + 1` can divide `n`, so no monochromatic `σ`-edge exists at exponent `2 * e`. -/
theorem opn_no_monochromatic_edge_of_minFac_gt {n e : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (he : 1 ≤ e)
    (hmin : 2 * e + 1 < n.minFac) :
    ∀ q ∈ P.m.primeFactors, ∀ r ∈ P.m.primeFactors,
      n.factorization q = 2 * e → n.factorization r = 2 * e → ¬ r ∣ σ 1 (q ^ (2 * e)) := by
  refine opn_no_monochromatic_edge_of_not_prime_dvd_succ hodd hperf P he fun ℓ hℓ hℓn ↦ ?_
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have hℓ_le : ℓ ≤ 2 * e + 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓ)
  have hmin_le : n.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓp.two_le hℓn
  omega

/-- **Multi-Level `ℓ`-Avalanche on `monoHitSet`**: for any OPN `n`, `P : OddPerfectParams n`,
and `1 ≤ e`,
`(monoHitSet n e P).card ≤ omega (2 * e + 1) + ∑ ℓ ∈ (2 * e + 1).primeFactors, v_ℓ(n) / v_ℓ(2e+1)`
and hence `(monoHitSet n e P).card ≤ ∑ ℓ ∈ (2 * e + 1).primeFactors, (v_ℓ(n) + 1)`. -/
theorem opn_monochromatic_hit_ell_avalanche_multi_level {n e : ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (he : 1 ≤ e) :
    (monoHitSet n e P).card ≤
      omega (2 * e + 1) +
        ∑ ℓ ∈ (2 * e + 1).primeFactors, n.factorization ℓ / (2 * e + 1).factorization ℓ ∧
    (monoHitSet n e P).card ≤
      ∑ ℓ ∈ (2 * e + 1).primeFactors, (n.factorization ℓ + 1) := by
  set L := 2 * e + 1
  set V := monoHitSet n e P
  have hsub := params_m_sub_n_mc hperf P
  set Vdiv := V.filter fun r ↦ r ∣ L
  set Vprim := V.filter fun r ↦ ¬ r ∣ L
  have hsplit : Vdiv.card + Vprim.card = V.card :=
    Finset.card_filter_add_card_filter_not (s := V) (p := fun r ↦ r ∣ L)
  have hVdiv_le : Vdiv.card ≤ omega L := Finset.card_le_card fun r hr ↦ by
    have hrV := (Finset.mem_filter.mp hr).1
    have hrm := (Finset.mem_filter.mp hrV).1
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hrm,
      (Finset.mem_filter.mp hr).2, by omega⟩
  let B : ℕ → Finset ℕ := fun ℓ ↦
    (n.primeFactors.filter fun r ↦ ℓ ^ L.factorization ℓ ∣ n.factorization r + 1).filter
      fun r ↦ r % ℓ = 1
  have hVprim_sub : Vprim ⊆ L.primeFactors.biUnion B := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrV, hndvd⟩
    rcases Finset.mem_filter.mp hrV with ⟨hrm, hre, q, hqm, hqr⟩
    have hrp := Nat.prime_of_mem_primeFactors hrm
    have hqp := Nat.prime_of_mem_primeFactors hqm
    obtain ⟨ℓ, hℓL, hℓr1, _⟩ := exists_prime_dvd_sigma_of_dvd_sigma_mc hqp hrp (by omega) hndvd
      (by simpa only [L, Nat.add_sub_cancel] using hqr)
    have hℓp := Nat.prime_of_mem_primeFactors hℓL
    have hr_mod : r % ℓ = 1 := by
      rcases hℓr1 with ⟨t, ht⟩
      have hr_eq : r = ℓ * t + 1 := by have := hrp.one_le; omega
      rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓp.one_lt]
    have hpow_dvd : ℓ ^ L.factorization ℓ ∣ n.factorization r + 1 := by
      rw [hre]; exact Nat.ordProj_dvd L ℓ
    exact Finset.mem_biUnion.mpr ⟨ℓ, hℓL,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hrm, hpow_dvd⟩, hr_mod⟩⟩
  have hVprim_le : Vprim.card ≤ ∑ ℓ ∈ L.primeFactors, n.factorization ℓ / L.factorization ℓ := by
    refine (Finset.card_le_card hVprim_sub).trans ((Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun ℓ hℓ ↦ ?_))
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓ_odd : Odd ℓ := odd_of_mem_primeFactors_odd_mc ⟨e, by ring⟩ hℓ
    have hk_pos : 1 ≤ L.factorization ℓ :=
      (hℓp.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hℓ)
    have hcap := (odd_perfect_ell_valuation_cap_multi_level hperf hℓp hℓ_odd hk_pos).2
    rw [Nat.le_div_iff_mul_le (by omega : 0 < L.factorization ℓ), mul_comm]
    exact hcap
  have hmain : V.card ≤ omega L + ∑ ℓ ∈ L.primeFactors, n.factorization ℓ / L.factorization ℓ := by
    omega
  refine ⟨hmain, hmain.trans ?_⟩
  have hsum_add : omega L + ∑ ℓ ∈ L.primeFactors, n.factorization ℓ / L.factorization ℓ =
      ∑ ℓ ∈ L.primeFactors, (n.factorization ℓ / L.factorization ℓ + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]; rfl
  rw [hsum_add]
  exact Finset.sum_le_sum fun ℓ _ ↦ Nat.add_le_add_right (Nat.div_le_self _ _) 1

/-! ### Block 2 — Local `abc` Two-Thirds Exponent Wall & Monochromatic Core Escape -/

private theorem one_lt_log_three_mc : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at hlog

private theorem log_le_inv_mul_rpow_mc {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have hdiv : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
  simpa only [one_div, inv_mul_eq_div] using hdiv

private theorem component_abc_rad_le_mc {q e : ℕ} (hq : q.Prime) :
    let b := (q - 1) * σ 1 (q ^ e)
    let c := q ^ (e + 1)
    0 < b ∧ 1 + b = c ∧ Nat.Coprime 1 b ∧
    radical (1 * b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
  intro b c
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hσ_pos : 0 < σ 1 (q ^ e) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩
  have hb_pos : 0 < b := Nat.mul_pos hq1_pos hσ_pos
  have hrad_le : radical (1 * b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    rw [one_mul]
    have h1 := radical_mul_le hb_pos.ne' (pow_ne_zero (e + 1) hq.ne_zero)
    have h2 := radical_mul_le hq1_pos.ne' hσ_pos.ne'
    have h3 : radical (q - 1) ≤ q :=
      (Nat.le_of_dvd hq1_pos (radical_dvd_self hq1_pos.ne').1).trans (Nat.sub_le q 1)
    have h4 : radical c = q := by
      unfold radical
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hq, Finset.prod_singleton]
    calc
      radical (b * c) ≤ radical b * radical c := h1
      _ ≤ (radical (q - 1) * radical (σ 1 (q ^ e))) * q := by
            rw [h4]; exact Nat.mul_le_mul_right q h2
      _ ≤ (q * radical (σ 1 (q ^ e))) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ h3)
      _ = q ^ 2 * radical (σ 1 (q ^ e)) := by ring
  exact ⟨hb_pos, one_add_pred_mul_sigma_one_prime_pow hq e, Nat.coprime_one_left b, hrad_le⟩

private theorem opn_prime_ge_three_mc {n ℓ : ℕ} (hodd : Odd n) (hℓ : ℓ ∈ n.primeFactors) :
    3 ≤ ℓ := by
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have hℓ_ne2 : ℓ ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors hℓ))
  have := hℓp.two_le
  omega

private theorem sigma_prime_pow_gt_one_mc {ℓ e : ℕ} (hℓ : ℓ.Prime) (he : 1 ≤ e) :
    1 < σ 1 (ℓ ^ e) := by
  rw [sigma_one_prime_pow hℓ]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ ℓ ^ i) hsub
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
  have := hℓ.two_le; omega

/-- **Local `abc` Two-Thirds Exponent Bound**: under `EffectiveABCConjectureStmt K`, for every
`δ > 0` there exists `C > 0` such that for every OPN `n` and every `ℓ ∈ n.primeFactors`, letting
`Y_ℓ := max ℓ (nthLargestPrimeFactor (σ 1 (ℓ ^ n.factorization ℓ)) 1)`,
we have `v_ℓ(n) + 1 ≤ C * Y_ℓ ^ (1/2 + δ)` and `Y_ℓ ≤ P₁(n)`. -/
theorem opn_local_exponent_two_thirds_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ ℓ ∈ n.primeFactors,
      let Y_ℓ := max ℓ (nthLargestPrimeFactor (σ 1 (ℓ ^ n.factorization ℓ)) 1)
      ((n.factorization ℓ + 1 : ℕ) : ℝ) ≤ C * (Y_ℓ : ℝ) ^ ((1 : ℝ) / 2 + δ) ∧
      Y_ℓ ≤ nthLargestPrimeFactor n 1 := by
  obtain ⟨hK_pos, hK_abc⟩ := hABC (1 / 2) (by norm_num)
  let K₀ : ℝ := K (1 / 2)
  let η : ℝ := δ / 2
  let δ' : ℝ := δ / (1 + 2 * δ)
  have hη : 0 < η := by positivity
  have hδ'_pos : 0 < δ' := by positivity
  have h1sub_eq : 1 - δ' = (1 + δ) / (1 + 2 * δ) := by
    dsimp only [δ']; have hne : (1 : ℝ) + 2 * δ ≠ 0 := by linarith
    field_simp [hne]; ring
  have h1sub_pos : 0 < 1 - δ' := by rw [h1sub_eq]; positivity
  have hexp_eq : ((1 : ℝ) / 2 + η) / (1 - δ') = (1 : ℝ) / 2 + δ := by
    rw [h1sub_eq]; dsimp only [η]
    have h1 : (1 : ℝ) + δ ≠ 0 := by linarith
    have h2 : (1 : ℝ) + 2 * δ ≠ 0 := by linarith
    field_simp [h1, h2]
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow hδ'_pos
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_mc
  let A₀ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₀_pos : 0 < A₀ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₀]; linarith
  let B : ℝ := (A₀ + 3) * Cτ * (1 / Real.sqrt (2 * η))
  have hB_pos : 0 < B := by positivity
  let C : ℝ := B ^ (1 / (1 - δ'))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hB_pos _
  refine ⟨C, hC_pos, fun n hodd hperf ℓ hℓ ↦ ?_⟩
  dsimp only
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have hℓ3 : 3 ≤ ℓ := opn_prime_ge_three_mc hodd hℓ
  set e : ℕ := n.factorization ℓ
  have he1 : 1 ≤ e := (hℓp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hℓ)
  set L : ℕ := e + 1
  have hL2 : 2 ≤ L := by omega
  set M := σ 1 (ℓ ^ e)
  set Y_nat := max ℓ (nthLargestPrimeFactor M 1)
  have hℓ_le_Y : ℓ ≤ Y_nat := le_max_left _ _
  have hY3 : 3 ≤ Y_nat := hℓ3.trans hℓ_le_Y
  have hSmooth : ∀ r ∈ (σ 1 (ℓ ^ (L - 1))).primeFactors, r ≤ Y_nat := fun r hr ↦ by
    have hr' : r ∈ M.primeFactors := by simpa only [L, Nat.add_sub_cancel, M] using hr
    exact (le_nthLargestPrimeFactor_one_of_mem hr').trans (le_max_right _ _)
  have hY_le_P1 : Y_nat ≤ nthLargestPrimeFactor n 1 := by
    refine max_le (le_nthLargestPrimeFactor_one_of_mem hℓ) ?_
    have hM_ne : M.primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (sigma_prime_pow_gt_one_mc hℓp he1)
    have hr1_mem := nthLargestPrimeFactor_one_mem_primeFactors hM_ne
    have hr1_p := Nat.prime_of_mem_primeFactors hr1_mem
    have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
      rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hM_dvd : M ∣ 2 * n := hσ_eq ▸ Finset.dvd_prod_of_mem _ hℓ
    have hr1_2n : nthLargestPrimeFactor M 1 ∣ 2 * n :=
      (Nat.dvd_of_mem_primeFactors hr1_mem).trans hM_dvd
    rcases hr1_p.dvd_mul.mp hr1_2n with h2 | hn
    · have hle2 : nthLargestPrimeFactor M 1 ≤ 2 := Nat.le_of_dvd (by decide) h2
      have hℓ_P1 : ℓ ≤ nthLargestPrimeFactor n 1 := le_nthLargestPrimeFactor_one_of_mem hℓ
      omega
    · exact le_nthLargestPrimeFactor_one_of_mem (Nat.mem_primeFactors.mpr ⟨hr1_p, hn, hn0⟩)
  refine ⟨?_, hY_le_P1⟩
  let Y : ℝ := (Y_nat : ℝ)
  have hYR3 : (3 : ℝ) ≤ Y := show (3 : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓR3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_mc (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hlogℓ_gt1 : 1 < Real.log (ℓ : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_mc (Real.log_le_log (by norm_num) hℓR3)
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := lt_trans zero_lt_one hlogℓ_gt1
  obtain ⟨hb_pos, hadd, hcop, hrad_le⟩ := component_abc_rad_le_mc (e := e) hℓp
  have habc_lt := hK_abc 1 ((ℓ - 1) * σ 1 (ℓ ^ e)) (ℓ ^ L) Nat.one_pos hb_pos hadd hcop
  have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (ℓ ^ (L - 1))) : ℝ) := by
    unfold radical
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
  have hrad_leR : (radical (1 * ((ℓ - 1) * σ 1 (ℓ ^ e)) * ℓ ^ L) : ℝ) ≤
      (ℓ : ℝ) ^ 2 * (radical (σ 1 (ℓ ^ (L - 1))) : ℝ) := by
    rw [show L - 1 = e by omega]; exact_mod_cast hrad_le
  have hpow_le : ((ℓ ^ L : ℕ) : ℝ) ≤
      K₀ * ((ℓ : ℝ) ^ 2 * (radical (σ 1 (ℓ ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) :=
    habc_lt.le.trans (mul_le_mul_of_nonneg_left
      (by rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)) hK_pos.le)
  have hlog_abc : (L : ℝ) * Real.log (ℓ : ℝ) ≤
      Real.log K₀ + 3 * Real.log (ℓ : ℝ) +
        (3 / 2) * Real.log (radical (σ 1 (ℓ ^ (L - 1))) : ℝ) := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hℓp.pos L)) hpow_le
    rw [Nat.cast_pow, Real.log_pow,
      Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos (mul_pos (pow_pos hℓ_pos 2) hrad_σ_pos) _).ne',
      Real.log_rpow (mul_pos (pow_pos hℓ_pos 2) hrad_σ_pos),
      Real.log_mul (pow_pos hℓ_pos 2).ne' hrad_σ_pos.ne', Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hsplit := log_radical_sigma_prime_pow_le_order_split hℓp hℓ3 hL2 hℓ_le_Y hSmooth
  have hlogL_le : (3 / 2) * Real.log (L : ℝ) ≤ (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith
  have hsqrt_ℓ_le : Real.sqrt (Y * Real.log Y * Real.log (ℓ : ℝ)) ≤
      Real.sqrt (Y * Real.log Y) * Real.log (ℓ : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg hY_pos.le hlogY_pos.le)]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_left hlogℓ_pos.le).mpr
      (by rw [sq]; exact le_mul_of_one_le_right hlogℓ_pos.le hlogℓ_gt1.le)) (Real.sqrt_nonneg _)
  have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (ℓ : ℝ) :=
    (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hlogℓ_gt1.le)
  have hlogL_term : (3 / 2) * Real.log (L : ℝ) ≤
      ((1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3) * Real.log (ℓ : ℝ) :=
    hlogL_le.trans (le_mul_of_one_le_right (by positivity) hlogℓ_gt1.le)
  have hmul_logℓ : (L : ℝ) * Real.log (ℓ : ℝ) ≤
      (max 0 (Real.log K₀) + 3 + (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 +
        (3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (ℓ : ℝ) := by
    have h32 : (3 / 2) * ((L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (ℓ : ℝ))) ≤
        ((3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (ℓ : ℝ) := by
      calc _ ≤ (3 / 2) * ((L.divisors.card : ℝ) * (Real.sqrt (Y * Real.log Y) * Real.log (ℓ : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_ℓ_le (Nat.cast_nonneg _))
              (by norm_num)
        _ = _ := by ring
    dsimp only [Y] at h32 ⊢; linarith
  have hL_lin : (L : ℝ) ≤ A₀ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
    have h := le_of_mul_le_mul_right hmul_logℓ hlogℓ_pos
    dsimp only [A₀]; linarith
  have htau_ge1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩ : 1 ≤ L.divisors.card)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Y * Real.log Y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) hlogY_gt1.le)
  have hL_prod : (L : ℝ) ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
    have hA_mul := le_mul_of_one_le_right hA₀_pos.le (one_le_mul_of_one_le_of_one_le htau_ge1 hsqrt_ge1)
    linarith
  have hsqrt_bound : Real.sqrt (Y * Real.log Y) ≤ (1 / Real.sqrt (2 * η)) * Y ^ ((1 : ℝ) / 2 + η) := by
    have hlogY_le : Real.log Y ≤ (1 / (2 * η)) * Y ^ (2 * η) :=
      log_le_inv_mul_rpow_mc hY_pos (by positivity)
    have hsqrt_log : Real.sqrt (Real.log Y) ≤ (1 / Real.sqrt (2 * η)) * Y ^ η := calc
      Real.sqrt (Real.log Y) ≤ Real.sqrt ((1 / (2 * η)) * Y ^ (2 * η)) := Real.sqrt_le_sqrt hlogY_le
      _ = Real.sqrt (1 / (2 * η)) * Real.sqrt (Y ^ (2 * η)) := Real.sqrt_mul (by positivity) _
      _ = (1 / Real.sqrt (2 * η)) * Y ^ η := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
          Real.sqrt_eq_rpow (Y ^ (2 * η)), ← Real.rpow_mul hY_pos.le,
          show 2 * η * ((1 : ℝ) / 2) = η by ring]
    calc
      Real.sqrt (Y * Real.log Y) = Real.sqrt Y * Real.sqrt (Real.log Y) := Real.sqrt_mul hY_pos.le _
      _ ≤ Real.sqrt Y * ((1 / Real.sqrt (2 * η)) * Y ^ η) :=
        mul_le_mul_of_nonneg_left hsqrt_log (Real.sqrt_nonneg _)
      _ = (1 / Real.sqrt (2 * η)) * (Y ^ ((1 : ℝ) / 2) * Y ^ η) := by rw [Real.sqrt_eq_rpow Y]; ring
      _ = (1 / Real.sqrt (2 * η)) * Y ^ ((1 : ℝ) / 2 + η) := by rw [← Real.rpow_add hY_pos]
  have hL_rpow_ineq : (L : ℝ) ≤ B * Y ^ ((1 : ℝ) / 2 + η) * (L : ℝ) ^ δ' := calc
    (L : ℝ) ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := hL_prod
    _ ≤ (A₀ + 3) * (Cτ * (L : ℝ) ^ δ') * ((1 / Real.sqrt (2 * η)) * Y ^ ((1 : ℝ) / 2 + η)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hτ L (by omega)) (by linarith)) hsqrt_bound
        (Real.sqrt_nonneg _) (by positivity)
    _ = B * Y ^ ((1 : ℝ) / 2 + η) * (L : ℝ) ^ δ' := by dsimp only [B]; ring
  have hL_sub : (L : ℝ) ^ (1 - δ') ≤ B * Y ^ ((1 : ℝ) / 2 + η) := by
    have hsplitL : (L : ℝ) = (L : ℝ) ^ (1 - δ') * (L : ℝ) ^ δ' := by
      rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
    exact le_of_mul_le_mul_right (by rwa [← hsplitL]) (Real.rpow_pos_of_pos hL_pos δ')
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) hL_sub (one_div_pos.mpr h1sub_pos).le
  rw [← Real.rpow_mul hL_pos.le, mul_one_div_cancel h1sub_pos.ne', Real.rpow_one,
    Real.mul_rpow hB_pos.le (Real.rpow_nonneg hY_pos.le _), ← Real.rpow_mul hY_pos.le,
    mul_one_div, hexp_eq] at hfinal
  exact hfinal

/-- **Monochromatic Core Cardinality & Escape Wall under `EffectiveABCConjectureStmt K`**:
for every finite exponent set `E` (`∀ e ∈ E, 1 ≤ e`) and `δ > 0`, there exists `C > 0` such that
for every OPN `n` and `P : OddPerfectParams n`:
1. `|(⋃_{e ∈ E} monoHitSet n e P)| ≤ W * C * P₁(n) ^ (1/2 + δ)` where `W = ∑ e ∈ E, ω(2e+1)`;
2. Any `e ∈ E` whose `monoHitSet n e P` exceeds `ω(2e+1) * C * (2e+1) ^ (1/2 + δ)` forces a
   prime `ℓ ∣ 2e+1` and an odd prime `r ∣ σ(ℓ^{v_ℓ(n)})` dividing `n` with
   `|monoHitSet n e P| / (ω(2e+1) * C) ≤ r ^ (1/2 + δ)`. -/
theorem opn_monochromatic_core_card_and_escape_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) (E : Finset ℕ) (hE : ∀ e ∈ E, 1 ≤ e)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      let W := ∑ e ∈ E, omega (2 * e + 1)
      let V_mono := E.biUnion (fun e ↦ monoHitSet n e P)
      (V_mono.card : ℝ) ≤ (W : ℝ) * C * (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + δ) ∧
      ∀ e ∈ E,
        (omega (2 * e + 1) : ℝ) * C * ((2 * e + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + δ) <
          ((monoHitSet n e P).card : ℝ) →
        ∃ ℓ ∈ (2 * e + 1).primeFactors,
          ∃ r ∈ (σ 1 (ℓ ^ n.factorization ℓ)).primeFactors,
            Odd r ∧ r ∣ n ∧
            ((monoHitSet n e P).card : ℝ) / ((omega (2 * e + 1) : ℝ) * C) ≤
              (r : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  obtain ⟨C₀, _, hloc⟩ := opn_local_exponent_two_thirds_of_abc hABC hδ
  let C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC₀_le : C₀ ≤ C := le_max_right 1 C₀
  refine ⟨C, hC_pos, fun n hodd hperf P ↦ ?_⟩
  dsimp only
  set Y_n := nthLargestPrimeFactor n 1
  have hn_ne : n.primeFactors.Nonempty := by
    have hn1 : 1 < n := by
      have hp := hperf.2
      by_contra hle
      have hn1' : n = 1 := by omega
      rw [hn1'] at hperf
      have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
      simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
    exact Nat.nonempty_primeFactors.mpr hn1
  have hYn_ge3 : 3 ≤ Y_n :=
    opn_prime_ge_three_mc hodd (nthLargestPrimeFactor_one_mem_primeFactors hn_ne)
  have hYn_ge1 : (1 : ℝ) ≤ (Y_n : ℝ) := by exact_mod_cast (show 1 ≤ Y_n by omega)
  have hpart1 : ((E.biUnion (fun e ↦ monoHitSet n e P)).card : ℝ) ≤
      ((∑ e ∈ E, omega (2 * e + 1) : ℕ) : ℝ) * C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
    have hcard_nat : (E.biUnion (fun e ↦ monoHitSet n e P)).card ≤
        ∑ e ∈ E, ∑ ℓ ∈ (2 * e + 1).primeFactors, (n.factorization ℓ + 1) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e he ↦
        (opn_monochromatic_hit_ell_avalanche_multi_level hodd hperf P (hE e he)).2)
    have hterm : ∀ e ∈ E, ∀ ℓ ∈ (2 * e + 1).primeFactors,
        ((n.factorization ℓ + 1 : ℕ) : ℝ) ≤ C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
      intro e _ ℓ _
      by_cases hℓn : ℓ ∈ n.primeFactors
      · obtain ⟨hbd, hYle⟩ := hloc n hodd hperf ℓ hℓn
        calc ((n.factorization ℓ + 1 : ℕ) : ℝ)
            ≤ C₀ * ((max ℓ (nthLargestPrimeFactor (σ 1 (ℓ ^ n.factorization ℓ)) 1) : ℕ) : ℝ) ^
                ((1 : ℝ) / 2 + δ) := hbd
          _ ≤ C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
              mul_le_mul hC₀_le (Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast hYle) (by positivity))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC_pos.le
      · have h0 : n.factorization ℓ = 0 := by
          by_contra hne
          exact hℓn (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
        rw [h0, zero_add, Nat.cast_one]
        exact one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_rpow hYn_ge1 (by positivity))
    calc ((E.biUnion (fun e ↦ monoHitSet n e P)).card : ℝ)
        ≤ ((∑ e ∈ E, ∑ ℓ ∈ (2 * e + 1).primeFactors, (n.factorization ℓ + 1) : ℕ) : ℝ) := by
          exact_mod_cast hcard_nat
      _ = ∑ e ∈ E, ∑ ℓ ∈ (2 * e + 1).primeFactors, ((n.factorization ℓ + 1 : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ e ∈ E, ∑ _ℓ ∈ (2 * e + 1).primeFactors, (C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ)) :=
          Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hterm e he ℓ hℓ
      _ = ∑ e ∈ E, (omega (2 * e + 1) : ℝ) * (C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ = ((∑ e ∈ E, omega (2 * e + 1) : ℕ) : ℝ) * C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
          rw [← Finset.sum_mul, Nat.cast_sum]; ring
  refine ⟨hpart1, fun e he hgt ↦ ?_⟩
  have he1 : 1 ≤ e := hE e he
  set L := 2 * e + 1
  have hL_ne : L.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hω_pos : (0 : ℝ) < (omega L : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hL_ne)
  have hsum_ge : ((monoHitSet n e P).card : ℝ) ≤
      ∑ ℓ ∈ L.primeFactors, ((n.factorization ℓ + 1 : ℕ) : ℝ) := by
    have := (opn_monochromatic_hit_ell_avalanche_multi_level hodd hperf P he1).2
    exact_mod_cast this
  have hex_ℓ : ∃ ℓ ∈ L.primeFactors,
      ((monoHitSet n e P).card : ℝ) ≤ (omega L : ℝ) * ((n.factorization ℓ + 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ ℓ ∈ L.primeFactors, (omega L : ℝ) * ((n.factorization ℓ + 1 : ℕ) : ℝ) <
        ∑ _ℓ ∈ L.primeFactors, ((monoHitSet n e P).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hL_ne hall
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
    have hle : (omega L : ℝ) * ((monoHitSet n e P).card : ℝ) ≤
        (omega L : ℝ) * ∑ ℓ ∈ L.primeFactors, ((n.factorization ℓ + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_ge hω_pos.le
    change (omega L : ℝ) * ∑ ℓ ∈ L.primeFactors, ((n.factorization ℓ + 1 : ℕ) : ℝ) <
      (omega L : ℝ) * ((monoHitSet n e P).card : ℝ) at hlt
    linarith
  obtain ⟨ℓ, hℓL, hℓ_avg⟩ := hex_ℓ
  have hℓ_gt : C * (L : ℝ) ^ ((1 : ℝ) / 2 + δ) < ((n.factorization ℓ + 1 : ℕ) : ℝ) := by
    have h1 : (omega L : ℝ) * (C * (L : ℝ) ^ ((1 : ℝ) / 2 + δ)) <
        (omega L : ℝ) * ((n.factorization ℓ + 1 : ℕ) : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left h1 hω_pos.le
  have hℓn : ℓ ∈ n.primeFactors := by
    by_contra hnot
    have h0 : n.factorization ℓ = 0 := by
      by_contra hne
      exact hnot (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
    rw [h0, zero_add, Nat.cast_one] at hℓ_gt
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hge1 : 1 ≤ C * (L : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
      one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_rpow hL1 (by positivity))
    linarith
  obtain ⟨hloc_bd, _⟩ := hloc n hodd hperf ℓ hℓn
  set r := nthLargestPrimeFactor (σ 1 (ℓ ^ n.factorization ℓ)) 1
  set Y_ℓ := max ℓ r
  have hloc_C : ((n.factorization ℓ + 1 : ℕ) : ℝ) ≤ C * (Y_ℓ : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
    hloc_bd.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hL_lt_Y : L < Y_ℓ := by
    have hpow_lt : (L : ℝ) ^ ((1 : ℝ) / 2 + δ) < (Y_ℓ : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
      lt_of_mul_lt_mul_left (lt_of_lt_of_le hℓ_gt hloc_C) hC_pos.le
    by_contra hle
    have : (Y_ℓ : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (L : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show Y_ℓ ≤ L by omega)) (by positivity)
    linarith
  have hℓ_le_L : ℓ ≤ L := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓL)
  have hY_eq_r : Y_ℓ = r := max_eq_right (by omega)
  have hr_gt3 : 3 < r := by omega
  have hℓp := Nat.prime_of_mem_primeFactors hℓn
  have heℓ : 1 ≤ n.factorization ℓ :=
    (hℓp.dvd_iff_one_le_factorization hperf.2.ne').mp (Nat.dvd_of_mem_primeFactors hℓn)
  have hr_mem : r ∈ (σ 1 (ℓ ^ n.factorization ℓ)).primeFactors :=
    nthLargestPrimeFactor_one_mem_primeFactors
      (Nat.nonempty_primeFactors.mpr (sigma_prime_pow_gt_one_mc hℓp heℓ))
  have hrp := Nat.prime_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := hrp.odd_of_ne_two (by omega)
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hperf.2.ne', sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hr_2n : r ∣ 2 * n := (Nat.dvd_of_mem_primeFactors hr_mem).trans
    (hσ_eq ▸ Finset.dvd_prod_of_mem _ hℓn)
  have hr_n : r ∣ n := odd_prime_dvd_n_of_dvd_two_mul_mc hrp hr_odd hr_2n
  refine ⟨ℓ, hℓL, r, hr_mem, hr_odd, hr_n, ?_⟩
  rw [div_le_iff₀ (mul_pos hω_pos hC_pos)]
  have hfinal := hℓ_avg.trans (mul_le_mul_of_nonneg_left hloc_C hω_pos.le)
  rw [hY_eq_r] at hfinal
  linarith

/-! ### Block 3 — Upper-Half Abundancy Vanishing, Dickson Finiteness, & Fourth-Root Sub-`log 2` Band -/

open Classical in
/-- **Upper-Half Monochromatic Abundancy Vanishing & Dickson Finiteness under `EffectiveABC`**:
for any finite exponent set `E` (`∀ e ∈ E, 1 ≤ e`), `η > 0`, and `ε₀ > 0`:
1. The reciprocal sum over `q ∈ V_mono` with `q ≥ P₁(n) ^ (1/2 + η)` decays as `W * C * P₁(n) ^ (-η/2)`;
2. The set of OPNs where this reciprocal sum is `≥ ε₀` is finite (via `dickson_odd_perfect_omega_le_finite`). -/
theorem opn_monochromatic_upper_half_abundancy_vanish_and_finite_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) (E : Finset ℕ) (hE : ∀ e ∈ E, 1 ≤ e)
    {η ε₀ : ℝ} (hη : 0 < η) (hε₀ : 0 < ε₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ∑ q ∈ (E.biUnion (fun e ↦ monoHitSet n e P)).filter
          (fun q : ℕ ↦ (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (q : ℝ)),
        (1 : ℝ) / (q : ℝ) ≤
        ((∑ e ∈ E, omega (2 * e + 1) : ℕ) : ℝ) * C *
          (nthLargestPrimeFactor n 1 : ℝ) ^ (-(η / 2))) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      ε₀ ≤ ∑ q ∈ (E.biUnion (fun e ↦ monoHitSet n e P)).filter
          (fun q : ℕ ↦ (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (q : ℝ)),
        (1 : ℝ) / (q : ℝ)}.Finite := by
  obtain ⟨C, hC_pos, hcore⟩ := opn_monochromatic_core_card_and_escape_of_abc hABC E hE (by positivity : 0 < η / 2)
  set W := ∑ e ∈ E, omega (2 * e + 1)
  have hbound : ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ∑ q ∈ (E.biUnion (fun e ↦ monoHitSet n e P)).filter
          (fun q : ℕ ↦ (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (q : ℝ)),
        (1 : ℝ) / (q : ℝ) ≤
        (W : ℝ) * C * (nthLargestPrimeFactor n 1 : ℝ) ^ (-(η / 2)) := by
    intro n hodd hperf P
    set Y_n := nthLargestPrimeFactor n 1
    have hn_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have hp := hperf.2
      by_contra hle; have hn1 : n = 1 := by omega
      rw [hn1] at hperf
      have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
      simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega)
    have hY_pos : (0 : ℝ) < (Y_n : ℝ) :=
      Nat.cast_pos.mpr (by have := opn_prime_ge_three_mc hodd (nthLargestPrimeFactor_one_mem_primeFactors hn_ne); omega)
    have hpow_pos : 0 < (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hY_pos _
    set V := E.biUnion (fun e ↦ monoHitSet n e P)
    set S := V.filter (fun q : ℕ ↦ (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (q : ℝ))
    have hS_le_V : (S.card : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V)
    have hV_bd : (V.card : ℝ) ≤ (W : ℝ) * C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) :=
      (hcore n hodd hperf P).1
    calc
      ∑ q ∈ S, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S, (1 : ℝ) / (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η) :=
            Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le hpow_pos (Finset.mem_filter.mp hq).2
      _ = (S.card : ℝ) / (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ((W : ℝ) * C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η / 2)) / (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η) :=
            div_le_div_of_nonneg_right (hS_le_V.trans hV_bd) hpow_pos.le
      _ = (W : ℝ) * C * ((Y_n : ℝ) ^ ((1 : ℝ) / 2 + η / 2) / (Y_n : ℝ) ^ ((1 : ℝ) / 2 + η)) := by
            ring
      _ = (W : ℝ) * C * (Y_n : ℝ) ^ (-(η / 2)) := by
            rw [← Real.rpow_sub hY_pos]; congr 2; ring
  refine ⟨⟨C, hC_pos, hbound⟩, ?_⟩
  let K_ω : ℕ := Nat.ceil (((W : ℝ) * C / ε₀) ^ (2 / η))
  refine (dickson_odd_perfect_omega_le_finite K_ω).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, P, hge⟩
  refine ⟨hodd, hperf, ?_⟩
  have hbd := hbound n hodd hperf P
  have hW_pos : (0 : ℝ) < (W : ℝ) := by
    by_contra hle
    have hW0 : (W : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg W)
    rw [hW0, zero_mul, zero_mul] at hbd; linarith
  set Y_n := nthLargestPrimeFactor n 1
  have hn_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
    have hp := hperf.2
    by_contra hle; have hn1 : n = 1 := by omega
    rw [hn1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega)
  have hY_pos : (0 : ℝ) < (Y_n : ℝ) :=
    Nat.cast_pos.mpr (by have := opn_prime_ge_three_mc hodd (nthLargestPrimeFactor_one_mem_primeFactors hn_ne); omega)
  have hYpow_le : (Y_n : ℝ) ^ (η / 2) ≤ (W : ℝ) * C / ε₀ := by
    have h1 : ε₀ ≤ (W : ℝ) * C / (Y_n : ℝ) ^ (η / 2) := by
      rw [Real.rpow_neg hY_pos.le] at hbd
      simpa only [div_eq_mul_inv] using hge.trans hbd
    have h2 : ε₀ * (Y_n : ℝ) ^ (η / 2) ≤ (W : ℝ) * C :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hY_pos _)).mp h1
    exact (le_div_iff₀ hε₀).mpr (by linarith)
  have hY_le_R : (Y_n : ℝ) ≤ ((W : ℝ) * C / ε₀) ^ (2 / η) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hY_pos.le _) hYpow_le (by positivity : 0 ≤ 2 / η)
    rw [← Real.rpow_mul hY_pos.le, show (η / 2) * (2 / η) = 1 by field_simp [hη.ne'],
      Real.rpow_one] at hpow
    exact hpow
  have hY_le_K : Y_n ≤ K_ω := Nat.le_ceil _ |>.trans' hY_le_R |> Nat.cast_le.mp
  have hω_le_Y : omega n ≤ Y_n := by
    unfold omega
    have hsub : n.primeFactors ⊆ Finset.Icc 1 Y_n := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).one_le, le_nthLargestPrimeFactor_one_of_mem hq⟩
    calc n.primeFactors.card ≤ (Finset.Icc 1 Y_n).card := Finset.card_le_card hsub
      _ = Y_n := by rw [Nat.card_Icc]; omega
  exact hω_le_Y.trans hY_le_K

open Classical in
/-- **Fourth-Root Monochromatic Band Strictly Below `log 2` under `EffectiveABC`**:
for every finite `E` (`∀ e ∈ E, 1 ≤ e`), `γ ∈ (1/4, 1/2]`, and `ρ ∈ (1 + 1 / (4 * γ), 2)`,
there exists `Y₀ : ℕ` such that for every OPN `n` with `Y₀ ≤ P₁(n)` and `P : OddPerfectParams n`,
`∑_{q ∈ V_mono, q ≥ P₁(n) ^ γ} 1 / q ≤ Real.log ρ` (and `Real.log ρ < Real.log 2`). -/
theorem opn_monochromatic_fourth_root_band_sub_log2_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) (E : Finset ℕ) (hE : ∀ e ∈ E, 1 ≤ e)
    {γ ρ : ℝ} (hγ_gt : (1 : ℝ) / 4 < γ) (hγ_le : γ ≤ (1 : ℝ) / 2)
    (hρ_gt : 1 + 1 / (4 * γ) < ρ) (hρ_lt : ρ < 2) :
    Real.log ρ < Real.log 2 ∧
    ∃ Y₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → Y₀ ≤ nthLargestPrimeFactor n 1 →
      ∀ P : OddPerfectParams n,
        ∑ q ∈ (E.biUnion (fun e ↦ monoHitSet n e P)).filter
            (fun q : ℕ ↦ (nthLargestPrimeFactor n 1 : ℝ) ^ γ ≤ (q : ℝ)),
          (1 : ℝ) / (q : ℝ) ≤ Real.log ρ := by
  have hγ_pos : 0 < γ := by linarith
  set ρ₁ : ℝ := 1 + 1 / (4 * γ)
  have hρ₁_gt1 : 1 < ρ₁ := by dsimp only [ρ₁]; linarith [show 0 < 1 / (4 * γ) by positivity]
  have hρ_gt1 : 1 < ρ := lt_trans hρ₁_gt1 hρ_gt
  have hρ_pos : 0 < ρ := by linarith
  have hlog_lt2 : Real.log ρ < Real.log 2 := Real.log_lt_log hρ_pos hρ_lt
  refine ⟨hlog_lt2, ?_⟩
  set W := ∑ e ∈ E, omega (2 * e + 1)
  by_cases hW0 : W = 0
  · refine ⟨0, fun n _ _ _ P ↦ ?_⟩
    have hE_empty : E = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have h1 : 1 ≤ omega (2 * e + 1) := Finset.card_pos.mpr
        (Nat.nonempty_primeFactors.mpr (by have := hE e he; omega))
      have hle : omega (2 * e + 1) ≤ W :=
        Finset.single_le_sum (f := fun x ↦ omega (2 * x + 1)) (fun _ _ ↦ Nat.zero_le _) he
      omega
    rw [hE_empty, Finset.biUnion_empty, Finset.filter_empty, Finset.sum_empty]
    exact Real.log_nonneg hρ_gt1.le
  · have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
    let δ : ℝ := (4 * γ - 1) / 16
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨C, hC_pos, hcore⟩ := opn_monochromatic_core_card_and_escape_of_abc hABC E hE hδ_pos
    let α : ℝ := ((1 : ℝ) / 2 + δ) / γ
    let c : ℝ := (ρ₁ - α) * γ
    have hc_eq : c = (3 / 4) * (γ - 1 / 4) := by
      dsimp only [c, ρ₁, α, δ]; field_simp [hγ_pos.ne']; ring
    have hc_pos : 0 < c := by rw [hc_eq]; linarith
    have hΔ_pos : 0 < Real.log ρ - Real.log ρ₁ :=
      sub_pos.mpr (Real.log_lt_log (by linarith) hρ_gt)
    have hlogρ₁_pos : 0 < Real.log ρ₁ := Real.log_pos hρ₁_gt1
    let A₁ : ℝ := max 0 (Real.log ((W : ℝ) * C) - 1 - Real.log (c / 2))
    let L₀ : ℝ := max (Real.log 3 / γ) (max ((21 / 4) / (γ * (Real.log ρ - Real.log ρ₁)))
      (2 * A₁ / c + 1))
    let Y₀ : ℕ := Nat.ceil (Real.exp L₀) + 3
    refine ⟨Y₀, fun n hodd hperf hY₀ P ↦ ?_⟩
    set Y_n := nthLargestPrimeFactor n 1
    have hY_ge3 : 3 ≤ Y_n := by omega
    have hY_pos : (0 : ℝ) < (Y_n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hY_ge_exp : Real.exp L₀ ≤ (Y_n : ℝ) := by
      have h1 : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp L₀) : ℝ) ≤ (Y_n : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp L₀) ≤ Y_n by omega)
      linarith
    have hlogY_ge : L₀ ≤ Real.log (Y_n : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos L₀) hY_ge_exp
      rwa [Real.log_exp] at h
    have hlogY_pos : 0 < Real.log (Y_n : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le
      (by have : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_mc; positivity)
      (le_max_left _ _)) hlogY_ge
    set X : ℕ := Nat.ceil ((Y_n : ℝ) ^ γ)
    have hYγ_le_X : (Y_n : ℝ) ^ γ ≤ (X : ℝ) := Nat.le_ceil _
    have hX_ge3 : 3 ≤ X := by
      have h3_le : (3 : ℝ) ≤ (Y_n : ℝ) ^ γ := by
        have h1 : Real.log 3 / γ ≤ Real.log (Y_n : ℝ) := (le_max_left _ _).trans hlogY_ge
        have h2 : Real.log 3 ≤ γ * Real.log (Y_n : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hγ_pos).mp h1
        have h3 := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 3), mul_comm, ← Real.rpow_def_of_pos hY_pos] at h3
        exact h3
      exact_mod_cast (h3_le.trans hYγ_le_X)
    have hX_le_Y : X ≤ Y_n := Nat.ceil_le.mpr (by
      calc (Y_n : ℝ) ^ γ ≤ (Y_n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y_n by omega)) (by linarith)
        _ = (Y_n : ℝ) := Real.rpow_one _)
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_ge : γ * Real.log (Y_n : ℝ) ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos γ) hYγ_le_X
      rwa [Real.log_rpow hY_pos] at h
    have hlogX_le : Real.log (X : ℝ) ≤ Real.log (Y_n : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast hX_le_Y)
    have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (mul_pos hγ_pos hlogY_pos) hlogX_ge
    have htail_bd : (21 / 4 : ℝ) / Real.log (X : ℝ) ≤ Real.log ρ - Real.log ρ₁ := by
      have h1 : (21 / 4) / (γ * (Real.log ρ - Real.log ρ₁)) ≤ Real.log (Y_n : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogY_ge
      have h2 : (21 / 4 : ℝ) ≤ (Real.log ρ - Real.log ρ₁) * (γ * Real.log (Y_n : ℝ)) := by
        have h3 := (div_le_iff₀ (mul_pos hγ_pos hΔ_pos)).mp h1
        linarith
      exact (div_le_iff₀ hlogX_pos).mpr (h2.trans (mul_le_mul_of_nonneg_left hlogX_ge hΔ_pos.le))
    set V := E.biUnion (fun e ↦ monoHitSet n e P)
    set S := V.filter (fun q : ℕ ↦ (Y_n : ℝ) ^ γ ≤ (q : ℝ))
    let M : ℝ := (W : ℝ) * C * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ)
    have hM_pos : 0 < M := by positivity
    have hS_card : (S.card : ℝ) ≤ M :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V) : (S.card : ℝ) ≤ (V.card : ℝ)).trans
        (hcore n hodd hperf P).1
    have hq_ge_X : ∀ q ∈ S, X ≤ q := fun q hq ↦ Nat.ceil_le.mpr (Finset.mem_filter.mp hq).2
    set Z : ℕ := Nat.floor (M * Real.log (X : ℝ))
    by_cases hXZ : X ≤ Z
    · set S_low := S.filter fun q ↦ q ≤ Z
      set S_high := S.filter fun q ↦ ¬ q ≤ Z
      have hsum_split : ∑ q ∈ S, (1 : ℝ) / (q : ℝ) =
          (∑ q ∈ S_low, (1 : ℝ) / (q : ℝ)) + ∑ q ∈ S_high, (1 : ℝ) / (q : ℝ) :=
        (Finset.sum_filter_add_sum_filter_not S (fun q ↦ q ≤ Z) (fun q ↦ (1 : ℝ) / (q : ℝ))).symm
      have hhigh_le : ∑ q ∈ S_high, (1 : ℝ) / (q : ℝ) ≤ 1 / Real.log (X : ℝ) := by
        have hlt_q : ∀ q ∈ S_high, M * Real.log (X : ℝ) ≤ (q : ℝ) := fun q hq ↦ by
          have hqgt : Z + 1 ≤ q := by have := (Finset.mem_filter.mp hq).2; omega
          have hfl : M * Real.log (X : ℝ) < (Z : ℝ) + 1 := Nat.lt_floor_add_one _
          have hqR : (Z : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqgt
          linarith
        calc
          ∑ q ∈ S_high, (1 : ℝ) / (q : ℝ)
              ≤ ∑ _q ∈ S_high, (1 : ℝ) / (M * Real.log (X : ℝ)) :=
                Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le (mul_pos hM_pos hlogX_pos) (hlt_q q hq)
          _ = (S_high.card : ℝ) / (M * Real.log (X : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ M / (M * Real.log (X : ℝ)) :=
                div_le_div_of_nonneg_right
                  ((by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S) :
                    (S_high.card : ℝ) ≤ (S.card : ℝ)).trans hS_card) (mul_pos hM_pos hlogX_pos).le
          _ = 1 / Real.log (X : ℝ) := by field_simp [hM_pos.ne', hlogX_pos.ne']
      have hlow_sub : S_low ⊆ (Finset.Icc X Z).filter Nat.Prime := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS, hqZ⟩
        have hqV := (Finset.mem_filter.mp hqS).1
        rcases Finset.mem_biUnion.mp hqV with ⟨e, _, hqe⟩
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqe).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_ge_X q hqS, hqZ⟩, hqp⟩
      have hlow_le : ∑ q ∈ S_low, (1 : ℝ) / (q : ℝ) ≤
          Real.log (Real.log (Z : ℝ) / Real.log (X : ℝ)) + (17 / 4) / Real.log (X : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hlow_sub fun _ _ _ ↦ by positivity).trans
          (mertens_second_upper hX_ge3 hXZ)
      have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogZ_le : Real.log (Z : ℝ) ≤ ρ₁ * Real.log (X : ℝ) := by
        have hZ_le_M : (Z : ℝ) ≤ M * Real.log (X : ℝ) := Nat.floor_le (mul_pos hM_pos hlogX_pos).le
        have hlogZ_1 : Real.log (Z : ℝ) ≤
            Real.log ((W : ℝ) * C) + ((1 : ℝ) / 2 + δ) * Real.log (Y_n : ℝ) + Real.log (Real.log (Y_n : ℝ)) := by
          have h1 := Real.log_le_log hZ_pos hZ_le_M
          rw [Real.log_mul hM_pos.ne' hlogX_pos.ne',
            show M = ((W : ℝ) * C) * (Y_n : ℝ) ^ ((1 : ℝ) / 2 + δ) by rfl,
            Real.log_mul (mul_pos hW_pos hC_pos).ne' (Real.rpow_pos_of_pos hY_pos _).ne',
            Real.log_rpow hY_pos] at h1
          have h2 : Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (Y_n : ℝ)) :=
            Real.log_le_log hlogX_pos hlogX_le
          linarith
        have hloglog : Real.log (Real.log (Y_n : ℝ)) ≤
            (c / 2) * Real.log (Y_n : ℝ) - 1 - Real.log (c / 2) := by
          have h := Real.log_le_sub_one_of_pos (mul_pos (by positivity : 0 < c / 2) hlogY_pos)
          rw [Real.log_mul (by positivity : c / 2 ≠ 0) hlogY_pos.ne'] at h
          linarith
        have hA₁_bd : A₁ ≤ (c / 2) * Real.log (Y_n : ℝ) := by
          have h1 : 2 * A₁ / c + 1 ≤ Real.log (Y_n : ℝ) :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans hlogY_ge
          have h2 : 2 * A₁ / c ≤ Real.log (Y_n : ℝ) := by linarith
          have h3 := (div_le_iff₀ hc_pos).mp h2
          linarith
        have hWC_loglog : Real.log ((W : ℝ) * C) + Real.log (Real.log (Y_n : ℝ)) ≤
            c * Real.log (Y_n : ℝ) := by
          have hleA : Real.log ((W : ℝ) * C) - 1 - Real.log (c / 2) ≤ A₁ := le_max_right _ _
          linarith
        have hα_term : ((1 : ℝ) / 2 + δ) * Real.log (Y_n : ℝ) ≤ α * Real.log (X : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hlogX_ge (by positivity : 0 ≤ α)
          have heq : α * (γ * Real.log (Y_n : ℝ)) = ((1 : ℝ) / 2 + δ) * Real.log (Y_n : ℝ) := by
            dsimp only [α]; field_simp [hγ_pos.ne']
          linarith
        have hc_term : c * Real.log (Y_n : ℝ) ≤ (ρ₁ - α) * Real.log (X : ℝ) := by
          have hρα_nn : 0 ≤ ρ₁ - α := by
            have : 0 < (ρ₁ - α) * γ := hc_pos
            nlinarith
          have h := mul_le_mul_of_nonneg_left hlogX_ge hρα_nn
          have heq : (ρ₁ - α) * (γ * Real.log (Y_n : ℝ)) = c * Real.log (Y_n : ℝ) := by
            dsimp only [c]; ring
          linarith
        linarith
      have hlog_ratio : Real.log (Real.log (Z : ℝ) / Real.log (X : ℝ)) ≤ Real.log ρ₁ := by
        have hlogZ_pos : 0 < Real.log (Z : ℝ) :=
          lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos (by exact_mod_cast hXZ))
        exact Real.log_le_log (div_pos hlogZ_pos hlogX_pos) ((div_le_iff₀ hlogX_pos).mpr hlogZ_le)
      rw [hsum_split]
      have hadd21 : (17 / 4 : ℝ) / Real.log (X : ℝ) + 1 / Real.log (X : ℝ) =
          (21 / 4 : ℝ) / Real.log (X : ℝ) := by ring
      linarith
    · have hM_lt_X : M * Real.log (X : ℝ) < (X : ℝ) := by
        have h1 : M * Real.log (X : ℝ) < (Z : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (Z : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast (show Z + 1 ≤ X by omega)
        linarith
      have hM_div_X : M / (X : ℝ) ≤ 1 / Real.log (X : ℝ) := by
        rw [div_le_div_iff₀ hX_pos hlogX_pos, one_mul]; exact hM_lt_X.le
      calc
        ∑ q ∈ S, (1 : ℝ) / (q : ℝ)
            ≤ ∑ _q ∈ S, (1 : ℝ) / (X : ℝ) :=
              Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le hX_pos (by exact_mod_cast hq_ge_X q hq)
        _ = (S.card : ℝ) / (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ M / (X : ℝ) := div_le_div_of_nonneg_right hS_card hX_pos.le
        _ ≤ 1 / Real.log (X : ℝ) := hM_div_X
        _ ≤ (21 / 4 : ℝ) / Real.log (X : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogX_pos.le
        _ ≤ Real.log ρ := by linarith

/-! ### Block 4 — Pure `ℕ`/`ℤ` Anti-Spoof Filter (Descartes & Voight) -/

/-- **Monochromatic Core & `abc` Anti-Spoof Filter**:
certifies Descartes' spoof `D = 198585576189 = 22021 * 3003 ^ 2 = 3² · 7² · 11² · 13² · 19² · 61`
(showing `{7, 13, 19}` all have `v_q(D) = 2` and `3 ∣ σ 1 (q ^ 2)` while `v_3(D) = 2 < 3`,
`127 ∣ σ 1 (19 ^ 2)`, `¬ 127 ∣ D`, `¬ Nat.Perfect D`) and Voight's negative prime `-127 < 0`. -/
theorem monochromatic_core_abc_antispoof_filter :
    let D : ℕ := 198585576189
    IsSpoofPerfect descartesSpoof ∧
    (spoofValue descartesSpoof).natAbs = D ∧
    D = 22021 * 3003 ^ 2 ∧
    ¬ Nat.Prime 22021 ∧
    (7 ∣ 3003 ∧ 13 ∣ 3003 ∧ 19 ^ 2 ∣ 22021) ∧
    (∀ q ∈ ({7, 13, 19} : Finset ℕ), D.factorization q = 2 ∧ 3 ∣ σ 1 (q ^ 2)) ∧
    D.factorization 3 = 2 ∧
    D.factorization 3 < ({7, 13, 19} : Finset ℕ).card ∧
    (127 ∣ σ 1 (19 ^ 2) ∧ ¬ 127 ∣ D) ∧
    ¬ Nat.Perfect D ∧
    (-127 : ℤ) < 0 := by
  dsimp only
  have hp3 : Nat.Prime 3 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  have hD_fac : (198585576189 : ℕ) = 3 ^ 2 * (7 ^ 2 * (11 ^ 2 * (13 ^ 2 * (19 ^ 2 * 61)))) := by
    norm_num
  have hfac_eq : ∀ q : ℕ, (198585576189 : ℕ).factorization q =
      (if q = 3 then 2 else 0) + (if q = 7 then 2 else 0) + (if q = 11 then 2 else 0) +
      (if q = 13 then 2 else 0) + (if q = 19 then 2 else 0) + (if q = 61 then 1 else 0) := by
    intro q
    rw [hD_fac,
      Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow,
      hp3.factorization, hp7.factorization, hp11.factorization,
      hp13.factorization, hp19.factorization, hp61.factorization]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs <;> omega
  have hσ7 : σ 1 (7 ^ 2) = 57 := by
    rw [sigma_one_prime_pow hp7]; norm_num [Finset.sum_range_succ]
  have hσ13 : σ 1 (13 ^ 2) = 183 := by
    rw [sigma_one_prime_pow hp13]; norm_num [Finset.sum_range_succ]
  have hσ19 : σ 1 (19 ^ 2) = 381 := by
    rw [sigma_one_prime_pow hp19]; norm_num [Finset.sum_range_succ]
  have h127_dvd : 127 ∣ σ 1 (19 ^ 2) := by rw [hσ19]; exact ⟨3, by norm_num⟩
  have hnot_perf : ¬ Nat.Perfect 198585576189 := by
    intro hperf
    have hσD : σ 1 198585576189 = 2 * 198585576189 := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have h19_mem : 19 ∈ (198585576189 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp19, by norm_num, by decide⟩
    have h127_2D : 127 ∣ 2 * 198585576189 := by
      rw [← hσD, sigma_one_eq_prod_primeFactors (by decide)]
      have hf19 : (198585576189 : ℕ).factorization 19 = 2 := by rw [hfac_eq 19]; decide
      exact (by rwa [hf19] : 127 ∣ σ 1 (19 ^ (198585576189 : ℕ).factorization 19)).trans
        (Finset.dvd_prod_of_mem _ h19_mem)
    have h127_not : ¬ 127 ∣ 2 * 198585576189 := by norm_num
    exact h127_not h127_2D
  refine ⟨descartesSpoof_isSpoofPerfect, rfl, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩, ?_, by rw [hfac_eq 3]; decide,
    by rw [hfac_eq 3]; decide, ⟨h127_dvd, by norm_num⟩, hnot_perf, by decide⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨by rw [hfac_eq 7]; decide, by rw [hσ7]; decide⟩
  · exact ⟨by rw [hfac_eq 13]; decide, by rw [hσ13]; decide⟩
  · exact ⟨by rw [hfac_eq 19]; decide, by rw [hσ19]; decide⟩

end Strategy.Proofs
