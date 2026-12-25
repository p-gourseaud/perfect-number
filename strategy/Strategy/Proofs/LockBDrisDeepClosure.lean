module

public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.LockBGeneralAlphaDeep
public import Strategy.Proofs.LockBGeneralDrisJointRadical
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.Voie5BakerSharpBridge
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
public import Strategy.Proofs.FlatLocksTightenedZeroPolyAndJRB
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.LinearForms2Log.Pell7AndDrisApplications
import Strategy.Proofs.LockBAlphaFiveAndPadicTight
import Strategy.Proofs.LockBAlphaFiveCardThreeAndFourTight
import Strategy.Proofs.LockBFactorization

/-!
# Lock B (`ResLockBAlpha5`, `ResLockBAlphaGe17`) & Dris Conjecture Deep Closure

Complete formalization in Lean `v4.37.0` (100% pure Mathlib, zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global instances [`IMP-06`], strictly anti-`IMP-12`):

- **Block 1 (`L1-VietaPhi3`)**: Pure-`ℕ` Reciprocal-`Φ₃` Vieta-jumping classification
  (`k = 5` and `k = 3`).
- **Block 2 (`L2-Card4Kill`)**: Total 0-`Poly` annihilation of `|S_p| = 4` in `ResLockBAlpha5`
  at zero threshold increase (`n < K (1 / 96) ^ 209`, hence `False` under Ochem–Rao `10^2200`
  and `K (1 / 96) ≤ 10 ^ 10`), incorporating all three Oracle-1 repairs.
- **Block 3 (`L3-OrderDPairJump`)**: Cyclotomic order-`d` pair jumps (`d ∈ {5, 7, 9}`) and
  0-`Poly` collapse of `ResLockBAlpha5` to `|S_p| = 5`, `∃ q ∈ S_p, 2 ≤ e_q`,
  `1 ≤ |S₁ˢ| ≤ 3`, and `|S_u| ≤ 1`.
- **Block 4 (`L4-GeneralAlphaReciprocity`)**: General-`α` Vieta valuation-cap halving on
  `ResLockBAlphaGe17` (`v_p(q² + q + 1) ≤ r` on `Q² + Q + 1`, and `≤ r - 1` or
  `p⁷ < 2²⁶ K(1/12)²⁴` on `Q² - Q + 1`).
- **Block 5 (`L5-Alpha5Dim2Vojta`)**: `SharpVojtaBelyiDim2Stmt` and exact Vojta box invariants
  of the Vieta conics `C₃` (excess `1/9`) and `C₅` (excess `1/18`).
- **Block 6 (`V5S-3B`, `V5S-3C`, `BPF(1/6, 1/4)`, `V5S-3A`, Dris `10^62`, & Anti-Spoof)**:
  Lock B `α = 5` three-factor product miracle, parametric-`N` `p % 3 = 2` impossibility,
  210-prime certified `BPF(1/6, 1/4) ≤ 31 * 10 ^ 26`, Lock B `α ∈ {9, 13, 17}` Baker-`5/12`
  impossibilities, Dris Narrow Band + `10^62` prime-power bound alone (`→ False`), and
  anti-spoof filter on Descartes' spoof `198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Shared Private Helpers (`_lbdd`) -/

private theorem m_pos_lbdd {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_lbdd {a b : ℕ} (hb : Odd b) (hdvd : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hdvd))
  · exact hod

private theorem sigma_pp_pos_lbdd {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem sigma_sq_eq_phi3_lbdd {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem two_mul_sigma_pp_lt_three_mul_pow_lbdd {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (k : ℕ) : 2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
  have hmul : (q - 1) * (2 * σ 1 (q ^ k)) < (q - 1) * (3 * q ^ k) := by
    calc (q - 1) * (2 * σ 1 (q ^ k))
        = 2 * ((q - 1) * σ 1 (q ^ k)) := by ring
      _ < 2 * q ^ (k + 1) := by omega
      _ = 2 * q * q ^ k := by rw [pow_succ']; ring
      _ ≤ 3 * (q - 1) * q ^ k := Nat.mul_le_mul_right _ hq_le
      _ = (q - 1) * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem n_lt_p_pow_3α_lbdd {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) :
    (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
  have hnat : n < P.p ^ (3 * P.α) := by
    calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
            (pow_pos P.hp_prime.pos P.α)
      _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  exact_mod_cast hnat

private theorem radical_4374_4375_le_210_lbdd : radical (1 * 4374 * 4375) ≤ 210 := by
  have hsub : (1 * 4374 * 4375 : ℕ).primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ 2 * 3 ^ 7 * 5 ^ 4 * 7 := by
      simpa only [show 1 * 4374 * 4375 = 2 * 3 ^ 7 * 5 ^ 4 * 7 by decide] using
        Nat.dvd_of_mem_primeFactors hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr_pr.dvd_mul.mp hr_dvd with h1 | h7
    · rcases hr_pr.dvd_mul.mp h1 with h2 | h5
      · rcases hr_pr.dvd_mul.mp h2 with h2' | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp h2')
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_three).mp
            (hr_pr.dvd_of_dvd_pow h3)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_five).mp
          (hr_pr.dvd_of_dvd_pow h5))))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr_pr (by norm_num)).mp h7)))
  calc radical (1 * 4374 * 4375)
      = ∏ r ∈ (1 * 4374 * 4375 : ℕ).primeFactors, r := rfl
    _ ≤ ∏ r ∈ ({2, 3, 5, 7} : Finset ℕ), r :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun x hx _ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          omega)
    _ = 210 := by decide

private theorem nineteen_lt_K_96_lbdd (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (19 : ℝ) < K (1 / 96) := by
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num)
  have habc := hK 1 4374 4375 (by decide) (by decide) (by decide) (Nat.coprime_one_left 4374)
  have hrad_le : (radical (1 * 4374 * 4375) : ℝ) ≤ 210 := by
    exact_mod_cast radical_4374_4375_le_210_lbdd
  have h1 : (4375 : ℝ) < K (1 / 96) * (210 : ℝ) ^ (97 / 96 : ℝ) := by
    calc (4375 : ℝ) < K (1 / 96) * (radical (1 * 4374 * 4375) : ℝ) ^ (1 + 1 / 96 : ℝ) := habc
      _ ≤ K (1 / 96) * (210 : ℝ) ^ (97 / 96 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
          have h97 : (1 : ℝ) + 1 / 96 = 97 / 96 := by norm_num
          rw [h97]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by norm_num)
  have hpow := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast ((210 : ℝ) ^ (97 / 96 : ℝ)) 96,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 210)] at hpow
  have hexp : (97 / 96 : ℝ) * ((96 : ℕ) : ℝ) = ((97 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast] at hpow
  have hnum : (19 : ℝ) ^ 96 * (210 : ℝ) ^ 97 < (4375 : ℝ) ^ 96 := by norm_num
  have hlt : (19 : ℝ) ^ 96 < K (1 / 96) ^ 96 :=
    lt_of_mul_lt_mul_right (lt_trans hnum hpow) (by positivity)
  exact lt_of_pow_lt_pow_left₀ 96 hK_pos.le hlt

/-! ### Block 1 (`L1-VietaPhi3`) — Pure-`ℕ` Reciprocal-`Φ₃` Vieta-Jumping Classification -/

private theorem vieta_phi3_plus_step_lbdd {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hp_dvd : p ∣ q ^ 2 + q + 1) (hq_dvd : q ∣ p ^ 2 + p + 1)
    (hlt : p < q) :
    ∃ q' : ℕ, 1 ≤ q' ∧ q' < q ∧ Nat.Coprime p q' ∧
      p ∣ q' ^ 2 + q' + 1 ∧ q' ∣ p ^ 2 + p + 1 ∧
      (p ^ 2 + q' ^ 2 + p + q' + 1 = 5 * p * q' → p ^ 2 + q ^ 2 + p + q + 1 = 5 * p * q) := by
  have hp_dvd_sum : p ∣ p ^ 2 + q ^ 2 + p + q + 1 := by
    have h1 : p ∣ p ^ 2 + p := ⟨p + 1, by ring⟩
    simpa only [show p ^ 2 + q ^ 2 + p + q + 1 = (p ^ 2 + p) + (q ^ 2 + q + 1) by ring] using
      dvd_add h1 hp_dvd
  have hq_dvd_sum : q ∣ p ^ 2 + q ^ 2 + p + q + 1 := by
    have h1 : q ∣ q ^ 2 + q := ⟨q + 1, by ring⟩
    simpa only [show p ^ 2 + q ^ 2 + p + q + 1 = (q ^ 2 + q) + (p ^ 2 + p + 1) by ring] using
      dvd_add h1 hq_dvd
  have hpq_dvd : p * q ∣ p ^ 2 + q ^ 2 + p + q + 1 :=
    hcop.mul_dvd_of_dvd_of_dvd hp_dvd_sum hq_dvd_sum
  set k : ℕ := (p ^ 2 + q ^ 2 + p + q + 1) / (p * q)
  have hk_eq : p ^ 2 + q ^ 2 + p + q + 1 = k * p * q := by
    have h := Nat.mul_div_cancel' hpq_dvd
    dsimp only [k]; linarith
  have hnot12 : ¬ (p = 1 ∧ q = 2) := by
    rintro ⟨rfl, rfl⟩
    revert hq_dvd; decide
  have hphi_lt_q2 : p ^ 2 + p + 1 < q ^ 2 := by
    by_cases hp1 : p = 1
    · subst hp1
      have hq3 : 3 ≤ q := by omega
      nlinarith
    · nlinarith
  set q' : ℕ := (p ^ 2 + p + 1) / q
  have hqq' : q * q' = p ^ 2 + p + 1 := Nat.mul_div_cancel' hq_dvd
  have hq'_pos : 1 ≤ q' := by
    rcases Nat.eq_zero_or_pos q' with h0 | hpos
    · rw [h0, mul_zero] at hqq'; omega
    · exact hpos
  have hq'_lt : q' < q := by nlinarith
  have hsum_q : q' + q + 1 = k * p := by
    have hmul : q * (q' + q + 1) = q * (k * p) := by
      calc q * (q' + q + 1) = q * q' + q ^ 2 + q := by ring
        _ = (p ^ 2 + p + 1) + q ^ 2 + q := by rw [hqq']
        _ = p ^ 2 + q ^ 2 + p + q + 1 := by ring
        _ = k * p * q := hk_eq
        _ = q * (k * p) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
  have hp_dvd_q' : p ∣ q' ^ 2 + q' + 1 := by
    have hZ : (p : ℤ) ∣ ((q' ^ 2 + q' + 1 : ℕ) : ℤ) := by
      have hdiff : ((q' ^ 2 + q' + 1 : ℕ) : ℤ) =
          ((q ^ 2 + q + 1 : ℕ) : ℤ) + (p : ℤ) * ((k : ℤ) * ((q' : ℤ) - (q : ℤ))) := by
        have hsumZ : (q' : ℤ) + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hsum_q
        push_cast
        nlinarith [hsumZ]
      rw [hdiff]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hp_dvd) (dvd_mul_right _ _)
    exact Int.natCast_dvd_natCast.mp hZ
  have hq'_dvd : q' ∣ p ^ 2 + p + 1 := ⟨q, by rw [← hqq', mul_comm]⟩
  have hcop' : Nat.Coprime p q' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd p q' ∣ q' ^ 2 + q' + 1 := dvd_trans (Nat.gcd_dvd_left p q') hp_dvd_q'
    have hd2 : Nat.gcd p q' ∣ q' * (q' + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q') _
    have hd_one : Nat.gcd p q' ∣ 1 :=
      (Nat.dvd_add_right hd2).mp (by simpa only [sq, mul_add, mul_one] using hd1)
    exact Nat.eq_one_of_dvd_one hd_one
  refine ⟨q', hq'_pos, hq'_lt, hcop', hp_dvd_q', hq'_dvd, fun h5 ↦ ?_⟩
  have hk_q' : p ^ 2 + q' ^ 2 + p + q' + 1 = k * p * q' := by
    calc p ^ 2 + q' ^ 2 + p + q' + 1
        = (p ^ 2 + p + 1) + q' ^ 2 + q' := by ring
      _ = q * q' + q' ^ 2 + q' := by rw [hqq']
      _ = q' * (q' + q + 1) := by ring
      _ = q' * (k * p) := by rw [hsum_q]
      _ = k * p * q' := by ring
  have hk5 : k = 5 := by
    have hmul : k * (p * q') = 5 * (p * q') := by linarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) hmul
  rw [hk_eq, hk5]

private theorem vieta_phi3_plus_aux_lbdd :
    ∀ s p q : ℕ, p + q ≤ s → 1 ≤ p → 1 ≤ q → Nat.Coprime p q →
      p ∣ q ^ 2 + q + 1 → q ∣ p ^ 2 + p + 1 →
      p ^ 2 + q ^ 2 + p + q + 1 = 5 * p * q := by
  intro s
  induction s with
  | zero => intro p q hle hp; omega
  | succ s ih =>
    intro p q hle hp hq hcop hp_dvd hq_dvd
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · obtain ⟨q', hq'1, hq'lt, hcop', hpd', hqd', hback⟩ :=
        vieta_phi3_plus_step_lbdd hp hq hcop hp_dvd hq_dvd hlt
      exact hback (ih p q' (by omega) hp hq'1 hcop' hpd' hqd')
    · have hp1 : p = 1 := by simpa only [Nat.gcd_self] using hcop.gcd_eq_one
      subst hp1; decide
    · obtain ⟨p', hp'1, hp'lt, hcop', hqd', hpd', hback⟩ :=
        vieta_phi3_plus_step_lbdd hq hp hcop.symm hq_dvd hp_dvd hgt
      have h5 : p' ^ 2 + q ^ 2 + p' + q + 1 = 5 * p' * q :=
        ih p' q (by omega) hp'1 hq hcop'.symm hpd' hqd'
      have h5' : q ^ 2 + p' ^ 2 + q + p' + 1 = 5 * q * p' := by linarith
      have hres := hback h5'
      linarith

private theorem vieta_phi3_minus_aux_lbdd :
    ∀ s p q : ℕ, p + q ≤ s → 1 ≤ p → 1 ≤ q → Nat.Coprime p q →
      p ∣ q ^ 2 + q + 1 → q ∣ p ^ 2 - p + 1 →
      p ^ 2 + q ^ 2 - p + q + 1 = 3 * p * q := by
  intro s
  induction s with
  | zero => intro p q hle hp; omega
  | succ s ih =>
    intro p q hle hp hq hcop hp_dvd hq_dvd
    have hp_le_sq : p ≤ p ^ 2 := by nlinarith
    have hsum_eq : p ^ 2 + q ^ 2 - p + q + 1 = (p ^ 2 - p + 1) + (q ^ 2 + q) := by omega
    have hsum_eq2 : p ^ 2 + q ^ 2 - p + q + 1 = (p ^ 2 - p) + (q ^ 2 + q + 1) := by omega
    have hp_dvd_sum : p ∣ p ^ 2 + q ^ 2 - p + q + 1 := by
      rw [hsum_eq2]
      have h1 : p ∣ p ^ 2 - p := ⟨p - 1, by zify [hp_le_sq, hp]; ring⟩
      exact dvd_add h1 hp_dvd
    have hq_dvd_sum : q ∣ p ^ 2 + q ^ 2 - p + q + 1 := by
      rw [hsum_eq]
      exact dvd_add hq_dvd ⟨q + 1, by ring⟩
    have hpq_dvd : p * q ∣ p ^ 2 + q ^ 2 - p + q + 1 :=
      hcop.mul_dvd_of_dvd_of_dvd hp_dvd_sum hq_dvd_sum
    set k : ℕ := (p ^ 2 + q ^ 2 - p + q + 1) / (p * q)
    have hk_eq : p ^ 2 + q ^ 2 - p + q + 1 = k * p * q := by
      have h := Nat.mul_div_cancel' hpq_dvd
      dsimp only [k]; linarith
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · -- Case `p < q`: jump `q ↦ q' := (p^2 - p + 1) / q < q`
      set q' : ℕ := (p ^ 2 - p + 1) / q
      have hqq' : q * q' = p ^ 2 - p + 1 := Nat.mul_div_cancel' hq_dvd
      have hq'_pos : 1 ≤ q' := by
        rcases Nat.eq_zero_or_pos q' with h0 | hpos
        · rw [h0, mul_zero] at hqq'; omega
        · exact hpos
      have hq'_lt : q' < q := by
        have hlt_sq : p ^ 2 - p + 1 < q ^ 2 := by zify [hp_le_sq]; nlinarith
        nlinarith
      have hsum_q : q' + q + 1 = k * p := by
        have hmul : q * (q' + q + 1) = q * (k * p) := by
          calc q * (q' + q + 1) = q * q' + (q ^ 2 + q) := by ring
            _ = (p ^ 2 - p + 1) + (q ^ 2 + q) := by rw [hqq']
            _ = p ^ 2 + q ^ 2 - p + q + 1 := hsum_eq.symm
            _ = k * p * q := hk_eq
            _ = q * (k * p) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
      have hp_dvd_q' : p ∣ q' ^ 2 + q' + 1 := by
        have hZ : (p : ℤ) ∣ ((q' ^ 2 + q' + 1 : ℕ) : ℤ) := by
          have hdiff : ((q' ^ 2 + q' + 1 : ℕ) : ℤ) =
              ((q ^ 2 + q + 1 : ℕ) : ℤ) + (p : ℤ) * ((k : ℤ) * ((q' : ℤ) - (q : ℤ))) := by
            have hsumZ : (q' : ℤ) + (q : ℤ) + 1 = (k : ℤ) * (p : ℤ) := by exact_mod_cast hsum_q
            push_cast; nlinarith [hsumZ]
          rw [hdiff]
          exact dvd_add (Int.natCast_dvd_natCast.mpr hp_dvd) (dvd_mul_right _ _)
        exact Int.natCast_dvd_natCast.mp hZ
      have hq'_dvd : q' ∣ p ^ 2 - p + 1 := ⟨q, by rw [← hqq', mul_comm]⟩
      have hcop' : Nat.Coprime p q' := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd p q' ∣ q' ^ 2 + q' + 1 := dvd_trans (Nat.gcd_dvd_left p q') hp_dvd_q'
        have hd2 : Nat.gcd p q' ∣ q' * (q' + 1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q') _
        exact Nat.eq_one_of_dvd_one
          ((Nat.dvd_add_right hd2).mp (by simpa only [sq, mul_add, mul_one] using hd1))
      have hih := ih p q' (by omega) hp hq'_pos hcop' hp_dvd_q' hq'_dvd
      have hk_q' : p ^ 2 + q' ^ 2 - p + q' + 1 = k * p * q' := by
        have hsp : p ^ 2 + q' ^ 2 - p + q' + 1 = (p ^ 2 - p + 1) + q' ^ 2 + q' := by omega
        calc p ^ 2 + q' ^ 2 - p + q' + 1
            = (p ^ 2 - p + 1) + q' ^ 2 + q' := hsp
          _ = q * q' + q' ^ 2 + q' := by rw [hqq']
          _ = q' * (q' + q + 1) := by ring
          _ = q' * (k * p) := by rw [hsum_q]
          _ = k * p * q' := by ring
      have hk3 : k = 3 := by
        have hmul : k * (p * q') = 3 * (p * q') := by linarith
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) hmul
      rw [hk_eq, hk3]
    · -- Case `p = q`: coprime forces `p = q = 1`
      have hp1 : p = 1 := by simpa only [Nat.gcd_self] using hcop.gcd_eq_one
      subst hp1; decide
    · -- Case `q < p`: jump `p ↦ p' := (q^2 + q + 1) / p < p`
      set p' : ℕ := (q ^ 2 + q + 1) / p
      have hpp' : p * p' = q ^ 2 + q + 1 := Nat.mul_div_cancel' hp_dvd
      have hp'_pos : 1 ≤ p' := by
        rcases Nat.eq_zero_or_pos p' with h0 | hpos
        · rw [h0, mul_zero] at hpp'; omega
        · exact hpos
      have hp'_lt : p' < p := by
        have hlt_sq : q ^ 2 + q + 1 < p ^ 2 := by nlinarith
        nlinarith
      have hsum_p : p' + p - 1 = k * q := by
        have hpp1 : 1 ≤ p' + p := by omega
        have hmul : p * (p' + p - 1) = p * (k * q) := by
          calc p * (p' + p - 1)
              = (p ^ 2 - p) + p * p' := by zify [hp_le_sq, hpp1]; ring
            _ = (p ^ 2 - p) + (q ^ 2 + q + 1) := by rw [hpp']
            _ = p ^ 2 + q ^ 2 - p + q + 1 := hsum_eq2.symm
            _ = k * p * q := hk_eq
            _ = p * (k * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hmul
      have hp'_le_sq : p' ≤ p' ^ 2 := by nlinarith
      have hq_dvd_p' : q ∣ p' ^ 2 - p' + 1 := by
        have hZ : (q : ℤ) ∣ ((p' ^ 2 - p' + 1 : ℕ) : ℤ) := by
          have hdiff : ((p' ^ 2 - p' + 1 : ℕ) : ℤ) =
              ((p ^ 2 - p + 1 : ℕ) : ℤ) + (q : ℤ) * ((k : ℤ) * ((p' : ℤ) - (p : ℤ))) := by
            have hsumZ : (p' : ℤ) + (p : ℤ) - 1 = (k : ℤ) * (q : ℤ) := by
              have : 1 ≤ p' + p := by omega
              zify [this] at hsum_p
              exact hsum_p
            zify [hp'_le_sq, hp_le_sq]
            nlinarith [hsumZ]
          rw [hdiff]
          exact dvd_add (Int.natCast_dvd_natCast.mpr hq_dvd) (dvd_mul_right _ _)
        exact Int.natCast_dvd_natCast.mp hZ
      have hp'_dvd : p' ∣ q ^ 2 + q + 1 := ⟨p, by rw [← hpp', mul_comm]⟩
      have hcop' : Nat.Coprime p' q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd p' q ∣ p' ^ 2 - p' + 1 := dvd_trans (Nat.gcd_dvd_right p' q) hq_dvd_p'
        have hd2 : Nat.gcd p' q ∣ p' ^ 2 - p' :=
          dvd_trans (Nat.gcd_dvd_left p' q) ⟨p' - 1, by zify [hp'_le_sq, hp'_pos]; ring⟩
        have hd_one : Nat.gcd p' q ∣ 1 := by
          have : (p' ^ 2 - p' + 1) - (p' ^ 2 - p') = 1 := by omega
          rw [← this]
          exact Nat.dvd_sub hd1 hd2
        exact Nat.eq_one_of_dvd_one hd_one
      have hih := ih p' q (by omega) hp'_pos hq hcop' hp'_dvd hq_dvd_p'
      have hk_p' : p' ^ 2 + q ^ 2 - p' + q + 1 = k * p' * q := by
        have hsp : p' ^ 2 + q ^ 2 - p' + q + 1 = (p' ^ 2 - p') + (q ^ 2 + q + 1) := by omega
        calc p' ^ 2 + q ^ 2 - p' + q + 1
            = (p' ^ 2 - p') + (q ^ 2 + q + 1) := hsp
          _ = (p' ^ 2 - p') + p * p' := by rw [hpp']
          _ = p' * (p' + p - 1) := by zify [hp'_le_sq, hp'_pos, (by omega : 1 ≤ p' + p)]; ring
          _ = p' * (k * q) := by rw [hsum_p]
          _ = k * p' * q := by ring
      have hk3 : k = 3 := by
        have hmul : k * (p' * q) = 3 * (p' * q) := by linarith
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) hmul
      rw [hk_eq, hk3]

/-- **Block 1 (`L1-VietaPhi3`)**: Pure-`ℕ` Reciprocal-`Φ₃` Vieta-jumping classification.
For coprime positive integers `p, q` with `p ∣ q² + q + 1`:
1. If `q ∣ p² + p + 1`, then `p² + q² + p + q + 1 = 5 p q`, `2 ≤ p → q < 5 p`, `2 ≤ q → p < 5 q`.
2. If `q ∣ p² - p + 1`, then `p² + q² - p + q + 1 = 3 p q`, `2 ≤ p → q < 3 p`, `2 ≤ q → p < 3 q`. -/
theorem reciprocal_phi3_vieta_jumping_pure_nat {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hp_dvd : p ∣ q ^ 2 + q + 1) :
    (q ∣ p ^ 2 + p + 1 →
      p ^ 2 + q ^ 2 + p + q + 1 = 5 * p * q ∧
      (2 ≤ p → q < 5 * p) ∧ (2 ≤ q → p < 5 * q)) ∧
    (q ∣ p ^ 2 - p + 1 →
      p ^ 2 + q ^ 2 - p + q + 1 = 3 * p * q ∧
      (2 ≤ p → q < 3 * p) ∧ (2 ≤ q → p < 3 * q)) := by
  refine ⟨fun hq_dvd ↦ ?_, fun hq_dvd ↦ ?_⟩
  · have h5 := vieta_phi3_plus_aux_lbdd (p + q) p q le_rfl hp hq hcop hp_dvd hq_dvd
    refine ⟨h5, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · nlinarith
    · nlinarith
  · have h3 := vieta_phi3_minus_aux_lbdd (p + q) p q le_rfl hp hq hcop hp_dvd hq_dvd
    have hp_le_sq : p ≤ p ^ 2 := by nlinarith only [hp]
    have hp_le_sqq : p ≤ p ^ 2 + q ^ 2 := by omega
    have h3Z : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 - (p : ℤ) + (q : ℤ) + 1 = 3 * (p : ℤ) * (q : ℤ) := by
      zify [hp_le_sqq] at h3; linarith
    refine ⟨h3, fun hp2 ↦ ?_, fun hq2 ↦ ?_⟩
    · have hq_sq_lt : (q : ℤ) ^ 2 < 3 * (p : ℤ) * (q : ℤ) := by nlinarith only [h3Z, hp2, hq]
      have hq_lt : (q : ℤ) < 3 * (p : ℤ) := by nlinarith only [hq_sq_lt, hq]
      omega
    · by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have h3Z' : (3 * (q : ℤ)) ^ 2 + (q : ℤ) ^ 2 - 3 * (q : ℤ) + (q : ℤ) + 1 =
            3 * (3 * (q : ℤ)) * (q : ℤ) := by
          push_cast at h3Z; linarith
        nlinarith only [h3Z', hq2]
      · have hp_ge : 3 * (q : ℤ) + 1 ≤ (p : ℤ) := by omega
        nlinarith only [h3Z, hp_ge, hq2]

/-! ### Block 2 (`L2-Card4Kill`) — Shared `S₁ˢ` Anatomy & Total 0-`Poly` Annihilation of `|S_p| = 4` -/

private theorem alpha_five_sqfreeS_anatomy_lbdd
    {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) (hp12 : P.p % 12 = 1) (hp37 : 37 ≤ P.p)
    {s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ}
    (hs₀_pos : 0 < s₀) (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂) (_hsB_pos : 0 < sB)
    (_hy₀_pos : 0 < y₀) (hz₁_pos : 0 < z₁) (_hz₂_pos : 0 < z₂) (_hy_pos : 0 < y)
    (_hs₀_sf : Squarefree s₀) (_hs₁_sf : Squarefree s₁) (hs₂_sf : Squarefree s₂)
    (hF0 : (P.p + 1) / 2 = s₀ * y₀ ^ 2) (hF1 : P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2)
    (hF2 : P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2) (hsBy2 : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2)
    (hPs : P.s = s₂ * sB) (hPv : P.v = z₂ * y) (hsB_eq : sB = s₀ * s₁)
    (T : Finset ℕ) (hT_sub : T ⊆ eulerPreimagesSqfreeS P) :
    T.card ≤ 3 ∧
    (T.card = 3 →
      ∃ q₂ q₃ q₄ q₄' t₂ : ℕ,
        q₂ ∈ T ∧ q₃ ∈ T ∧ q₄ ∈ T ∧ q₂ ≠ q₃ ∧ q₂ ≠ q₄ ∧ q₃ ≠ q₄ ∧
        q₂ + q₃ = 3 * P.p - 1 ∧ q₂ * q₃ = P.p ^ 2 - P.p + 1 ∧ s₁ = q₂ * q₃ ∧ z₁ = 1 ∧
        q₄ + q₄' = 5 * P.p - 1 ∧ q₄ * q₄' = P.p ^ 2 + P.p + 1 ∧
        s₂ = 3 * q₄ * t₂ ∧ 0 < t₂ ∧ ¬ (3 ∣ t₂) ∧ ¬ (3 ∣ s₀) ∧
        3 * t₂ * z₂ ^ 2 = q₄' ∧ P.v = y₀ * z₂ ∧ P.s = 3 * s₀ * t₂ * q₂ * q₃ * q₄ ∧
        6 * s₀ * t₂ * P.v ^ 2 = (P.p + 1) * q₄' ∧ P.v < P.p ∧
        P.p ^ 2 + P.p + 7 ∣ P.s * P.u ^ 2 ∧ 9 ∣ P.p ^ 2 + P.p + 7) := by
  classical
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hp_le_sq : P.p ≤ P.p ^ 2 := by nlinarith
  have hPs_prod : P.s = s₀ * s₁ * s₂ := by rw [hPs, hsB_eq]; ring
  have hy_eq : y = y₀ * z₁ := by
    have hsq : y ^ 2 = (y₀ * z₁) ^ 2 := by
      rw [hsB_eq] at hsBy2
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hs₀_pos hs₁_pos) hsBy2
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  have h3_ndvd_s0 : ¬ (3 ∣ s₀) := by
    intro h3
    have h2 : 2 * ((P.p + 1) / 2) = P.p + 1 := by omega
    have : 3 ∣ P.p + 1 := by
      rw [← h2, hF0]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3 _) 2
    omega
  have h3_dvd_phi2 : 3 ∣ P.p ^ 2 + P.p + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, P.p = 3 * k + 1 := ⟨P.p / 3, by omega⟩
    exact ⟨3 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
  have h9_ndvd_phi2 : ¬ (9 ∣ P.p ^ 2 + P.p + 1) := by
    obtain ⟨k, hk⟩ : ∃ k, P.p = 3 * k + 1 := ⟨P.p / 3, by omega⟩
    rw [hk]
    intro h9
    have hmod : (3 * k + 1) ^ 2 + (3 * k + 1) + 1 = 9 * (k ^ 2 + k) + 3 := by ring
    rw [hmod] at h9
    have : 9 ∣ 3 := (Nat.dvd_add_right ⟨k ^ 2 + k, rfl⟩).mp h9
    revert this; decide
  have h3_dvd_s2 : 3 ∣ s₂ := by
    have h3m : 3 ∣ s₂ * z₂ ^ 2 := hF2 ▸ h3_dvd_phi2
    rcases Nat.prime_three.dvd_mul.mp h3m with h | h
    · exact h
    · exfalso
      have h3z : 3 ∣ z₂ := Nat.prime_three.dvd_of_dvd_pow h
      exact h9_ndvd_phi2 (hF2 ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h3z 2) s₂)
  set T₁ : Finset ℕ := T.filter (fun q ↦ q ∣ s₁)
  set T₂ : Finset ℕ := T.filter (fun q ↦ q ∣ s₂)
  have hq_props : ∀ q ∈ T,
      q.Prime ∧ P.m.factorization q = 1 ∧ q ∣ P.s ∧ P.p ∣ q ^ 2 + q + 1 ∧ Nat.Coprime P.p q ∧
      q ≠ 3 ∧ (q ∣ s₁ ∨ q ∣ s₂) := by
    intro q hqT
    have hqS := hT_sub hqT
    have hqE : q ∈ eulerPreimages P := (Finset.mem_filter.mp hqS).1
    have hq_s : q ∣ P.s := (Finset.mem_filter.mp hqS).2.1
    have hq_e1 : P.m.factorization q = 1 := (Finset.mem_filter.mp hqS).2.2
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hqE).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hp_dvd_q : P.p ∣ q ^ 2 + q + 1 := by
      have h1 := (Finset.mem_filter.mp hqE).2
      rw [hq_e1, mul_one, sigma_sq_eq_phi3_lbdd hq_pr] at h1
      exact h1
    have hcop : Nat.Coprime P.p q := by
      have hndvd : ¬ (P.p ∣ q) := by
        intro h
        have hpm : P.p ∣ P.m := dvd_trans h (Nat.dvd_of_mem_primeFactors hqm)
        exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
      exact P.hp_prime.coprime_iff_not_dvd.mpr hndvd
    have hq_ne3 : q ≠ 3 := by
      rintro rfl
      have h13 : P.p ∣ 13 := by simpa using hp_dvd_q
      have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h13
      omega
    have hndvd_s0 : ¬ (q ∣ s₀) := by
      intro hqs0
      exact hB.halpha5_div.1 q hqE hq_e1 (hF0.symm ▸ dvd_mul_of_dvd_left hqs0 _)
    have h12 : q ∣ s₁ ∨ q ∣ s₂ := by
      rw [hPs_prod] at hq_s
      rcases hq_pr.dvd_mul.mp hq_s with h01 | h2
      · exact Or.inl ((hq_pr.dvd_mul.mp h01).resolve_left hndvd_s0)
      · exact Or.inr h2
    exact ⟨hq_pr, hq_e1, hq_s, hp_dvd_q, hcop, hq_ne3, h12⟩
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hq_pr := (hq_props q (Finset.mem_filter.mp h1).1).1
    have hcop := (hq_props q (Finset.mem_filter.mp h1).1).2.2.2.2.1
    have hd1 : q ∣ P.p ^ 2 - P.p + 1 := hF1.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp h1).2 _
    have hd2 : q ∣ P.p ^ 2 + P.p + 1 := hF2.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp h2).2 _
    have hdiff : (P.p ^ 2 + P.p + 1) - (P.p ^ 2 - P.p + 1) = 2 * P.p := by omega
    have hd2p : q ∣ 2 * P.p := hdiff ▸ Nat.dvd_sub hd2 hd1
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      have hodd1 : Odd (P.p ^ 2 + P.p + 1) := by
        obtain ⟨t, ht⟩ : ∃ t, P.p = 2 * t + 1 := ⟨P.p / 2, by omega⟩
        exact ⟨2 * t ^ 2 + 3 * t + 1, by rw [ht]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hodd1) (even_iff_two_dvd.mpr hd2)
    have hd_p : q ∣ P.p := (hq_pr.dvd_mul.mp hd2p).resolve_left
      (fun h2' ↦ hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h2'))
    exact hq_pr.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_p)
  have hunion : T₁ ∪ T₂ = T := by
    ext q
    simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases (hq_props q h).2.2.2.2.2.2 with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hT1_vieta : ∀ q ∈ T₁, P.p ^ 2 + q ^ 2 - P.p + q + 1 = 3 * P.p * q := by
    intro q hq1
    have hqT := (Finset.mem_filter.mp hq1).1
    obtain ⟨hq_pr, _, _, hp_dvd_q, hcop, _, _⟩ := hq_props q hqT
    have hq_dvd : q ∣ P.p ^ 2 - P.p + 1 :=
      hF1.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hq1).2 _
    exact ((reciprocal_phi3_vieta_jumping_pure_nat P.hp_prime.one_le hq_pr.one_le hcop hp_dvd_q).2
      hq_dvd).1
  have hT2_vieta : ∀ q ∈ T₂, P.p ^ 2 + q ^ 2 + P.p + q + 1 = 5 * P.p * q := by
    intro q hq2
    have hqT := (Finset.mem_filter.mp hq2).1
    obtain ⟨hq_pr, _, _, hp_dvd_q, hcop, _, _⟩ := hq_props q hqT
    have hq_dvd : q ∣ P.p ^ 2 + P.p + 1 :=
      hF2.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hq2).2 _
    exact ((reciprocal_phi3_vieta_jumping_pure_nat P.hp_prime.one_le hq_pr.one_le hcop hp_dvd_q).1
      hq_dvd).1
  have hT1_pair : ∀ q_a ∈ T₁, ∀ q_b ∈ T₁, q_a ≠ q_b →
      q_a + q_b = 3 * P.p - 1 ∧ q_a * q_b = P.p ^ 2 - P.p + 1 := by
    intro q_a ha q_b hb hne
    have hva := hT1_vieta q_a ha
    have hvb := hT1_vieta q_b hb
    have hfa : (P.p : ℤ) ^ 2 + (q_a : ℤ) ^ 2 - (P.p : ℤ) + (q_a : ℤ) + 1 =
        3 * (P.p : ℤ) * (q_a : ℤ) := by
      have hle : P.p ≤ P.p ^ 2 + q_a ^ 2 := by omega
      zify [hle] at hva; linarith
    have hfb : (P.p : ℤ) ^ 2 + (q_b : ℤ) ^ 2 - (P.p : ℤ) + (q_b : ℤ) + 1 =
        3 * (P.p : ℤ) * (q_b : ℤ) := by
      have hle : P.p ≤ P.p ^ 2 + q_b ^ 2 := by omega
      zify [hle] at hvb; linarith
    have hsumZ : (q_a : ℤ) + (q_b : ℤ) = 3 * (P.p : ℤ) - 1 := by
      have hfac : ((q_a : ℤ) - (q_b : ℤ)) * ((q_a : ℤ) + (q_b : ℤ) - (3 * (P.p : ℤ) - 1)) = 0 := by
        linear_combination hfa - hfb
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd (by omega) hne
      · linarith
    have hsum : q_a + q_b = 3 * P.p - 1 := by omega
    have hprodZ : (q_a : ℤ) * (q_b : ℤ) = (P.p : ℤ) ^ 2 - (P.p : ℤ) + 1 := by
      linear_combination -hfa + (q_a : ℤ) * hsumZ
    have hprod : q_a * q_b = P.p ^ 2 - P.p + 1 := by zify [hp_le_sq]; exact hprodZ
    exact ⟨hsum, hprod⟩
  have hT1_le2 : T₁.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ T₁.card := by omega
    obtain ⟨q_a, ha, q_b, hb, q_c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < T₁.card)
    have h1 := (hT1_pair q_a ha q_b hb hab).1
    have h2 := (hT1_pair q_a ha q_c hc hac).1
    omega
  have hT2_le1 : T₂.card ≤ 1 := by
    by_contra hgt
    obtain ⟨q_a, ha, q_b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T₂.card)
    have hva := hT2_vieta q_a ha
    have hvb := hT2_vieta q_b hb
    have hfa : (P.p : ℤ) ^ 2 + (q_a : ℤ) ^ 2 + (P.p : ℤ) + (q_a : ℤ) + 1 =
        5 * (P.p : ℤ) * (q_a : ℤ) := by exact_mod_cast hva
    have hfb : (P.p : ℤ) ^ 2 + (q_b : ℤ) ^ 2 + (P.p : ℤ) + (q_b : ℤ) + 1 =
        5 * (P.p : ℤ) * (q_b : ℤ) := by exact_mod_cast hvb
    have hsumZ : (q_a : ℤ) + (q_b : ℤ) = 5 * (P.p : ℤ) - 1 := by
      have hfac : ((q_a : ℤ) - (q_b : ℤ)) * ((q_a : ℤ) + (q_b : ℤ) - (5 * (P.p : ℤ) - 1)) = 0 := by
        linear_combination hfa - hfb
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd (by omega) hne
      · linarith
    have hprod : q_a * q_b = P.p ^ 2 + P.p + 1 := by
      have hprodZ : (q_a : ℤ) * (q_b : ℤ) = (P.p : ℤ) ^ 2 + (P.p : ℤ) + 1 := by
        linear_combination -hfa + (q_a : ℤ) * hsumZ
      exact_mod_cast hprodZ
    have h3ab : 3 ∣ q_a * q_b := hprod.symm ▸ h3_dvd_phi2
    rcases Nat.prime_three.dvd_mul.mp h3ab with h3a | h3b
    · have hqa_pr := (hq_props q_a (Finset.mem_filter.mp ha).1).1
      have hqa_ne3 := (hq_props q_a (Finset.mem_filter.mp ha).1).2.2.2.2.2.1
      exact hqa_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqa_pr).mp h3a).symm
    · have hqb_pr := (hq_props q_b (Finset.mem_filter.mp hb).1).1
      have hqb_ne3 := (hq_props q_b (Finset.mem_filter.mp hb).1).2.2.2.2.2.1
      exact hqb_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqb_pr).mp h3b).symm
  have hT_card_eq : T.card = T₁.card + T₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨by omega, fun hT3 ↦ ?_⟩
  have hT1_eq2 : T₁.card = 2 := by omega
  have hT2_eq1 : T₂.card = 1 := by omega
  obtain ⟨q₂, q₃, hq23_ne, hT1_eq⟩ := Finset.card_eq_two.mp hT1_eq2
  obtain ⟨q₄, hT2_eq⟩ := Finset.card_eq_one.mp hT2_eq1
  have hq2_T1 : q₂ ∈ T₁ := by rw [hT1_eq]; exact Finset.mem_insert_self _ _
  have hq3_T1 : q₃ ∈ T₁ := by rw [hT1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hq4_T2 : q₄ ∈ T₂ := by rw [hT2_eq]; exact Finset.mem_singleton_self _
  have hq2_T : q₂ ∈ T := (Finset.mem_filter.mp hq2_T1).1
  have hq3_T : q₃ ∈ T := (Finset.mem_filter.mp hq3_T1).1
  have hq4_T : q₄ ∈ T := (Finset.mem_filter.mp hq4_T2).1
  have hq24_ne : q₂ ≠ q₄ := fun h ↦ Finset.disjoint_left.mp hdisj hq2_T1 (h ▸ hq4_T2)
  have hq34_ne : q₃ ≠ q₄ := fun h ↦ Finset.disjoint_left.mp hdisj hq3_T1 (h ▸ hq4_T2)
  obtain ⟨h23_sum, h23_prod⟩ := hT1_pair q₂ hq2_T1 q₃ hq3_T1 hq23_ne
  have hq2_pr := (hq_props q₂ hq2_T).1
  have hq3_pr := (hq_props q₃ hq3_T).1
  have hq4_pr := (hq_props q₄ hq4_T).1
  have hq4_ne3 := (hq_props q₄ hq4_T).2.2.2.2.2.1
  have hq23_dvd_s1 : q₂ * q₃ ∣ s₁ :=
    ((Nat.coprime_primes hq2_pr hq3_pr).mpr hq23_ne).mul_dvd_of_dvd_of_dvd
      (Finset.mem_filter.mp hq2_T1).2 (Finset.mem_filter.mp hq3_T1).2
  have hs1_eq : s₁ = q₂ * q₃ ∧ z₁ = 1 := by
    have hle : q₂ * q₃ ≤ s₁ := Nat.le_of_dvd hs₁_pos hq23_dvd_s1
    have hmul : s₁ * z₁ ^ 2 = q₂ * q₃ := hF1.symm.trans h23_prod.symm
    have hz1 : z₁ ^ 2 = 1 := by nlinarith only [hle, hmul, hs₁_pos, hz₁_pos]
    have hz1' : z₁ = 1 := by nlinarith only [hz1, hz₁_pos]
    exact ⟨by rw [hz1', one_pow, mul_one] at hmul; exact hmul, hz1'⟩
  have hq4_v := hT2_vieta q₄ hq4_T2
  set q₄' : ℕ := (P.p ^ 2 + P.p + 1) / q₄
  have hq4_dvd_phi2 : q₄ ∣ P.p ^ 2 + P.p + 1 :=
    hF2.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hq4_T2).2 _
  have hq4q4' : q₄ * q₄' = P.p ^ 2 + P.p + 1 := Nat.mul_div_cancel' hq4_dvd_phi2
  have hq4_sum : q₄ + q₄' = 5 * P.p - 1 := by
    have hmul : q₄ * (q₄ + q₄' + 1) = q₄ * (5 * P.p) := by
      calc q₄ * (q₄ + q₄' + 1) = q₄ ^ 2 + q₄ * q₄' + q₄ := by ring
        _ = q₄ ^ 2 + (P.p ^ 2 + P.p + 1) + q₄ := by rw [hq4q4']
        _ = P.p ^ 2 + q₄ ^ 2 + P.p + q₄ + 1 := by ring
        _ = 5 * P.p * q₄ := hq4_v
        _ = q₄ * (5 * P.p) := by ring
    have hadd := Nat.eq_of_mul_eq_mul_left hq4_pr.pos hmul
    omega
  have h3q4_dvd_s2 : 3 * q₄ ∣ s₂ :=
    ((Nat.coprime_primes Nat.prime_three hq4_pr).mpr hq4_ne3.symm).mul_dvd_of_dvd_of_dvd
      h3_dvd_s2 (Finset.mem_filter.mp hq4_T2).2
  set t₂ : ℕ := s₂ / (3 * q₄)
  have hs2_eq : s₂ = 3 * q₄ * t₂ := (Nat.mul_div_cancel' h3q4_dvd_s2).symm
  have ht2_pos : 0 < t₂ := by
    rcases Nat.eq_zero_or_pos t₂ with h0 | hpos
    · rw [h0, mul_zero] at hs2_eq; omega
    · exact hpos
  have h3_ndvd_t2 : ¬ (3 ∣ t₂) := by
    intro h3t
    have h9s2 : 9 ∣ s₂ := by
      rw [hs2_eq]
      rcases h3t with ⟨c, hc⟩
      exact ⟨q₄ * c, by rw [hc]; ring⟩
    exact Nat.prime_three.not_isUnit (hs₂_sf 3 (by simpa only [show 3 * 3 = 9 by decide] using h9s2))
  have h3t2z2 : 3 * t₂ * z₂ ^ 2 = q₄' := by
    have hmul : q₄ * (3 * t₂ * z₂ ^ 2) = q₄ * q₄' := by
      calc q₄ * (3 * t₂ * z₂ ^ 2) = (3 * q₄ * t₂) * z₂ ^ 2 := by ring
        _ = s₂ * z₂ ^ 2 := by rw [← hs2_eq]
        _ = P.p ^ 2 + P.p + 1 := hF2.symm
        _ = q₄ * q₄' := hq4q4'.symm
    exact Nat.eq_of_mul_eq_mul_left hq4_pr.pos hmul
  have hPv_eq : P.v = y₀ * z₂ := by rw [hPv, hy_eq, hs1_eq.2, mul_one, mul_comm]
  have hPs_eq : P.s = 3 * s₀ * t₂ * q₂ * q₃ * q₄ := by
    rw [hPs_prod, hs1_eq.1, hs2_eq]; ring
  have h6v2 : 6 * s₀ * t₂ * P.v ^ 2 = (P.p + 1) * q₄' := by
    have h2F0 : 2 * s₀ * y₀ ^ 2 = P.p + 1 := by
      have h2 : 2 * ((P.p + 1) / 2) = P.p + 1 := by omega
      rw [hF0] at h2; linarith
    calc 6 * s₀ * t₂ * P.v ^ 2 = (2 * s₀ * y₀ ^ 2) * (3 * t₂ * z₂ ^ 2) := by rw [hPv_eq]; ring
      _ = (P.p + 1) * q₄' := by rw [h2F0, h3t2z2]
  have hPv_lt_p : P.v < P.p := by
    have h6v2_lt : 6 * P.v ^ 2 < 6 * P.p ^ 2 := by
      have hq4'_lt : q₄' < 5 * P.p := by omega
      have h1 : 6 * P.v ^ 2 ≤ 6 * s₀ * t₂ * P.v ^ 2 := by
        have hst : 1 ≤ s₀ * t₂ := Nat.mul_pos hs₀_pos ht2_pos
        calc 6 * P.v ^ 2 = 1 * (6 * P.v ^ 2) := (one_mul _).symm
          _ ≤ (s₀ * t₂) * (6 * P.v ^ 2) := Nat.mul_le_mul_right _ hst
          _ = 6 * s₀ * t₂ * P.v ^ 2 := by ring
      have h2 : (P.p + 1) * q₄' < (P.p + 1) * (5 * P.p) :=
        Nat.mul_lt_mul_of_pos_left hq4'_lt (by omega)
      nlinarith only [h1, h2, h6v2, hp37]
    nlinarith only [h6v2_lt]
  -- Divisibility `P.p ^ 2 + P.p + 7 ∣ P.s * P.u ^ 2` and `9 ∣ P.p ^ 2 + P.p + 7`:
  have hq2_e1 := (hq_props q₂ hq2_T).2.1
  have hq3_e1 := (hq_props q₃ hq3_T).2.1
  have hq2_s := (hq_props q₂ hq2_T).2.2.1
  have hq3_s := (hq_props q₃ hq3_T).2.2.1
  have hm_pos : 0 < P.m := m_pos_lbdd P
  have hq2_dvd_m : q₂ ∣ P.m := dvd_trans hq2_s ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
  have hq3_dvd_m : q₃ ∣ P.m := dvd_trans hq3_s ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
  have hq23_dvd_m : q₂ * q₃ ∣ P.m :=
    ((Nat.coprime_primes hq2_pr hq3_pr).mpr hq23_ne).mul_dvd_of_dvd_of_dvd hq2_dvd_m hq3_dvd_m
  set m' : ℕ := P.m / (q₂ * q₃)
  have hm_split : P.m = q₂ * q₃ * m' := (Nat.mul_div_cancel' hq23_dvd_m).symm
  have hm'_pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | hpos
    · rw [h0, mul_zero] at hm_split; omega
    · exact hpos
  have hcop_q2_m' : Nat.Coprime q₂ m' := by
    refine hq2_pr.coprime_iff_not_dvd.mpr fun h ↦ ?_
    have h2 : q₂ ^ 2 ∣ P.m := by
      rw [hm_split]; rcases h with ⟨c, hc⟩; exact ⟨q₃ * c, by rw [hc]; ring⟩
    have := (hq2_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
    omega
  have hcop_q3_m' : Nat.Coprime q₃ m' := by
    refine hq3_pr.coprime_iff_not_dvd.mpr fun h ↦ ?_
    have h2 : q₃ ^ 2 ∣ P.m := by
      rw [hm_split]; rcases h with ⟨c, hc⟩; exact ⟨q₂ * c, by rw [hc]; ring⟩
    have := (hq3_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
    omega
  have hσ_dvd : σ 1 (q₂ ^ 2) * σ 1 (q₃ ^ 2) ∣ P.p ^ 5 * (P.s * P.u ^ 2) := by
    have hm2_split : P.m ^ 2 = q₂ ^ 2 * q₃ ^ 2 * m' ^ 2 := by rw [hm_split]; ring
    have hcop23 : Nat.Coprime (q₂ ^ 2) (q₃ ^ 2) :=
      ((Nat.coprime_primes hq2_pr hq3_pr).mpr hq23_ne).pow 2 2
    have hcop23_m' : Nat.Coprime (q₂ ^ 2 * q₃ ^ 2) (m' ^ 2) :=
      (hcop_q2_m'.pow 2 2).mul_left (hcop_q3_m'.pow 2 2)
    have hσm : σ 1 (P.m ^ 2) = σ 1 (q₂ ^ 2) * σ 1 (q₃ ^ 2) * σ 1 (m' ^ 2) := by
      rw [hm2_split, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop23_m',
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop23]
    have hσm_eq : σ 1 (P.m ^ 2) = P.p ^ 5 * (P.s * P.u ^ 2) := by
      dsimp only [OddPerfectParams.m]
      rw [P.hsigma_m, hB.hα5]; ring
    exact ⟨σ 1 (m' ^ 2), by rw [← hσm_eq, hσm]⟩
  have hp_le_3q2 : P.p ≤ 3 * q₂ + 1 := by
    have h := hT1_vieta q₂ hq2_T1
    have hle : P.p ≤ P.p ^ 2 + q₂ ^ 2 := by omega
    zify [hle] at h
    have hpos1 : 0 < (q₂ : ℤ) ^ 2 + (q₂ : ℤ) + 1 := by positivity
    have hpos2 : 0 < (P.p : ℤ) * (3 * (q₂ : ℤ) + 1 - (P.p : ℤ)) := by linarith
    nlinarith only [hpos2, hp_pos]
  have hp_le_3q3 : P.p ≤ 3 * q₃ + 1 := by
    have h := hT1_vieta q₃ hq3_T1
    have hle : P.p ≤ P.p ^ 2 + q₃ ^ 2 := by omega
    zify [hle] at h
    have hpos1 : 0 < (q₃ : ℤ) ^ 2 + (q₃ : ℤ) + 1 := by positivity
    have hpos2 : 0 < (P.p : ℤ) * (3 * (q₃ : ℤ) + 1 - (P.p : ℤ)) := by linarith
    nlinarith only [hpos2, hp_pos]
  set L₂ : ℕ := 3 * q₂ + 1 - P.p
  set L₃ : ℕ := 3 * q₃ + 1 - P.p
  have hσ2_eq : σ 1 (q₂ ^ 2) = P.p * L₂ := by
    rw [sigma_sq_eq_phi3_lbdd hq2_pr]
    dsimp only [L₂]
    have h := hT1_vieta q₂ hq2_T1
    have hle : P.p ≤ P.p ^ 2 + q₂ ^ 2 := by omega
    zify [hle, hp_le_3q2] at h ⊢
    linarith
  have hσ3_eq : σ 1 (q₃ ^ 2) = P.p * L₃ := by
    rw [sigma_sq_eq_phi3_lbdd hq3_pr]
    dsimp only [L₃]
    have h := hT1_vieta q₃ hq3_T1
    have hle : P.p ≤ P.p ^ 2 + q₃ ^ 2 := by omega
    zify [hle, hp_le_3q3] at h ⊢
    linarith
  have hL23_eq : L₂ * L₃ = P.p ^ 2 + P.p + 7 := by
    dsimp only [L₂, L₃]
    zify [hp_le_3q2, hp_le_3q3]
    have hsZ : (q₂ : ℤ) + (q₃ : ℤ) = 3 * (P.p : ℤ) - 1 := by omega
    have hpZ : (q₂ : ℤ) * (q₃ : ℤ) = (P.p : ℤ) ^ 2 - (P.p : ℤ) + 1 := by
      zify [hp_le_sq] at h23_prod; exact h23_prod
    have h1 : (3 * (q₂ : ℤ) + 1 - (P.p : ℤ)) * (3 * (q₃ : ℤ) + 1 - (P.p : ℤ)) =
        9 * ((q₂ : ℤ) * (q₃ : ℤ)) + 3 * (1 - (P.p : ℤ)) * ((q₂ : ℤ) + (q₃ : ℤ)) +
          (1 - (P.p : ℤ)) ^ 2 := by ring
    rw [h1, hsZ, hpZ]; ring
  have hcop_L2 : Nat.Coprime L₂ P.p := by
    refine (P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
    have hsq : P.p ^ 2 ∣ q₂ ^ 2 + q₂ + 1 := by
      rw [← sigma_sq_eq_phi3_lbdd hq2_pr, hσ2_eq, sq]
      exact mul_dvd_mul_left P.p h
    exact hB.hphi3_not_sq q₂ hq2_pr (dvd_mul_of_dvd_left hq2_s P.v) hsq
  have hcop_L3 : Nat.Coprime L₃ P.p := by
    refine (P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
    have hsq : P.p ^ 2 ∣ q₃ ^ 2 + q₃ + 1 := by
      rw [← sigma_sq_eq_phi3_lbdd hq3_pr, hσ3_eq, sq]
      exact mul_dvd_mul_left P.p h
    exact hB.hphi3_not_sq q₃ hq3_pr (dvd_mul_of_dvd_left hq3_s P.v) hsq
  have hL23_dvd : P.p ^ 2 + P.p + 7 ∣ P.s * P.u ^ 2 := by
    rw [← hL23_eq]
    have h1 : L₂ * L₃ ∣ P.p ^ 5 * (P.s * P.u ^ 2) := by
      rw [hσ2_eq, hσ3_eq] at hσ_dvd
      exact dvd_trans ⟨P.p ^ 2, by ring⟩ hσ_dvd
    exact ((hcop_L2.mul_left hcop_L3).pow_right 5).dvd_of_dvd_mul_left h1
  have h9_dvd : 9 ∣ P.p ^ 2 + P.p + 7 := by
    obtain ⟨k, hk⟩ : ∃ k, P.p = 3 * k + 1 := ⟨P.p / 3, by omega⟩
    exact ⟨k ^ 2 + k + 1, by rw [hk]; ring⟩
  exact ⟨q₂, q₃, q₄, q₄', t₂, hq2_T, hq3_T, hq4_T, hq23_ne, hq24_ne, hq34_ne,
    h23_sum, h23_prod, hs1_eq.1, hs1_eq.2, hq4_sum, hq4q4', hs2_eq, ht2_pos, h3_ndvd_t2,
    h3_ndvd_s0, h3t2z2, hPv_eq, hPs_eq, h6v2, hPv_lt_p, hL23_dvd, h9_dvd⟩

/-- **Block 2 (`L2-Card4Kill` — HEADLINE 0-`Poly` ANNIHILATION WITH ALL 3 ORACLE-1 REPAIRS!)**:
100% of `|S_p| = 4` in `ResLockBAlpha5` is eliminated at ZERO threshold increase
(`n < K (1 / 96) ^ 209`, 0 `Poly`). -/
theorem resLockBAlpha5_card4_total_annihilation_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hB : ResLockBAlpha5 a b R S n P)
    (hcard4 : (eulerPreimages P).card = 4) :
    (n : ℝ) < K (1 / 96) ^ 209 := by
  have _ := hperf
  by_contra hge
  push Not at hge
  have hK19 : (19 : ℝ) < K (1 / 96) := nineteen_lt_K_96_lbdd K hABC
  have hK1 : 1 < K (1 / 96) := by linarith
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have h := n_lt_p_pow_3α_lbdd P hm_lt
    rwa [hB.hα5] at h
  have hmaster := resLockBAlpha5_complete_zero_poly_master K hABC hodd hB hge
  have hp12 : P.p % 12 = 1 := hmaster.1
  -- Oracle-1 Repair #1: handle `P.p = 13` explicitly (`13^15 < 19^209 < K(1/96)^209`)
  have hp_ne13 : P.p ≠ 13 := by
    intro h13
    have hlt : (n : ℝ) < K (1 / 96) ^ 209 := by
      calc (n : ℝ) < (P.p : ℝ) ^ 15 := hn15
        _ = (13 : ℝ) ^ 15 := by rw [h13]; norm_num
        _ < (19 : ℝ) ^ 15 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
        _ ≤ (19 : ℝ) ^ 209 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ < K (1 / 96) ^ 209 := pow_lt_pow_left₀ hK19 (by norm_num) (by decide)
    linarith
  have hp37 : 37 ≤ P.p := by
    have hp13 := hB.hp13
    have hne25 : P.p ≠ 25 := fun h ↦ absurd (h ▸ P.hp_prime) (by norm_num)
    omega
  obtain ⟨q₁, hq₁, hv₁2, hq₁_u, he₁_12, hrest⟩ :=
    resLockBAlpha5_card4_structural_collapse_abc K hABC hodd hB hcard4 hge
  have hq₁m : q₁ ∈ P.m.primeFactors := (Finset.mem_filter.mp hq₁).1
  have hq₁_pr : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁m
  have hp97_q1 : (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 := by
    rcases he₁_12 with he1 | he2
    · exact resLockBAlpha5_v2_e1_preimage_abc_96 K hABC P hq₁ he1
        (by simpa only [he1, mul_one] using hv₁2)
    · exact resLockBAlpha5_v2_preimage_abc_96 K hABC P hq₁ he2 hv₁2
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y, hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos,
    hy₀_pos, hz₁_pos, hz₂_pos, hy_pos, hs₀_sf, hs₁_sf, hs₂_sf, _, hF0, hF1, hF2, _,
    hsBy2, hPs, hPv, _, _, _, _, _, _, _, _, _, hmod1, _, _, _, _, _⟩ := hB.hthree
  have hsB_eq : sB = s₀ * s₁ := (hmod1 (by omega)).2.2.1
  set T : Finset ℕ := (eulerPreimages P).erase q₁
  have hT_sub : T ⊆ eulerPreimagesSqfreeS P := by
    intro q hq
    have h := hrest q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq, h.2.2.1, h.2.1⟩
  have hT_card : T.card = 3 := by rw [Finset.card_erase_of_mem hq₁, hcard4]
  obtain ⟨q₂, q₃, q₄, q₄', t₂, hq₂T, hq₃T, hq₄T, hq23_ne, hq24_ne, hq34_ne,
    _, _, _, _, hq4_sum, _, _, ht₂_pos, h3_ndvd_t₂, h3_ndvd_s₀, h3t2z2, hPv_eq, hPs_eq,
    h6v2, hPv_lt_p, hL23_dvd, h9_dvd⟩ :=
    (alpha_five_sqfreeS_anatomy_lbdd hB hp12 hp37 hs₀_pos hs₁_pos hs₂_pos hsB_pos
      hy₀_pos hz₁_pos hz₂_pos hy_pos hs₀_sf hs₁_sf hs₂_sf hF0 hF1 hF2 hsBy2 hPs hPv hsB_eq
      T hT_sub).2 hT_card
  have hq4'_lt : q₄' < 5 * P.p := by omega
  have hu_lt_2v : P.u < 2 * P.v := hB.hv_bounds.1
  rcases he₁_12 with he1 | he2
  · -- **Branch 1 (`e₁ = 1`) — Oracle-1 Repair #2**: `s₀ * t₂ * u'^2 = 1`, `9 ∣ P.s * P.u^2 ⇒ q₁ = 3`!
    have hσ1_eq : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₁ ^ 2 + q₁ + 1 := by
      rw [he1, mul_one, sigma_sq_eq_phi3_lbdd hq₁_pr]
    have hp2_dvd_q1 : P.p ^ 2 ∣ q₁ ^ 2 + q₁ + 1 := by
      have hpos : 0 < q₁ ^ 2 + q₁ + 1 := by positivity
      rw [hσ1_eq] at hv₁2
      exact (P.hp_prime.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
    obtain ⟨k₁, hk₁⟩ := hp2_dvd_q1
    have hq₁_odd : Odd q₁ := by
      have hq₁_n : q₁ ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₁m) (by decide)) _
      exact odd_of_dvd_odd_lbdd hodd hq₁_n
    have hk₁_ge3 : 3 ≤ k₁ := by
      have hne0 : k₁ ≠ 0 := by rintro rfl; omega
      have hne1 : k₁ ≠ 1 := by
        rintro rfl
        rw [mul_one] at hk₁
        rcases le_or_gt P.p q₁ with h | h <;> nlinarith only [hk₁, h, hq₁_pr.pos]
      have hne2 : k₁ ≠ 2 := by
        rintro rfl
        have hodd_phi : Odd (q₁ ^ 2 + q₁ + 1) := by
          rcases hq₁_odd with ⟨t, rfl⟩
          exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
        have hev : Even (P.p ^ 2 * 2) := ⟨P.p ^ 2, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hodd_phi) (hk₁ ▸ hev)
      omega
    have hq1_lt_2p : q₁ < 2 * P.p := by
      have hle : q₁ ≤ P.u := Nat.le_of_dvd P.hu_pos hq₁_u
      omega
    have hq1_sq_lb : 3 * P.p ^ 2 < q₁ ^ 2 + 2 * P.p + 1 := by
      have : 3 * P.p ^ 2 ≤ P.p ^ 2 * k₁ := by nlinarith only [hk₁_ge3]
      omega
    set u' : ℕ := P.u / q₁
    have hu_split : P.u = q₁ * u' := (Nat.mul_div_cancel' hq₁_u).symm
    have hu'_pos : 0 < u' := by
      rcases Nat.eq_zero_or_pos u' with h0 | hpos
      · rw [h0, mul_zero] at hu_split; exact absurd hu_split P.hu_pos.ne'
      · exact hpos
    have hprod_lt2 : s₀ * t₂ * u' ^ 2 < 2 := by
      by_contra hge2
      push Not at hge2
      have h1 : 6 * (s₀ * t₂ * u' ^ 2) * q₁ ^ 2 < 20 * P.p * (P.p + 1) := by
        have hu2 : P.u ^ 2 < 4 * P.v ^ 2 := by nlinarith only [hu_lt_2v]
        calc 6 * (s₀ * t₂ * u' ^ 2) * q₁ ^ 2
            = 6 * s₀ * t₂ * P.u ^ 2 := by rw [hu_split]; ring
          _ < 6 * s₀ * t₂ * (4 * P.v ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hu2 (by positivity)
          _ = 4 * (6 * s₀ * t₂ * P.v ^ 2) := by ring
          _ = 4 * ((P.p + 1) * q₄') := by rw [h6v2]
          _ < 4 * ((P.p + 1) * (5 * P.p)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq4'_lt (by omega)) (by decide)
          _ = 20 * P.p * (P.p + 1) := by ring
      have h2 : 12 * q₁ ^ 2 ≤ 6 * (s₀ * t₂ * u' ^ 2) * q₁ ^ 2 := by
        have : 12 ≤ 6 * (s₀ * t₂ * u' ^ 2) := by omega
        exact Nat.mul_le_mul_right _ this
      nlinarith only [h1, h2, hq1_sq_lb, hp37]
    have hprod_eq1 : s₀ * t₂ * u' ^ 2 = 1 := by
      have : 1 ≤ s₀ * t₂ * u' ^ 2 := Nat.mul_pos (Nat.mul_pos hs₀_pos ht₂_pos) (pow_pos hu'_pos 2)
      omega
    have hu'_eq1 : u' = 1 := by
      have : u' ^ 2 ≤ 1 := by
        have hst : 1 ≤ s₀ * t₂ := Nat.mul_pos hs₀_pos ht₂_pos
        nlinarith only [hprod_eq1, hst]
      nlinarith only [this, hu'_pos]
    have hu_eq : P.u = q₁ := by rw [hu_split, hu'_eq1, mul_one]
    have h9_su2 : 9 ∣ 3 * (s₀ * t₂ * q₂ * q₃ * q₄ * q₁ ^ 2) := by
      have h1 : 9 ∣ P.s * P.u ^ 2 := dvd_trans h9_dvd hL23_dvd
      rwa [hPs_eq, hu_eq, show 3 * s₀ * t₂ * q₂ * q₃ * q₄ * q₁ ^ 2 =
        3 * (s₀ * t₂ * q₂ * q₃ * q₄ * q₁ ^ 2) by ring] at h1
    have h3_dvd_prod : 3 ∣ s₀ * t₂ * q₂ * q₃ * q₄ * q₁ ^ 2 := by
      rcases h9_su2 with ⟨c, hc⟩
      exact ⟨c, by omega⟩
    have hq_ne3_of_T : ∀ q ∈ T, q ≠ 3 := by
      intro q hq rfl
      have hqE := Finset.mem_of_mem_erase hq
      have h1 := (Finset.mem_filter.mp hqE).2
      rw [(hrest 3 hq).2.1, mul_one, sigma_sq_eq_phi3_lbdd Nat.prime_three] at h1
      have h13 : P.p ∣ 13 := by simpa using h1
      have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h13
      omega
    have hq1_ne3 : q₁ ≠ 3 := by
      rintro rfl
      have h13 : P.p ^ 2 ∣ 13 := ⟨k₁, by simpa using hk₁⟩
      have hle := Nat.le_of_dvd (by decide) h13
      nlinarith only [hle, hp37]
    have h3_ndvd_q : ∀ q : ℕ, q.Prime → q ≠ 3 → ¬ (3 ∣ q) := fun q hqp hne h3 ↦
      hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h3).symm
    have hq2_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₂T)).1
    have hq3_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₃T)).1
    have hq4_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₄T)).1
    rcases Nat.prime_three.dvd_mul.mp h3_dvd_prod with h1 | hq1_3
    · rcases Nat.prime_three.dvd_mul.mp h1 with h2 | hq4_3
      · rcases Nat.prime_three.dvd_mul.mp h2 with h3 | hq3_3
        · rcases Nat.prime_three.dvd_mul.mp h3 with h4 | hq2_3
          · rcases Nat.prime_three.dvd_mul.mp h4 with hs0_3 | ht2_3
            · exact h3_ndvd_s₀ hs0_3
            · exact h3_ndvd_t₂ ht2_3
          · exact h3_ndvd_q q₂ hq2_pr (hq_ne3_of_T q₂ hq₂T) hq2_3
        · exact h3_ndvd_q q₃ hq3_pr (hq_ne3_of_T q₃ hq₃T) hq3_3
      · exact h3_ndvd_q q₄ hq4_pr (hq_ne3_of_T q₄ hq₄T) hq4_3
    · exact h3_ndvd_q q₁ hq₁_pr hq1_ne3 (Nat.prime_three.dvd_of_dvd_pow hq1_3)
  · -- **Branch 2 (`e₁ = 2`) — Oracle-1 Repair #3**: split `q₁ ∣ P.v ∨ q₁^2 ∣ P.u ∨ q₁ ∣ P.s`!
    have hfac_m : P.s.factorization q₁ + P.u.factorization q₁ + P.v.factorization q₁ = 2 := by
      have hm : P.m.factorization q₁ =
          P.s.factorization q₁ + P.u.factorization q₁ + P.v.factorization q₁ := by
        dsimp only [OddPerfectParams.m]
        rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
      omega
    have hu_ge1 : 1 ≤ P.u.factorization q₁ :=
      (hq₁_pr.dvd_iff_one_le_factorization P.hu_pos.ne').mp hq₁_u
    have hcase3 : q₁ ^ 2 < 2 * P.p ∨ q₁ ^ 3 < 4 * P.p ^ 2 := by
      by_cases hv1 : 1 ≤ P.v.factorization q₁
      · left
        have hq1_v : q₁ ∣ y₀ * z₂ :=
          hPv_eq ▸ (hq₁_pr.dvd_iff_one_le_factorization P.hv_pos.ne').mpr hv1
        rcases hq₁_pr.dvd_mul.mp hq1_v with hq1_y0 | hq1_z2
        · have hle : q₁ ^ 2 ≤ y₀ ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd hy₀_pos hq1_y0) 2
          have hy0_le : y₀ ^ 2 ≤ (P.p + 1) / 2 := hF0.symm ▸ Nat.le_mul_of_pos_left _ hs₀_pos
          omega
        · have hle : q₁ ^ 2 ≤ z₂ ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd hz₂_pos hq1_z2) 2
          have hz2_le : 3 * z₂ ^ 2 ≤ q₄' := by
            have : 3 * z₂ ^ 2 ≤ 3 * t₂ * z₂ ^ 2 := by
              calc 3 * z₂ ^ 2 = 3 * 1 * z₂ ^ 2 := by ring
                _ ≤ 3 * t₂ * z₂ ^ 2 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ht₂_pos)
            omega
          omega
      · by_cases hu2 : 2 ≤ P.u.factorization q₁
        · left
          have hq1_sq_u : q₁ ^ 2 ∣ P.u :=
            (hq₁_pr.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr hu2
          have hle : q₁ ^ 2 ≤ P.u := Nat.le_of_dvd P.hu_pos hq1_sq_u
          omega
        · right
          have hs1_fac : 1 ≤ P.s.factorization q₁ := by omega
          have hq1_s : q₁ ∣ P.s := (hq₁_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mpr hs1_fac
          have hq1_ne3 : q₁ ≠ 3 := by
            rintro rfl
            have h1 := (Finset.mem_filter.mp hq₁).2
            rw [he2, show 2 * 2 = 4 by decide, sigma_one_prime_pow Nat.prime_three 4] at h1
            have h121 : P.p ∣ 11 ^ 2 := by
              simpa only [show ∑ i ∈ Finset.range 5, 3 ^ i = 11 ^ 2 by decide] using h1
            have h11 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp
              (P.hp_prime.dvd_of_dvd_pow h121)
            omega
          have hq1_ne2 : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₂T).1.symm
          have hq1_ne3' : q₁ ≠ q₃ := (Finset.mem_erase.mp hq₃T).1.symm
          have hq1_ne4 : q₁ ≠ q₄ := (Finset.mem_erase.mp hq₄T).1.symm
          have hq1_dvd_st : q₁ ∣ s₀ * t₂ := by
            rw [hPs_eq] at hq1_s
            have h1 : q₁ ∣ (s₀ * t₂) * (3 * q₂ * q₃ * q₄) := by
              simpa only [show 3 * s₀ * t₂ * q₂ * q₃ * q₄ = (s₀ * t₂) * (3 * q₂ * q₃ * q₄) by ring]
                using hq1_s
            have hq2_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₂T)).1
            have hq3_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₃T)).1
            have hq4_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq₄T)).1
            have hcop_r : Nat.Coprime q₁ (3 * q₂ * q₃ * q₄) :=
              (((Nat.coprime_primes hq₁_pr Nat.prime_three).mpr hq1_ne3).mul_right
                ((Nat.coprime_primes hq₁_pr hq2_pr).mpr hq1_ne2)).mul_right
                ((Nat.coprime_primes hq₁_pr hq3_pr).mpr hq1_ne3') |>.mul_right
                ((Nat.coprime_primes hq₁_pr hq4_pr).mpr hq1_ne4)
            exact hcop_r.dvd_of_dvd_mul_right h1
          have hq1_le_st : q₁ ≤ s₀ * t₂ := Nat.le_of_dvd (Nat.mul_pos hs₀_pos ht₂_pos) hq1_dvd_st
          have hq1_le_u : q₁ ≤ P.u := Nat.le_of_dvd P.hu_pos hq₁_u
          have h6q3 : 6 * q₁ ^ 3 < 24 * P.p ^ 2 := by
            have hu2 : P.u ^ 2 < 4 * P.v ^ 2 := by nlinarith only [hu_lt_2v]
            calc 6 * q₁ ^ 3 = 6 * q₁ * q₁ ^ 2 := by ring
              _ ≤ 6 * (s₀ * t₂) * P.u ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 6 hq1_le_st) (Nat.pow_le_pow_left hq1_le_u 2)
              _ < 6 * (s₀ * t₂) * (4 * P.v ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hu2 (by positivity)
              _ = 4 * (6 * s₀ * t₂ * P.v ^ 2) := by ring
              _ = 4 * ((P.p + 1) * q₄') := by rw [h6v2]
              _ < 4 * ((P.p + 1) * (5 * P.p)) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq4'_lt (by omega)) (by decide)
              _ < 24 * P.p ^ 2 := by nlinarith only [hp37]
          omega
    rcases hcase3 with hq1_sq | hq1_cube
    · have hq1_sq_r : (q₁ : ℝ) ^ 2 < 2 * (P.p : ℝ) := by exact_mod_cast hq1_sq
      have hp46 : (P.p : ℝ) ^ 46 < (2 : ℝ) ^ 51 * K (1 / 96) ^ 96 := by
        have h1 : (P.p : ℝ) ^ 46 * (P.p : ℝ) ^ 51 <
            ((2 : ℝ) ^ 51 * K (1 / 96) ^ 96) * (P.p : ℝ) ^ 51 := by
          calc (P.p : ℝ) ^ 46 * (P.p : ℝ) ^ 51 = (P.p : ℝ) ^ 97 := by rw [← pow_add]
            _ < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 := hp97_q1
            _ = K (1 / 96) ^ 96 * ((q₁ : ℝ) ^ 2) ^ 51 := by rw [← pow_mul]
            _ < K (1 / 96) ^ 96 * (2 * (P.p : ℝ)) ^ 51 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_sq_r (by positivity) (by decide))
                  (by positivity)
            _ = ((2 : ℝ) ^ 51 * K (1 / 96) ^ 96) * (P.p : ℝ) ^ 51 := by rw [mul_pow]; ring
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have hn46 : (n : ℝ) ^ 46 < (K (1 / 96) ^ 209) ^ 46 := by
        have h2K : (2 : ℝ) < K (1 / 96) := by linarith
        calc (n : ℝ) ^ 46 < ((P.p : ℝ) ^ 15) ^ 46 :=
              pow_lt_pow_left₀ hn15 (Nat.cast_nonneg _) (by decide)
          _ = ((P.p : ℝ) ^ 46) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < ((2 : ℝ) ^ 51 * K (1 / 96) ^ 96) ^ 15 :=
              pow_lt_pow_left₀ hp46 (by positivity) (by decide)
          _ = (2 : ℝ) ^ 765 * K (1 / 96) ^ 1440 := by rw [mul_pow, ← pow_mul, ← pow_mul]
          _ < K (1 / 96) ^ 765 * K (1 / 96) ^ 1440 :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h2K (by norm_num) (by decide)) (by positivity)
          _ = K (1 / 96) ^ 2205 := by rw [← pow_add]
          _ ≤ K (1 / 96) ^ 9614 := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 96) ^ 209) ^ 46 := by rw [← pow_mul]
      have hn_lt : (n : ℝ) < K (1 / 96) ^ 209 := lt_of_pow_lt_pow_left₀ 46 (by positivity) hn46
      linarith
    · have hq1_cube_r : (q₁ : ℝ) ^ 3 < 4 * (P.p : ℝ) ^ 2 := by exact_mod_cast hq1_cube
      have hp29 : (P.p : ℝ) ^ 29 < (4 : ℝ) ^ 34 * K (1 / 96) ^ 96 := by
        have h1 : (P.p : ℝ) ^ 29 * (P.p : ℝ) ^ 68 <
            ((4 : ℝ) ^ 34 * K (1 / 96) ^ 96) * (P.p : ℝ) ^ 68 := by
          calc (P.p : ℝ) ^ 29 * (P.p : ℝ) ^ 68 = (P.p : ℝ) ^ 97 := by rw [← pow_add]
            _ < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 := hp97_q1
            _ = K (1 / 96) ^ 96 * ((q₁ : ℝ) ^ 3) ^ 34 := by rw [← pow_mul]
            _ < K (1 / 96) ^ 96 * (4 * (P.p : ℝ) ^ 2) ^ 34 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_cube_r (by positivity) (by decide))
                  (by positivity)
            _ = ((4 : ℝ) ^ 34 * K (1 / 96) ^ 96) * (P.p : ℝ) ^ 68 := by
                rw [mul_pow, ← pow_mul]; ring
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have hn29 : (n : ℝ) ^ 29 < (K (1 / 96) ^ 209) ^ 29 := by
        have h4K : (4 : ℝ) < K (1 / 96) := by linarith
        calc (n : ℝ) ^ 29 < ((P.p : ℝ) ^ 15) ^ 29 :=
              pow_lt_pow_left₀ hn15 (Nat.cast_nonneg _) (by decide)
          _ = ((P.p : ℝ) ^ 29) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < ((4 : ℝ) ^ 34 * K (1 / 96) ^ 96) ^ 15 :=
              pow_lt_pow_left₀ hp29 (by positivity) (by decide)
          _ = (4 : ℝ) ^ 510 * K (1 / 96) ^ 1440 := by rw [mul_pow, ← pow_mul, ← pow_mul]
          _ < K (1 / 96) ^ 510 * K (1 / 96) ^ 1440 :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h4K (by norm_num) (by decide)) (by positivity)
          _ = K (1 / 96) ^ 1950 := by rw [← pow_add]
          _ ≤ K (1 / 96) ^ 6061 := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 96) ^ 209) ^ 29 := by rw [← pow_mul]
      have hn_lt : (n : ℝ) < K (1 / 96) ^ 209 := lt_of_pow_lt_pow_left₀ 29 (by positivity) hn29
      linarith

/-- Direct Ochem–Rao `10^2200` impossibility of `|S_p| = 4` in `ResLockBAlpha5` at
`K (1 / 96) ≤ 10 ^ 10` (0 `Poly`). -/
theorem resLockBAlpha5_card4_impossible_of_ochem_rao_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hOR : OchemRaoUpdatedLowerBoundStmt) (hK : K (1 / 96) ≤ 10 ^ 10)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hB : ResLockBAlpha5 a b R S n P)
    (hcard4 : (eulerPreimages P).card = 4) : False := by
  have hlt := resLockBAlpha5_card4_total_annihilation_zero_poly K hABC hodd hperf P hB hcard4
  have hKpos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hOR_n : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hOR n hodd hperf).1
  have hpow : K (1 / 96) ^ 209 ≤ (10 : ℝ) ^ 2090 := by
    calc K (1 / 96) ^ 209 ≤ ((10 : ℝ) ^ 10) ^ 209 := pow_le_pow_left₀ hKpos.le hK 209
      _ = (10 : ℝ) ^ 2090 := by rw [← pow_mul]
  have hlt2200 : (10 : ℝ) ^ 2090 < (10 : ℝ) ^ 2200 :=
    pow_lt_pow_right₀ (by norm_num) (by decide)
  exact lt_asymm (lt_trans hlt (lt_of_le_of_lt hpow hlt2200)) hOR_n

/-! ### Block 3 (`L3-OrderDPairJump`) — Cyclotomic Order-`d` Pair Jumps & `|S_p| = 5` Collapse -/

private theorem lt_max_of_zmod_pow_eq_lbdd {p q₁ q₂ a b : ℕ}
    (_hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (ha : 1 ≤ a) (_hb : 1 ≤ b) (heq : (q₁ : ZMod p) ^ a = (q₂ : ZMod p) ^ b) :
    p < max (q₁ ^ a) (q₂ ^ b) := by
  have hcast : ((q₁ ^ a : ℕ) : ZMod p) = ((q₂ ^ b : ℕ) : ZMod p) := by
    push_cast; exact heq
  have hmod : q₁ ^ a ≡ q₂ ^ b [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
  have hpow_ne : q₁ ^ a ≠ q₂ ^ b := by
    intro h
    have hdvd : q₁ ∣ q₂ ^ b := h ▸ dvd_pow_self q₁ (by omega)
    exact hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp (hq₁.dvd_of_dvd_pow hdvd))
  have h1 : 0 < q₁ ^ a := pow_pos hq₁.pos a
  have h2 : 0 < q₂ ^ b := pow_pos hq₂.pos b
  rcases lt_or_gt_of_ne hpow_ne with hlt | hgt
  · have hdvd : p ∣ q₂ ^ b - q₁ ^ a := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hle : p ≤ q₂ ^ b - q₁ ^ a := Nat.le_of_dvd (by omega) hdvd
    exact lt_of_lt_of_le (by omega : p < q₂ ^ b) (le_max_right _ _)
  · have hdvd : p ∣ q₁ ^ a - q₂ ^ b := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    have hle : p ≤ q₁ ^ a - q₂ ^ b := Nat.le_of_dvd (by omega) hdvd
    exact lt_of_lt_of_le (by omega : p < q₁ ^ a) (le_max_left _ _)

private theorem lt_prod_of_zmod_pow_mul_eq_one_lbdd {p q₁ q₂ a b : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hab : 1 ≤ a + b)
    (heq : (q₁ : ZMod p) ^ a * (q₂ : ZMod p) ^ b = 1) :
    p < q₁ ^ a * q₂ ^ b := by
  have hcast : ((q₁ ^ a * q₂ ^ b : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; exact heq
  have hmod : q₁ ^ a * q₂ ^ b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
  have hgt1 : 1 < q₁ ^ a * q₂ ^ b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : 1 ≤ b := by omega
      have h1 : 2 ≤ q₂ ^ b := le_trans hq₂.two_le (Nat.le_self_pow (by omega) q₂)
      have h2 : 1 < q₂ ^ b := by omega
      simpa using h2
    · have h1 : 2 ≤ q₁ ^ a := le_trans hq₁.two_le (Nat.le_self_pow (by omega) q₁)
      have h2 : 1 ≤ q₂ ^ b := pow_pos hq₂.pos b
      nlinarith only [h1, h2]
  have hdvd : p ∣ q₁ ^ a * q₂ ^ b - 1 := (Nat.modEq_iff_dvd' hgt1.le).mp hmod.symm
  have hle : p ≤ q₁ ^ a * q₂ ^ b - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem order5_single_bound_lbdd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hodd : Odd q)
    (hord : orderOf (q : ZMod p) = 5) : p < 2 * q ^ 4 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; rcases hodd with ⟨t, rfl⟩; omega
  have hpow5 : ((q ^ 5 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; rw [← hord, pow_orderOf_eq_one]
  have hdvd5 : p ∣ q ^ 5 - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow 5 q hq.one_le)).mp
      ((ZMod.natCast_eq_natCast_iff _ _ p).mp hpow5).symm
  have hndvd1 : ¬ (p ∣ q - 1) := by
    intro h
    have h1 : ((q : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff q 1 p).mpr ((Nat.modEq_iff_dvd' hq.one_le).mpr h).symm
    have hord1 : orderOf (q : ZMod p) = 1 := by
      rw [show (q : ZMod p) = 1 by simpa using h1, orderOf_one]
    omega
  have hfac : q ^ 5 - 1 = (q - 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    zify [Nat.one_le_pow 5 q hq.one_le, hq.one_le]; ring
  have hdvd_phi : p ∣ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 :=
    (hp.dvd_mul.mp (hfac ▸ hdvd5)).resolve_left hndvd1
  have hle : p ≤ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hdvd_phi
  have hlt : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 < 2 * q ^ 4 := by
    have h1 : q ^ 2 ≤ q ^ 3 := by nlinarith only [hq3]
    have h2 : 3 * q ^ 3 ≤ q ^ 4 := by
      calc 3 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ hq3
        _ = q ^ 4 := by ring
    nlinarith only [hq3, h1, h2]
  exact lt_of_le_of_lt hle hlt

private theorem order7_single_bound_lbdd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hodd : Odd q)
    (hord : orderOf (q : ZMod p) = 7) : p < 2 * q ^ 6 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; rcases hodd with ⟨t, rfl⟩; omega
  have hpow7 : ((q ^ 7 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; rw [← hord, pow_orderOf_eq_one]
  have hdvd7 : p ∣ q ^ 7 - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow 7 q hq.one_le)).mp
      ((ZMod.natCast_eq_natCast_iff _ _ p).mp hpow7).symm
  have hndvd1 : ¬ (p ∣ q - 1) := by
    intro h
    have h1 : ((q : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff q 1 p).mpr ((Nat.modEq_iff_dvd' hq.one_le).mpr h).symm
    have hord1 : orderOf (q : ZMod p) = 1 := by
      rw [show (q : ZMod p) = 1 by simpa using h1, orderOf_one]
    omega
  have hfac : q ^ 7 - 1 = (q - 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    zify [Nat.one_le_pow 7 q hq.one_le, hq.one_le]; ring
  have hdvd_phi : p ∣ q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 :=
    (hp.dvd_mul.mp (hfac ▸ hdvd7)).resolve_left hndvd1
  have hle : p ≤ q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 :=
    Nat.le_of_dvd (by positivity) hdvd_phi
  have hlt : q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 < 2 * q ^ 6 := by
    have h1 : (q - 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) < (q - 1) * (2 * q ^ 6) := by
      have hq2 : q ≤ 2 * (q - 1) := by omega
      calc (q - 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
          = q ^ 7 - 1 := hfac.symm
        _ < q ^ 7 := Nat.sub_lt (pow_pos hq.pos 7) (by decide)
        _ = q * q ^ 6 := by rw [pow_succ']
        _ ≤ 2 * (q - 1) * q ^ 6 := Nat.mul_le_mul_right _ hq2
        _ = (q - 1) * (2 * q ^ 6) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  exact lt_of_le_of_lt hle hlt

private theorem order9_single_bound_lbdd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hodd : Odd q)
    (hord : orderOf (q : ZMod p) = 9) : p < 2 * q ^ 6 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; rcases hodd with ⟨t, rfl⟩; omega
  have hpow9 : ((q ^ 9 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; rw [← hord, pow_orderOf_eq_one]
  have hdvd9 : p ∣ q ^ 9 - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow 9 q hq.one_le)).mp
      ((ZMod.natCast_eq_natCast_iff _ _ p).mp hpow9).symm
  have hndvd3 : ¬ (p ∣ q ^ 3 - 1) := by
    intro h
    have h1 : ((q ^ 3 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff (q ^ 3) 1 p).mpr
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 q hq.one_le)).mpr h).symm
    have hpow3 : (q : ZMod p) ^ 3 = 1 := by simpa using h1
    have hdvd_ord : orderOf (q : ZMod p) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    rw [hord] at hdvd_ord
    revert hdvd_ord; decide
  have hfac : q ^ 9 - 1 = (q ^ 3 - 1) * (q ^ 6 + q ^ 3 + 1) := by
    zify [Nat.one_le_pow 9 q hq.one_le, Nat.one_le_pow 3 q hq.one_le]; ring
  have hdvd_phi : p ∣ q ^ 6 + q ^ 3 + 1 :=
    (hp.dvd_mul.mp (hfac ▸ hdvd9)).resolve_left hndvd3
  have hle : p ≤ q ^ 6 + q ^ 3 + 1 := Nat.le_of_dvd (by positivity) hdvd_phi
  have hq3_ge : 27 ≤ q ^ 3 := by
    have : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq3 3
    omega
  have hlt : q ^ 6 + q ^ 3 + 1 < 2 * q ^ 6 := by
    have : q ^ 3 + 1 < q ^ 6 := by nlinarith only [hq3_ge]
    omega
  exact lt_of_le_of_lt hle hlt

private theorem exists_coprime_pow_eq_of_orderOf_eq_lbdd {p d : ℕ} (hp : p.Prime) [NeZero d]
    {x y : ZMod p} (hx : orderOf x = d) (hy : orderOf y = d) :
    ∃ j < d, Nat.Coprime j d ∧ x ^ j = y := by
  have : Fact p.Prime := ⟨hp⟩
  have hpx : IsPrimitiveRoot x d := IsPrimitiveRoot.iff_orderOf.mpr hx
  have hpy : IsPrimitiveRoot y d := IsPrimitiveRoot.iff_orderOf.mpr hy
  obtain ⟨j, hjd, hj_eq⟩ := hpx.eq_pow_of_pow_eq_one hpy.pow_eq_one
  have hcop : Nat.Coprime j d := by
    rw [← hj_eq] at hpy
    exact (hpx.pow_iff_coprime (NeZero.pos d) j).mp hpy
  exact ⟨j, hjd, hcop, hj_eq⟩

private theorem order5_pair_j2_lbdd {p q₁ q₂ : ℕ}
    (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hodd₁ : Odd q₁) (hne : q₁ ≠ q₂)
    (hord₁ : orderOf (q₁ : ZMod p) = 5) (hj2 : (q₁ : ZMod p) ^ 2 = (q₂ : ZMod p)) :
    p ^ 3 < 2 * (q₁ * q₂) ^ 4 := by
  have hmax : p < max (q₁ ^ 2) q₂ := by
    simpa only [pow_one] using
      lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
        (by simpa only [pow_one] using hj2)
  have hprod : p < q₁ * q₂ ^ 2 := by
    have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 2 = 1 := by
      rw [← hj2, pow_one, ← pow_mul, ← pow_succ', show 1 + 2 * 2 = 5 by decide,
        ← hord₁, pow_orderOf_eq_one]
    simpa only [pow_one] using
      lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 2) hmul
  rcases le_or_gt q₂ (q₁ ^ 2) with hle | hgt
  · have hp_q12 : p < q₁ ^ 2 := by rwa [max_eq_left hle] at hmax
    have h1 : p ^ 3 < q₁ ^ 4 * q₂ ^ 4 := by
      calc p ^ 3 = p * p ^ 2 := by ring
        _ < q₁ ^ 2 * (q₁ * q₂ ^ 2) ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_lt hp_q12 (Nat.pow_lt_pow_left hprod (by decide))
        _ = q₁ ^ 4 * q₂ ^ 4 := by ring
    have h2 : q₁ ^ 4 * q₂ ^ 4 = (q₁ * q₂) ^ 4 := (mul_pow q₁ q₂ 4).symm
    have hpos : 0 < (q₁ * q₂) ^ 4 := pow_pos (Nat.mul_pos hq₁.pos hq₂.pos) 4
    omega
  · have hp_q2 : p < q₂ := by rwa [max_eq_right hgt.le] at hmax
    have hp_q1 : p < 2 * q₁ ^ 4 := order5_single_bound_lbdd hp hq₁ hodd₁ hord₁
    have hq2_le : q₂ ^ 2 ≤ q₂ ^ 4 := Nat.pow_le_pow_right hq₂.pos (by decide)
    calc p ^ 3 = p * p ^ 2 := by ring
      _ < (2 * q₁ ^ 4) * q₂ ^ 2 :=
          Nat.mul_lt_mul_of_lt_of_lt hp_q1 (Nat.pow_lt_pow_left hp_q2 (by decide))
      _ ≤ (2 * q₁ ^ 4) * q₂ ^ 4 := Nat.mul_le_mul_left _ hq2_le
      _ = 2 * (q₁ * q₂) ^ 4 := by rw [mul_pow]; ring

private theorem order7_pair_j2_lbdd {p q₁ q₂ : ℕ}
    (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hodd₁ : Odd q₁) (hne : q₁ ≠ q₂)
    (hord₁ : orderOf (q₁ : ZMod p) = 7) (hj2 : (q₁ : ZMod p) ^ 2 = (q₂ : ZMod p)) :
    p ^ 3 < 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by
  have hmax : p < max (q₁ ^ 2) q₂ := by
    simpa only [pow_one] using
      lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
        (by simpa only [pow_one] using hj2)
  have hprod : p < q₁ * q₂ ^ 3 := by
    have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 3 = 1 := by
      rw [← hj2, pow_one, ← pow_mul, ← pow_succ', show 1 + 2 * 3 = 7 by decide,
        ← hord₁, pow_orderOf_eq_one]
    simpa only [pow_one] using
      lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 3) hmul
  rcases le_or_gt q₂ (q₁ ^ 2) with hle | hgt
  · have hp_q12 : p < q₁ ^ 2 := by rwa [max_eq_left hle] at hmax
    calc p ^ 3 = p * p ^ 2 := by ring
      _ < q₁ ^ 2 * (q₁ * q₂ ^ 3) ^ 2 :=
          Nat.mul_lt_mul_of_lt_of_lt hp_q12 (Nat.pow_lt_pow_left hprod (by decide))
      _ = q₁ ^ 4 * q₂ ^ 6 := by ring
      _ ≤ q₁ ^ 6 * q₂ ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq₁.pos (by decide))
      _ ≤ 2 * (q₁ ^ 6 * q₂ ^ 6) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by ring
  · have hp_q2 : p < q₂ := by rwa [max_eq_right hgt.le] at hmax
    have hp_q1 : p < 2 * q₁ ^ 6 := order7_single_bound_lbdd hp hq₁ hodd₁ hord₁
    calc p ^ 3 = p * p ^ 2 := by ring
      _ < (2 * q₁ ^ 6) * q₂ ^ 2 :=
          Nat.mul_lt_mul_of_lt_of_lt hp_q1 (Nat.pow_lt_pow_left hp_q2 (by decide))
      _ ≤ (2 * q₁ ^ 6) * q₂ ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq₂.pos (by decide))
      _ = 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by ring

private theorem order7_pair_j3_lbdd {p q₁ q₂ : ℕ}
    (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hodd₁ : Odd q₁) (hne : q₁ ≠ q₂)
    (hord₁ : orderOf (q₁ : ZMod p) = 7) (hj3 : (q₁ : ZMod p) ^ 3 = (q₂ : ZMod p)) :
    p ^ 3 < 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by
  have hmax : p < max (q₁ ^ 3) q₂ := by
    simpa only [pow_one] using
      lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 3) (by decide : 1 ≤ 1)
        (by simpa only [pow_one] using hj3)
  have hprod : p < q₁ * q₂ ^ 2 := by
    have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 2 = 1 := by
      rw [← hj3, pow_one, ← pow_mul, ← pow_succ', show 1 + 3 * 2 = 7 by decide,
        ← hord₁, pow_orderOf_eq_one]
    simpa only [pow_one] using
      lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 2) hmul
  rcases le_or_gt q₂ (q₁ ^ 3) with hle | hgt
  · have hp_q13 : p < q₁ ^ 3 := by rwa [max_eq_left hle] at hmax
    calc p ^ 3 = p * p ^ 2 := by ring
      _ < q₁ ^ 3 * (q₁ * q₂ ^ 2) ^ 2 :=
          Nat.mul_lt_mul_of_lt_of_lt hp_q13 (Nat.pow_lt_pow_left hprod (by decide))
      _ = q₁ ^ 5 * q₂ ^ 4 := by ring
      _ ≤ q₁ ^ 6 * q₂ ^ 6 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hq₁.pos (by decide))
            (Nat.pow_le_pow_right hq₂.pos (by decide))
      _ ≤ 2 * (q₁ ^ 6 * q₂ ^ 6) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by ring
  · have hp_q2 : p < q₂ := by rwa [max_eq_right hgt.le] at hmax
    have hp_q1 : p < 2 * q₁ ^ 6 := order7_single_bound_lbdd hp hq₁ hodd₁ hord₁
    calc p ^ 3 = p * p ^ 2 := by ring
      _ < (2 * q₁ ^ 6) * q₂ ^ 2 :=
          Nat.mul_lt_mul_of_lt_of_lt hp_q1 (Nat.pow_lt_pow_left hp_q2 (by decide))
      _ ≤ (2 * q₁ ^ 6) * q₂ ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq₂.pos (by decide))
      _ = 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by ring

private theorem order9_pair_j2_lbdd {p q₁ q₂ : ℕ}
    (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hodd₁ : Odd q₁) (hne : q₁ ≠ q₂)
    (hord₁ : orderOf (q₁ : ZMod p) = 9) (hj2 : (q₁ : ZMod p) ^ 2 = (q₂ : ZMod p)) :
    p ^ 9 < 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by
  have hmax : p < max (q₁ ^ 2) q₂ := by
    simpa only [pow_one] using
      lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
        (by simpa only [pow_one] using hj2)
  have hprod : p < q₁ * q₂ ^ 4 := by
    have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 4 = 1 := by
      rw [← hj2, pow_one, ← pow_mul, ← pow_succ', show 1 + 2 * 4 = 9 by decide,
        ← hord₁, pow_orderOf_eq_one]
    simpa only [pow_one] using
      lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 4) hmul
  rcases le_or_gt q₂ (q₁ ^ 2) with hle | hgt
  · have hp_q12 : p < q₁ ^ 2 := by rwa [max_eq_left hle] at hmax
    calc p ^ 9 = p ^ 3 * p ^ 6 := by ring
      _ < (q₁ ^ 2) ^ 3 * (q₁ * q₂ ^ 4) ^ 6 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hp_q12 (by decide))
            (Nat.pow_lt_pow_left hprod (by decide))
      _ = q₁ ^ 12 * q₂ ^ 24 := by ring
      _ ≤ q₁ ^ 24 * q₂ ^ 24 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq₁.pos (by decide))
      _ ≤ 8 * (q₁ ^ 24 * q₂ ^ 24) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by ring
  · have hp_q2 : p < q₂ := by rwa [max_eq_right hgt.le] at hmax
    have hp_q1 : p < 2 * q₁ ^ 6 := order9_single_bound_lbdd hp hq₁ hodd₁ hord₁
    calc p ^ 9 = p ^ 3 * p ^ 6 := by ring
      _ < (2 * q₁ ^ 6) ^ 3 * q₂ ^ 6 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hp_q1 (by decide))
            (Nat.pow_lt_pow_left hp_q2 (by decide))
      _ = 8 * (q₁ ^ 18 * q₂ ^ 6) := by ring
      _ ≤ 8 * (q₁ ^ 24 * q₂ ^ 24) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.pow_le_pow_right hq₁.pos (by decide))
            (Nat.pow_le_pow_right hq₂.pos (by decide)))
      _ = 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by ring

private theorem order9_pair_j4_lbdd {p q₁ q₂ : ℕ}
    (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hodd₁ : Odd q₁) (hne : q₁ ≠ q₂)
    (hord₁ : orderOf (q₁ : ZMod p) = 9) (hj4 : (q₁ : ZMod p) ^ 4 = (q₂ : ZMod p)) :
    p ^ 9 < 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by
  have hmax : p < max (q₁ ^ 4) q₂ := by
    simpa only [pow_one] using
      lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 4) (by decide : 1 ≤ 1)
        (by simpa only [pow_one] using hj4)
  have hprod : p < q₁ * q₂ ^ 2 := by
    have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 2 = 1 := by
      rw [← hj4, pow_one, ← pow_mul, ← pow_succ', show 1 + 4 * 2 = 9 by decide,
        ← hord₁, pow_orderOf_eq_one]
    simpa only [pow_one] using
      lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 2) hmul
  rcases le_or_gt q₂ (q₁ ^ 4) with hle | hgt
  · have hp_q14 : p < q₁ ^ 4 := by rwa [max_eq_left hle] at hmax
    calc p ^ 9 = p ^ 3 * p ^ 6 := by ring
      _ < (q₁ ^ 4) ^ 3 * (q₁ * q₂ ^ 2) ^ 6 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hp_q14 (by decide))
            (Nat.pow_lt_pow_left hprod (by decide))
      _ = q₁ ^ 18 * q₂ ^ 12 := by ring
      _ ≤ q₁ ^ 24 * q₂ ^ 24 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hq₁.pos (by decide))
            (Nat.pow_le_pow_right hq₂.pos (by decide))
      _ ≤ 8 * (q₁ ^ 24 * q₂ ^ 24) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by ring
  · have hp_q2 : p < q₂ := by rwa [max_eq_right hgt.le] at hmax
    have hp_q1 : p < 2 * q₁ ^ 6 := order9_single_bound_lbdd hp hq₁ hodd₁ hord₁
    calc p ^ 9 = p ^ 3 * p ^ 6 := by ring
      _ < (2 * q₁ ^ 6) ^ 3 * q₂ ^ 6 :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hp_q1 (by decide))
            (Nat.pow_lt_pow_left hp_q2 (by decide))
      _ = 8 * (q₁ ^ 18 * q₂ ^ 6) := by ring
      _ ≤ 8 * (q₁ ^ 24 * q₂ ^ 24) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.pow_le_pow_right hq₁.pos (by decide))
            (Nat.pow_le_pow_right hq₂.pos (by decide)))
      _ = 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by ring

/-- **Block 3 (`L3-OrderDPairJump`)**: Pure-`ℕ` cyclotomic order-`d` pair jumps (`d ∈ {5, 7, 9}`).
For distinct odd primes `q₁ ≠ q₂` (both `≠ p`) of equal multiplicative order `d ∈ {5, 7, 9}`
modulo an odd prime `p`:
- `d = 5`: `p ^ 3 < 2 * (q₁ * q₂) ^ 4`;
- `d = 7`: `p ^ 3 < 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3`;
- `d = 9`: `p ^ 9 < 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8`. -/
theorem cyclotomic_order_d_pair_jumps_pure_nat {p q₁ q₂ : ℕ}
    (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hodd_p : Odd p) (hodd₁ : Odd q₁) (hodd₂ : Odd q₂) (hne : q₁ ≠ q₂)
    (hp_ne₁ : p ≠ q₁) (hp_ne₂ : p ≠ q₂) :
    (orderOf (q₁ : ZMod p) = 5 → orderOf (q₂ : ZMod p) = 5 → p ^ 3 < 2 * (q₁ * q₂) ^ 4) ∧
    (orderOf (q₁ : ZMod p) = 7 → orderOf (q₂ : ZMod p) = 7 → p ^ 3 < 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3) ∧
    (orderOf (q₁ : ZMod p) = 9 → orderOf (q₂ : ZMod p) = 9 → p ^ 9 < 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8) := by
  have _ := hodd_p; have _ := hp_ne₁; have _ := hp_ne₂
  have hmax_lt_prod : max q₁ q₂ < q₁ * q₂ := by
    have h1 := hq₁.two_le; have h2 := hq₂.two_le
    rw [max_lt_iff]; constructor <;> nlinarith only [h1, h2]
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · obtain ⟨j, hj5, hcop, hj_eq⟩ := exists_coprime_pow_eq_of_orderOf_eq_lbdd hp h1 h2
    interval_cases j
    · exfalso; revert hcop; decide
    · have hp_lt : p < q₁ * q₂ := lt_trans (by
          simpa only [pow_one] using
            lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
              (by simpa only [pow_one] using hj_eq)) hmax_lt_prod
      calc p ^ 3 < (q₁ * q₂) ^ 3 := Nat.pow_lt_pow_left hp_lt (by decide)
        _ ≤ (q₁ * q₂) ^ 4 := Nat.pow_le_pow_right (Nat.mul_pos hq₁.pos hq₂.pos) (by decide)
        _ ≤ 2 * (q₁ * q₂) ^ 4 := Nat.le_mul_of_pos_left _ (by decide)
    · exact order5_pair_j2_lbdd hp hq₁ hq₂ hodd₁ hne h1 hj_eq
    · have hj2' : (q₂ : ZMod p) ^ 2 = (q₁ : ZMod p) := by
        rw [← hj_eq, ← pow_mul, show 3 * 2 = 5 + 1 by decide, pow_add,
          ← h1, pow_orderOf_eq_one, one_mul, pow_one]
      have hres := order5_pair_j2_lbdd hp hq₂ hq₁ hodd₂ hne.symm h2 hj2'
      rwa [mul_comm q₂ q₁] at hres
    · have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 1 = 1 := by
        rw [← hj_eq, pow_one, pow_one, ← pow_succ', show 1 + 4 = 5 by decide,
          ← h1, pow_orderOf_eq_one]
      have hp_lt : p < q₁ * q₂ := by
        simpa only [pow_one] using
          lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 1) hmul
      calc p ^ 3 < (q₁ * q₂) ^ 3 := Nat.pow_lt_pow_left hp_lt (by decide)
        _ ≤ (q₁ * q₂) ^ 4 := Nat.pow_le_pow_right (Nat.mul_pos hq₁.pos hq₂.pos) (by decide)
        _ ≤ 2 * (q₁ * q₂) ^ 4 := Nat.le_mul_of_pos_left _ (by decide)
  · obtain ⟨j, hj7, hcop, hj_eq⟩ := exists_coprime_pow_eq_of_orderOf_eq_lbdd hp h1 h2
    interval_cases j
    · exfalso; revert hcop; decide
    · have hp_lt : p < q₁ * q₂ := lt_trans (by
          simpa only [pow_one] using
            lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
              (by simpa only [pow_one] using hj_eq)) hmax_lt_prod
      calc p ^ 3 < (q₁ * q₂) ^ 3 := Nat.pow_lt_pow_left hp_lt (by decide)
        _ ≤ (q₁ * q₂) ^ 6 := Nat.pow_le_pow_right (Nat.mul_pos hq₁.pos hq₂.pos) (by decide)
        _ ≤ 2 * (q₁ * q₂) ^ 6 := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by ring
    · exact order7_pair_j2_lbdd hp hq₁ hq₂ hodd₁ hne h1 hj_eq
    · exact order7_pair_j3_lbdd hp hq₁ hq₂ hodd₁ hne h1 hj_eq
    · have hj2' : (q₂ : ZMod p) ^ 2 = (q₁ : ZMod p) := by
        rw [← hj_eq, ← pow_mul, show 4 * 2 = 7 + 1 by decide, pow_add,
          ← h1, pow_orderOf_eq_one, one_mul, pow_one]
      have hres := order7_pair_j2_lbdd hp hq₂ hq₁ hodd₂ hne.symm h2 hj2'
      rwa [mul_comm (q₂ ^ 2) (q₁ ^ 2)] at hres
    · have hj3' : (q₂ : ZMod p) ^ 3 = (q₁ : ZMod p) := by
        rw [← hj_eq, ← pow_mul, show 5 * 3 = 7 * 2 + 1 by decide, pow_add, pow_mul,
          ← h1, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
      have hres := order7_pair_j3_lbdd hp hq₂ hq₁ hodd₂ hne.symm h2 hj3'
      rwa [mul_comm (q₂ ^ 2) (q₁ ^ 2)] at hres
    · have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 1 = 1 := by
        rw [← hj_eq, pow_one, pow_one, ← pow_succ', show 1 + 6 = 7 by decide,
          ← h1, pow_orderOf_eq_one]
      have hp_lt : p < q₁ * q₂ := by
        simpa only [pow_one] using
          lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 1) hmul
      calc p ^ 3 < (q₁ * q₂) ^ 3 := Nat.pow_lt_pow_left hp_lt (by decide)
        _ ≤ (q₁ * q₂) ^ 6 := Nat.pow_le_pow_right (Nat.mul_pos hq₁.pos hq₂.pos) (by decide)
        _ ≤ 2 * (q₁ * q₂) ^ 6 := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * (q₁ ^ 2 * q₂ ^ 2) ^ 3 := by ring
  · obtain ⟨j, hj9, hcop, hj_eq⟩ := exists_coprime_pow_eq_of_orderOf_eq_lbdd hp h1 h2
    interval_cases j
    · exfalso; revert hcop; decide
    · have hp_lt : p < q₁ * q₂ := lt_trans (by
          simpa only [pow_one] using
            lt_max_of_zmod_pow_eq_lbdd hp hq₁ hq₂ hne (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
              (by simpa only [pow_one] using hj_eq)) hmax_lt_prod
      calc p ^ 9 < (q₁ * q₂) ^ 9 := Nat.pow_lt_pow_left hp_lt (by decide)
        _ ≤ (q₁ * q₂) ^ 24 := Nat.pow_le_pow_right (Nat.mul_pos hq₁.pos hq₂.pos) (by decide)
        _ ≤ 8 * (q₁ * q₂) ^ 24 := Nat.le_mul_of_pos_left _ (by decide)
        _ = 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by ring
    · exact order9_pair_j2_lbdd hp hq₁ hq₂ hodd₁ hne h1 hj_eq
    · exfalso; revert hcop; decide
    · exact order9_pair_j4_lbdd hp hq₁ hq₂ hodd₁ hne h1 hj_eq
    · have hj2' : (q₂ : ZMod p) ^ 2 = (q₁ : ZMod p) := by
        rw [← hj_eq, ← pow_mul, show 5 * 2 = 9 + 1 by decide, pow_add,
          ← h1, pow_orderOf_eq_one, one_mul, pow_one]
      have hres := order9_pair_j2_lbdd hp hq₂ hq₁ hodd₂ hne.symm h2 hj2'
      rwa [mul_comm (q₂ ^ 3) (q₁ ^ 3)] at hres
    · exfalso; revert hcop; decide
    · have hj4' : (q₂ : ZMod p) ^ 4 = (q₁ : ZMod p) := by
        rw [← hj_eq, ← pow_mul, show 7 * 4 = 9 * 3 + 1 by decide, pow_add, pow_mul,
          ← h1, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
      have hres := order9_pair_j4_lbdd hp hq₂ hq₁ hodd₂ hne.symm h2 hj4'
      rwa [mul_comm (q₂ ^ 3) (q₁ ^ 3)] at hres
    · have hmul : (q₁ : ZMod p) ^ 1 * (q₂ : ZMod p) ^ 1 = 1 := by
        rw [← hj_eq, pow_one, pow_one, ← pow_succ', show 1 + 8 = 9 by decide,
          ← h1, pow_orderOf_eq_one]
      have hp_lt : p < q₁ * q₂ := by
        simpa only [pow_one] using
          lt_prod_of_zmod_pow_mul_eq_one_lbdd hq₁ hq₂ (by decide : 1 ≤ 1 + 1) hmul
      calc p ^ 9 < (q₁ * q₂) ^ 9 := Nat.pow_lt_pow_left hp_lt (by decide)
        _ ≤ (q₁ * q₂) ^ 24 := Nat.pow_le_pow_right (Nat.mul_pos hq₁.pos hq₂.pos) (by decide)
        _ ≤ 8 * (q₁ * q₂) ^ 24 := Nat.le_mul_of_pos_left _ (by decide)
        _ = 8 * (q₁ ^ 3 * q₂ ^ 3) ^ 8 := by ring

/-- **Block 3 (`ResLockBAlpha5` `|S_p| = 5` Collapse, 0 `Poly`)**:
above `K (1 / 96) ^ 692`, EVERY `ResLockBAlpha5` survivor has `(eulerPreimages P).card = 5`,
at least one preimage with `2 ≤ P.m.factorization q`, `1 ≤ |S₁ˢ| ≤ 3`, and
`(eulerPreimagesPureU P).card ≤ 1`! -/
theorem resLockBAlpha5_card5_collapse_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hB : ResLockBAlpha5 a b R S n P)
    (hn_ge : K (1 / 96) ^ 692 ≤ (n : ℝ)) :
    (eulerPreimages P).card = 5 ∧
    (∃ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q) ∧
    1 ≤ (eulerPreimagesSqfreeS P).card ∧ (eulerPreimagesSqfreeS P).card ≤ 3 ∧
    (eulerPreimagesPureU P).card ≤ 1 := by
  have hK19 : (19 : ℝ) < K (1 / 96) := nineteen_lt_K_96_lbdd K hABC
  have hK1 : 1 < K (1 / 96) := by linarith
  have hn209 : K (1 / 96) ^ 209 ≤ (n : ℝ) :=
    le_trans (pow_le_pow_right₀ hK1.le (by decide)) hn_ge
  have hn79 : K (1 / 96) ^ 79 ≤ (n : ℝ) :=
    le_trans (pow_le_pow_right₀ hK1.le (by decide)) hn_ge
  have hmaster := resLockBAlpha5_complete_zero_poly_master K hABC hodd hB hn209
  have hp12 : P.p % 12 = 1 := hmaster.1
  have hcard_ge4 : 4 ≤ (eulerPreimages P).card := hmaster.2.1
  have hcard_le5 : (eulerPreimages P).card ≤ 5 := hmaster.2.2.1
  have hall_q := hmaster.2.2.2.1
  have hsqS_ge1 : 1 ≤ (eulerPreimagesSqfreeS P).card := hmaster.2.2.2.2.1
  have hcard5 : (eulerPreimages P).card = 5 := by
    by_contra hne5
    have hcard4 : (eulerPreimages P).card = 4 := by omega
    have hlt := resLockBAlpha5_card4_total_annihilation_zero_poly K hABC hodd hperf P hB hcard4
    linarith
  have hm_pos : 0 < P.m := m_pos_lbdd P
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have h := n_lt_p_pow_3α_lbdd P hm_lt
    rwa [hB.hα5] at h
  have hp37 : 37 ≤ P.p := by
    have hne13 : P.p ≠ 13 := by
      intro h13
      have hlt : (n : ℝ) < K (1 / 96) ^ 209 := by
        calc (n : ℝ) < (P.p : ℝ) ^ 15 := hn15
          _ = (13 : ℝ) ^ 15 := by rw [h13]; norm_num
          _ < (19 : ℝ) ^ 15 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
          _ ≤ (19 : ℝ) ^ 209 := pow_le_pow_right₀ (by norm_num) (by decide)
          _ < K (1 / 96) ^ 209 := pow_lt_pow_left₀ hK19 (by norm_num) (by decide)
      linarith
    have hp13 := hB.hp13
    have hne25 : P.p ≠ 25 := fun h ↦ absurd (h ▸ P.hp_prime) (by norm_num)
    omega
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y, hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos,
    hy₀_pos, hz₁_pos, hz₂_pos, hy_pos, hs₀_sf, hs₁_sf, hs₂_sf, _, hF0, hF1, hF2, _,
    hsBy2, hPs, hPv, _, _, _, _, _, _, _, _, _, hmod1, _, _, _, _, _⟩ := hB.hthree
  have h3_dvd_Ps : 3 ∣ P.s := (hmod1 (by omega)).1
  have hsB_eq : sB = s₀ * s₁ := (hmod1 (by omega)).2.2.1
  have hanat := alpha_five_sqfreeS_anatomy_lbdd hB hp12 hp37 hs₀_pos hs₁_pos hs₂_pos hsB_pos
    hy₀_pos hz₁_pos hz₂_pos hy_pos hs₀_sf hs₁_sf hs₂_sf hF0 hF1 hF2 hsBy2 hPs hPv hsB_eq
    (eulerPreimagesSqfreeS P) Subset.rfl
  have hsqS_le3 : (eulerPreimagesSqfreeS P).card ≤ 3 := hanat.1
  have hq_odd_of_ep : ∀ q ∈ eulerPreimages P, Odd q := fun q hq ↦ by
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
    exact odd_of_dvd_odd_lbdd hodd hq_n
  have h2p_lt_3q : ∀ q ∈ eulerPreimages P, 2 * P.p < 3 * q ^ (2 * P.m.factorization q) := by
    intro q hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hq3 : 3 ≤ q := by
      have := hq_pr.two_le; rcases hq_odd_of_ep q hq with ⟨t, ht⟩; omega
    have hp_le : P.p ≤ σ 1 (q ^ (2 * P.m.factorization q)) :=
      Nat.le_of_dvd (sigma_pp_pos_lbdd hq_pr _) (Finset.mem_filter.mp hq).2
    have hlt := two_mul_sigma_pp_lt_three_mul_pow_lbdd hq_pr hq3 (2 * P.m.factorization q)
    omega
  have hpureU_pow_dvd : ∀ q ∈ eulerPreimagesPureU P, q ^ P.m.factorization q ∣ P.u := by
    intro q hq
    have hqE : q ∈ eulerPreimages P := (Finset.mem_filter.mp hq).1
    have hndvd_sv : ¬ (q ∣ P.s * P.v) := (Finset.mem_filter.mp hq).2
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hqE).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hcop_sv : Nat.Coprime (q ^ P.m.factorization q) (P.s * P.v) :=
      (hq_pr.coprime_iff_not_dvd.mpr hndvd_sv).pow_left _
    have hdvd_m : q ^ P.m.factorization q ∣ P.u * (P.s * P.v) := by
      have h1 : q ^ P.m.factorization q ∣ P.m := Nat.ordProj_dvd P.m q
      simpa only [OddPerfectParams.m, show P.s * P.u * P.v = P.u * (P.s * P.v) by ring] using h1
    exact hcop_sv.dvd_of_dvd_mul_right hdvd_m
  -- Prove `(eulerPreimagesPureU P).card ≤ 1`
  have hpureU_le1 : (eulerPreimagesPureU P).card ≤ 1 := by
    by_contra hgt1
    have hpureU_le2 : (eulerPreimagesPureU P).card ≤ 2 := hB.halpha5_s1.2.1
    have hpureU_eq2 : (eulerPreimagesPureU P).card = 2 := by omega
    obtain ⟨q_a, q_b, hab_ne, hpureU_eq⟩ := Finset.card_eq_two.mp hpureU_eq2
    have hqa_U : q_a ∈ eulerPreimagesPureU P := by rw [hpureU_eq]; exact Finset.mem_insert_self _ _
    have hqb_U : q_b ∈ eulerPreimagesPureU P := by
      rw [hpureU_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hqa_E : q_a ∈ eulerPreimages P := (Finset.mem_filter.mp hqa_U).1
    have hqb_E : q_b ∈ eulerPreimages P := (Finset.mem_filter.mp hqb_U).1
    have hqa_pr : q_a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqa_E).1
    have hqb_pr : q_b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqb_E).1
    have hcop_ab : Nat.Coprime (q_a ^ P.m.factorization q_a) (q_b ^ P.m.factorization q_b) :=
      ((Nat.coprime_primes hqa_pr hqb_pr).mpr hab_ne).pow _ _
    have hab_dvd_u : q_a ^ P.m.factorization q_a * q_b ^ P.m.factorization q_b ∣ P.u :=
      hcop_ab.mul_dvd_of_dvd_of_dvd (hpureU_pow_dvd q_a hqa_U) (hpureU_pow_dvd q_b hqb_U)
    set S_ge2 : Finset ℕ := (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)
    by_cases hex_c : ∃ q_c ∈ S_ge2, q_c ∉ eulerPreimagesPureU P
    · -- **Case A**: `∃ q_c ∈ S_{≥2} \ S_u`, so `q_a^{e_a} q_b^{e_b} q_c^{e_c - 1} ∣ W`,
      -- forcing `P.p^5 < (4 * eulerVsq P)^4 ⇒ n < K(1/96)^79 < n`!
      obtain ⟨q_c, hqc_ge2, hqc_notU⟩ := hex_c
      have hqc_E : q_c ∈ eulerPreimages P := (Finset.mem_filter.mp hqc_ge2).1
      have hec2 : 2 ≤ P.m.factorization q_c := (Finset.mem_filter.mp hqc_ge2).2
      have hqc_pr : q_c.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqc_E).1
      have hca_ne : q_c ≠ q_a := fun h ↦ hqc_notU (h ▸ hqa_U)
      have hcb_ne : q_c ≠ q_b := fun h ↦ hqc_notU (h ▸ hqb_U)
      set W : ℕ := P.u * Nat.gcd P.s P.v * (P.v / radical P.v)
      have hrad_m := radical_dvd_self hm_pos.ne'
      have hkm_pos : 0 < P.m / radical P.m :=
        Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
      have hkm_dvd_W : P.m / radical P.m ∣ W := (radical_quotient_m_dvd_u_gcd_Kv P).1
      have hqc_dvd_km : q_c ^ (P.m.factorization q_c - 1) ∣ P.m / radical P.m := by
        have hmul : radical P.m * (P.m / radical P.m) = P.m := Nat.mul_div_cancel' hrad_m.1
        have hrad_fac : (radical P.m).factorization q_c ≤ 1 := by
          unfold radical
          rw [Nat.factorization_prod_apply (fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
          have hcongr : ∑ r ∈ P.m.primeFactors, r.factorization q_c =
              ∑ r ∈ P.m.primeFactors, (if q_c = r then 1 else 0) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
          rw [hcongr, Finset.sum_ite_eq]
          split_ifs <;> omega
        have hsum : (radical P.m).factorization q_c + (P.m / radical P.m).factorization q_c =
            P.m.factorization q_c := by
          rw [← add_apply, ← Nat.factorization_mul hrad_m.2.ne' hkm_pos.ne', hmul]
        rw [hqc_pr.pow_dvd_iff_le_factorization hkm_pos.ne']
        omega
      have hqc_dvd_W : q_c ^ (P.m.factorization q_c - 1) ∣ W := dvd_trans hqc_dvd_km hkm_dvd_W
      have hab_dvd_W : q_a ^ P.m.factorization q_a * q_b ^ P.m.factorization q_b ∣ W :=
        dvd_trans hab_dvd_u ⟨Nat.gcd P.s P.v * (P.v / radical P.v), by dsimp only [W]; ring⟩
      have hcop_abc : Nat.Coprime (q_a ^ P.m.factorization q_a * q_b ^ P.m.factorization q_b)
          (q_c ^ (P.m.factorization q_c - 1)) :=
        (((Nat.coprime_primes hqa_pr hqc_pr).mpr hca_ne.symm).pow _ _).mul_left
          (((Nat.coprime_primes hqb_pr hqc_pr).mpr hcb_ne.symm).pow _ _)
      have hrad_v := radical_dvd_self P.hv_pos.ne'
      have hkv_pos : 0 < P.v / radical P.v :=
        Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
      have hW_pos : 0 < W :=
        Nat.mul_pos (Nat.mul_pos P.hu_pos (Nat.gcd_pos_of_pos_left P.v P.hs_pos)) hkv_pos
      have hprod_le_W : q_a ^ P.m.factorization q_a * q_b ^ P.m.factorization q_b *
          q_c ^ (P.m.factorization q_c - 1) ≤ W :=
        Nat.le_of_dvd hW_pos (hcop_abc.mul_dvd_of_dvd_of_dvd hab_dvd_W hqc_dvd_W)
      have hW_lt : W < 2 * eulerVsq P := by
        dsimp only [W, eulerVsq]
        simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right hB.hv_bounds.1 (Nat.gcd_pos_of_pos_left P.v P.hs_pos))
          hkv_pos
      have hqa_lt := h2p_lt_3q q_a hqa_E
      have hqb_lt := h2p_lt_3q q_b hqb_E
      have hqc_lt := h2p_lt_3q q_c hqc_E
      have hqc_pow : q_c ^ (2 * P.m.factorization q_c) ≤ (q_c ^ (P.m.factorization q_c - 1)) ^ 4 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hqc_pr.pos (by omega)
      have h32_lt : 32 * P.p ^ 5 < 512 * W ^ 4 := by
        calc 32 * P.p ^ 5 = (2 * P.p) ^ 2 * (2 * P.p) ^ 2 * (2 * P.p) := by ring
          _ < (3 * q_a ^ (2 * P.m.factorization q_a)) ^ 2 *
              (3 * q_b ^ (2 * P.m.factorization q_b)) ^ 2 *
              (3 * q_c ^ (2 * P.m.factorization q_c)) :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hqa_lt (by decide))
                  (Nat.pow_lt_pow_left hqb_lt (by decide))) hqc_lt
          _ ≤ (3 * q_a ^ (2 * P.m.factorization q_a)) ^ 2 *
              (3 * q_b ^ (2 * P.m.factorization q_b)) ^ 2 *
              (3 * (q_c ^ (P.m.factorization q_c - 1)) ^ 4) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hqc_pow)
          _ = 243 * (q_a ^ P.m.factorization q_a * q_b ^ P.m.factorization q_b *
                q_c ^ (P.m.factorization q_c - 1)) ^ 4 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
          _ ≤ 243 * W ^ 4 := Nat.mul_le_mul_left 243 (Nat.pow_le_pow_left hprod_le_W 4)
          _ ≤ 512 * W ^ 4 := Nat.mul_le_mul_right _ (by decide)
      have hp5_lt : P.p ^ 5 < (4 * eulerVsq P) ^ 4 := by
        have h1 : P.p ^ 5 < (2 * W) ^ 4 := by
          have : 32 * P.p ^ 5 < 32 * (2 * W) ^ 4 := by
            simpa only [show 32 * (2 * W) ^ 4 = 512 * W ^ 4 by ring] using h32_lt
          exact Nat.lt_of_mul_lt_mul_left this
        exact lt_trans h1 (Nat.pow_lt_pow_left (by omega) (by decide))
      have hv97 : ((4 * eulerVsq P : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
        have h := euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide)
        rwa [hB.hα5] at h
      have hp5_r : (P.p : ℝ) ^ 5 < ((4 * eulerVsq P : ℕ) : ℝ) ^ 4 := by exact_mod_cast hp5_lt
      have hp73 : (P.p : ℝ) ^ 73 < K (1 / 96) ^ 384 := by
        have h1 : (P.p : ℝ) ^ 73 * (P.p : ℝ) ^ 412 < K (1 / 96) ^ 384 * (P.p : ℝ) ^ 412 := by
          calc (P.p : ℝ) ^ 73 * (P.p : ℝ) ^ 412 = ((P.p : ℝ) ^ 5) ^ 97 := by
                rw [← pow_add, ← pow_mul]
            _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ 97 :=
                pow_lt_pow_left₀ hp5_r (by positivity) (by decide)
            _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 4 :=
                pow_lt_pow_left₀ hv97 (by positivity) (by decide)
            _ = K (1 / 96) ^ 384 * (P.p : ℝ) ^ 412 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have hn73 : (n : ℝ) ^ 73 < (K (1 / 96) ^ 79) ^ 73 := by
        calc (n : ℝ) ^ 73 < ((P.p : ℝ) ^ 15) ^ 73 :=
              pow_lt_pow_left₀ hn15 (Nat.cast_nonneg _) (by decide)
          _ = ((P.p : ℝ) ^ 73) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (K (1 / 96) ^ 384) ^ 15 := pow_lt_pow_left₀ hp73 (by positivity) (by decide)
          _ = K (1 / 96) ^ 5760 := by rw [← pow_mul]
          _ ≤ K (1 / 96) ^ 5767 := pow_le_pow_right₀ hK1.le (by decide)
          _ = (K (1 / 96) ^ 79) ^ 73 := by rw [← pow_mul]
      have hn_lt79 : (n : ℝ) < K (1 / 96) ^ 79 := lt_of_pow_lt_pow_left₀ 73 (by positivity) hn73
      linarith
    · -- **Case B**: `S_{≥2} ⊆ eulerPreimagesPureU P`, forcing `|S₁ˢ| = 3`, `u' = 1`, and `9 ∣ P.s * P.u^2`!
      push Not at hex_c
      have hsub_union : eulerPreimages P ⊆ eulerPreimagesSqfreeS P ∪ eulerPreimagesPureU P := by
        intro q hq
        have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
        have he_ge1 : 1 ≤ P.m.factorization q :=
          (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
        by_cases he2 : 2 ≤ P.m.factorization q
        · exact Finset.mem_union_right _ (hex_c q (Finset.mem_filter.mpr ⟨hq, he2⟩))
        · have he1 : P.m.factorization q = 1 := by omega
          have hnv : ¬ (q ∣ P.v) := (hall_q q hq).2.2 he1
          by_cases hqs : q ∣ P.s
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hqs, he1⟩)
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, fun hsv ↦ ?_⟩)
            rcases hq_pr.dvd_mul.mp hsv with hs | hv
            · exact hqs hs
            · exact hnv hv
      have hsqS_eq3 : (eulerPreimagesSqfreeS P).card = 3 := by
        have hle := le_trans (Finset.card_le_card hsub_union)
          (Finset.card_union_le (eulerPreimagesSqfreeS P) (eulerPreimagesPureU P))
        omega
      obtain ⟨q₂, q₃, q₄, q₄', t₂, hq₂S, hq₃S, hq₄S, _, _, _, _, _, _, _, hq4_sum, _, _,
        ht₂_pos, h3_ndvd_t₂, h3_ndvd_s₀, _, _, hPs_eq, h6v2, _, hL23_dvd, h9_dvd⟩ := hanat.2 hsqS_eq3
      have hq4'_lt : q₄' < 5 * P.p := by omega
      set U₀ : ℕ := q_a ^ P.m.factorization q_a * q_b ^ P.m.factorization q_b
      set u' : ℕ := P.u / U₀
      have hu_split : P.u = U₀ * u' := (Nat.mul_div_cancel' hab_dvd_u).symm
      have hu'_pos : 0 < u' := by
        rcases Nat.eq_zero_or_pos u' with h0 | hpos
        · rw [h0, mul_zero] at hu_split; exact absurd hu_split P.hu_pos.ne'
        · exact hpos
      have h4p2_lt : 4 * P.p ^ 2 < 9 * U₀ ^ 2 := by
        have h1 := h2p_lt_3q q_a hqa_E
        have h2 := h2p_lt_3q q_b hqb_E
        calc 4 * P.p ^ 2 = (2 * P.p) * (2 * P.p) := by ring
          _ < (3 * q_a ^ (2 * P.m.factorization q_a)) *
              (3 * q_b ^ (2 * P.m.factorization q_b)) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 9 * U₀ ^ 2 := by
              dsimp only [U₀]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2]; ring
      have hu'_eq1 : u' = 1 := by
        have hprod_lt8 : s₀ * t₂ * u' ^ 2 < 8 := by
          by_contra hge8
          push Not at hge8
          have hu2 : P.u ^ 2 < 4 * P.v ^ 2 := by nlinarith only [hB.hv_bounds.1]
          have h1 : 24 * (s₀ * t₂ * u' ^ 2) * P.p ^ 2 < 180 * P.p * (P.p + 1) := by
            calc 24 * (s₀ * t₂ * u' ^ 2) * P.p ^ 2
                = 6 * s₀ * t₂ * u' ^ 2 * (4 * P.p ^ 2) := by ring
              _ < 6 * s₀ * t₂ * u' ^ 2 * (9 * U₀ ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left h4p2_lt (by positivity)
              _ = 54 * s₀ * t₂ * P.u ^ 2 := by rw [hu_split]; ring
              _ < 54 * s₀ * t₂ * (4 * P.v ^ 2) := Nat.mul_lt_mul_of_pos_left hu2 (by positivity)
              _ = 36 * (6 * s₀ * t₂ * P.v ^ 2) := by ring
              _ = 36 * ((P.p + 1) * q₄') := by rw [h6v2]
              _ < 36 * ((P.p + 1) * (5 * P.p)) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hq4'_lt (by omega)) (by decide)
              _ = 180 * P.p * (P.p + 1) := by ring
          have h2 : 192 * P.p ^ 2 ≤ 24 * (s₀ * t₂ * u' ^ 2) * P.p ^ 2 :=
            Nat.mul_le_mul_right _ (by omega : 192 ≤ 24 * (s₀ * t₂ * u' ^ 2))
          nlinarith only [h1, h2, hp37]
        have hu'_odd : Odd u' := by
          have hu'_dvd_n : u' ∣ n := by
            conv_rhs => rw [P.hn_eq]
            have h1 : u' ∣ P.u := ⟨U₀, by rw [hu_split, mul_comm]⟩
            have h2 : u' ∣ P.s * P.u * P.v := dvd_trans h1 ⟨P.s * P.v, by ring⟩
            exact dvd_mul_of_dvd_right (dvd_pow h2 (by decide)) _
          exact odd_of_dvd_odd_lbdd hodd hu'_dvd_n
        have hst : 1 ≤ s₀ * t₂ := Nat.mul_pos hs₀_pos ht₂_pos
        have hu'_sq : u' ^ 2 < 8 := by nlinarith only [hprod_lt8, hst]
        rcases hu'_odd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith only [hu'_sq, hk]
        omega
      have hu_eq : P.u = U₀ := by rw [hu_split, hu'_eq1, mul_one]
      have h9_su2 : 9 ∣ 3 * (s₀ * t₂ * q₂ * q₃ * q₄ * U₀ ^ 2) := by
        have h1 : 9 ∣ P.s * P.u ^ 2 := dvd_trans h9_dvd hL23_dvd
        rwa [hPs_eq, hu_eq, show 3 * s₀ * t₂ * q₂ * q₃ * q₄ * U₀ ^ 2 =
          3 * (s₀ * t₂ * q₂ * q₃ * q₄ * U₀ ^ 2) by ring] at h1
      have h3_dvd_prod : 3 ∣ s₀ * t₂ * q₂ * q₃ * q₄ * U₀ ^ 2 := by
        rcases h9_su2 with ⟨c, hc⟩
        exact ⟨c, by omega⟩
      have h3_ndvd_q : ∀ q : ℕ, q.Prime → q ≠ 3 → ¬ (3 ∣ q) := fun q hqp hne h3 ↦
        hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h3).symm
      have hq_ne3_of_S : ∀ q ∈ eulerPreimagesSqfreeS P, q ≠ 3 := by
        intro q hq rfl
        have hqE := (Finset.mem_filter.mp hq).1
        have h1 := (Finset.mem_filter.mp hqE).2
        rw [(Finset.mem_filter.mp hq).2.2, mul_one, sigma_sq_eq_phi3_lbdd Nat.prime_three] at h1
        have h13 : P.p ∣ 13 := by simpa using h1
        have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h13
        omega
      have hqa_ne3 : q_a ≠ 3 := fun h ↦
        (Finset.mem_filter.mp hqa_U).2 (h ▸ dvd_mul_of_dvd_left h3_dvd_Ps P.v)
      have hqb_ne3 : q_b ≠ 3 := fun h ↦
        (Finset.mem_filter.mp hqb_U).2 (h ▸ dvd_mul_of_dvd_left h3_dvd_Ps P.v)
      have hq2_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂S).1).1
      have hq3_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq₃S).1).1
      have hq4_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq₄S).1).1
      rcases Nat.prime_three.dvd_mul.mp h3_dvd_prod with h1 | hU0
      · rcases Nat.prime_three.dvd_mul.mp h1 with h2 | hq4_3
        · rcases Nat.prime_three.dvd_mul.mp h2 with h3 | hq3_3
          · rcases Nat.prime_three.dvd_mul.mp h3 with h4 | hq2_3
            · rcases Nat.prime_three.dvd_mul.mp h4 with hs0_3 | ht2_3
              · exact h3_ndvd_s₀ hs0_3
              · exact h3_ndvd_t₂ ht2_3
            · exact h3_ndvd_q q₂ hq2_pr (hq_ne3_of_S q₂ hq₂S) hq2_3
          · exact h3_ndvd_q q₃ hq3_pr (hq_ne3_of_S q₃ hq₃S) hq3_3
        · exact h3_ndvd_q q₄ hq4_pr (hq_ne3_of_S q₄ hq₄S) hq4_3
      · rcases Nat.prime_three.dvd_mul.mp (Nat.prime_three.dvd_of_dvd_pow hU0) with hqa_3 | hqb_3
        · exact h3_ndvd_q q_a hqa_pr hqa_ne3 (Nat.prime_three.dvd_of_dvd_pow hqa_3)
        · exact h3_ndvd_q q_b hqb_pr hqb_ne3 (Nat.prime_three.dvd_of_dvd_pow hqb_3)
  -- Finally, `∃ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q` (else `5 ≤ 3 + 1`)!
  have hex_ge2 : ∃ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
    by_contra hno
    push Not at hno
    have hsub : eulerPreimages P ⊆ eulerPreimagesSqfreeS P ∪ eulerPreimagesPureU P := by
      intro q hq
      have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
      have he_ge1 : 1 ≤ P.m.factorization q :=
        (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
      have hlt2 := hno q hq
      have he1 : P.m.factorization q = 1 := by omega
      have hnv : ¬ (q ∣ P.v) := (hall_q q hq).2.2 he1
      by_cases hqs : q ∣ P.s
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hqs, he1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, fun hsv ↦ ?_⟩)
        rcases hq_pr.dvd_mul.mp hsv with hs | hv
        · exact hqs hs
        · exact hnv hv
    have hle := le_trans (Finset.card_le_card hsub)
      (Finset.card_union_le (eulerPreimagesSqfreeS P) (eulerPreimagesPureU P))
    omega
  exact ⟨hcard5, hex_ge2, hsqS_ge1, hsqS_le3, hpureU_le1⟩

/-! ### Block 4 (`L4-GeneralAlphaReciprocity`) — General-`α` Vieta Valuation-Cap Halving -/

private theorem exists_sq_of_coprime_mul_eq_sq_lbdd {a b c : ℕ}
    (hcop : Nat.Coprime a b) (heq : a * b = c ^ 2) : ∃ u : ℕ, a = u ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨0, by decide⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero] at heq
    have hc0 : c = 0 := by nlinarith only [heq]
    have ha1 : a = 1 := by simpa only [Nat.gcd_zero_right] using hcop.gcd_eq_one
    exact ⟨1, by rw [ha1]; decide⟩
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · have : 0 < a * b := Nat.mul_pos ha hb; omega
    · exact hpos
  refine ⟨∏ r ∈ a.primeFactors, r ^ (a.factorization r / 2), ?_⟩
  rw [← Finset.prod_pow]
  have hcongr : ∏ r ∈ a.primeFactors, (r ^ (a.factorization r / 2)) ^ 2 =
      ∏ r ∈ a.primeFactors, r ^ a.factorization r := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [← pow_mul]
    congr 1
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ndvd_b : ¬ (r ∣ b) := fun hrb ↦
      hr_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hrb)
    have hb0 : b.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_ndvd_b
    have hfac : a.factorization r + b.factorization r = 2 * c.factorization r := by
      have h1 : (a * b).factorization r = (c ^ 2).factorization r := congrArg (fun f ↦ f r) (congrArg Nat.factorization heq)
      rw [Nat.factorization_mul ha.ne' hb.ne', add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
      exact h1
    omega
  rw [hcongr, ← Nat.support_factorization]
  simpa only [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self ha.ne').symm

/-- **Block 4 (`L4-GeneralAlphaReciprocity`)**: General-`α` Vieta valuation-cap halving on
`ResLockBAlphaGe17`. With `r = (P.α + 1) / 6 ≥ 3` and `Q = P.p ^ r`, for every `e_q = 1`
Euler preimage `q ∣ P.s * P.v`:
1. If `q ∣ Q ^ 2 + Q + 1`, then `(q ^ 2 + q + 1).factorization P.p ≤ r` unconditionally;
2. If `q ∣ Q ^ 2 - Q + 1`, then either `(q ^ 2 + q + 1).factorization P.p ≤ r - 1` or
   `(P.p : ℝ) ^ 7 < 2 ^ 26 * K (1 / 12) ^ 24`. -/
theorem lock_b_general_alpha_vieta_val_cap_halving
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hB : ResLockBAlphaGe17 a b R S n P) :
    let r := (P.α + 1) / 6
    let Q := P.p ^ r
    ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v →
      (q ∣ Q ^ 2 + Q + 1 → (q ^ 2 + q + 1).factorization P.p ≤ r) ∧
      (q ∣ Q ^ 2 - Q + 1 →
        (q ^ 2 + q + 1).factorization P.p ≤ r - 1 ∨
        (P.p : ℝ) ^ 7 < 2 ^ 26 * K (1 / 12) ^ 24) := by
  have _ := hodd; have _ := hperf
  intro r Q q hq he1 hq_sv
  have _ := hq_sv
  have hr3 : 3 ≤ r := by
    have hα17 := hB.hα17
    have hk3 := hB.hk3
    have hα4 := P.hα4
    dsimp only [r]
    omega
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow r P.p P.hp_prime.one_le
  have hQ_ge2 : 2 ≤ Q := le_trans P.hp_prime.two_le (Nat.le_self_pow (by omega) P.p)
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hcop_pq : Nat.Coprime P.p q := by
    refine P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ ?_
    have hpm : P.p ∣ P.m := dvd_trans h (Nat.dvd_of_mem_primeFactors hqm)
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
  have hcop_Qq : Nat.Coprime Q q := hcop_pq.pow_left r
  have hp_dvd_Q : P.p ∣ Q := dvd_pow_self P.p (by omega)
  have hphi_pos : 0 < q ^ 2 + q + 1 := by positivity
  have hp_dvd_phi : P.p ∣ q ^ 2 + q + 1 := by
    have h1 := (Finset.mem_filter.mp hq).2
    rw [he1, mul_one, sigma_sq_eq_phi3_lbdd hq_pr] at h1
    exact h1
  constructor
  · intro hq_dvd_plus
    by_contra hgt
    have hr1 : r + 1 ≤ (q ^ 2 + q + 1).factorization P.p := by omega
    have hQp_dvd : Q * P.p ∣ q ^ 2 + q + 1 := by
      have h1 : P.p ^ (r + 1) ∣ q ^ 2 + q + 1 :=
        (P.hp_prime.pow_dvd_iff_le_factorization hphi_pos.ne').mpr hr1
      simpa only [Q, pow_succ] using h1
    have hQ_dvd : Q ∣ q ^ 2 + q + 1 := dvd_trans (dvd_mul_right Q P.p) hQp_dvd
    have h5 := ((reciprocal_phi3_vieta_jumping_pure_nat hQ_pos hq_pr.one_le hcop_Qq hQ_dvd).1
      hq_dvd_plus).1
    have hZ : ((q ^ 2 + q + 1 : ℕ) : ℤ) = (Q : ℤ) * (5 * (q : ℤ) - (Q : ℤ) - 1) := by
      have h5Z : (Q : ℤ) ^ 2 + (q : ℤ) ^ 2 + (Q : ℤ) + (q : ℤ) + 1 = 5 * (Q : ℤ) * (q : ℤ) := by
        exact_mod_cast h5
      push_cast; linarith
    have hp_dvd_lin : (P.p : ℤ) ∣ 5 * (q : ℤ) - (Q : ℤ) - 1 := by
      have hQpZ : (Q : ℤ) * (P.p : ℤ) ∣ (Q : ℤ) * (5 * (q : ℤ) - (Q : ℤ) - 1) := by
        rw [← hZ]; exact_mod_cast hQp_dvd
      exact (mul_dvd_mul_iff_left (by omega : (Q : ℤ) ≠ 0)).mp hQpZ
    have hp_dvd_5q1 : (P.p : ℤ) ∣ 5 * (q : ℤ) - 1 := by
      have hQ_Z : (P.p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_Q
      have : 5 * (q : ℤ) - 1 = (5 * (q : ℤ) - (Q : ℤ) - 1) + (Q : ℤ) := by ring
      rw [this]; exact dvd_add hp_dvd_lin hQ_Z
    have hp_dvd_31Z : (P.p : ℤ) ∣ 31 := by
      have hphiZ : (P.p : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + 1 := by exact_mod_cast hp_dvd_phi
      have hid : (31 : ℤ) = 25 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) - (5 * (q : ℤ) - 1) * (5 * (q : ℤ) + 6) := by
        ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hphiZ 25) (dvd_mul_of_dvd_left hp_dvd_5q1 _)
    have hp_dvd_31 : P.p ∣ 31 := Int.natCast_dvd_natCast.mp hp_dvd_31Z
    have hp31 : P.p = 31 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_31
    have := P.hp4; omega
  · intro hq_dvd_minus
    have hle_r : (q ^ 2 + q + 1).factorization P.p ≤ r := by
      by_contra hgt
      have hr1 : r + 1 ≤ (q ^ 2 + q + 1).factorization P.p := by omega
      have hQp_dvd : Q * P.p ∣ q ^ 2 + q + 1 := by
        have h1 : P.p ^ (r + 1) ∣ q ^ 2 + q + 1 :=
          (P.hp_prime.pow_dvd_iff_le_factorization hphi_pos.ne').mpr hr1
        simpa only [Q, pow_succ] using h1
      have hQ_dvd : Q ∣ q ^ 2 + q + 1 := dvd_trans (dvd_mul_right Q P.p) hQp_dvd
      have h3 := ((reciprocal_phi3_vieta_jumping_pure_nat hQ_pos hq_pr.one_le hcop_Qq hQ_dvd).2
        hq_dvd_minus).1
      have hQ_le_sq : Q ≤ Q ^ 2 + q ^ 2 := by nlinarith only [hQ_pos]
      have hZ : ((q ^ 2 + q + 1 : ℕ) : ℤ) = (Q : ℤ) * (3 * (q : ℤ) - (Q : ℤ) + 1) := by
        have h3Z : (Q : ℤ) ^ 2 + (q : ℤ) ^ 2 - (Q : ℤ) + (q : ℤ) + 1 = 3 * (Q : ℤ) * (q : ℤ) := by
          zify [hQ_le_sq] at h3; linarith
        push_cast; linarith
      have hp_dvd_lin : (P.p : ℤ) ∣ 3 * (q : ℤ) - (Q : ℤ) + 1 := by
        have hQpZ : (Q : ℤ) * (P.p : ℤ) ∣ (Q : ℤ) * (3 * (q : ℤ) - (Q : ℤ) + 1) := by
          rw [← hZ]; exact_mod_cast hQp_dvd
        exact (mul_dvd_mul_iff_left (by omega : (Q : ℤ) ≠ 0)).mp hQpZ
      have hp_dvd_3q1 : (P.p : ℤ) ∣ 3 * (q : ℤ) + 1 := by
        have hQ_Z : (P.p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd_Q
        have : 3 * (q : ℤ) + 1 = (3 * (q : ℤ) - (Q : ℤ) + 1) + (Q : ℤ) := by ring
        rw [this]; exact dvd_add hp_dvd_lin hQ_Z
      have hp_dvd_7Z : (P.p : ℤ) ∣ 7 := by
        have hphiZ : (P.p : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + 1 := by exact_mod_cast hp_dvd_phi
        have hid : (7 : ℤ) = 9 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) - (3 * (q : ℤ) + 1) * (3 * (q : ℤ) + 2) := by
          ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hphiZ 9) (dvd_mul_of_dvd_left hp_dvd_3q1 _)
      have hp_dvd_7 : P.p ∣ 7 := Int.natCast_dvd_natCast.mp hp_dvd_7Z
      have hp7 : P.p = 7 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_7
      have := P.hp4; omega
    by_cases hle_r1 : (q ^ 2 + q + 1).factorization P.p ≤ r - 1
    · exact Or.inl hle_r1
    · right
      have hval_eq : (q ^ 2 + q + 1).factorization P.p = r := by omega
      have hQ_dvd : Q ∣ q ^ 2 + q + 1 :=
        (P.hp_prime.pow_dvd_iff_le_factorization hphi_pos.ne').mpr (by omega)
      have h3 := ((reciprocal_phi3_vieta_jumping_pure_nat hQ_pos hq_pr.one_le hcop_Qq hQ_dvd).2
        hq_dvd_minus).1
      have hQ_le_sq : Q ≤ Q ^ 2 + q ^ 2 := by nlinarith only [hQ_pos]
      have h3Z : (Q : ℤ) ^ 2 + (q : ℤ) ^ 2 - (Q : ℤ) + (q : ℤ) + 1 = 3 * (Q : ℤ) * (q : ℤ) := by
        zify [hQ_le_sq] at h3; linarith
      set Az : ℤ := 2 * (q : ℤ) - (3 * (Q : ℤ) - 1)
      have hdiscZ : Az ^ 2 = ((Q : ℤ) - 1) * (5 * (Q : ℤ) + 3) := by
        dsimp only [Az]; linear_combination 4 * h3Z
      set A : ℕ := Az.natAbs
      have hdiscN : A ^ 2 = (Q - 1) * (5 * Q + 3) := by
        zify [hQ_pos]
        rw [show (A : ℤ) ^ 2 = Az ^ 2 from Int.natAbs_sq Az]
        exact hdiscZ
      set g : ℕ := Nat.gcd (Q - 1) (5 * Q + 3)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hg_dvd_8 : g ∣ 8 := by
        have h1 : g ∣ Q - 1 := Nat.gcd_dvd_left _ _
        have h2 : g ∣ 5 * Q + 3 := Nat.gcd_dvd_right _ _
        have hsub : (5 * Q + 3) - 5 * (Q - 1) = 8 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h2 (dvd_mul_of_dvd_right h1 5)
      set a₁ : ℕ := (Q - 1) / g
      set b₁ : ℕ := (5 * Q + 3) / g
      have ha1_eq : g * a₁ = Q - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hb1_eq : g * b₁ = 5 * Q + 3 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hg_dvd_A : g ∣ A := by
        have hsq : g ^ 2 ∣ A ^ 2 := ⟨a₁ * b₁, by rw [hdiscN, ← ha1_eq, ← hb1_eq]; ring⟩
        exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
      set A' : ℕ := A / g
      have hA_eq : g * A' = A := Nat.mul_div_cancel' hg_dvd_A
      have hab_sq : a₁ * b₁ = A' ^ 2 := by
        have hmul : g ^ 2 * (a₁ * b₁) = g ^ 2 * A' ^ 2 := by
          calc g ^ 2 * (a₁ * b₁) = (g * a₁) * (g * b₁) := by ring
            _ = (Q - 1) * (5 * Q + 3) := by rw [ha1_eq, hb1_eq]
            _ = A ^ 2 := hdiscN.symm
            _ = (g * A') ^ 2 := by rw [hA_eq]
            _ = g ^ 2 * A' ^ 2 := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) hmul
      have hcop_ab : Nat.Coprime a₁ b₁ := Nat.coprime_div_gcd_div_gcd hg_pos
      obtain ⟨u₀, hu₀⟩ := exists_sq_of_coprime_mul_eq_sq_lbdd hcop_ab hab_sq
      have hQ1_eq : Q - 1 = g * u₀ ^ 2 := by rw [← ha1_eq, hu₀]
      have hex_cu : ∃ c u : ℕ, (c = 1 ∨ c = 2) ∧ 1 ≤ u ∧ Q - 1 = c * u ^ 2 := by
        have hg_le8 : g ≤ 8 := Nat.le_of_dvd (by decide) hg_dvd_8
        have hu0_pos : 1 ≤ u₀ := by
          rcases Nat.eq_zero_or_pos u₀ with h0 | hpos
          · rw [h0, zero_pow (by decide), mul_zero] at hQ1_eq; omega
          · exact hpos
        interval_cases g
        · exact ⟨1, u₀, Or.inl rfl, hu0_pos, hQ1_eq⟩
        · exact ⟨2, u₀, Or.inr rfl, hu0_pos, hQ1_eq⟩
        · exfalso; revert hg_dvd_8; decide
        · exact ⟨1, 2 * u₀, Or.inl rfl, by omega, by rw [hQ1_eq]; ring⟩
        · exfalso; revert hg_dvd_8; decide
        · exfalso; revert hg_dvd_8; decide
        · exfalso; revert hg_dvd_8; decide
        · exact ⟨2, 2 * u₀, Or.inr rfl, by omega, by rw [hQ1_eq]; ring⟩
      obtain ⟨c, u, hc12, hu1, hcu_eq⟩ := hex_cu
      have hc_pos : 0 < c := by rcases hc12 with rfl | rfl <;> decide
      have hc_le2 : c ≤ 2 := by rcases hc12 with rfl | rfl <;> decide
      have hsum : 1 + c * u ^ 2 = Q := by omega
      obtain ⟨hK_pos, hK⟩ := hABC (1 / 12) (by norm_num)
      have habc := hK 1 (c * u ^ 2) Q (by decide) (Nat.mul_pos hc_pos (pow_pos hu1 2))
        hsum (Nat.coprime_one_left _)
      have hrad_le : radical (1 * (c * u ^ 2) * Q) ≤ 2 * u * P.p := by
        have hsub : (1 * (c * u ^ 2) * Q).primeFactors ⊆ (c * u * P.p).primeFactors := by
          intro t ht
          have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
          have ht_dvd : t ∣ c * u ^ 2 * P.p ^ r := by
            simpa only [one_mul, Q] using Nat.dvd_of_mem_primeFactors ht
          rw [Nat.mem_primeFactors]
          refine ⟨ht_pr, ?_, (Nat.mul_pos (Nat.mul_pos hc_pos hu1) P.hp_prime.pos).ne'⟩
          rcases ht_pr.dvd_mul.mp ht_dvd with hcu | hpr
          · rcases ht_pr.dvd_mul.mp hcu with hc' | hu'
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc' u) P.p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (ht_pr.dvd_of_dvd_pow hu') c) P.p
          · exact dvd_mul_of_dvd_right (ht_pr.dvd_of_dvd_pow hpr) (c * u)
        calc radical (1 * (c * u ^ 2) * Q)
            = ∏ t ∈ (1 * (c * u ^ 2) * Q).primeFactors, t := rfl
          _ ≤ ∏ t ∈ (c * u * P.p).primeFactors, t :=
              Finset.prod_le_prod_of_subset_of_one_le hsub
                (fun t ht _ ↦ (Nat.prime_of_mem_primeFactors ht).one_le)
          _ = radical (c * u * P.p) := rfl
          _ ≤ c * u * P.p :=
              Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hc_pos hu1) P.hp_prime.pos)
                (radical_dvd_self (Nat.mul_pos (Nat.mul_pos hc_pos hu1) P.hp_prime.pos).ne').1
          _ ≤ 2 * u * P.p := Nat.mul_le_mul_right P.p (Nat.mul_le_mul_right u hc_le2)
      have hrad_r : (radical (1 * (c * u ^ 2) * Q) : ℝ) ≤ 2 * (u : ℝ) * (P.p : ℝ) := by
        exact_mod_cast hrad_le
      have h1312 : (1 : ℝ) + 1 / 12 = 13 / 12 := by norm_num
      have hstep : (P.p : ℝ) ^ r < K (1 / 12) * (2 * (u : ℝ) * (P.p : ℝ)) ^ (13 / 12 : ℝ) := by
        calc (P.p : ℝ) ^ r = (Q : ℝ) := by dsimp only [Q]; push_cast; rfl
          _ < K (1 / 12) * (radical (1 * (c * u ^ 2) * Q) : ℝ) ^ (1 + 1 / 12 : ℝ) := habc
          _ ≤ K (1 / 12) * (2 * (u : ℝ) * (P.p : ℝ)) ^ (13 / 12 : ℝ) := by
              rw [h1312]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num)) hK_pos.le
      have hpow24 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 24 ≠ 0)
      rw [← pow_mul, mul_pow,
        ← Real.rpow_natCast ((2 * (u : ℝ) * (P.p : ℝ)) ^ (13 / 12 : ℝ)) 24,
        ← Real.rpow_mul (by positivity)] at hpow24
      have h26 : (13 / 12 : ℝ) * ((24 : ℕ) : ℝ) = ((26 : ℕ) : ℝ) := by norm_num
      rw [h26, Real.rpow_natCast] at hpow24
      have hu2_lt : (u : ℝ) ^ 2 < (P.p : ℝ) ^ r := by
        have hnat : u ^ 2 < Q := by
          have : u ^ 2 ≤ c * u ^ 2 := Nat.le_mul_of_pos_left _ hc_pos
          omega
        simpa only [Q, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr hnat
      have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
      have hcomb : (P.p : ℝ) ^ (11 * r - 26) * (P.p : ℝ) ^ (13 * r + 26) <
          ((2 : ℝ) ^ 26 * K (1 / 12) ^ 24) * (P.p : ℝ) ^ (13 * r + 26) := by
        have hexp_eq : (11 * r - 26) + (13 * r + 26) = r * 24 := by omega
        calc (P.p : ℝ) ^ (11 * r - 26) * (P.p : ℝ) ^ (13 * r + 26)
            = (P.p : ℝ) ^ (r * 24) := by rw [← pow_add, hexp_eq]
          _ < K (1 / 12) ^ 24 * (2 * (u : ℝ) * (P.p : ℝ)) ^ 26 := hpow24
          _ = K (1 / 12) ^ 24 * (2 : ℝ) ^ 26 * (P.p : ℝ) ^ 26 * ((u : ℝ) ^ 2) ^ 13 := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
          _ < K (1 / 12) ^ 24 * (2 : ℝ) ^ 26 * (P.p : ℝ) ^ 26 * ((P.p : ℝ) ^ r) ^ 13 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu2_lt (by positivity) (by decide))
                (by positivity)
          _ = ((2 : ℝ) ^ 26 * K (1 / 12) ^ 24) * (P.p : ℝ) ^ (13 * r + 26) := by
              rw [← pow_mul, mul_comm r 13, pow_add]; ring
      have hp_11r : (P.p : ℝ) ^ (11 * r - 26) < (2 : ℝ) ^ 26 * K (1 / 12) ^ 24 :=
        lt_of_mul_lt_mul_right hcomb (by positivity)
      have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
      exact lt_of_le_of_lt (pow_le_pow_right₀ hp_ge1 (by omega : 7 ≤ 11 * r - 26)) hp_11r

/-! ### Block 5 (`L5-Alpha5Dim2Vojta`) — Exact Vojta-Box Invariants of Conics `C₃, C₅` -/

/-- **Block 5 (`L5-Alpha5Dim2Vojta`)**: Exact Vojta box invariants of the Vieta conics
`C₃` (`p² + q² - p + q + 1 = 3pq`: `d_tot = 18, g = 0, r = 18`, ratio `8/9`, exact excess `1/9`)
and `C₅` (`p² + q² + p + q + 1 = 5pq`: `d_tot = 18, g = 0, r = 19`, ratio `17/18`, exact excess
`1/18`):
- `InVojtaBox η 18 0 18 ↔ η ≤ 1 / 9` (hence `C₃` lies IN `InVojtaBox (1/12)` and OUT of `InVojtaBox (1/8)`);
- `InVojtaBox η 18 0 19 ↔ η ≤ 1 / 18` (hence `C₅` lies OUT of `InVojtaBox (1/12)` and IN `InVojtaBox (1/18)`). -/
theorem conics_C3_C5_exact_vojta_excess_and_not_in_box :
    (∀ η : ℝ, InVojtaBox η 18 0 18 ↔ η ≤ 1 / 9) ∧
    (∀ η : ℝ, InVojtaBox η 18 0 19 ↔ η ≤ 1 / 18) ∧
    InVojtaBox (1 / 12 : ℝ) 18 0 18 ∧
    ¬ InVojtaBox (1 / 8 : ℝ) 18 0 18 ∧
    ¬ InVojtaBox (1 / 12 : ℝ) 18 0 19 ∧
    InVojtaBox (1 / 18 : ℝ) 18 0 19 := by
  refine ⟨fun η ↦ ?_, fun η ↦ ?_, ?_, ?_, ?_, ?_⟩
  · unfold InVojtaBox; norm_num; constructor <;> intro h <;> linarith
  · unfold InVojtaBox; norm_num; constructor <;> intro h <;> linarith
  · unfold InVojtaBox; norm_num
  · unfold InVojtaBox; norm_num
  · unfold InVojtaBox; norm_num
  · unfold InVojtaBox; norm_num

/-! ### Block 6 (`V5S-3B`, `V5S-3C`, `BPF(1/6, 1/4)`, `V5S-3A`, Dris `10^62`, & Anti-Spoof) -/

private theorem eq_of_squarefree_mul_sq_eq_lbdd {a b x y : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hx : 0 < x) (hy : 0 < y)
    (heq : a * x ^ 2 = b * y ^ 2) : a = b := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hfac_le1 : ∀ {z : ℕ}, Squarefree z → ∀ r : ℕ, z.factorization r ≤ 1 := by
    intro z hz r
    by_cases hr : r.Prime
    · by_contra hgt
      have hsq : r ^ 2 ∣ z := (hr.pow_dvd_iff_le_factorization hz.ne_zero).mpr (by omega)
      exact hr.not_isUnit (hz r (by simpa only [sq] using hsq))
    · rw [Nat.factorization_eq_zero_of_not_prime z hr]; omega
  refine Nat.eq_of_factorization_eq ha0 hb0 fun r ↦ ?_
  have h1 : (a * x ^ 2).factorization r = (b * y ^ 2).factorization r :=
    congrArg (fun f ↦ f r) (congrArg Nat.factorization heq)
  rw [Nat.factorization_mul ha0 (pow_ne_zero 2 hx.ne'), add_apply,
    Nat.factorization_mul hb0 (pow_ne_zero 2 hy.ne'), add_apply,
    Nat.factorization_pow, smul_apply, smul_eq_mul,
    Nat.factorization_pow, smul_apply, smul_eq_mul] at h1
  have ha1 := hfac_le1 ha r
  have hb1 := hfac_le1 hb r
  omega

private theorem alpha5_three_factor_abc_lbdd
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (N : ℕ) (hN : 7 ≤ N) :
    (P.p : ℝ) ^ (2 * N - 13) < K (1 / (N : ℝ)) ^ (3 * N) * (P.s : ℝ) ^ (N + 1) := by
  have hα5_le : 5 ≤ P.α := by omega
  have hk3 : 3 ∣ (P.α + 1) / 2 := by rw [hα5]
  have htf := alpha_mod_six_eq_five_three_factorization n P hα5_le hk3
  dsimp only at htf
  have hr_eq : (P.α + 1) / 2 / 3 = 1 := by rw [hα5]
  have hk_eq : (P.α + 1) / 2 = 3 := by rw [hα5]
  obtain ⟨_, _, _, _, _, _, hσk, hp3_fac, _, _, _, _, _, _,
    s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
    hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
    hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
    hF0, hF1, hF2, hFA, hFB, hPs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := htf
  rw [hr_eq, pow_one] at hF0 hF1 hF2 hσk hp3_fac
  rw [hk_eq] at hFA hFB hσk hp3_fac
  have hsA_eq : sA = s₂ := by
    have h1 : sA * x ^ 2 = s₂ * z₂ ^ 2 := by
      have h0 : σ 1 (P.p ^ (1 - 1)) = 1 := by simp only [Nat.sub_self, pow_zero]; decide
      rw [h0, one_mul] at hσk
      rw [← hFA, hσk, hF2]
    exact eq_of_squarefree_mul_sq_eq_lbdd hsA_sf hs₂_sf hx_pos hz₂_pos h1
  have hPs_eq : P.s = s₂ * sB := by rw [hPs, hsA_eq]
  have hsBy2 : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 := by
    have h2 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
    have hmul : 2 * (sB * y ^ 2) = 2 * (s₀ * s₁ * (y₀ * z₁) ^ 2) := by
      calc 2 * (sB * y ^ 2) = P.p ^ 3 + 1 := by linarith [hFB]
        _ = (P.p + 1) * (P.p ^ 2 - P.p + 1) := hp3_fac
        _ = (2 * (s₀ * y₀ ^ 2)) * (s₁ * z₁ ^ 2) := by rw [← hF0, h2, hF1]
        _ = 2 * (s₀ * s₁ * (y₀ * z₁) ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  have htight := alpha_five_pairwise_product_and_eisenstein_tight P hα5
    hs₀_pos hs₁_pos hs₂_pos hsB_pos hy₀_pos hz₁_pos hz₂_pos hy_pos
    hs₀_sf hs₁_sf hs₂_sf hsB_sf hF0 hF1 hF2 hsBy2 hPs_eq
  set g : ℕ := Nat.gcd s₀ s₁
  have hg_le3 : g ≤ 3 := Nat.le_of_dvd (by decide) htight.1
  have hsB_g2 : sB * g ^ 2 = s₀ * s₁ := htight.2.1
  have hprod_s_le : sB * (s₁ * s₂) * (s₀ * s₂) ≤ 9 * P.s ^ 2 := by
    have heq : sB * (s₁ * s₂) * (s₀ * s₂) = g ^ 2 * P.s ^ 2 := by
      calc sB * (s₁ * s₂) * (s₀ * s₂) = sB * (s₀ * s₁) * s₂ ^ 2 := by ring
        _ = sB * (sB * g ^ 2) * s₂ ^ 2 := by rw [← hsB_g2]
        _ = g ^ 2 * (s₂ * sB) ^ 2 := by ring
        _ = g ^ 2 * P.s ^ 2 := by rw [← hPs_eq]
    rw [heq]
    exact Nat.mul_le_mul_right _ (by nlinarith only [hg_le3])
  set ε : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_pos : 0 < ε := div_pos one_pos hN_pos
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one hN_pos]
    exact_mod_cast (by omega : 1 < N)
  have hK_pos : 0 < K ε := (hABC ε hε_pos).1
  have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hpair := alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds K hABC n P hα5_le hk3
  dsimp only at hpair
  rw [hr_eq, pow_one] at hpair
  have hI : (16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 10 * ε) <
      K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε) := by
    have h := (hpair.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos hF1 hF2).1 ε hε_pos
    simpa only [Nat.cast_one, mul_one, show (4 : ℝ) - 8 * ε - (2 + 2 * ε) = 2 - 10 * ε by ring]
      using h
  have hII : (8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 11 * ε) <
      K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε) := by
    have h := (hpair.2 s₀ s₂ y₀ z₂ hs₀_pos hs₂_pos hy₀_pos hz₂_pos hF0 hF2).1 ε hε_pos
    simpa only [Nat.cast_one, mul_one, show (3 : ℝ) - 9 * ε - (2 + 2 * ε) = 1 - 11 * ε by ring]
      using h
  -- Third factor `sB` from `1 + P.p ^ 3 = 2 * sB * y ^ 2`:
  have hIII : (1 / 2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 5 * ε) <
      K ε ^ 2 * (sB : ℝ) ^ (1 + ε) := by
    have habc := (hABC ε hε_pos).2 1 (P.p ^ 3) (2 * sB * y ^ 2) (by decide)
      (pow_pos P.hp_prime.pos 3) (by linarith [hFB]) (Nat.coprime_one_left _)
    have hrad_le : radical (1 * P.p ^ 3 * (2 * sB * y ^ 2)) ≤ 2 * P.p * sB * y := by
      have hsub : (1 * P.p ^ 3 * (2 * sB * y ^ 2)).primeFactors ⊆ (2 * P.p * sB * y).primeFactors := by
        intro r hr
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ P.p ^ 3 * (2 * sB * y ^ 2) := by
          simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
        rw [Nat.mem_primeFactors]
        refine ⟨hr_pr, ?_, (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos)
          hsB_pos) hy_pos).ne'⟩
        rcases hr_pr.dvd_mul.mp hr_dvd with hp3 | h2sy
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (hr_pr.dvd_of_dvd_pow hp3) 2) sB) y
        · rcases hr_pr.dvd_mul.mp h2sy with h2s | hy2
          · rcases hr_pr.dvd_mul.mp h2s with h2 | hs
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 P.p) sB) y
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs (2 * P.p)) y
          · exact dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hy2) (2 * P.p * sB)
      have h2psy : 0 < 2 * P.p * sB * y :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hsB_pos) hy_pos
      calc radical (1 * P.p ^ 3 * (2 * sB * y ^ 2))
          = ∏ r ∈ (1 * P.p ^ 3 * (2 * sB * y ^ 2)).primeFactors, r := rfl
        _ ≤ ∏ r ∈ (2 * P.p * sB * y).primeFactors, r :=
            Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun r hr _ ↦ (Nat.prime_of_mem_primeFactors hr).one_le)
        _ = radical (2 * P.p * sB * y) := rfl
        _ ≤ 2 * P.p * sB * y :=
            Nat.le_of_dvd h2psy (radical_dvd_self h2psy.ne').1
    have hC_pos : (0 : ℝ) < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by positivity
    have hstep1 : ((2 * sB * y ^ 2 : ℕ) : ℝ) < K ε * (2 * (P.p : ℝ) * (sB : ℝ) * (y : ℝ)) ^ (1 + ε) := by
      have hrad_r : (radical (1 * P.p ^ 3 * (2 * sB * y ^ 2)) : ℝ) ≤
          2 * (P.p : ℝ) * (sB : ℝ) * (y : ℝ) := by exact_mod_cast hrad_le
      calc ((2 * sB * y ^ 2 : ℕ) : ℝ)
          < K ε * (radical (1 * P.p ^ 3 * (2 * sB * y ^ 2)) : ℝ) ^ (1 + ε) := habc
        _ ≤ K ε * (2 * (P.p : ℝ) * (sB : ℝ) * (y : ℝ)) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith)) hK_pos.le
    have hsq := pow_lt_pow_left₀ hstep1 hC_pos.le (by decide : 2 ≠ 0)
    have hrad_sq : ((2 * (P.p : ℝ) * (sB : ℝ) * (y : ℝ)) ^ (1 + ε)) ^ 2 =
        (2 * (P.p : ℝ) ^ 2 * (sB : ℝ)) ^ (1 + ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_natCast ((2 * (P.p : ℝ) * (sB : ℝ) * (y : ℝ)) ^ (1 + ε)) 2,
        ← Real.rpow_mul (by positivity), mul_comm (1 + ε), Real.rpow_mul (by positivity),
        Real.rpow_natCast, ← Real.mul_rpow (by positivity) hC_pos.le]
      congr 1; push_cast; ring
    rw [mul_pow, hrad_sq] at hsq
    have hcancel : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 + ε) =
        ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ 2 := by
      rw [← Real.rpow_add hC_pos, show (1 - ε) + (1 + ε) = ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [← hcancel, ← mul_assoc] at hsq
    have hC_1e : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) <
        K ε ^ 2 * (2 * (P.p : ℝ) ^ 2 * (sB : ℝ)) ^ (1 + ε) :=
      lt_of_mul_lt_mul_right hsq (by positivity)
    have hp3_lt_C : (P.p : ℝ) ^ 3 < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
      have : P.p ^ 3 < 2 * sB * y ^ 2 := by omega
      exact_mod_cast this
    have hp3_rpow : (P.p : ℝ) ^ (3 * (1 - ε)) < ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) := by
      calc (P.p : ℝ) ^ (3 * (1 - ε)) = ((P.p : ℝ) ^ ((3 : ℕ) : ℝ)) ^ (1 - ε) := by
            rw [← Real.rpow_mul hp_pos_r.le]; push_cast; rfl
        _ = ((P.p : ℝ) ^ 3) ^ (1 - ε) := by rw [Real.rpow_natCast]
        _ < ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) :=
            Real.rpow_lt_rpow (by positivity) hp3_lt_C (by linarith)
    have hcomb := lt_trans hp3_rpow hC_1e
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg sB),
      Real.mul_rpow (by norm_num) (by positivity)] at hcomb
    have hp2_rpow : ((P.p : ℝ) ^ 2) ^ (1 + ε) = (P.p : ℝ) ^ (2 + 2 * ε) := by
      rw [← Real.rpow_natCast (P.p : ℝ) 2, ← Real.rpow_mul hp_pos_r.le]; push_cast; ring_nf
    rw [hp2_rpow] at hcomb
    have hsplit_p : (P.p : ℝ) ^ (3 * (1 - ε)) = (P.p : ℝ) ^ (1 - 5 * ε) * (P.p : ℝ) ^ (2 + 2 * ε) := by
      rw [← Real.rpow_add hp_pos_r]; congr 1; ring
    rw [hsplit_p] at hcomb
    have hdiv_p : (P.p : ℝ) ^ (1 - 5 * ε) < K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε) := by
      have h1 : (P.p : ℝ) ^ (1 - 5 * ε) * (P.p : ℝ) ^ (2 + 2 * ε) <
          (K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε)) * (P.p : ℝ) ^ (2 + 2 * ε) := by
        linarith
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hhalf_mul : (1 / 2 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ (1 + ε) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc (1 / 2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 5 * ε)
        < (1 / 2 : ℝ) ^ (1 + ε) * (K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε)) :=
          mul_lt_mul_of_pos_left hdiv_p (by positivity)
      _ = K ε ^ 2 * ((1 / 2 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ (1 + ε)) * (sB : ℝ) ^ (1 + ε) := by ring
      _ = K ε ^ 2 * (sB : ℝ) ^ (1 + ε) := by rw [hhalf_mul, mul_one]
  -- Multiply (I) * (II) * (III):
  have hmul3 : (64 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (4 - 26 * ε) <
      K ε ^ 6 * (9 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ 2) ^ (1 + ε) := by
    have hprod_lhs :
        ((16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 10 * ε)) *
        ((8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 11 * ε)) *
        ((1 / 2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 5 * ε)) =
        (64 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (4 - 26 * ε) := by
      have hc : (16 : ℝ) ^ (1 + ε) * (8 : ℝ) ^ (1 + ε) * (1 / 2 : ℝ) ^ (1 + ε) = (64 : ℝ) ^ (1 + ε) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num),
          ← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have hp : (P.p : ℝ) ^ (2 - 10 * ε) * (P.p : ℝ) ^ (1 - 11 * ε) * (P.p : ℝ) ^ (1 - 5 * ε) =
          (P.p : ℝ) ^ (4 - 26 * ε) := by
        rw [← Real.rpow_add hp_pos_r, ← Real.rpow_add hp_pos_r]; congr 1; ring
      calc _ = ((16 : ℝ) ^ (1 + ε) * (8 : ℝ) ^ (1 + ε) * (1 / 2 : ℝ) ^ (1 + ε)) *
              ((P.p : ℝ) ^ (2 - 10 * ε) * (P.p : ℝ) ^ (1 - 11 * ε) * (P.p : ℝ) ^ (1 - 5 * ε)) := by
            ring
        _ = (64 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (4 - 26 * ε) := by rw [hc, hp]
    have hprod_rhs :
        (K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
        (K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
        (K ε ^ 2 * (sB : ℝ) ^ (1 + ε)) ≤
        K ε ^ 6 * (9 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ 2) ^ (1 + ε) := by
      have hsr : (((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) * (((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
          ((sB : ℝ) ^ (1 + ε)) ≤ (9 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ 2) ^ (1 + ε) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
          ← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        have hcast : ((sB * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ≤ ((9 * P.s ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hprod_s_le
        push_cast at hcast ⊢; linarith
      calc _ = K ε ^ 6 * ((((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) * (((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
              ((sB : ℝ) ^ (1 + ε))) := by ring
        _ ≤ K ε ^ 6 * ((9 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ 2) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left hsr (by positivity)
        _ = K ε ^ 6 * (9 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ 2) ^ (1 + ε) := by ring
    have hlt12 := mul_lt_mul'' hI hII (by positivity) (by positivity)
    have hlt123 := mul_lt_mul'' hlt12 hIII (by positivity) (by positivity)
    rw [hprod_lhs] at hlt123
    exact lt_of_lt_of_le hlt123 hprod_rhs
  -- Drop `9^(1+ε) < 64^(1+ε)` to get `(P.p : ℝ) ^ (4 - 26 * ε) < K ε ^ 6 * ((P.s : ℝ) ^ 2) ^ (1 + ε)`!
  have hdrop : (P.p : ℝ) ^ (4 - 26 * ε) < K ε ^ 6 * ((P.s : ℝ) ^ 2) ^ (1 + ε) := by
    have h9_le_64 : (9 : ℝ) ^ (1 + ε) ≤ (64 : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
    have h1 : (9 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (4 - 26 * ε) <
        (9 : ℝ) ^ (1 + ε) * (K ε ^ 6 * ((P.s : ℝ) ^ 2) ^ (1 + ε)) := by
      calc (9 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (4 - 26 * ε)
          ≤ (64 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (4 - 26 * ε) :=
            mul_le_mul_of_nonneg_right h9_le_64 (by positivity)
        _ < K ε ^ 6 * (9 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ 2) ^ (1 + ε) := hmul3
        _ = (9 : ℝ) ^ (1 + ε) * (K ε ^ 6 * ((P.s : ℝ) ^ 2) ^ (1 + ε)) := by ring
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  -- Raise to power `N` and take square root:
  have hpowN := pow_lt_pow_left₀ hdrop (by positivity) (by omega : N ≠ 0)
  have hL : ((P.p : ℝ) ^ (4 - 26 * ε)) ^ N = ((P.p : ℝ) ^ (2 * N - 13)) ^ 2 := by
    rw [← Real.rpow_natCast ((P.p : ℝ) ^ (4 - 26 * ε)) N, ← Real.rpow_mul hp_pos_r.le,
      ← pow_mul]
    have hexp : (4 - 26 * ε) * (N : ℝ) = (((2 * N - 13) * 2 : ℕ) : ℝ) := by
      dsimp only [ε]
      have hge : 13 ≤ 2 * N := by omega
      push_cast [Nat.cast_sub hge]
      field_simp [hN_pos.ne']
      ring
    rw [hexp, Real.rpow_natCast]
  have hR : (K ε ^ 6 * ((P.s : ℝ) ^ 2) ^ (1 + ε)) ^ N =
      (K ε ^ (3 * N) * (P.s : ℝ) ^ (N + 1)) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (((P.s : ℝ) ^ 2) ^ (1 + ε)) N,
      ← Real.rpow_mul (by positivity)]
    have hexp : (1 + ε) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      dsimp only [ε]; push_cast; field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_natCast, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hL, hR] at hpowN
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hpowN

/-- **Block 6 (`V5S-3B`)**: Lock B `α = 5` three-factor `P.s` product miracle impossibility
under `EffectiveABC` + `OchemRaoUpdatedLowerBoundStmt` (`n > 10 ^ 2200`). -/
theorem lock_b_alpha_five_three_factor_product_miracle_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hOR : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5)
    (hcase : (K (1 / 48) ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 219) ∨
             (K (1 / 24) ≤ 10 ^ 20 ∧ P.s ≤ 10 ^ 147) ∨
             (K (1 / 24) ≤ 10 ^ 50 ∧ P.s ≤ 10 ^ 61) ∨
             (K (1 / 12) ≤ 10 ^ 20 ∧ P.s ≤ 10 ^ 16)) : False := by
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hOR n hodd hperf).1
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have h := n_lt_p_pow_3α_lbdd P (by simpa only [hα5] using hm_lt)
    rwa [hα5] at h
  have h10_lt_p15 : (10 : ℝ) ^ 2200 < (P.p : ℝ) ^ 15 := lt_trans hn_gt hn15
  have hstep : ∀ (N kK kS : ℕ), 7 ≤ N →
      K (1 / (N : ℝ)) ≤ (10 : ℝ) ^ kK → P.s ≤ 10 ^ kS →
      45 * N * kK + 15 * (N + 1) * kS ≤ 2200 * (2 * N - 13) → False := by
    intro N kK kS hN hK_le hS_le hexp
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    have h3 := alpha5_three_factor_abc_lbdd K hABC P hα5 N hN
    have hS_r : (P.s : ℝ) ≤ (10 : ℝ) ^ kS := by exact_mod_cast hS_le
    have hLHS : (10 : ℝ) ^ (2200 * (2 * N - 13)) < ((P.p : ℝ) ^ (2 * N - 13)) ^ 15 := by
      calc (10 : ℝ) ^ (2200 * (2 * N - 13)) = ((10 : ℝ) ^ 2200) ^ (2 * N - 13) := by rw [pow_mul]
        _ < ((P.p : ℝ) ^ 15) ^ (2 * N - 13) :=
            pow_lt_pow_left₀ h10_lt_p15 (by positivity) (by omega)
        _ = ((P.p : ℝ) ^ (2 * N - 13)) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hRHS : (K (1 / (N : ℝ)) ^ (3 * N) * (P.s : ℝ) ^ (N + 1)) ^ 15 ≤
        (10 : ℝ) ^ (45 * N * kK + 15 * (N + 1) * kS) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · calc K (1 / (N : ℝ)) ^ (3 * N * 15)
            ≤ ((10 : ℝ) ^ kK) ^ (3 * N * 15) := pow_le_pow_left₀ hK_pos.le hK_le _
          _ = (10 : ℝ) ^ (45 * N * kK) := by rw [← pow_mul]; congr 1; ring
      · calc (P.s : ℝ) ^ ((N + 1) * 15)
            ≤ ((10 : ℝ) ^ kS) ^ ((N + 1) * 15) := pow_le_pow_left₀ (Nat.cast_nonneg _) hS_r _
          _ = (10 : ℝ) ^ (15 * (N + 1) * kS) := by rw [← pow_mul]; congr 1; ring
    have hlt := lt_trans hLHS (lt_of_lt_of_le (pow_lt_pow_left₀ h3 (by positivity) (by decide)) hRHS)
    have hle : (10 : ℝ) ^ (45 * N * kK + 15 * (N + 1) * kS) ≤ (10 : ℝ) ^ (2200 * (2 * N - 13)) :=
      pow_le_pow_right₀ (by norm_num) hexp
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  rcases hcase with ⟨hK, hS⟩ | ⟨hK, hS⟩ | ⟨hK, hS⟩ | ⟨hK, hS⟩
  · exact hstep 48 10 219 (by decide) (by simpa using hK) hS (by decide)
  · exact hstep 24 20 147 (by decide) (by simpa using hK) hS (by decide)
  · exact hstep 24 50 61 (by decide) (by simpa using hK) hS (by decide)
  · exact hstep 12 20 16 (by decide) (by simpa using hK) hS (by decide)

private theorem p_pow_alpha_lt_vsq4_of_mod3_eq2_lbdd
    {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2) :
    P.p ^ P.α < (4 * eulerVsq P) ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_lbdd P
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have he_ge2 : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
    intro q hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    by_contra hlt
    have heq1 : P.m.factorization q = 1 := by omega
    have hdvd := (Finset.mem_filter.mp hq).2
    rw [heq1, mul_one, sigma_sq_eq_phi3_lbdd hq_pr] at hdvd
    -- `P.p % 3 = 2` cannot divide `q^2 + q + 1`:
    have hq3 : P.p ∣ q ^ 3 - 1 := by
      have hid : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
        zify [Nat.one_le_pow 3 q hq_pr.one_le, hq_pr.one_le]; ring
      rw [hid]; exact dvd_mul_of_dvd_right hdvd _
    have hcop_qp : Nat.Coprime q P.p := by
      refine (P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
      have h1 : P.p ∣ q * (q + 1) := dvd_mul_of_dvd_left h _
      have h2 : P.p ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa only [sq, mul_add, mul_one] using hdvd)
      exact P.hp_prime.not_dvd_one h2
    have hflt : q ^ (P.p - 1) ≡ 1 [MOD P.p] := by
      simpa only [Nat.totient_prime P.hp_prime] using Nat.ModEq.pow_totient hcop_qp
    have hq3_mod : q ^ 3 ≡ 1 [MOD P.p] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 q hq_pr.one_le)).mpr hq3).symm
    have hp_sp : P.p - 1 = 3 * ((P.p - 1) / 3) + 1 := by have := P.hp_prime.two_le; omega
    have hq_mod1 : q ≡ 1 [MOD P.p] := by
      have hpow : q ^ (P.p - 1) ≡ q [MOD P.p] := by
        rw [hp_sp, pow_add, pow_mul, pow_one]
        simpa only [one_pow, one_mul] using (hq3_mod.pow ((P.p - 1) / 3)).mul_right q
      exact hpow.symm.trans hflt
    have hsq : q ^ 2 ≡ 1 [MOD P.p] := by simpa only [one_pow] using hq_mod1.pow 2
    have hphi3 : q ^ 2 + q + 1 ≡ 3 [MOD P.p] := (hsq.add hq_mod1).add_right 1
    have h3_dvd : P.p ∣ 3 := Nat.dvd_of_mod_eq_zero (by
      have h0 : (q ^ 2 + q + 1) % P.p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.ModEq] at hphi3; omega)
    have := (Nat.prime_dvd_prime_iff_eq P.hp_prime Nat.prime_three).mp h3_dvd
    omega
  have hprod_dvd_km : (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ∣ P.m / radical P.m := by
    have hrad_fac : ∀ q : ℕ, (radical P.m).factorization q ≤ 1 := by
      intro q
      unfold radical
      rw [Nat.factorization_prod_apply (fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
      have hcongr : ∑ r ∈ P.m.primeFactors, r.factorization q =
          ∑ r ∈ P.m.primeFactors, (if q = r then 1 else 0) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
      rw [hcongr, Finset.sum_ite_eq]
      split_ifs <;> omega
    have hmul : radical P.m * (P.m / radical P.m) = P.m := Nat.mul_div_cancel' hrad_m.1
    have hfac_km : ∀ q : ℕ, P.m.factorization q - 1 ≤ (P.m / radical P.m).factorization q := by
      intro q
      have hsum : (radical P.m).factorization q + (P.m / radical P.m).factorization q =
          P.m.factorization q := by
        rw [← add_apply, ← Nat.factorization_mul hrad_m.2.ne' hkm_pos.ne', hmul]
      have := hrad_fac q; omega
    -- Induction on `S ⊆ eulerPreimages P`:
    suffices ∀ S : Finset ℕ, S ⊆ eulerPreimages P →
        (∏ q ∈ S, q ^ (P.m.factorization q - 1)) ∣ P.m / radical P.m from this _ Subset.rfl
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp only [Finset.prod_empty, one_dvd]
    | insert a s ha ih =>
      intro hsub
      rw [Finset.prod_insert ha]
      have ha_pr : a.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a s))).1
      have hcop : Nat.Coprime (a ^ (P.m.factorization a - 1))
          (∏ q ∈ s, q ^ (P.m.factorization q - 1)) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hq))).1
        exact ((Nat.coprime_primes ha_pr hq_pr).mpr (fun h ↦ ha (h ▸ hq))).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd
        ((ha_pr.pow_dvd_iff_le_factorization hkm_pos.ne').mpr (hfac_km a))
        (ih (Finset.Subset.trans (Finset.subset_insert a s) hsub))
  have hprod_sq_le : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 ≤
      (P.m / radical P.m) ^ 4 := by
    have hle1 : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 ≤
        (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ^ 4 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have h2 := he_ge2 q hq
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hq_pr.pos (by omega)
    exact le_trans hle1 (Nat.pow_le_pow_left (Nat.le_of_dvd hkm_pos hprod_dvd_km) 4)
  have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P)
    (Finset.filter_subset _ _)).2
  unfold eulerPreimagesValSum at hmir
  rw [(eulerPreimages_sum_factorization_and_card_bounds P).1] at hmir
  have h2km_lt := (radical_quotient_m_dvd_u_gcd_Kv P).2 hm_lt
  calc P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := hmir
    _ ≤ 2 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_left 2 hprod_sq_le
    _ ≤ 16 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_right _ (by decide)
    _ = (2 * (P.m / radical P.m)) ^ 4 := by ring
    _ < (4 * eulerVsq P) ^ 4 := Nat.pow_lt_pow_left h2km_lt (by decide)

/-- **Block 6 (`V5S-3C`, Oracle-3 Verified Thresholds)**: Parametric-`N` `EffectiveABC`
impossibility on Lock B `P.p % 3 = 2` (`5 ≤ P.α`) under `OchemRaoUpdatedLowerBoundStmt`. -/
theorem lock_b_mod3_eq2_parametric_N_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hOR : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2)
    (hcase : (17 ≤ P.α ∧ (K (1 / 6) ≤ 10 ^ 34 ∨ K (1 / 12) ≤ 10 ^ 87 ∨ K (1 / 24) ≤ 10 ^ 113)) ∨
             (13 ≤ P.α ∧ (K (1 / 6) ≤ 10 ^ 16 ∨ K (1 / 24) ≤ 10 ^ 99)) ∨
             (9 ≤ P.α ∧ (K (1 / 12) ≤ 10 ^ 42 ∨ K (1 / 24) ≤ 10 ^ 72)) ∨
             (K (1 / 48) ≤ 10 ^ 19 ∨ K (1 / 192) ≤ 10 ^ 32)) : False := by
  have hpα_lt := p_pow_alpha_lt_vsq4_of_mod3_eq2_lbdd P hm_lt hp32
  have hpα_r : (P.p : ℝ) ^ P.α < ((4 * eulerVsq P : ℕ) : ℝ) ^ 4 := by exact_mod_cast hpα_lt
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hOR n hodd hperf).1
  have hn3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := n_lt_p_pow_3α_lbdd P hm_lt
  have hstep : ∀ (α₀ N kK : ℕ), 5 ≤ α₀ → α₀ ≤ P.α → 6 ≤ N →
      4 * N + 8 < (N - 3) * α₀ →
      12 * α₀ * N * kK ≤ 2200 * ((N - 3) * α₀ - 4 * N - 8) →
      K (1 / (N : ℝ)) ≤ (10 : ℝ) ^ kK → False := by
    intro α₀ N kK hα₀5 hα₀ hN hD0_pos hrat hK_le
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    have hv := euler_eq_v_sq_upper_of_effective_abc K hABC P N (by omega)
    set D : ℕ := (N - 3) * P.α - 4 * N - 8
    have hD_pos : 0 < D := by
      have : (N - 3) * α₀ ≤ (N - 3) * P.α := Nat.mul_le_mul_left _ hα₀
      omega
    have hpD : (P.p : ℝ) ^ D < K (1 / (N : ℝ)) ^ (4 * N) := by
      have hcomb : (P.p : ℝ) ^ D * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8) <
          K (1 / (N : ℝ)) ^ (4 * N) * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8) := by
        have hexp_eq : D + (4 * N + 4 * P.α + 8) = P.α * (N + 1) := by
          dsimp only [D]
          rw [Nat.sub_sub]
          have h3 : 4 * N + 8 ≤ (N - 3) * P.α :=
            le_trans hD0_pos.le (Nat.mul_le_mul_left _ hα₀)
          have hN3 : 3 ≤ N := by omega
          zify [h3, hN3]; ring
        calc (P.p : ℝ) ^ D * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8)
            = ((P.p : ℝ) ^ P.α) ^ (N + 1) := by rw [← pow_add, hexp_eq, pow_mul]
          _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ (N + 1) :=
              pow_lt_pow_left₀ hpα_r (by positivity) (by omega)
          _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1)) ^ 4 := by
              rw [← pow_mul, ← pow_mul, mul_comm 4 (N + 1)]
          _ < (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2)) ^ 4 :=
              pow_lt_pow_left₀ hv (by positivity) (by decide)
          _ = K (1 / (N : ℝ)) ^ (4 * N) * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1
              · congr 1; ring
              · congr 1; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    -- Monotonicity in `P.α`: `α₀ ≤ P.α` ⇒ `12 * P.α * N * kK ≤ 2200 * D`!
    have hexp_mon : 12 * P.α * N * kK ≤ 2200 * D := by
      have hcross : α₀ * (12 * P.α * N * kK) ≤ α₀ * (2200 * D) := by
        have hD_α : α₀ * D = P.α * ((N - 3) * α₀ - 4 * N - 8) + (4 * N + 8) * (P.α - α₀) := by
          dsimp only [D]
          rw [Nat.sub_sub, Nat.sub_sub]
          have h3 : 4 * N + 8 ≤ (N - 3) * P.α :=
            le_trans hD0_pos.le (Nat.mul_le_mul_left _ hα₀)
          have hN3 : 3 ≤ N := by omega
          zify [h3, hD0_pos.le, hα₀, hN3]; ring
        calc α₀ * (12 * P.α * N * kK)
            = P.α * (12 * α₀ * N * kK) := by ring
          _ ≤ P.α * (2200 * ((N - 3) * α₀ - 4 * N - 8)) := Nat.mul_le_mul_left P.α hrat
          _ = 2200 * (P.α * ((N - 3) * α₀ - 4 * N - 8)) := by ring
          _ ≤ 2200 * (P.α * ((N - 3) * α₀ - 4 * N - 8) + (4 * N + 8) * (P.α - α₀)) :=
              Nat.mul_le_mul_left 2200 (Nat.le_add_right _ _)
          _ = α₀ * (2200 * D) := by rw [← hD_α]; ring
      exact Nat.le_of_mul_le_mul_left hcross (by omega)
    have hLHS : (10 : ℝ) ^ (2200 * D) < (n : ℝ) ^ D := by
      rw [pow_mul]; exact pow_lt_pow_left₀ hn_gt (by positivity) hD_pos.ne'
    have hRHS : (n : ℝ) ^ D < (10 : ℝ) ^ (12 * P.α * N * kK) := by
      calc (n : ℝ) ^ D < ((P.p : ℝ) ^ (3 * P.α)) ^ D :=
            pow_lt_pow_left₀ hn3α (Nat.cast_nonneg _) hD_pos.ne'
        _ = ((P.p : ℝ) ^ D) ^ (3 * P.α) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (K (1 / (N : ℝ)) ^ (4 * N)) ^ (3 * P.α) :=
            pow_lt_pow_left₀ hpD (by positivity) (by omega)
        _ = K (1 / (N : ℝ)) ^ (12 * P.α * N) := by rw [← pow_mul]; congr 1; ring
        _ ≤ ((10 : ℝ) ^ kK) ^ (12 * P.α * N) := pow_le_pow_left₀ hK_pos.le hK_le _
        _ = (10 : ℝ) ^ (12 * P.α * N * kK) := by rw [← pow_mul]; congr 1; ring
    have hle : (10 : ℝ) ^ (12 * P.α * N * kK) ≤ (10 : ℝ) ^ (2200 * D) :=
      pow_le_pow_right₀ (by norm_num) hexp_mon
    exact absurd (lt_of_lt_of_le (lt_trans hLHS hRHS) hle) (lt_irrefl _)
  rcases hcase with ⟨h17, hK⟩ | ⟨h13, hK⟩ | ⟨h9, hK⟩ | hK
  · rcases hK with hK | hK | hK
    · exact hstep 17 6 34 (by decide) h17 (by decide) (by decide) (by decide) (by simpa using hK)
    · exact hstep 17 12 87 (by decide) h17 (by decide) (by decide) (by decide) (by simpa using hK)
    · exact hstep 17 24 113 (by decide) h17 (by decide) (by decide) (by decide) (by simpa using hK)
  · rcases hK with hK | hK
    · exact hstep 13 6 16 (by decide) h13 (by decide) (by decide) (by decide) (by simpa using hK)
    · exact hstep 13 24 99 (by decide) h13 (by decide) (by decide) (by decide) (by simpa using hK)
  · rcases hK with hK | hK
    · exact hstep 9 12 42 (by decide) h9 (by decide) (by decide) (by decide) (by simpa using hK)
    · exact hstep 9 24 72 (by decide) h9 (by decide) (by decide) (by decide) (by simpa using hK)
  · rcases hK with hK | hK
    · exact hstep 5 48 19 (by decide) hα5 (by decide) (by decide) (by decide) (by simpa using hK)
    · exact hstep 5 192 32 (by decide) hα5 (by decide) (by decide) (by decide) (by simpa using hK)

/-! #### Dris Narrow Band + `10^62` Prime-Power Bound Alone (`→ False`) -/

private def primesLe36List_lbdd : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem pow_six_omega_sq_le_811_cert_lbdd {M : ℕ} (hM : 0 < M) :
    6 ^ (2 * omega M) ≤ 811 ^ 2 * M := by
  have hpow : 6 ^ (2 * omega M) = 36 ^ omega M := by rw [pow_mul]; rfl
  rw [hpow]
  set S : Finset ℕ := primesLe36List_lbdd.toFinset
  set A : Finset ℕ := M.primeFactors ∩ S
  set D : Finset ℕ := M.primeFactors \ S
  have hdisj : Disjoint A D := Finset.disjoint_iff_inter_eq_empty.mpr (by
    ext x; simp only [A, D, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto)
  have hunion : A ∪ D = M.primeFactors := by
    ext x; simp only [A, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hcard : omega M = A.card + D.card := by
    unfold omega; rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hrad : radical M = (∏ r ∈ A, r) * (∏ r ∈ D, r) := by
    unfold radical; rw [← hunion, Finset.prod_union hdisj]
  have hS_prod : ∏ r ∈ S, r = (∏ r ∈ A, r) * (∏ r ∈ S \ A, r) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset Finset.inter_subset_right]
  have hS_card : S.card = A.card + (S \ A).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset Finset.inter_subset_right]
  have hS_le : ∀ r ∈ S, r ≤ 36 := by decide
  have hS_pos : 0 < ∏ r ∈ S, r := Finset.prod_pos (by decide)
  have hprod_SA : ∏ r ∈ S \ A, r ≤ 36 ^ (S \ A).card := by
    calc ∏ r ∈ S \ A, r ≤ ∏ _r ∈ S \ A, 36 :=
          Finset.prod_le_prod fun r hr ↦ hS_le r (Finset.mem_sdiff.mp hr).1
      _ = 36 ^ (S \ A).card := Finset.prod_const 36
  have hcert : 36 ^ S.card ≤ 811 ^ 2 * ∏ r ∈ S, r := by
    have hcardS : S.card = 11 := by dsimp only [S]; decide
    have hprodS : ∏ r ∈ S, r = 200560490130 := by
      have hnodup : primesLe36List_lbdd.Nodup := by decide
      dsimp only [S]
      rw [List.prod_toFinset _ hnodup, List.map_id']
      dsimp only [primesLe36List_lbdd]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      norm_num
    rw [hcardS, hprodS]; norm_num
  have hA_bd : 36 ^ A.card ≤ 811 ^ 2 * ∏ r ∈ A, r := by
    have hmul : 36 ^ A.card * (∏ r ∈ S, r) ≤ (811 ^ 2 * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by
      calc 36 ^ A.card * (∏ r ∈ S, r)
          = 36 ^ A.card * ((∏ r ∈ A, r) * (∏ r ∈ S \ A, r)) := by rw [hS_prod]
        _ ≤ 36 ^ A.card * ((∏ r ∈ A, r) * 36 ^ (S \ A).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_SA)
        _ = (∏ r ∈ A, r) * (36 ^ A.card * 36 ^ (S \ A).card) := by ring
        _ = (∏ r ∈ A, r) * 36 ^ S.card := by rw [← pow_add, ← hS_card]
        _ ≤ (∏ r ∈ A, r) * (811 ^ 2 * ∏ r ∈ S, r) := Nat.mul_le_mul_left _ hcert
        _ = (811 ^ 2 * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hS_pos
  have houtside : ∀ r ∈ M.primeFactors, r ∉ S → 36 ≤ r := by
    intro r hr hnot
    by_contra hlt
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_le35 : r ≤ 35 := by omega
    have hmem : r ∈ primesLe36List_lbdd := by
      interval_cases r <;> first | decide | exact absurd hr_pr (by decide)
    exact hnot (List.mem_toFinset.mpr hmem)
  have hD_bd : 36 ^ D.card ≤ ∏ r ∈ D, r := by
    calc 36 ^ D.card = ∏ _r ∈ D, 36 := (Finset.prod_const 36).symm
      _ ≤ ∏ r ∈ D, r := Finset.prod_le_prod
          fun r hr ↦ houtside r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
  have hrad_le_M : radical M ≤ M := Nat.le_of_dvd hM (radical_dvd_self hM.ne').1
  calc 36 ^ omega M = 36 ^ A.card * 36 ^ D.card := by rw [hcard, pow_add]
    _ ≤ (811 ^ 2 * ∏ r ∈ A, r) * (∏ r ∈ D, r) := Nat.mul_le_mul hA_bd hD_bd
    _ = 811 ^ 2 * radical M := by rw [hrad]; ring
    _ ≤ 811 ^ 2 * M := Nat.mul_le_mul_left _ hrad_le_M

/-- **Block 6 (Dris `10^62` Alone)**: Dris Narrow Band (`P.α = 1, P.m < P.p`) + Baker-*abc*
(`C ≤ 10 ^ 2`, incl. `C = 6 / 5`) + Ochem–Rao's `10 ^ 62` prime-power lower bound ALONE
(ZERO `n > 10 ^ 1500` needed!) implies `False`! -/
theorem dris_narrow_band_baker_prime_power_62_alone_impossible
    (C : ℝ) (hC : 0 < C) (hC100 : C ≤ 10 ^ 2)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p)
    (hpp62 : ∃ r ∈ n.primeFactors, 10 ^ 62 < r ^ (n.factorization r)) : False := by
  obtain ⟨hs1, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨q, hq_mem, hu_eq, he8, hfree, _, _, _⟩ :=
    dris_narrow_band_baker_abc_bounds C hC hBaker n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q', hq'_mem, hq7, _, _, _, hu'_eq, _, hp_eq, h2v2,
    hcop_qv, _, h3pow, _, _⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := by
    have hm_pos := m_pos_lbdd P
    have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
    have hq'_pr := Nat.prime_of_mem_primeFactors hq'_mem
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    have hdvd : q ∣ q' ^ P.m.factorization q' := by
      rw [← hu'_eq, hu_eq]; exact dvd_pow_self q (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hq_pr hq'_pr).mp (hq_pr.dvd_of_dvd_pow hdvd)
  subst hqq'
  set e : ℕ := P.m.factorization q
  set W : ℕ := narrowBandBakerOmega q e P.v
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
  have hm_eq : P.m = q ^ e * P.v := by dsimp only [OddPerfectParams.m]; rw [hs1, hu_eq, one_mul]
  have hn_eq : n = P.p * (q ^ (2 * e) * P.v ^ 2) := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * (q ^ (2 * e) * P.v ^ 2)
    rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2]
  have hcop_pq : Nat.Coprime P.p q := by
    refine P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ ?_
    have hpm : P.p ∣ P.m := dvd_trans h (Nat.dvd_of_mem_primeFactors hq_mem)
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
  have hcop_pv : Nat.Coprime P.p P.v := by
    refine Nat.Coprime.symm (Nat.Coprime.coprime_dvd_left ?_ P.hcop.symm)
    exact ⟨P.s * P.u, by ring⟩
  -- Every prime power dividing `n` is `≤ P.p`, so `10^62 < P.p`!
  have h10_62_p : 10 ^ 62 < P.p := by
    obtain ⟨r, hr_mem, hr_gt⟩ := hpp62
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_le_p : r ^ (n.factorization r) ≤ P.p := by
      have hfac_n : n.factorization r =
          P.p.factorization r + 2 * e * q.factorization r + 2 * P.v.factorization r := by
        conv_lhs => rw [hn_eq]
        rw [Nat.factorization_mul P.hp_prime.ne_zero
            (mul_ne_zero (pow_ne_zero _ hq_pr.ne_zero) (pow_ne_zero _ P.hv_pos.ne')), add_apply,
          Nat.factorization_mul (pow_ne_zero _ hq_pr.ne_zero) (pow_ne_zero _ P.hv_pos.ne'),
          add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_pow, smul_apply, smul_eq_mul, add_assoc]
      have hr_dvd : r ∣ P.p * (q ^ (2 * e) * P.v ^ 2) := hn_eq ▸ Nat.dvd_of_mem_primeFactors hr_mem
      rcases hr_pr.dvd_mul.mp hr_dvd with hrp | hqv
      · have hr_eq : r = P.p := (Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hrp
        have hq0 : q.factorization P.p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp hcop_pq)
        have hv0 : P.v.factorization P.p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp hcop_pv)
        rw [hfac_n, hr_eq, hq0, hv0, P.hp_prime.factorization_self]; simp
      · rcases hr_pr.dvd_mul.mp hqv with hrq | hrv
        · have hr_eq : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hrq)
          have hp0 : P.p.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (hq_pr.coprime_iff_not_dvd.mp hcop_pq.symm)
          have hv0 : P.v.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (hq_pr.coprime_iff_not_dvd.mp hcop_qv)
          rw [hfac_n, hr_eq, hp0, hv0, hq_pr.factorization_self, mul_one, zero_add, mul_zero, add_zero]
          have hlt : q ^ (2 * e) < P.p := by
            rw [hp_eq, sigma_one_prime_pow hq_pr, Finset.sum_range_succ]
            have hpos : 0 < ∑ i ∈ Finset.range (2 * e), q ^ i :=
              Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
            omega
          exact hlt.le
        · have hrv' : r ∣ P.v := hr_pr.dvd_of_dvd_pow hrv
          have hp0 : P.p.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦
            hr_pr.not_dvd_one (hcop_pv.gcd_eq_one ▸ Nat.dvd_gcd h hrv')
          have hq0 : q.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦
            hr_pr.not_dvd_one (hcop_qv.gcd_eq_one ▸ Nat.dvd_gcd h hrv')
          rw [hfac_n, hp0, hq0, mul_zero, zero_add, zero_add, mul_comm 2 _, pow_mul]
          have hle_v : r ^ P.v.factorization r ≤ P.v :=
            Nat.le_of_dvd P.hv_pos (Nat.ordProj_dvd P.v r)
          have hsq : (r ^ P.v.factorization r) ^ 2 ≤ P.v ^ 2 := Nat.pow_le_pow_left hle_v 2
          have hv2_lt : P.v ^ 2 ≤ P.p := by omega
          exact le_trans hsq hv2_lt
    exact lt_of_lt_of_le hr_gt hr_le_p
  have h10_61_q2e : (10 : ℝ) ^ 61 < (q : ℝ) ^ (2 * e) := by
    have hp_lt_2q : P.p < 2 * q ^ (2 * e) := by
      have h3 := two_mul_sigma_pp_lt_three_mul_pow_lbdd hq_pr (by omega) (2 * e)
      rw [← hp_eq] at h3
      omega
    have hnat : 10 ^ 61 < q ^ (2 * e) := by
      have h10 : 2 * 10 ^ 61 < 10 ^ 62 := by
        rw [show 10 ^ 62 = 10 * 10 ^ 61 by rw [pow_succ']]
        have : 0 < 10 ^ 61 := by positivity
        omega
      omega
    exact_mod_cast hnat
  obtain ⟨_, _, hW_ub⟩ := narrowBandBakerOmega_bounds n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  set N : ℕ := (q - 2) * (q - 1)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hcop_q21 : Nat.Coprime (q - 2) (q - 1) := by
    have h1 : q - 1 = (q - 2) + 1 := by omega
    rw [h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hωN : omega N = omega (q - 2) + omega (q - 1) := by
    unfold omega
    have hdisj : Disjoint (q - 2).primeFactors (q - 1).primeFactors := by
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr1
      exact hrp.not_dvd_one (hcop_q21.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr1) (Nat.dvd_of_mem_primeFactors hr2))
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hdisj]
  have hW_ub' : W ≤ 1 + omega N + omega P.v := by dsimp only [W, e]; omega
  by_cases hq_eq7 : q = 7
  · -- **Branch 1 (`q = 7`)**: `N = 30`, `omega N = 3`, `ε = 1/3`, `9^7 < 7^8` ⇒ `7^(6e) < 10^143`!
    have hω30 : omega N = 3 := by
      have hN30 : N = 30 := by dsimp only [N]; rw [hq_eq7]
      rw [hN30]; unfold omega
      have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
        ext r; rw [Nat.mem_primeFactors]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hdvd, _⟩
          have hdvd' : r ∣ 2 * 3 * 5 := hdvd
          rcases hr.dvd_mul.mp hdvd' with h23 | h5
          · rcases hr.dvd_mul.mp h23 with h2 | h3
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3))
          · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp h5))
        · rintro (rfl | rfl | rfl) <;> exact ⟨by norm_num, by decide, by decide⟩
      rw [hpf]; decide
    have h3_3W : 3 ^ (3 * W) < 3 ^ 12 * 9 ^ e * 7 := by
      have hW4 : W ≤ 4 + omega P.v := by omega
      calc 3 ^ (3 * W) ≤ 3 ^ (3 * (4 + omega P.v)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 hW4)
        _ = 3 ^ 12 * 3 ^ (3 * omega P.v) := by rw [mul_add, pow_add]
        _ < 3 ^ 12 * (9 ^ e * 7) := Nat.mul_lt_mul_of_pos_left (hq_eq7 ▸ h3pow) (by positivity)
        _ = 3 ^ 12 * 9 ^ e * 7 := by ring
    have h13 := hfree (1 / 3) (by norm_num)
    have hinv3 : (1 / 3 : ℝ) ^ (-(W : ℤ)) = (3 : ℝ) ^ W := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    rw [hinv3, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, hq_eq7] at h13
    have hpow3 := pow_lt_pow_left₀ h13 (by positivity) (by decide : 3 ≠ 0)
    have hrpow3 : (((7 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (7 : ℝ) ^ (4 * e + 12) := by
      rw [← Real.rpow_natCast (((7 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) 3,
        ← Real.rpow_mul (Nat.cast_nonneg _),
        show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
      congr 1; ring
    rw [← pow_mul, mul_pow, mul_pow, hrpow3] at hpow3
    have h3_3W_r : ((3 : ℝ) ^ W) ^ 3 < (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * 7 := by
      rw [← pow_mul, mul_comm W 3]; exact_mod_cast h3_3W
    have h7_2e : (7 : ℝ) ^ (2 * e) < C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * (7 : ℝ) ^ 10 := by
      have hcomb : (7 : ℝ) ^ (2 * e) * (7 : ℝ) ^ (4 * e + 3) <
          (C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * (7 : ℝ) ^ 10) * (7 : ℝ) ^ (4 * e + 3) := by
        calc (7 : ℝ) ^ (2 * e) * (7 : ℝ) ^ (4 * e + 3)
            = (7 : ℝ) ^ ((2 * e + 1) * 3) := by rw [← pow_add]; congr 1; ring
          _ < C ^ 3 * ((3 : ℝ) ^ W) ^ 3 * (7 : ℝ) ^ (4 * e + 12) := hpow3
          _ < C ^ 3 * ((3 : ℝ) ^ 12 * (9 : ℝ) ^ e * 7) * (7 : ℝ) ^ (4 * e + 12) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3_3W_r (pow_pos hC 3)) (by positivity)
          _ = (C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * (7 : ℝ) ^ 10) * (7 : ℝ) ^ (4 * e + 3) := by
              have h7s : (7 : ℝ) * (7 : ℝ) ^ (4 * e + 12) = (7 : ℝ) ^ 10 * (7 : ℝ) ^ (4 * e + 3) := by
                rw [← pow_succ', ← pow_add]; congr 1; ring
              calc C ^ 3 * ((3 : ℝ) ^ 12 * (9 : ℝ) ^ e * 7) * (7 : ℝ) ^ (4 * e + 12)
                  = C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * ((7 : ℝ) * (7 : ℝ) ^ (4 * e + 12)) := by ring
                _ = C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * ((7 : ℝ) ^ 10 * (7 : ℝ) ^ (4 * e + 3)) := by rw [h7s]
                _ = _ := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have h97 : (9 : ℝ) ^ 7 ≤ (7 : ℝ) ^ 8 := by norm_num
    have h7_6e : (7 : ℝ) ^ (6 * e) < (10 : ℝ) ^ 143 := by
      have hcomb : (7 : ℝ) ^ (6 * e) * (7 : ℝ) ^ (8 * e) <
          (10 : ℝ) ^ 143 * (7 : ℝ) ^ (8 * e) := by
        calc (7 : ℝ) ^ (6 * e) * (7 : ℝ) ^ (8 * e)
            = ((7 : ℝ) ^ (2 * e)) ^ 7 := by rw [← pow_add, ← pow_mul]; congr 1; ring
          _ < (C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * (7 : ℝ) ^ 10) ^ 7 :=
              pow_lt_pow_left₀ h7_2e (by positivity) (by decide)
          _ = (C ^ 21 * ((3 : ℝ) ^ 84 * (7 : ℝ) ^ 70)) * ((9 : ℝ) ^ 7) ^ e := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
                ← pow_mul, mul_comm e 7]; ring
          _ ≤ (((10 : ℝ) ^ 2) ^ 21 * (10 : ℝ) ^ 101) * ((7 : ℝ) ^ 8) ^ e := by
              refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hC.le hC100 21) (by norm_num)
                (by positivity) (by positivity))
                (pow_le_pow_left₀ (by positivity) h97 e) (by positivity) (by positivity)
          _ = (10 : ℝ) ^ 143 * (7 : ℝ) ^ (8 * e) := by
              rw [← pow_mul, ← pow_add, ← pow_mul]
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have h10_183 : (10 : ℝ) ^ 183 < (7 : ℝ) ^ (6 * e) := by
      rw [hq_eq7] at h10_61_q2e
      calc (10 : ℝ) ^ 183 = ((10 : ℝ) ^ 61) ^ 3 := by rw [← pow_mul]
        _ < ((7 : ℝ) ^ (2 * e)) ^ 3 := pow_lt_pow_left₀ h10_61_q2e (by positivity) (by decide)
        _ = (7 : ℝ) ^ (6 * e) := by rw [← pow_mul]; congr 1; ring
    have h143_lt : (10 : ℝ) ^ 143 < (10 : ℝ) ^ 183 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact lt_asymm (lt_trans h10_183 h7_6e) h143_lt
  · by_cases hq_eq11 : q = 11
    · -- **Branch 2 (`q = 11`)**: `N = 90`, `omega N = 3`, `ε = 1/3`, `9 < 11` ⇒ `11^e < 10^23`!
      have hω90 : omega N = 3 := by
        have hN90 : N = 90 := by dsimp only [N]; rw [hq_eq11]
        rw [hN90]; unfold omega
        have hpf : (90 : ℕ).primeFactors = {2, 3, 5} := by
          ext r; rw [Nat.mem_primeFactors]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, hdvd, _⟩
            have hdvd' : r ∣ 2 * 3 ^ 2 * 5 := hdvd
            rcases hr.dvd_mul.mp hdvd' with h23 | h5
            · rcases hr.dvd_mul.mp h23 with h2 | h3
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
                  (hr.dvd_of_dvd_pow h3)))
            · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp h5))
          · rintro (rfl | rfl | rfl) <;> exact ⟨by norm_num, by decide, by decide⟩
        rw [hpf]; decide
      have h3_3W : 3 ^ (3 * W) < 3 ^ 12 * 9 ^ e * 11 := by
        have hW4 : W ≤ 4 + omega P.v := by omega
        calc 3 ^ (3 * W) ≤ 3 ^ (3 * (4 + omega P.v)) :=
              Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 hW4)
          _ = 3 ^ 12 * 3 ^ (3 * omega P.v) := by rw [mul_add, pow_add]
          _ < 3 ^ 12 * (9 ^ e * 11) := Nat.mul_lt_mul_of_pos_left (hq_eq11 ▸ h3pow) (by positivity)
          _ = 3 ^ 12 * 9 ^ e * 11 := by ring
      have h13 := hfree (1 / 3) (by norm_num)
      have hinv3 : (1 / 3 : ℝ) ^ (-(W : ℤ)) = (3 : ℝ) ^ W := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
      rw [hinv3, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, hq_eq11] at h13
      have hpow3 := pow_lt_pow_left₀ h13 (by positivity) (by decide : 3 ≠ 0)
      have hrpow3 : (((11 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (11 : ℝ) ^ (4 * e + 12) := by
        rw [← Real.rpow_natCast (((11 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) 3,
          ← Real.rpow_mul (Nat.cast_nonneg _),
          show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
        congr 1; ring
      rw [← pow_mul, mul_pow, mul_pow, hrpow3] at hpow3
      have h3_3W_r : ((3 : ℝ) ^ W) ^ 3 < (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * 11 := by
        rw [← pow_mul, mul_comm W 3]; exact_mod_cast h3_3W
      have h11_e : (11 : ℝ) ^ e < (10 : ℝ) ^ 23 := by
        have h9_le_11 : (9 : ℝ) ^ e ≤ (11 : ℝ) ^ e :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) e
        have hcomb : (11 : ℝ) ^ e * (11 : ℝ) ^ (5 * e + 3) <
            (10 : ℝ) ^ 23 * (11 : ℝ) ^ (5 * e + 3) := by
          calc (11 : ℝ) ^ e * (11 : ℝ) ^ (5 * e + 3)
              = (11 : ℝ) ^ ((2 * e + 1) * 3) := by rw [← pow_add]; congr 1; ring
            _ < C ^ 3 * ((3 : ℝ) ^ W) ^ 3 * (11 : ℝ) ^ (4 * e + 12) := hpow3
            _ < C ^ 3 * ((3 : ℝ) ^ 12 * (9 : ℝ) ^ e * 11) * (11 : ℝ) ^ (4 * e + 12) :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3_3W_r (pow_pos hC 3)) (by positivity)
            _ = (C ^ 3 * ((3 : ℝ) ^ 12 * (11 : ℝ) ^ 10)) * ((9 : ℝ) ^ e * (11 : ℝ) ^ (4 * e + 3)) := by
                have h11s : (11 : ℝ) * (11 : ℝ) ^ (4 * e + 12) = (11 : ℝ) ^ 10 * (11 : ℝ) ^ (4 * e + 3) := by
                  rw [← pow_succ', ← pow_add]; congr 1; ring
                calc _ = C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * ((11 : ℝ) * (11 : ℝ) ^ (4 * e + 12)) := by ring
                  _ = C ^ 3 * (3 : ℝ) ^ 12 * (9 : ℝ) ^ e * ((11 : ℝ) ^ 10 * (11 : ℝ) ^ (4 * e + 3)) := by rw [h11s]
                  _ = _ := by ring
            _ ≤ (((10 : ℝ) ^ 2) ^ 3 * (10 : ℝ) ^ 17) * ((11 : ℝ) ^ e * (11 : ℝ) ^ (4 * e + 3)) := by
                refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hC.le hC100 3) (by norm_num)
                  (by positivity) (by positivity))
                  (mul_le_mul_of_nonneg_right h9_le_11 (by positivity)) (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 23 * (11 : ℝ) ^ (5 * e + 3) := by
                rw [← pow_mul, ← pow_add, ← pow_add]; congr 2; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      rw [hq_eq11] at h10_61_q2e
      have h11_2e : (11 : ℝ) ^ (2 * e) < (10 : ℝ) ^ 46 := by
        calc (11 : ℝ) ^ (2 * e) = ((11 : ℝ) ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
          _ < ((10 : ℝ) ^ 23) ^ 2 := pow_lt_pow_left₀ h11_e (by positivity) (by decide)
          _ = (10 : ℝ) ^ 46 := by rw [← pow_mul]
      have h46_lt : (10 : ℝ) ^ 46 < (10 : ℝ) ^ 61 := pow_lt_pow_right₀ (by norm_num) (by decide)
      exact lt_asymm (lt_trans h10_61_q2e h11_2e) h46_lt
    · -- **Branch 3 (`13 ≤ q`)**: 11-prime cert `811` (`ε = 1/6`), `6^3 < 3^5`, `9^7 < 13^6 ≤ q^6`!
      have hq13 : 13 ≤ q := by
        have hne9 : q ≠ 9 := fun h ↦ absurd (h ▸ hq_pr) (by decide)
        rcases hq_odd with ⟨t, ht⟩; omega
      have hN_lt_q2 : N < q ^ 2 := by
        dsimp only [N]; rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      have h6_18W : 6 ^ (18 * W) < (6 * 811) ^ 18 * 9 ^ (10 * e) * q ^ 28 := by
        have h6N : 6 ^ (18 * omega N) ≤ 811 ^ 18 * q ^ 18 := by
          have h1 := Nat.pow_le_pow_left (pow_six_omega_sq_le_811_cert_lbdd hN_pos) 9
          rw [← pow_mul, mul_pow, ← pow_mul, show 2 * omega N * 9 = 18 * omega N by ring] at h1
          have hN9 : N ^ 9 ≤ q ^ 18 := by
            calc N ^ 9 ≤ (q ^ 2) ^ 9 := Nat.pow_le_pow_left hN_lt_q2.le 9
              _ = q ^ 18 := by rw [← pow_mul]
          exact le_trans h1 (Nat.mul_le_mul_left _ hN9)
        have h6v : 6 ^ (18 * omega P.v) < 9 ^ (10 * e) * q ^ 10 := by
          have h63 : 6 ^ 3 ≤ 3 ^ 5 := by decide
          calc 6 ^ (18 * omega P.v) = ((6 ^ 3) ^ omega P.v) ^ 6 := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
            _ ≤ ((3 ^ 5) ^ omega P.v) ^ 6 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h63 _) 6
            _ = (3 ^ (3 * omega P.v)) ^ 10 := by
                rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            _ < (9 ^ e * q) ^ 10 := Nat.pow_lt_pow_left h3pow (by decide)
            _ = 9 ^ (10 * e) * q ^ 10 := by rw [mul_pow, ← pow_mul, mul_comm e 10]
        calc 6 ^ (18 * W) ≤ 6 ^ (18 * (1 + omega N + omega P.v)) :=
              Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 18 hW_ub')
          _ = 6 ^ 18 * 6 ^ (18 * omega N) * 6 ^ (18 * omega P.v) := by
              rw [mul_add, mul_add, mul_one, pow_add, pow_add]
          _ ≤ 6 ^ 18 * (811 ^ 18 * q ^ 18) * 6 ^ (18 * omega P.v) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6N)
          _ < 6 ^ 18 * (811 ^ 18 * q ^ 18) * (9 ^ (10 * e) * q ^ 10) :=
              Nat.mul_lt_mul_of_pos_left h6v (by positivity)
          _ = (6 * 811) ^ 18 * 9 ^ (10 * e) * (q ^ 18 * q ^ 10) := by rw [mul_pow]; ring
          _ = (6 * 811) ^ 18 * 9 ^ (10 * e) * q ^ 28 := by rw [← pow_add]
      have h16 := hfree (1 / 6) (by norm_num)
      have hinv6 : (1 / 6 : ℝ) ^ (-(W : ℤ)) = (6 : ℝ) ^ W := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
      rw [hinv6, show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num] at h16
      have hpow18 := pow_lt_pow_left₀ h16 (by positivity) (by decide : 18 ≠ 0)
      have hrpow18 : (((q ^ (e + 3) : ℕ) : ℝ) ^ (7 / 6 : ℝ)) ^ (18 : ℕ) = (q : ℝ) ^ (21 * e + 63) := by
        rw [← Real.rpow_natCast (((q ^ (e + 3) : ℕ) : ℝ) ^ (7 / 6 : ℝ)) 18,
          ← Real.rpow_mul (Nat.cast_nonneg _),
          show (7 / 6 : ℝ) * ((18 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
        congr 1; ring
      rw [← pow_mul, mul_pow, mul_pow, hrpow18] at hpow18
      have h6_18W_r : ((6 : ℝ) ^ W) ^ 18 < (6 * 811 : ℝ) ^ 18 * (9 : ℝ) ^ (10 * e) * (q : ℝ) ^ 28 := by
        rw [← pow_mul, mul_comm W 18]; exact_mod_cast h6_18W
      have hq_15e : (q : ℝ) ^ (15 * e) < (6 * 811 * C) ^ 18 * (9 : ℝ) ^ (10 * e) * (q : ℝ) ^ 73 := by
        have hcomb : (q : ℝ) ^ (15 * e) * (q : ℝ) ^ (21 * e + 18) <
            ((6 * 811 * C) ^ 18 * (9 : ℝ) ^ (10 * e) * (q : ℝ) ^ 73) * (q : ℝ) ^ (21 * e + 18) := by
          calc (q : ℝ) ^ (15 * e) * (q : ℝ) ^ (21 * e + 18)
              = (q : ℝ) ^ ((2 * e + 1) * 18) := by rw [← pow_add]; congr 1; ring
            _ < C ^ 18 * ((6 : ℝ) ^ W) ^ 18 * (q : ℝ) ^ (21 * e + 63) := hpow18
            _ < C ^ 18 * ((6 * 811 : ℝ) ^ 18 * (9 : ℝ) ^ (10 * e) * (q : ℝ) ^ 28) *
                  (q : ℝ) ^ (21 * e + 63) :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h6_18W_r (pow_pos hC 18)) (by positivity)
            _ = (6 * 811 * C) ^ 18 * (9 : ℝ) ^ (10 * e) * ((q : ℝ) ^ 28 * (q : ℝ) ^ (21 * e + 63)) := by
                rw [mul_pow]; ring
            _ = ((6 * 811 * C) ^ 18 * (9 : ℝ) ^ (10 * e) * (q : ℝ) ^ 73) * (q : ℝ) ^ (21 * e + 18) := by
                have hqs : (q : ℝ) ^ 28 * (q : ℝ) ^ (21 * e + 63) =
                    (q : ℝ) ^ 73 * (q : ℝ) ^ (21 * e + 18) := by
                  rw [← pow_add, ← pow_add]; congr 1; ring
                rw [hqs]; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have h97_q6 : (9 : ℝ) ^ 7 ≤ (q : ℝ) ^ 6 :=
        le_trans (by norm_num : (9 : ℝ) ^ 7 ≤ (13 : ℝ) ^ 6)
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq13) 6)
      have h9_shift : (9 : ℝ) ^ (70 * e) ≤ (9 : ℝ) ^ 560 * (q : ℝ) ^ (60 * (e - 8)) := by
        have hsp : 70 * e = 560 + 70 * (e - 8) := by omega
        rw [hsp, pow_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (9 : ℝ) ^ (70 * (e - 8)) = ((9 : ℝ) ^ 7) ^ (10 * (e - 8)) := by rw [← pow_mul]; congr 1; ring
          _ ≤ ((q : ℝ) ^ 6) ^ (10 * (e - 8)) := pow_le_pow_left₀ (by positivity) h97_q6 _
          _ = (q : ℝ) ^ (60 * (e - 8)) := by rw [← pow_mul]; congr 1; ring
      have hq_45e : (q : ℝ) ^ (45 * e - 31) < (10 : ℝ) ^ 1253 := by
        have hC_ub : (6 * 811 * C) ^ 126 ≤ (5 : ℝ) ^ 126 * (10 : ℝ) ^ 630 := by
          have h1 : 6 * 811 * C ≤ 5 * (10 : ℝ) ^ 5 := by linarith
          calc (6 * 811 * C) ^ 126 ≤ (5 * (10 : ℝ) ^ 5) ^ 126 := pow_le_pow_left₀ (by positivity) h1 126
            _ = (5 : ℝ) ^ 126 * (10 : ℝ) ^ 630 := by rw [mul_pow, ← pow_mul]
        have h5_9 : (5 : ℝ) ^ 126 * (9 : ℝ) ^ 560 ≤ (10 : ℝ) ^ 623 := by
          have h5_63 : (5 : ℝ) ^ 63 ≤ 11 * (10 : ℝ) ^ 43 := by norm_num
          have h9_70 : (9 : ℝ) ^ 70 ≤ 63 * (10 : ℝ) ^ 65 := by norm_num
          have h5_126 : (5 : ℝ) ^ 126 ≤ 121 * (10 : ℝ) ^ 86 := by
            calc (5 : ℝ) ^ 126 = ((5 : ℝ) ^ 63) ^ 2 := by rw [← pow_mul]
              _ ≤ (11 * (10 : ℝ) ^ 43) ^ 2 := pow_le_pow_left₀ (by positivity) h5_63 2
              _ = 121 * (10 : ℝ) ^ 86 := by rw [mul_pow, ← pow_mul]; norm_num
          have h9_560 : (9 : ℝ) ^ 560 ≤ (63 : ℝ) ^ 8 * (10 : ℝ) ^ 520 := by
            calc (9 : ℝ) ^ 560 = ((9 : ℝ) ^ 70) ^ 8 := by rw [← pow_mul]
              _ ≤ (63 * (10 : ℝ) ^ 65) ^ 8 := pow_le_pow_left₀ (by positivity) h9_70 8
              _ = (63 : ℝ) ^ 8 * (10 : ℝ) ^ 520 := by rw [mul_pow, ← pow_mul]
          have hcoef : (121 : ℝ) * (63 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 17 := by norm_num
          calc (5 : ℝ) ^ 126 * (9 : ℝ) ^ 560
              ≤ (121 * (10 : ℝ) ^ 86) * ((63 : ℝ) ^ 8 * (10 : ℝ) ^ 520) :=
                mul_le_mul h5_126 h9_560 (by positivity) (by positivity)
            _ = (121 * (63 : ℝ) ^ 8) * ((10 : ℝ) ^ 86 * (10 : ℝ) ^ 520) := by
                rw [mul_assoc, mul_left_comm ((10 : ℝ) ^ 86), ← mul_assoc]
            _ ≤ (10 : ℝ) ^ 17 * ((10 : ℝ) ^ 86 * (10 : ℝ) ^ 520) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = (10 : ℝ) ^ 623 := by rw [← pow_add, ← pow_add]
        have hcomb : (q : ℝ) ^ (45 * e - 31) * (q : ℝ) ^ (60 * (e - 8) + 511) <
            (10 : ℝ) ^ 1253 * (q : ℝ) ^ (60 * (e - 8) + 511) := by
          have hexp_eq : (45 * e - 31) + (60 * (e - 8) + 511) = 15 * e * 7 := by omega
          calc (q : ℝ) ^ (45 * e - 31) * (q : ℝ) ^ (60 * (e - 8) + 511)
              = ((q : ℝ) ^ (15 * e)) ^ 7 := by rw [← pow_add, hexp_eq, pow_mul]
            _ < ((6 * 811 * C) ^ 18 * (9 : ℝ) ^ (10 * e) * (q : ℝ) ^ 73) ^ 7 :=
                pow_lt_pow_left₀ hq_15e (by positivity) (by decide)
            _ = (6 * 811 * C) ^ 126 * (9 : ℝ) ^ (70 * e) * (q : ℝ) ^ 511 := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1
                · congr 1; congr 1; ring
            _ ≤ ((5 : ℝ) ^ 126 * (10 : ℝ) ^ 630) * ((9 : ℝ) ^ 560 * (q : ℝ) ^ (60 * (e - 8))) *
                  (q : ℝ) ^ 511 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hC_ub h9_shift (by positivity) (by positivity)) (by positivity)
            _ = ((10 : ℝ) ^ 630 * ((5 : ℝ) ^ 126 * (9 : ℝ) ^ 560)) *
                  (q : ℝ) ^ (60 * (e - 8) + 511) := by
                rw [pow_add]
                simp only [mul_assoc, mul_left_comm ((10 : ℝ) ^ 630), mul_comm ((5 : ℝ) ^ 126) ((10 : ℝ) ^ 630)]
            _ ≤ ((10 : ℝ) ^ 630 * (10 : ℝ) ^ 623) * (q : ℝ) ^ (60 * (e - 8) + 511) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5_9 (by positivity))
                  (by positivity)
            _ = (10 : ℝ) ^ 1253 * (q : ℝ) ^ (60 * (e - 8) + 511) := by rw [← pow_add]
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.one_le
      have h10_lt : (10 : ℝ) ^ 20069 < (10 : ℝ) ^ 20048 := by
        calc (10 : ℝ) ^ 20069 = ((10 : ℝ) ^ 61) ^ 329 := by rw [← pow_mul]
          _ < ((q : ℝ) ^ (2 * e)) ^ 329 := pow_lt_pow_left₀ h10_61_q2e (by positivity) (by decide)
          _ = (q : ℝ) ^ (658 * e) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (q : ℝ) ^ ((45 * e - 31) * 16) := pow_le_pow_right₀ hq_ge1 (by omega)
          _ = ((q : ℝ) ^ (45 * e - 31)) ^ 16 := by rw [pow_mul]
          _ < ((10 : ℝ) ^ 1253) ^ 16 := pow_lt_pow_left₀ hq_45e (by positivity) (by decide)
          _ = (10 : ℝ) ^ 20048 := by rw [← pow_mul]
      have hgt : (10 : ℝ) ^ 20048 < (10 : ℝ) ^ 20069 := pow_lt_pow_right₀ (by norm_num) (by decide)
      exact lt_asymm h10_lt hgt

/-! #### 210-Prime Certified `BPF(1/6, 1/4) ≤ 31 * 10 ^ 26` & `V5S-3A` (`α ∈ {9, 13, 17}`) -/

private def isPrimeLe1296_lbdd (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all fun d ↦
      !(decide (d < n) && n % d == 0)

private theorem prime_iff_isPrimeLe1296_lbdd {n : ℕ} (hn : n ≤ 1296) :
    n.Prime ↔ isPrimeLe1296_lbdd n = true := by
  simp only [isPrimeLe1296_lbdd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hdn : d < n
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact Or.inl hdn
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le36 : n.minFac ≤ 36 := by nlinarith only [hm_sq, hn]
    have hm_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hm_prime)
      omega
    have hm_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
      have h36 : ∀ k ≤ 36, k.Prime → k ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
        intro k hk hkp
        interval_cases k <;> first | decide | exact absurd hkp (by decide)
      exact h36 n.minFac hm_le36 hm_prime
    rcases hall n.minFac hm_mem with hnotlt | hmod
    · exact hnotlt hm_lt
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private def pB0_lbdd : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def pB1_lbdd : List ℕ :=
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
private def pB2_lbdd : List ℕ :=
  [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
private def pB3_lbdd : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]
private def pB4_lbdd : List ℕ :=
  [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
private def pB5_lbdd : List ℕ :=
  [503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
private def pB6_lbdd : List ℕ :=
  [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691]
private def pB7_lbdd : List ℕ :=
  [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]
private def pB8_lbdd : List ℕ :=
  [809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]
private def pB9_lbdd : List ℕ :=
  [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
private def pB10_lbdd : List ℕ :=
  [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]
private def pB11_lbdd : List ℕ :=
  [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193]
private def pB12_lbdd : List ℕ :=
  [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291]

private def primesLe1296List_lbdd : List ℕ :=
  pB0_lbdd ++ pB1_lbdd ++ pB2_lbdd ++ pB3_lbdd ++ pB4_lbdd ++ pB5_lbdd ++ pB6_lbdd ++
  pB7_lbdd ++ pB8_lbdd ++ pB9_lbdd ++ pB10_lbdd ++ pB11_lbdd ++ pB12_lbdd

private theorem pB_filter_eq_lbdd :
    ((List.range 100).map (fun k ↦ 0 + k)).filter isPrimeLe1296_lbdd = pB0_lbdd ∧
    ((List.range 100).map (fun k ↦ 100 + k)).filter isPrimeLe1296_lbdd = pB1_lbdd ∧
    ((List.range 100).map (fun k ↦ 200 + k)).filter isPrimeLe1296_lbdd = pB2_lbdd ∧
    ((List.range 100).map (fun k ↦ 300 + k)).filter isPrimeLe1296_lbdd = pB3_lbdd ∧
    ((List.range 100).map (fun k ↦ 400 + k)).filter isPrimeLe1296_lbdd = pB4_lbdd ∧
    ((List.range 100).map (fun k ↦ 500 + k)).filter isPrimeLe1296_lbdd = pB5_lbdd ∧
    ((List.range 100).map (fun k ↦ 600 + k)).filter isPrimeLe1296_lbdd = pB6_lbdd ∧
    ((List.range 100).map (fun k ↦ 700 + k)).filter isPrimeLe1296_lbdd = pB7_lbdd ∧
    ((List.range 100).map (fun k ↦ 800 + k)).filter isPrimeLe1296_lbdd = pB8_lbdd ∧
    ((List.range 100).map (fun k ↦ 900 + k)).filter isPrimeLe1296_lbdd = pB9_lbdd ∧
    ((List.range 100).map (fun k ↦ 1000 + k)).filter isPrimeLe1296_lbdd = pB10_lbdd ∧
    ((List.range 100).map (fun k ↦ 1100 + k)).filter isPrimeLe1296_lbdd = pB11_lbdd ∧
    ((List.range 97).map (fun k ↦ 1200 + k)).filter isPrimeLe1296_lbdd = pB12_lbdd :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem mem_pB_iff_lbdd {lo len : ℕ} {L : List ℕ}
    (hf : ((List.range len).map (fun k ↦ lo + k)).filter isPrimeLe1296_lbdd = L) (n : ℕ) :
    n ∈ L ↔ (lo ≤ n ∧ n < lo + len ∧ isPrimeLe1296_lbdd n = true) := by
  rw [← hf, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hbool⟩
    rw [List.mem_range] at hk
    exact ⟨by omega, by omega, hbool⟩
  · rintro ⟨hlo, hhi, hbool⟩
    exact ⟨⟨n - lo, List.mem_range.mpr (by omega), by omega⟩, hbool⟩

private theorem filter_primes_Icc_1296_eq_lbdd :
    (Finset.Icc 1 1296).filter Nat.Prime = primesLe1296List_lbdd.toFinset := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := pB_filter_eq_lbdd
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  dsimp only [primesLe1296List_lbdd]
  simp only [List.mem_append,
    mem_pB_iff_lbdd h0, mem_pB_iff_lbdd h1, mem_pB_iff_lbdd h2, mem_pB_iff_lbdd h3,
    mem_pB_iff_lbdd h4, mem_pB_iff_lbdd h5, mem_pB_iff_lbdd h6, mem_pB_iff_lbdd h7,
    mem_pB_iff_lbdd h8, mem_pB_iff_lbdd h9, mem_pB_iff_lbdd h10, mem_pB_iff_lbdd h11,
    mem_pB_iff_lbdd h12]
  constructor
  · rintro ⟨⟨_, hn1296⟩, hp⟩
    have hb : isPrimeLe1296_lbdd n = true := (prime_iff_isPrimeLe1296_lbdd hn1296).mp hp
    have hdiv : n / 100 ≤ 12 := by omega
    interval_cases hq : n / 100
    · left; left; left; left; left; left; left; left; left; left; left; left; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; left; left; left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; left; left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; left; right; exact ⟨by omega, by omega, hb⟩
    · left; right; exact ⟨by omega, by omega, hb⟩
    · right; exact ⟨by omega, by omega, hb⟩
  · intro h
    have hboth : n ≤ 1296 ∧ isPrimeLe1296_lbdd n = true := by
      rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
        exact ⟨by omega, h.2.2⟩
    have hp : n.Prime := (prime_iff_isPrimeLe1296_lbdd hboth.1).mpr hboth.2
    exact ⟨⟨hp.one_le, hboth.1⟩, hp⟩

private theorem nodup_primesLe1296List_lbdd : primesLe1296List_lbdd.Nodup := by
  have hlt_app : ∀ (L₁ L₂ : List ℕ) (M : ℕ),
      L₁.Nodup → L₂.Nodup → (∀ x ∈ L₁, x < M) → (∀ x ∈ L₂, M ≤ x) → (L₁ ++ L₂).Nodup := by
    intro L₁ L₂ M h1 h2 hlt hge
    rw [List.nodup_append]
    exact ⟨h1, h2, fun a ha b hb hab ↦ by have := hlt a ha; have := hge b hb; omega⟩
  have h12 : (pB11_lbdd ++ pB12_lbdd).Nodup :=
    hlt_app pB11_lbdd pB12_lbdd 1200 (by decide) (by decide) (by decide) (by decide)
  have h11 : (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd)).Nodup :=
    hlt_app pB10_lbdd _ 1100 (by decide) h12 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 1100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 1100 ≤ y) x h)
  have h10 : (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd))).Nodup :=
    hlt_app pB9_lbdd _ 1000 (by decide) h11 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 1000 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 1000 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 1000 ≤ y) x h)
  have h9 : (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd)))).Nodup :=
    hlt_app pB8_lbdd _ 900 (by decide) h10 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 900 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 900 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 900 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 900 ≤ y) x h)
  have h8 : (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd))))).Nodup :=
    hlt_app pB7_lbdd _ 800 (by decide) h9 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 800 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 800 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 800 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 800 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 800 ≤ y) x h)
  have h7 : (pB6_lbdd ++ (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd)))))).Nodup :=
    hlt_app pB6_lbdd _ 700 (by decide) h8 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB7_lbdd, 700 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 700 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 700 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 700 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 700 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 700 ≤ y) x h)
  have h6 : (pB5_lbdd ++ (pB6_lbdd ++ (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd))))))).Nodup :=
    hlt_app pB5_lbdd _ 600 (by decide) h7 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB6_lbdd, 600 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB7_lbdd, 600 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 600 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 600 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 600 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 600 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 600 ≤ y) x h)
  have h5 : (pB4_lbdd ++ (pB5_lbdd ++ (pB6_lbdd ++ (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd)))))))).Nodup :=
    hlt_app pB4_lbdd _ 500 (by decide) h6 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB5_lbdd, 500 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB6_lbdd, 500 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB7_lbdd, 500 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 500 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 500 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 500 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 500 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 500 ≤ y) x h)
  have h4 : (pB3_lbdd ++ (pB4_lbdd ++ (pB5_lbdd ++ (pB6_lbdd ++ (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd))))))))).Nodup :=
    hlt_app pB3_lbdd _ 400 (by decide) h5 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB4_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB5_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB6_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB7_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 400 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 400 ≤ y) x h)
  have h3 : (pB2_lbdd ++ (pB3_lbdd ++ (pB4_lbdd ++ (pB5_lbdd ++ (pB6_lbdd ++ (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd)))))))))).Nodup :=
    hlt_app pB2_lbdd _ 300 (by decide) h4 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h | h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB3_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB4_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB5_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB6_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB7_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 300 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 300 ≤ y) x h)
  have h2 : (pB1_lbdd ++ (pB2_lbdd ++ (pB3_lbdd ++ (pB4_lbdd ++ (pB5_lbdd ++ (pB6_lbdd ++ (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd))))))))))).Nodup :=
    hlt_app pB1_lbdd _ 200 (by decide) h3 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h | h | h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB2_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB3_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB4_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB5_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB6_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB7_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 200 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 200 ≤ y) x h)
  have h1 : (pB0_lbdd ++ (pB1_lbdd ++ (pB2_lbdd ++ (pB3_lbdd ++ (pB4_lbdd ++ (pB5_lbdd ++ (pB6_lbdd ++ (pB7_lbdd ++ (pB8_lbdd ++ (pB9_lbdd ++ (pB10_lbdd ++ (pB11_lbdd ++ pB12_lbdd)))))))))))).Nodup :=
    hlt_app pB0_lbdd _ 100 (by decide) h2 (by decide) (by
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h | h | h | h | h | h | h | h | h | h | h
      · exact (by decide : ∀ y ∈ pB1_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB2_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB3_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB4_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB5_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB6_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB7_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB8_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB9_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB10_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB11_lbdd, 100 ≤ y) x h
      · exact (by decide : ∀ y ∈ pB12_lbdd, 100 ≤ y) x h)
  simpa only [primesLe1296List_lbdd, List.append_assoc] using h1

private theorem prod_primesLe1296_lb_lbdd :
    (2305 * 3383 * 2620 * 4976 * 1227 * 2530 * 8790 * 1686 * 8362 * 5001 * 2224 * 5236 * 2225 : ℕ) *
        10 ^ 498 ≤ ∏ p ∈ primesLe1296List_lbdd.toFinset, p := by
  rw [List.prod_toFinset _ nodup_primesLe1296List_lbdd, List.map_id']
  dsimp only [primesLe1296List_lbdd]
  simp only [List.prod_append]
  have hb0 : 2305 * 10 ^ 33 ≤ pB0_lbdd.prod := by
    dsimp only [pB0_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb1 : 3383 * 10 ^ 42 ≤ pB1_lbdd.prod := by
    dsimp only [pB1_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb2 : 2620 * 10 ^ 35 ≤ pB2_lbdd.prod := by
    dsimp only [pB2_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb3 : 4976 * 10 ^ 37 ≤ pB3_lbdd.prod := by
    dsimp only [pB3_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb4 : 1227 * 10 ^ 42 ≤ pB4_lbdd.prod := by
    dsimp only [pB4_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb5 : 2530 * 10 ^ 35 ≤ pB5_lbdd.prod := by
    dsimp only [pB5_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb6 : 8790 * 10 ^ 41 ≤ pB6_lbdd.prod := by
    dsimp only [pB6_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb7 : 1686 * 10 ^ 37 ≤ pB7_lbdd.prod := by
    dsimp only [pB7_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb8 : 8362 * 10 ^ 40 ≤ pB8_lbdd.prod := by
    dsimp only [pB8_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb9 : 5001 * 10 ^ 38 ≤ pB9_lbdd.prod := by
    dsimp only [pB9_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb10 : 2224 * 10 ^ 45 ≤ pB10_lbdd.prod := by
    dsimp only [pB10_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb11 : 5236 * 10 ^ 33 ≤ pB11_lbdd.prod := by
    dsimp only [pB11_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hb12 : 2225 * 10 ^ 40 ≤ pB12_lbdd.prod := by
    dsimp only [pB12_lbdd]; simp only [List.prod_cons, List.prod_nil, mul_one]; norm_num
  have hstep : ∀ {a₁ a₂ b₁ b₂ e₁ e₂ : ℕ}, a₁ * 10 ^ e₁ ≤ b₁ → a₂ * 10 ^ e₂ ≤ b₂ →
      (a₁ * a₂) * 10 ^ (e₁ + e₂) ≤ b₁ * b₂ := by
    intro a₁ a₂ b₁ b₂ e₁ e₂ h₁ h₂
    calc (a₁ * a₂) * 10 ^ (e₁ + e₂) = (a₁ * 10 ^ e₁) * (a₂ * 10 ^ e₂) := by rw [pow_add]; ring
      _ ≤ b₁ * b₂ := Nat.mul_le_mul h₁ h₂
  have h01 := hstep hb0 hb1
  have h02 := hstep h01 hb2
  have h03 := hstep h02 hb3
  have h04 := hstep h03 hb4
  have h05 := hstep h04 hb5
  have h06 := hstep h05 hb6
  have h07 := hstep h06 hb7
  have h08 := hstep h07 hb8
  have h09 := hstep h08 hb9
  have h010 := hstep h09 hb10
  have h011 := hstep h010 hb11
  have h012 := hstep h011 hb12
  have heq : 33 + 42 + 35 + 37 + 42 + 35 + 41 + 37 + 40 + 38 + 45 + 33 + 40 = 498 := by decide
  rwa [heq] at h012

/-- **Block 6 (210-Prime Certified `BPF(1/6, 1/4)`, Oracle-3 Repaired)**:
`bakerPrimeProdFactor (1 / 6) (1 / 4) ≤ 31 * 10 ^ 26` (`π(1296) = 210`, largest prime `1291`,
batched across 13 prime blocks `≤ 100` to avoid `maxRecDepth` / `exponentiation.threshold`).
Named `lock_b_baker_prime_prod_sixth_quarter_cert` to remain 100% disjoint from `W8`. -/
theorem lock_b_baker_prime_prod_sixth_quarter_cert :
    bakerPrimeProdFactor (1 / 6) (1 / 4) ≤ 31 * 10 ^ 26 := by
  have hcutoff : (1 / 6 : ℝ) ^ (-(1 / (1 / 4 : ℝ))) = 1296 := by
    have h4 : -(1 / (1 / 4 : ℝ)) = (-4 : ℝ) := by norm_num
    rw [h4, Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hfloor : ⌊(1 / 6 : ℝ) ^ (-(1 / (1 / 4 : ℝ)))⌋₊ = 1296 := by
    rw [hcutoff]; exact Nat.floor_natCast 1296
  set S : Finset ℕ := (Finset.Icc 1 1296).filter Nat.Prime
  have hS_eq : S = primesLe1296List_lbdd.toFinset := filter_primes_Icc_1296_eq_lbdd
  have hcard : S.card = 210 := by
    rw [hS_eq, List.toFinset_card_of_nodup nodup_primesLe1296List_lbdd]
    dsimp only [primesLe1296List_lbdd]
    simp only [List.length_append]
    have hlen : pB0_lbdd.length + pB1_lbdd.length + pB2_lbdd.length + pB3_lbdd.length +
        pB4_lbdd.length + pB5_lbdd.length + pB6_lbdd.length + pB7_lbdd.length + pB8_lbdd.length +
        pB9_lbdd.length + pB10_lbdd.length + pB11_lbdd.length + pB12_lbdd.length = 210 := by decide
    exact hlen
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos)
  have hpow4 :
      bakerPrimeProdFactor (1 / 6) (1 / 4) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) = (1296 : ℝ) ^ 210 := by
    dsimp only [bakerPrimeProdFactor]
    rw [hfloor]
    change (∏ p ∈ S, (1 / 6 : ℝ)⁻¹ * (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) = _
    rw [← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_mul_distrib]
    have hcongr :
        ∏ p ∈ S, (((1 / 6 : ℝ)⁻¹ * (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 * (p : ℝ)) =
          ∏ _p ∈ S, (1296 : ℝ) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul hp_pos.le]
      have hneg1 : -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 := by norm_num
      have h1296 : ((1 / 6 : ℝ)⁻¹) ^ 4 = (1296 : ℝ) := by norm_num
      rw [hneg1, Real.rpow_neg_one, h1296, mul_assoc, inv_mul_cancel₀ hp_pos.ne', mul_one]
    rw [hcongr, Finset.prod_const, hcard]
  -- Certify `1296 ^ 210 = 6 ^ 840 ≤ (31 * 10 ^ 26) ^ 4 * ∏ p ∈ S, p` via 4-digit mantissas:
  have hcert_nat : 1296 ^ 210 ≤ (31 * 10 ^ 26) ^ 4 * ∏ p ∈ S, p := by
    have h6_70 : 6 ^ 70 ≤ 2956 * 10 ^ 51 := by norm_num
    have hLHS_le : 1296 ^ 210 ≤ 2956 ^ 12 * 10 ^ 612 := by
      have h6_840 : 1296 ^ 210 = (6 ^ 70) ^ 12 := by
        rw [show (1296 : ℕ) = 6 ^ 4 by decide, ← pow_mul, ← pow_mul]
      rw [h6_840]
      calc (6 ^ 70) ^ 12 ≤ (2956 * 10 ^ 51) ^ 12 := Nat.pow_le_pow_left h6_70 12
        _ = 2956 ^ 12 * 10 ^ 612 := by rw [mul_pow, ← pow_mul]
    set M : ℕ := 2305 * 3383 * 2620 * 4976 * 1227 * 2530 * 8790 * 1686 * 8362 * 5001 * 2224 * 5236 * 2225
    have hmant : 2956 ^ 12 * 10 ^ 10 ≤ 31 ^ 4 * M := by dsimp only [M]; norm_num
    have hprod_lb : M * 10 ^ 498 ≤ ∏ p ∈ S, p := by rw [hS_eq]; exact prod_primesLe1296_lb_lbdd
    calc 1296 ^ 210 ≤ 2956 ^ 12 * 10 ^ 612 := hLHS_le
      _ = (2956 ^ 12 * 10 ^ 10) * 10 ^ 602 := by rw [mul_assoc, ← pow_add]
      _ ≤ (31 ^ 4 * M) * 10 ^ 602 := Nat.mul_le_mul_right _ hmant
      _ = (31 ^ 4 * 10 ^ 104) * (M * 10 ^ 498) := by
          rw [show (10 : ℕ) ^ 602 = 10 ^ 104 * 10 ^ 498 by rw [← pow_add]]
          rw [mul_assoc, mul_left_comm M, ← mul_assoc]
      _ = (31 * 10 ^ 26) ^ 4 * (M * 10 ^ 498) := by rw [mul_pow, ← pow_mul]
      _ ≤ (31 * 10 ^ 26) ^ 4 * ∏ p ∈ S, p := Nat.mul_le_mul_left _ hprod_lb
  have hcert_r : (1296 : ℝ) ^ 210 ≤ (31 * (10 : ℝ) ^ 26) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) := by
    have hcast : ((1296 ^ 210 : ℕ) : ℝ) ≤ (((31 * 10 ^ 26) ^ 4 * ∏ p ∈ S, p : ℕ) : ℝ) := by
      exact_mod_cast hcert_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hpow4_le : bakerPrimeProdFactor (1 / 6) (1 / 4) ^ 4 ≤ (31 * (10 : ℝ) ^ 26) ^ 4 := by
    have hmul : bakerPrimeProdFactor (1 / 6) (1 / 4) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) ≤
        (31 * (10 : ℝ) ^ 26) ^ 4 * ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [hpow4]; exact hcert_r
    exact le_of_mul_le_mul_right hmul hprod_pos
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow4_le

/-- **Block 6 (`V5S-3A`, Oracle-3 Repaired 10/10)**: Lock B (`α ∈ {9, 13, 17}`) Baker-`5/12`
impossibilities under `OchemRaoUpdatedLowerBoundStmt` (`n > 10 ^ 2200`) using our 210-prime
certified `lock_b_baker_prime_prod_sixth_quarter_cert`. -/
theorem lock_b_alpha_ge9_baker_five_twelfths_impossible
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hOR : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α)
    (hcase :
      (P.α = 9 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 51) ∨ (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 37) ∨
        (C ≤ 10 ^ 7 ∧ P.s ^ 2 ≤ P.p))) ∨
      (P.α = 13 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 116) ∨ (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 102) ∨
        (C ≤ 10 ^ 2 ∧ P.s ≤ P.p ^ 2) ∨ (C ≤ 10 ^ 42 ∧ P.s ≤ P.p))) ∨
      (P.α = 17 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 150) ∨ (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 136) ∨
        (C ≤ 10 ^ 15 ∧ P.s ≤ P.p ^ 3)))) : False := by
  have hα9 : 9 ≤ P.α := by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  -- Core Euler triple bound at `ε = 5 / 12` (`ε₀ = 1/6, δ = 1/4`):
  -- `(P.p : ℝ) ^ (7 * P.α - 44) < (31 * 10 ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17`!
  set b : ℕ := (P.p - 1) * (2 * P.s * P.v ^ 2)
  set c : ℕ := P.p ^ (P.α + 1)
  have hb_pos : 0 < b := Nat.mul_pos (by omega)
    (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have hsum : 1 + b = c := by
    dsimp only [b, c]
    rw [← P.hsigma_p]
    exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hM_ne : 1 * b * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero one_ne_zero hb_pos.ne') (pow_ne_zero _ P.hp_prime.ne_zero)
  have hrad_le : radical (1 * b * c) ≤ ((P.p - 1) / 2) * P.p * P.s * P.v := by
    have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
    have h2_half : 2 ∣ (P.p - 1) / 2 := Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega)
    have h2_mul : 2 * ((P.p - 1) / 2) = P.p - 1 := by have := P.hp4; omega
    have hT_pos : 0 < ((P.p - 1) / 2) * P.p * P.s * P.v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hhalf_pos P.hp_prime.pos) P.hs_pos) P.hv_pos
    have hsub : (1 * b * c).primeFactors ⊆ (((P.p - 1) / 2) * P.p * P.s * P.v).primeFactors := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ b * c := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
      rw [Nat.mem_primeFactors]
      refine ⟨hr_pr, ?_, hT_pos.ne'⟩
      rcases hr_pr.dvd_mul.mp hr_dvd with hrb | hrc
      · rcases hr_pr.dvd_mul.mp hrb with hrp1 | hrsv
        · rw [← h2_mul] at hrp1
          rcases hr_pr.dvd_mul.mp hrp1 with hr2 | hr_h
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_trans hr2 h2_half) P.p) P.s) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_h P.p) P.s) P.v
        · rcases hr_pr.dvd_mul.mp hrsv with hr2s | hrv2
          · rcases hr_pr.dvd_mul.mp hr2s with hr2 | hrs
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hr2 h2_half) P.p) P.s) P.v
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) P.v
          · exact dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hrv2) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (hr_pr.dvd_of_dvd_pow hrc) _) P.s) P.v
    calc radical (1 * b * c) = ∏ r ∈ (1 * b * c).primeFactors, r := rfl
      _ ≤ ∏ r ∈ (((P.p - 1) / 2) * P.p * P.s * P.v).primeFactors, r :=
          Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun r hr _ ↦ (Nat.prime_of_mem_primeFactors hr).one_le)
      _ = radical (((P.p - 1) / 2) * P.p * P.s * P.v) := rfl
      _ ≤ ((P.p - 1) / 2) * P.p * P.s * P.v := Nat.le_of_dvd hT_pos (radical_dvd_self hT_pos.ne').1
  have hrad_sq_lt : (radical (1 * b * c) : ℝ) ^ 2 < (P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ) := by
    have hsv2_lt : 2 * P.s * P.v ^ 2 < 2 * P.p ^ P.α := by
      have h1 : (P.p - 1) * (2 * P.s * P.v ^ 2) < (P.p - 1) * (2 * P.p ^ P.α) := by
        have hle : P.p ≤ 2 * (P.p - 1) := by omega
        calc (P.p - 1) * (2 * P.s * P.v ^ 2) = b := rfl
          _ < c := by omega
          _ = P.p * P.p ^ P.α := by dsimp only [c]; rw [pow_succ']
          _ ≤ 2 * (P.p - 1) * P.p ^ P.α := Nat.mul_le_mul_right _ hle
          _ = (P.p - 1) * (2 * P.p ^ P.α) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hnat : radical (1 * b * c) ^ 2 < P.p ^ (P.α + 4) * P.s := by
      have hhalf_lt : 2 * ((P.p - 1) / 2) < P.p := by omega
      have h4_le : 4 * (radical (1 * b * c) ^ 2) < 4 * (P.p ^ (P.α + 4) * P.s) := by
        calc 4 * (radical (1 * b * c) ^ 2)
            ≤ 4 * (((P.p - 1) / 2) * P.p * P.s * P.v) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hrad_le 2)
          _ = (2 * ((P.p - 1) / 2)) ^ 2 * P.p ^ 2 * P.s * (P.s * P.v ^ 2) := by ring
          _ < P.p ^ 2 * P.p ^ 2 * P.s * P.p ^ P.α := by
              have h1 : (2 * ((P.p - 1) / 2)) ^ 2 < P.p ^ 2 := Nat.pow_lt_pow_left hhalf_lt (by decide)
              have h2 : P.s * P.v ^ 2 < P.p ^ P.α := by nlinarith only [hsv2_lt]
              have h1' : (2 * ((P.p - 1) / 2)) ^ 2 * P.p ^ 2 * P.s < P.p ^ 2 * P.p ^ 2 * P.s :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (pow_pos P.hp_prime.pos 2))
                  P.hs_pos
              exact Nat.mul_lt_mul_of_lt_of_lt h1' h2
          _ = P.p ^ (P.α + 4) * P.s := by rw [pow_add]; ring
          _ ≤ 4 * (P.p ^ (P.α + 4) * P.s) := Nat.le_mul_of_pos_left _ (by decide)
      exact Nat.lt_of_mul_lt_mul_left h4_le
    exact_mod_cast hnat
  have h512 : (c : ℝ) < (31 * (10 : ℝ) ^ 26 * C) * (radical (1 * b * c) : ℝ) ^ (17 / 12 : ℝ) := by
    have hstep := hBaker (1 / 6) (by norm_num) 1 b c (by decide) hb_pos hsum (Nat.coprime_one_left b)
    have habs := baker_prime_prod_absorption (ε₀ := 1 / 6) (δ := 1 / 4)
      (by norm_num) (by norm_num) hM_ne
    have hcert := lock_b_baker_prime_prod_sixth_quarter_cert
    have hR_pos : (0 : ℝ) < (radical (1 * b * c) : ℝ) := Nat.cast_pos.mpr (radical_dvd_self hM_ne).2
    have hR_add : (radical (1 * b * c) : ℝ) ^ (1 / 4 : ℝ) *
        (radical (1 * b * c) : ℝ) ^ (1 + 1 / 6 : ℝ) =
        (radical (1 * b * c) : ℝ) ^ (17 / 12 : ℝ) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    calc (c : ℝ) < C * (1 / 6 : ℝ) ^ (-(omega (1 * b * c) : ℤ)) *
          (radical (1 * b * c) : ℝ) ^ (1 + 1 / 6 : ℝ) := hstep
      _ ≤ C * (bakerPrimeProdFactor (1 / 6) (1 / 4) * (radical (1 * b * c) : ℝ) ^ (1 / 4 : ℝ)) *
          (radical (1 * b * c) : ℝ) ^ (1 + 1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hC.le) (by positivity)
      _ = (bakerPrimeProdFactor (1 / 6) (1 / 4) * C) *
          ((radical (1 * b * c) : ℝ) ^ (1 / 4 : ℝ) * (radical (1 * b * c) : ℝ) ^ (1 + 1 / 6 : ℝ)) := by
          ring
      _ = (bakerPrimeProdFactor (1 / 6) (1 / 4) * C) * (radical (1 * b * c) : ℝ) ^ (17 / 12 : ℝ) := by
          rw [hR_add]
      _ ≤ (31 * (10 : ℝ) ^ 26 * C) * (radical (1 * b * c) : ℝ) ^ (17 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcert hC.le) (by positivity)
  have hcore : (P.p : ℝ) ^ (7 * P.α - 44) < (31 * (10 : ℝ) ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17 := by
    have hpow24 := pow_lt_pow_left₀ h512 (Nat.cast_nonneg _) (by decide : 24 ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast ((radical (1 * b * c) : ℝ) ^ (17 / 12 : ℝ)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg _),
      show (17 / 12 : ℝ) * ((24 : ℕ) : ℝ) = ((34 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hpow24
    have hcomb : (P.p : ℝ) ^ (7 * P.α - 44) * (P.p : ℝ) ^ (17 * P.α + 68) <
        ((31 * (10 : ℝ) ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17) * (P.p : ℝ) ^ (17 * P.α + 68) := by
      have hexp : (7 * P.α - 44) + (17 * P.α + 68) = (P.α + 1) * 24 := by omega
      calc (P.p : ℝ) ^ (7 * P.α - 44) * (P.p : ℝ) ^ (17 * P.α + 68)
          = ((P.p : ℝ) ^ (P.α + 1)) ^ 24 := by rw [← pow_add, hexp, pow_mul]
        _ = (c : ℝ) ^ 24 := by dsimp only [c]; push_cast; rfl
        _ < (31 * (10 : ℝ) ^ 26 * C) ^ 24 * (radical (1 * b * c) : ℝ) ^ 34 := hpow24
        _ = (31 * (10 : ℝ) ^ 26 * C) ^ 24 * ((radical (1 * b * c) : ℝ) ^ 2) ^ 17 := by rw [← pow_mul]
        _ < (31 * (10 : ℝ) ^ 26 * C) ^ 24 * ((P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ)) ^ 17 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad_sq_lt (by positivity) (by decide))
              (by positivity)
        _ = ((31 * (10 : ℝ) ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17) * (P.p : ℝ) ^ (17 * P.α + 68) := by
            rw [mul_pow ((P.p : ℝ) ^ (P.α + 4)) (P.s : ℝ) 17, ← pow_mul]
            have h17 : (P.α + 4) * 17 = 17 * P.α + 68 := by ring
            rw [h17]
            rw [mul_assoc, mul_comm ((P.p : ℝ) ^ (17 * P.α + 68)), ← mul_assoc]
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hOR n hodd hperf).1
  have h10_lt_p3α : (10 : ℝ) ^ 2200 < (P.p : ℝ) ^ (3 * P.α) :=
    lt_trans hn_gt (n_lt_p_pow_3α_lbdd P hm_lt)
  have hC_bound : ∀ kC : ℕ, C ≤ (10 : ℝ) ^ kC → 31 * (10 : ℝ) ^ 26 * C ≤ (10 : ℝ) ^ (28 + kC) := by
    intro kC hCle
    calc 31 * (10 : ℝ) ^ 26 * C ≤ 100 * (10 : ℝ) ^ 26 * (10 : ℝ) ^ kC :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hCle hC.le (by positivity)
      _ = (10 : ℝ) ^ 2 * (10 : ℝ) ^ 26 * (10 : ℝ) ^ kC := by norm_num
      _ = (10 : ℝ) ^ (28 + kC) := by rw [← pow_add, ← pow_add]
  have hC65_bound : C ≤ 6 / 5 → 31 * (10 : ℝ) ^ 26 * C ≤ (10 : ℝ) ^ 28 := by
    intro hCle
    calc 31 * (10 : ℝ) ^ 26 * C ≤ 31 * (10 : ℝ) ^ 26 * (6 / 5) :=
          mul_le_mul_of_nonneg_left hCle (by positivity)
      _ = (186 / 5 : ℝ) * (10 : ℝ) ^ 26 := by ring
      _ ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 26 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ 28 := by rw [← pow_add]
  have hkill_const : ∀ (kC kS : ℕ), 31 * (10 : ℝ) ^ 26 * C ≤ (10 : ℝ) ^ (28 + kC) →
      P.s ≤ 10 ^ kS → 3 * P.α * (24 * (28 + kC) + 17 * kS) ≤ 2200 * (7 * P.α - 44) → False := by
    intro kC kS hCB hS hexp
    have hS_r : (P.s : ℝ) ≤ (10 : ℝ) ^ kS := by exact_mod_cast hS
    have hLHS : (10 : ℝ) ^ (2200 * (7 * P.α - 44)) < ((P.p : ℝ) ^ (7 * P.α - 44)) ^ (3 * P.α) := by
      calc (10 : ℝ) ^ (2200 * (7 * P.α - 44)) = ((10 : ℝ) ^ 2200) ^ (7 * P.α - 44) := by rw [pow_mul]
        _ < ((P.p : ℝ) ^ (3 * P.α)) ^ (7 * P.α - 44) :=
            pow_lt_pow_left₀ h10_lt_p3α (by positivity) (by omega)
        _ = ((P.p : ℝ) ^ (7 * P.α - 44)) ^ (3 * P.α) := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hRHS : ((31 * (10 : ℝ) ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17) ^ (3 * P.α) ≤
        (10 : ℝ) ^ (3 * P.α * (24 * (28 + kC) + 17 * kS)) := by
      have h1 : (31 * (10 : ℝ) ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17 ≤
          (10 : ℝ) ^ (24 * (28 + kC) + 17 * kS) := by
        rw [pow_add]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · calc (31 * (10 : ℝ) ^ 26 * C) ^ 24 ≤ ((10 : ℝ) ^ (28 + kC)) ^ 24 :=
                pow_le_pow_left₀ (by positivity) hCB 24
            _ = (10 : ℝ) ^ (24 * (28 + kC)) := by rw [← pow_mul, mul_comm]
        · calc (P.s : ℝ) ^ 17 ≤ ((10 : ℝ) ^ kS) ^ 17 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS_r 17
            _ = (10 : ℝ) ^ (17 * kS) := by rw [← pow_mul, mul_comm]
      calc ((31 * (10 : ℝ) ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17) ^ (3 * P.α)
          ≤ ((10 : ℝ) ^ (24 * (28 + kC) + 17 * kS)) ^ (3 * P.α) :=
            pow_le_pow_left₀ (by positivity) h1 (3 * P.α)
        _ = (10 : ℝ) ^ (3 * P.α * (24 * (28 + kC) + 17 * kS)) := by rw [← pow_mul, mul_comm]
    have hlt := lt_trans hLHS (lt_of_lt_of_le (pow_lt_pow_left₀ hcore (by positivity) (by omega)) hRHS)
    have hle : (10 : ℝ) ^ (3 * P.α * (24 * (28 + kC) + 17 * kS)) ≤
        (10 : ℝ) ^ (2200 * (7 * P.α - 44)) := pow_le_pow_right₀ (by norm_num) hexp
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have hkill_pow : ∀ (kC tn td : ℕ), 1 ≤ td → 17 * tn < td * (7 * P.α - 44) →
      31 * (10 : ℝ) ^ 26 * C ≤ (10 : ℝ) ^ (28 + kC) →
      P.s ^ td ≤ P.p ^ tn →
      3 * P.α * (24 * td * (28 + kC)) ≤ 2200 * (td * (7 * P.α - 44) - 17 * tn) → False := by
    intro kC tn td htd hnet hCB hSp hexp
    have hSp_r : (P.s : ℝ) ^ td ≤ (P.p : ℝ) ^ tn := by exact_mod_cast hSp
    set D : ℕ := td * (7 * P.α - 44) - 17 * tn
    have hpD : (P.p : ℝ) ^ D < (10 : ℝ) ^ (24 * td * (28 + kC)) := by
      have hcomb : (P.p : ℝ) ^ D * (P.p : ℝ) ^ (17 * tn) <
          (10 : ℝ) ^ (24 * td * (28 + kC)) * (P.p : ℝ) ^ (17 * tn) := by
        have hD_add : D + 17 * tn = (7 * P.α - 44) * td := by
          dsimp only [D]; rw [Nat.sub_add_cancel hnet.le, mul_comm]
        calc (P.p : ℝ) ^ D * (P.p : ℝ) ^ (17 * tn)
            = ((P.p : ℝ) ^ (7 * P.α - 44)) ^ td := by rw [← pow_add, hD_add, pow_mul]
          _ < ((31 * (10 : ℝ) ^ 26 * C) ^ 24 * (P.s : ℝ) ^ 17) ^ td :=
              pow_lt_pow_left₀ hcore (by positivity) (by omega)
          _ = (31 * (10 : ℝ) ^ 26 * C) ^ (24 * td) * ((P.s : ℝ) ^ td) ^ 17 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 17 td]
          _ ≤ ((10 : ℝ) ^ (28 + kC)) ^ (24 * td) * ((P.p : ℝ) ^ tn) ^ 17 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hCB _)
                (pow_le_pow_left₀ (by positivity) hSp_r 17) (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (24 * td * (28 + kC)) * (P.p : ℝ) ^ (17 * tn) := by
              rw [← pow_mul, ← pow_mul, mul_comm (28 + kC), mul_comm tn 17]
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hLHS : (10 : ℝ) ^ (2200 * D) < ((P.p : ℝ) ^ D) ^ (3 * P.α) := by
      calc (10 : ℝ) ^ (2200 * D) = ((10 : ℝ) ^ 2200) ^ D := by rw [pow_mul]
        _ < ((P.p : ℝ) ^ (3 * P.α)) ^ D := pow_lt_pow_left₀ h10_lt_p3α (by positivity) (by omega)
        _ = ((P.p : ℝ) ^ D) ^ (3 * P.α) := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hRHS : ((P.p : ℝ) ^ D) ^ (3 * P.α) < (10 : ℝ) ^ (3 * P.α * (24 * td * (28 + kC))) := by
      calc ((P.p : ℝ) ^ D) ^ (3 * P.α) < ((10 : ℝ) ^ (24 * td * (28 + kC))) ^ (3 * P.α) :=
            pow_lt_pow_left₀ hpD (by positivity) (by omega)
        _ = (10 : ℝ) ^ (3 * P.α * (24 * td * (28 + kC))) := by rw [← pow_mul, mul_comm]
    have hle : (10 : ℝ) ^ (3 * P.α * (24 * td * (28 + kC))) ≤ (10 : ℝ) ^ (2200 * D) :=
      pow_le_pow_right₀ (by norm_num) hexp
    exact absurd (lt_of_lt_of_le (lt_trans hLHS hRHS) hle) (lt_irrefl _)
  rcases hcase with ⟨hα, h9⟩ | ⟨hα, h13⟩ | ⟨hα, h17⟩
  · rcases h9 with ⟨hC1, hS⟩ | ⟨hC1, hS⟩ | ⟨hC1, hS⟩
    · exact hkill_const 0 51 (by simpa using hC65_bound hC1) hS (by rw [hα]; decide)
    · exact hkill_const 10 37 (hC_bound 10 hC1) hS (by rw [hα]; decide)
    · exact hkill_pow 7 1 2 (by decide) (by rw [hα]; decide) (hC_bound 7 hC1) (by simpa using hS)
        (by rw [hα]; decide)
  · rcases h13 with ⟨hC1, hS⟩ | ⟨hC1, hS⟩ | ⟨hC1, hS⟩ | ⟨hC1, hS⟩
    · exact hkill_const 0 116 (by simpa using hC65_bound hC1) hS (by rw [hα]; decide)
    · exact hkill_const 10 102 (hC_bound 10 hC1) hS (by rw [hα]; decide)
    · exact hkill_pow 2 2 1 (by decide) (by rw [hα]; decide) (hC_bound 2 hC1) (by simpa using hS)
        (by rw [hα]; decide)
    · exact hkill_pow 42 1 1 (by decide) (by rw [hα]; decide) (hC_bound 42 hC1) (by simpa using hS)
        (by rw [hα]; decide)
  · rcases h17 with ⟨hC1, hS⟩ | ⟨hC1, hS⟩ | ⟨hC1, hS⟩
    · exact hkill_const 0 150 (by simpa using hC65_bound hC1) hS (by rw [hα]; decide)
    · exact hkill_const 10 136 (hC_bound 10 hC1) hS (by rw [hα]; decide)
    · exact hkill_pow 15 3 1 (by decide) (by rw [hα]; decide) (hC_bound 15 hC1) (by simpa using hS)
        (by rw [hα]; decide)

/-- Anti-spoof filter on Descartes' spoof `N = 198585576189` and Vieta-jumping witnesses
on `C₅` (`(3, 13)`) and `C₃` (`(3, 7)`). -/
theorem descartesSpoof_lockB_dris_deep_filter :
    let N : ℕ := 198585576189
    ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61 ∧
    (3 ^ 2 + 13 ^ 2 + 3 + 13 + 1 = 5 * 3 * 13) ∧
    (3 ^ 2 + 7 ^ 2 - 3 + 7 + 1 = 3 * 3 * 7) := by
  intro N
  refine ⟨?_, by decide, by decide, by decide⟩
  have hspoof := descartesSpoof_true_radical_eq_and_not_perfect.2
  have hval : (spoofValue descartesSpoof).natAbs = N := by decide
  rwa [← hval]

end Strategy.Proofs
