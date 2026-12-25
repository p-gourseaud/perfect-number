module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Strategy.CanonicalForm
public import Strategy.Proofs.EvenPerfectToOPNBridges
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Even/Mersenne → OPN Lock B Quadratic-Reciprocity Bridge (Pure Mathlib)

Transfers the Mersenne quadratic-reciprocity law (`legendreSym_eq_one_of_dvd_sigma_even_pow`)
directly onto the Euler-generator set `S_p = {q ∈ P.m.primeFactors | P.p ∣ σ(q^(2e_q))}` of
Lock B / Lock C:

1. `opn_euler_prime_qr_mod_every_euler_gen` & `opn_euler_prime_jacobiSym_eq_one`:
   for every `q ∈ S_p`, `(q / P.p) = (P.p / q) = 1`;
2. `opn_euler_gen_three_forces_p_mod_twelve_eq_one` & `opn_p_mod_three_eq_two_not_three_euler_gen`:
   `3 ∈ S_p → P.p % 12 = 1`, eliminating `3 ∈ S_p` across the entire `P.p % 3 = 2` branch;
3. `opn_euler_gen_five_and_seven_congruences`:
   `5 ∈ S_p → P.p % 20 ∈ {1, 9}` and `7 ∈ S_p → P.p % 28 ∈ {1, 9, 25}`;
4. `opn_euler_gen_set_qr_density_collapse`:
   for any finite set `T` of distinct odd primes (`Q = ∏ q ∈ T, q`), the admissible QR unit
   subgroup `eulerGenQRUnits T ⊆ (ZMod Q)ˣ` has exact cardinality `φ(Q) / 2^|T|`
   (`2^|T| * (eulerGenQRUnits T).card = Q.totient`), and `P.p` lies in it whenever `T ⊆ S_p`;
5. `AnkenyGRHLeastNonResidueStmt` & `opn_euler_gen_missing_small_prime_of_ankeny_grh`:
   under Ankeny's GRH least quadratic non-residue theorem (`q ≤ C (log p)^2`), every OPN
   satisfies either `P.p % 8 = 5` or there exists an odd prime `q ≤ C (log P.p)^2` missing
   from `S_p` (`∀ e, ¬ P.p ∣ σ(q^(2e))`);
6. `lockB_qr_bridge_anti_spoof_check`: concrete small-prime sharpness witnesses (`5, 13, 17`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-! ### Part 1 — Reciprocal Quadratic-Residue Law on Every Euler Generator `q ∈ S_p` -/

private theorem opn_m_odd_lbqr {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  by_contra hnot
  have h2m : 2 ∣ P.m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
  have h2n : 2 ∣ n := by
    rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow h2m (by decide)) _
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)

private theorem opn_m_pos_lbqr {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem prime_odd_of_mem_m_lbqr {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  by_contra hnot
  have h2m : 2 ∣ P.m := dvd_trans (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot))
    (Nat.dvd_of_mem_primeFactors hq)
  exact (Nat.not_even_iff_odd.mpr (opn_m_odd_lbqr hodd P)) (even_iff_two_dvd.mpr h2m)

/-- **Reciprocal Quadratic-Residue Law on `S_p` (Legendre form)**:
for every OPN `n` and every Euler generator `q ∈ P.m.primeFactors` (`P.p ∣ σ(q^(2e_q))`),
both `legendreSym P.p q = 1` and `legendreSym q P.p = 1`. -/
theorem opn_euler_prime_qr_mod_every_euler_gen {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    [Fact P.p.Prime] [Fact q.Prime] :
    legendreSym P.p (q : ℤ) = 1 ∧ legendreSym q (P.p : ℤ) = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := prime_odd_of_mem_m_lbqr hodd P hq
  have hq2 : q ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h2 ▸ by decide)
  have hp2 : P.p ≠ 2 := by have := P.hp4; omega
  have he : 1 ≤ P.m.factorization q :=
    hqp.factorization_pos_of_dvd (opn_m_pos_lbqr P).ne' (Nat.dvd_of_mem_primeFactors hq)
  have h1 : legendreSym P.p (q : ℤ) = 1 :=
    legendreSym_eq_one_of_dvd_sigma_even_pow hqp hp2 he hp_dvd
  have h2 : legendreSym q (P.p : ℤ) = 1 := by
    rw [legendreSym.quadratic_reciprocity_one_mod_four P.hp4 hq2]
    exact h1
  exact ⟨h1, h2⟩

/-- **Reciprocal Quadratic-Residue Law on `S_p` (Jacobi form, zero `[Fact]` hypotheses)**:
for every OPN `n` and every `q ∈ S_p`, `jacobiSym q P.p = 1 ∧ jacobiSym P.p q = 1`. -/
theorem opn_euler_prime_jacobiSym_eq_one {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    jacobiSym (q : ℤ) P.p = 1 ∧ jacobiSym (P.p : ℤ) q = 1 := by
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hleg := opn_euler_prime_qr_mod_every_euler_gen hodd P hq hp_dvd
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym] at hleg
  exact hleg

/-! ### Part 2 — Explicit Small-Prime Lock B / Lock C Congruences (`q ∈ {3, 5, 7}`) -/

/-- If `3 ∈ S_p` (`3 ∈ P.m.primeFactors` and `P.p ∣ σ(3^(2e_3))`), then `P.p ≡ 1 [MOD 12]`. -/
theorem opn_euler_gen_three_forces_p_mod_twelve_eq_one {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (h3 : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) :
    P.p % 12 = 1 := by
  have hJ : jacobiSym (P.p : ℤ) 3 = 1 := (opn_euler_prime_jacobiSym_eq_one hodd P h3 hp_dvd).2
  rw [jacobiSym.mod_left] at hJ
  have hrem : (P.p : ℤ) % 3 = ((P.p % 3 : ℕ) : ℤ) := by omega
  rw [show ((3 : ℕ) : ℤ) = 3 by rfl, hrem] at hJ
  have hp3 : P.p % 3 = 1 := by
    rcases (by omega : P.p % 3 = 0 ∨ P.p % 3 = 1 ∨ P.p % 3 = 2) with h0 | h1 | h2
    · rw [h0] at hJ; norm_num at hJ
    · exact h1
    · rw [h2] at hJ; norm_num at hJ
  have hp4 := P.hp4
  omega

/-- Contrapositive: whenever `P.p ≡ 2 [MOD 3]`, `3` cannot belong to the Euler-generator set `S_p`. -/
theorem opn_p_mod_three_eq_two_not_three_euler_gen {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hp3 : P.p % 3 = 2) (h3 : 3 ∈ P.m.primeFactors) :
    ¬ P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) := by
  intro hp_dvd
  have h12 := opn_euler_gen_three_forces_p_mod_twelve_eq_one hodd P h3 hp_dvd
  omega

/-- Small-prime Lock B congruences for `q = 5` and `q = 7`:
- `5 ∈ S_p → P.p % 20 ∈ {1, 9}`;
- `7 ∈ S_p → P.p % 28 ∈ {1, 9, 25}`. -/
theorem opn_euler_gen_five_and_seven_congruences {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    (5 ∈ P.m.primeFactors → P.p ∣ σ 1 (5 ^ (2 * P.m.factorization 5)) →
      P.p % 20 = 1 ∨ P.p % 20 = 9) ∧
    (7 ∈ P.m.primeFactors → P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7)) →
      P.p % 28 = 1 ∨ P.p % 28 = 9 ∨ P.p % 28 = 25) := by
  have hp4 := P.hp4
  constructor
  · intro h5 hp_dvd
    have hJ : jacobiSym (P.p : ℤ) 5 = 1 := (opn_euler_prime_jacobiSym_eq_one hodd P h5 hp_dvd).2
    rw [jacobiSym.mod_left] at hJ
    have hrem : (P.p : ℤ) % 5 = ((P.p % 5 : ℕ) : ℤ) := by omega
    rw [show ((5 : ℕ) : ℤ) = 5 by rfl, hrem] at hJ
    rcases (by omega : P.p % 5 = 0 ∨ P.p % 5 = 1 ∨ P.p % 5 = 2 ∨ P.p % 5 = 3 ∨ P.p % 5 = 4)
      with h0 | h1 | h2 | h3 | h4
    · rw [h0] at hJ; norm_num at hJ
    · left; omega
    · rw [h2] at hJ; norm_num at hJ
    · rw [h3] at hJ; norm_num at hJ
    · right; omega
  · intro h7 hp_dvd
    have hJ : jacobiSym (P.p : ℤ) 7 = 1 := (opn_euler_prime_jacobiSym_eq_one hodd P h7 hp_dvd).2
    rw [jacobiSym.mod_left] at hJ
    have hrem : (P.p : ℤ) % 7 = ((P.p % 7 : ℕ) : ℤ) := by omega
    rw [show ((7 : ℕ) : ℤ) = 7 by rfl, hrem] at hJ
    rcases (by omega : P.p % 7 = 0 ∨ P.p % 7 = 1 ∨ P.p % 7 = 2 ∨ P.p % 7 = 3 ∨
        P.p % 7 = 4 ∨ P.p % 7 = 5 ∨ P.p % 7 = 6) with h0 | h1 | h2 | h3 | h4 | h5 | h6
    · rw [h0] at hJ; norm_num at hJ
    · left; omega
    · right; left; omega
    · rw [h3] at hJ; norm_num at hJ
    · right; right; omega
    · rw [h5] at hJ; norm_num at hJ
    · rw [h6] at hJ; norm_num at hJ

/-! ### Part 3 — Exponential `2^{-|T|}` QR-Subgroup Density Collapse on `(ZMod (∏ q ∈ T, q))ˣ` -/

/-- Admissible quadratic-residue unit subset of `(ZMod (∏ q ∈ T, q))ˣ`:
units `u` satisfying `jacobiSym u q = 1` for every `q ∈ T`. -/
@[expose] noncomputable def eulerGenQRUnits (T : Finset ℕ) [NeZero (∏ q ∈ T, q)] :
    Finset (ZMod (∏ q ∈ T, q))ˣ :=
  Finset.univ.filter (fun u ↦ ∀ q ∈ T, jacobiSym (u.val.val : ℤ) q = 1)

private theorem card_qr_units_prime_lbqr {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) [NeZero q] :
    2 * (Finset.univ.filter fun u : (ZMod q)ˣ ↦ jacobiSym (u.val.val : ℤ) q = 1).card =
      q.totient := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h2 ▸ by decide)
  have hcard_univ : (Finset.univ : Finset (ZMod q)ˣ).card = q.totient := by
    rw [Finset.card_univ, ZMod.card_units, Nat.totient_prime hq]
  set Spos := Finset.univ.filter fun u : (ZMod q)ˣ ↦ jacobiSym (u.val.val : ℤ) q = 1
  set Sneg := Finset.univ.filter fun u : (ZMod q)ˣ ↦ jacobiSym (u.val.val : ℤ) q = -1
  have hval_leg : ∀ u : (ZMod q)ˣ, jacobiSym (u.val.val : ℤ) q = legendreSym q (u.val.val : ℤ) :=
    fun _ ↦ (jacobiSym.legendreSym.to_jacobiSym q _).symm
  have hne0_unit : ∀ u : (ZMod q)ˣ, ((u.val.val : ℤ) : ZMod q) ≠ 0 := by
    intro u
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact u.ne_zero
  have htrich : ∀ u : (ZMod q)ˣ,
      jacobiSym (u.val.val : ℤ) q = 1 ∨ jacobiSym (u.val.val : ℤ) q = -1 := by
    intro u
    rcases jacobiSym.trichotomy (u.val.val : ℤ) q with h0 | h1 | hm1
    · exfalso
      rw [hval_leg u] at h0
      exact hne0_unit u ((legendreSym.eq_zero_iff q (u.val.val : ℤ)).mp h0)
    · exact Or.inl h1
    · exact Or.inr hm1
  have hmul_J : ∀ u v : (ZMod q)ˣ,
      jacobiSym ((u * v).val.val : ℤ) q =
        jacobiSym (u.val.val : ℤ) q * jacobiSym (v.val.val : ℤ) q := by
    intro u v
    have hval_mul : ((u * v).val.val : ℤ) % (q : ℤ) = ((u.val.val : ℤ) * (v.val.val : ℤ)) % (q : ℤ) := by
      have : (u * v).val.val = (u.val.val * v.val.val) % q := by
        change (u.val * v.val).val = (u.val.val * v.val.val) % q
        exact ZMod.val_mul u.val v.val
      rw [this]
      push_cast
      rw [Int.emod_emod]
    rw [jacobiSym.mod_left, hval_mul, ← jacobiSym.mod_left, jacobiSym.mul_left]
  obtain ⟨x, hx_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  have hx_ne0 : x ≠ 0 := fun h0 ↦ hx_nsq (h0 ▸ IsSquare.zero)
  let v₀ : (ZMod q)ˣ := Units.mk0 x hx_ne0
  have hv₀_neg : jacobiSym (v₀.val.val : ℤ) q = -1 := by
    rw [hval_leg v₀, legendreSym.eq_neg_one_iff]
    simpa only [v₀, Units.val_mk0, Int.cast_natCast, ZMod.natCast_zmod_val] using hx_nsq
  have hcard_eq : Spos.card = Sneg.card := by
    refine Finset.card_bij (fun u _ ↦ v₀ * u) ?_ ?_ ?_
    · intro u hu
      have h1 : jacobiSym (u.val.val : ℤ) q = 1 := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hmul_J v₀ u, hv₀_neg, h1, mul_one]
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro u hu
      have hm1 : jacobiSym (u.val.val : ℤ) q = -1 := (Finset.mem_filter.mp hu).2
      refine ⟨v₀⁻¹ * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left v₀ u⟩
      have hinv : jacobiSym (v₀⁻¹.val.val : ℤ) q = -1 := by
        have h1 : jacobiSym ((v₀ * v₀⁻¹).val.val : ℤ) q = 1 := by
          rw [mul_inv_cancel]
          have hval1 : ((1 : (ZMod q)ˣ).val.val : ℤ) = 1 := by
            change ((1 : ZMod q).val : ℤ) = 1
            rw [ZMod.val_one]
            rfl
          rw [hval1, jacobiSym.one_left]
        rw [hmul_J v₀ v₀⁻¹, hv₀_neg] at h1
        omega
      rw [hmul_J v₀⁻¹ u, hinv, hm1]
      norm_num
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext u
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact htrich u
  have hsum : Spos.card + Sneg.card = q.totient := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_univ]
  omega

private theorem card_eulerGenQRUnits_eq_lbqr (T : Finset ℕ) :
    (∀ q ∈ T, q.Prime ∧ Odd q) → ∀ [NeZero (∏ q ∈ T, q)],
      2 ^ T.card * (eulerGenQRUnits T).card = (∏ q ∈ T, q).totient := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    have hcard1 : (eulerGenQRUnits (∅ : Finset ℕ)).card = 1 := by
      unfold eulerGenQRUnits
      have huniv : Finset.univ.filter
          (fun u : (ZMod (∏ q ∈ (∅ : Finset ℕ), q))ˣ ↦
            ∀ q ∈ (∅ : Finset ℕ), jacobiSym (u.val.val : ℤ) q = 1) = Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, false_implies,
          implies_true, and_self]
      rw [huniv, Finset.card_univ, ZMod.card_units_eq_totient, Finset.prod_empty, Nat.totient_one]
    rw [Finset.card_empty, pow_zero, one_mul, hcard1, Finset.prod_empty, Nat.totient_one]
  | insert q S hqS ih =>
    intro hT _
    have hqp : q.Prime := (hT q (Finset.mem_insert_self q S)).1
    have hq_odd : Odd q := (hT q (Finset.mem_insert_self q S)).2
    have hS : ∀ r ∈ S, r.Prime ∧ Odd r := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    set Q₁ : ℕ := ∏ r ∈ S, r
    have hQ₁_pos : 0 < Q₁ := Finset.prod_pos fun r hr ↦ (hS r hr).1.pos
    have : NeZero q := ⟨hqp.ne_zero⟩
    have : NeZero Q₁ := ⟨hQ₁_pos.ne'⟩
    have hcop : Nat.Coprime q Q₁ := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact (Nat.coprime_primes hqp (hS r hr).1).mpr (fun heq ↦ hqS (heq ▸ hr))
    have hprod_eq : ∏ r ∈ insert q S, r = q * Q₁ := Finset.prod_insert hqS
    let eQ : ZMod (∏ r ∈ insert q S, r) ≃+* ZMod (q * Q₁) := ZMod.ringEquivCongr hprod_eq
    let eCRT : ZMod (q * Q₁) ≃+* ZMod q × ZMod Q₁ := ZMod.chineseRemainder hcop
    let eRing : ZMod (∏ r ∈ insert q S, r) ≃+* ZMod q × ZMod Q₁ := eQ.trans eCRT
    let eU : (ZMod (∏ r ∈ insert q S, r))ˣ ≃* (ZMod q)ˣ × (ZMod Q₁)ˣ :=
      (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
    have hproj1 : ∀ u : (ZMod (∏ r ∈ insert q S, r))ˣ,
        (eU u).1.val.val = u.val.val % q := by
      intro u
      have hcast1 : (eU u).1.val = (u.val.val : ZMod q) := by
        change (eCRT (eQ u.val)).1 = (u.val.val : ZMod q)
        have hval : u.val = (u.val.val : ZMod (∏ r ∈ insert q S, r)) :=
          (ZMod.natCast_zmod_val u.val).symm
        conv_lhs => rw [hval]
        rw [map_natCast, map_natCast]
        rfl
      rw [hcast1, ZMod.val_natCast]
    have hproj2 : ∀ u : (ZMod (∏ r ∈ insert q S, r))ˣ,
        (eU u).2.val.val = u.val.val % Q₁ := by
      intro u
      have hcast2 : (eU u).2.val = (u.val.val : ZMod Q₁) := by
        change (eCRT (eQ u.val)).2 = (u.val.val : ZMod Q₁)
        have hval : u.val = (u.val.val : ZMod (∏ r ∈ insert q S, r)) :=
          (ZMod.natCast_zmod_val u.val).symm
        conv_lhs => rw [hval]
        rw [map_natCast, map_natCast]
        rfl
      rw [hcast2, ZMod.val_natCast]
    set Sq := Finset.univ.filter fun u : (ZMod q)ˣ ↦ jacobiSym (u.val.val : ℤ) q = 1
    have hcard_bij : (eulerGenQRUnits (insert q S)).card = Sq.card * (eulerGenQRUnits S).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun u _ ↦ eU u) ?_ ?_ ?_
      · intro u hu
        have hcond := (Finset.mem_filter.mp hu).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_⟩⟩
        · rw [hproj1 u, Int.natCast_emod, ← jacobiSym.mod_left]
          exact hcond q (Finset.mem_insert_self q S)
        · have hr_dvd : r ∣ Q₁ := Finset.dvd_prod_of_mem id hr
          have hmod_r : ((u.val.val % Q₁ : ℕ) : ℤ) % (r : ℤ) = (u.val.val : ℤ) % (r : ℤ) := by
            have hnat : (u.val.val % Q₁) % r = u.val.val % r := Nat.mod_mod_of_dvd u.val.val hr_dvd
            exact_mod_cast hnat
          rw [hproj2 u, jacobiSym.mod_left, hmod_r, ← jacobiSym.mod_left]
          exact hcond r (Finset.mem_insert_of_mem hr)
      · intro u₁ _ u₂ _ heq
        exact eU.injective heq
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        refine ⟨eU.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_⟩,
          eU.apply_symm_apply p⟩
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · have hpr := hproj1 (eU.symm p)
          rw [eU.apply_symm_apply] at hpr
          rw [jacobiSym.mod_left, ← Int.natCast_emod, ← hpr]
          exact h1
        · have hpr := hproj2 (eU.symm p)
          rw [eU.apply_symm_apply] at hpr
          have hr_dvd : r ∣ Q₁ := Finset.dvd_prod_of_mem id hrS
          have hmod_r : ((p.2.val.val : ℕ) : ℤ) % (r : ℤ) = ((eU.symm p).val.val : ℤ) % (r : ℤ) := by
            rw [hpr]
            have hnat : ((eU.symm p).val.val % Q₁) % r = (eU.symm p).val.val % r :=
              Nat.mod_mod_of_dvd _ hr_dvd
            exact_mod_cast hnat
          rw [jacobiSym.mod_left, ← hmod_r, ← jacobiSym.mod_left]
          exact h2 r hrS
    have hq_card : 2 * Sq.card = q.totient := card_qr_units_prime_lbqr hqp hq_odd
    have hS_card : 2 ^ S.card * (eulerGenQRUnits S).card = Q₁.totient := ih hS
    rw [Finset.card_insert_of_notMem hqS, pow_succ', hcard_bij, hprod_eq, Nat.totient_mul hcop]
    calc
      2 * 2 ^ S.card * (Sq.card * (eulerGenQRUnits S).card)
          = (2 * Sq.card) * (2 ^ S.card * (eulerGenQRUnits S).card) := by ring
      _ = q.totient * Q₁.totient := by rw [hq_card, hS_card]

/-- **Exponential `2^{-|T|}` QR-Subgroup Density Collapse for Euler-Generator Sets `T ⊆ S_p`**:
for any finite set `T` of distinct odd primes (`Q := ∏ q ∈ T, q`):
1. The admissible QR unit subset `eulerGenQRUnits T ⊆ (ZMod Q)ˣ` has exact cardinality
   `2^|T| * (eulerGenQRUnits T).card = φ(Q)`;
2. For every OPN `n` with `T ⊆ S_p`, `P.p` is coprime to `Q`, every `q ∈ T` satisfies
   `jacobiSym P.p q = 1`, and the unit `(P.p : ZMod Q)` belongs to `eulerGenQRUnits T`. -/
theorem opn_euler_gen_set_qr_density_collapse (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ Odd q) :
    let Q := ∏ q ∈ T, q
    haveI : NeZero Q := ⟨(Finset.prod_pos fun q hq ↦ (hT q hq).1.pos).ne'⟩
    2 ^ T.card * (eulerGenQRUnits T).card = Q.totient ∧
    ∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n),
      (∀ q ∈ T, q ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) →
      Nat.Coprime P.p Q ∧ (∀ q ∈ T, jacobiSym (P.p : ℤ) q = 1) ∧
        ∃ u : (ZMod Q)ˣ, u.val = (P.p : ZMod Q) ∧ u ∈ eulerGenQRUnits T := by
  intro Q
  have : NeZero Q := ⟨(Finset.prod_pos fun q hq ↦ (hT q hq).1.pos).ne'⟩
  refine ⟨card_eulerGenQRUnits_eq_lbqr T hT, fun hodd P hsub ↦ ?_⟩
  have hcop_Q : Nat.Coprime P.p Q := by
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    have hqm : q ∈ P.m.primeFactors := (hsub q hq).1
    exact P.hcop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hqm)
  have hJ : ∀ q ∈ T, jacobiSym (P.p : ℤ) q = 1 := fun q hq ↦
    (opn_euler_prime_jacobiSym_eq_one hodd P (hsub q hq).1 (hsub q hq).2).2
  have hu_isUnit : IsUnit (P.p : ZMod Q) := (ZMod.isUnit_iff_coprime P.p Q).mpr hcop_Q
  obtain ⟨u, hu_eq⟩ := hu_isUnit
  refine ⟨hcop_Q, hJ, u, hu_eq, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun q hq ↦ ?_⟩⟩
  have hq_dvd_Q : q ∣ Q := Finset.dvd_prod_of_mem id hq
  have hu_val : u.val.val = P.p % Q := by
    rw [hu_eq, ZMod.val_natCast]
  have hmod_q : ((u.val.val : ℕ) : ℤ) % (q : ℤ) = (P.p : ℤ) % (q : ℤ) := by
    rw [hu_val]
    have hnat : (P.p % Q) % q = P.p % q := Nat.mod_mod_of_dvd P.p hq_dvd_Q
    exact_mod_cast hnat
  rw [jacobiSym.mod_left, hmod_q, ← jacobiSym.mod_left]
  exact hJ q hq

/-! ### Part 4 — Ankeny's GRH Least Quadratic Non-Residue Theorem → Missing Small Prime in `S_p` -/

/-- **Ankeny's GRH Theorem (1952)**: under GRH, there exists an absolute constant `C > 0` such
that for every odd prime `p ≥ 3`, the least prime quadratic non-residue `q` modulo `p` satisfies
`q ≤ C * (log p)^2`. -/
@[expose] def AnkenyGRHLeastNonResidueStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
    ∃ q : ℕ, q.Prime ∧ jacobiSym (q : ℤ) p = -1 ∧ (q : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 2

/-- **GRH Missing Small Prime in `S_p`**:
under `AnkenyGRHLeastNonResidueStmt`, there exists `C > 0` such that every OPN satisfies EITHER
`P.p % 8 = 5`, OR there exists an odd prime `q ≤ C * (log P.p)^2` dividing NO even-exponent
Euler-generator component (`∀ e : ℕ, ¬ P.p ∣ σ(q^(2e))`). -/
theorem opn_euler_gen_missing_small_prime_of_ankeny_grh (hA : AnkenyGRHLeastNonResidueStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : OddPerfectParams n),
      P.p % 8 = 5 ∨
      ∃ q : ℕ, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ C * (Real.log (P.p : ℝ)) ^ 2 ∧
        ∀ e : ℕ, ¬ P.p ∣ σ 1 (q ^ (2 * e)) := by
  obtain ⟨C, hC, hAnk⟩ := hA
  refine ⟨C, hC, fun n P ↦ ?_⟩
  have hp3 : 3 ≤ P.p := by
    have := P.hp_prime.two_le
    have := P.hp4
    omega
  have hp2 : P.p ≠ 2 := by omega
  have : Fact P.p.Prime := ⟨P.hp_prime⟩
  obtain ⟨q, hqp, hJq, hq_le⟩ := hAnk P.p P.hp_prime hp3
  rcases eq_or_ne q 2 with rfl | hq2
  · left
    have hleg2 : legendreSym P.p 2 = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact hJq
    have hnsq : ¬ IsSquare (2 : ZMod P.p) := by
      have h := (legendreSym.eq_neg_one_iff P.p).mp hleg2
      simpa only [Int.cast_ofNat] using h
    have hnot17 : ¬ (P.p % 8 = 1 ∨ P.p % 8 = 7) := by
      rwa [← ZMod.exists_sq_eq_two_iff hp2]
    have hp4 := P.hp4
    omega
  · right
    refine ⟨q, hqp, hqp.odd_of_ne_two hq2, hq_le, fun e hp_dvd ↦ ?_⟩
    rcases eq_or_ne e 0 with rfl | he0
    · rw [mul_zero, pow_zero] at hp_dvd
      have hsig1 : σ 1 1 = 1 := by decide
      rw [hsig1] at hp_dvd
      exact P.hp_prime.not_dvd_one hp_dvd
    · have hleg : legendreSym P.p (q : ℤ) = 1 :=
        legendreSym_eq_one_of_dvd_sigma_even_pow hqp hp2 (by omega) hp_dvd
      rw [jacobiSym.legendreSym.to_jacobiSym] at hleg
      omega

/-! ### Part 5 — Anti-Spoof & Concrete Sharpness Witnesses (`p ∈ {5, 13, 17}`) -/

private theorem not_dvd_sigma_of_jacobiSym_neg_one_lbqr {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hJ : jacobiSym (p : ℤ) q = -1) :
    ∀ e : ℕ, ¬ p ∣ σ 1 (q ^ (2 * e)) := by
  intro e hdvd
  rcases eq_or_ne e 0 with rfl | he0
  · rw [mul_zero, pow_zero] at hdvd
    have hsig1 : σ 1 1 = 1 := by decide
    rw [hsig1] at hdvd
    exact hp.not_dvd_one hdvd
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    have h1 : legendreSym p (q : ℤ) = 1 :=
      legendreSym_eq_one_of_dvd_sigma_even_pow hq (by omega) (by omega) hdvd
    have h2 : legendreSym q (p : ℤ) = 1 := by
      rw [legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2]
      exact h1
    rw [jacobiSym.legendreSym.to_jacobiSym] at h2
    omega

/-- Concrete small-prime sharpness verification for the Lock B QR bridge:
- `p = 5`: `5 % 3 = 2`, `jacobiSym 5 3 = -1`, `∀ e, 5 ∤ σ(3^(2e))`;
- `p = 13`: `13 % 20 = 13`, `jacobiSym 13 5 = -1`, `∀ e, 13 ∤ σ(5^(2e))`;
- `p = 17`: `17 % 12 = 5`, `jacobiSym 17 3 = -1`, `∀ e, 17 ∤ σ(3^(2e))`. -/
theorem lockB_qr_bridge_anti_spoof_check :
    (5 % 3 = 2 ∧ jacobiSym 5 3 = -1 ∧ ∀ e : ℕ, ¬ 5 ∣ σ 1 (3 ^ (2 * e))) ∧
    (13 % 20 = 13 ∧ jacobiSym 13 5 = -1 ∧ ∀ e : ℕ, ¬ 13 ∣ σ 1 (5 ^ (2 * e))) ∧
    (17 % 12 = 5 ∧ jacobiSym 17 3 = -1 ∧ ∀ e : ℕ, ¬ 17 ∣ σ 1 (3 ^ (2 * e))) := by
  refine ⟨⟨by decide, by norm_num, ?_⟩, ⟨by decide, by norm_num, ?_⟩, ⟨by decide, by norm_num, ?_⟩⟩
  · exact not_dvd_sigma_of_jacobiSym_neg_one_lbqr (by norm_num) (by decide)
      (by norm_num) (by decide) (by norm_num)
  · exact not_dvd_sigma_of_jacobiSym_neg_one_lbqr (by norm_num) (by decide)
      (by norm_num) (by decide) (by norm_num)
  · exact not_dvd_sigma_of_jacobiSym_neg_one_lbqr (by norm_num) (by decide)
      (by norm_num) (by decide) (by norm_num)

end Strategy.Proofs
