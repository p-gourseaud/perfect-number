module

public import Strategy.Proofs.CubicReciprocityEisensteinCore
public import Strategy.Proofs.Phi3LinkingMap
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow
public import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SigmaIncidence
import Strategy.Proofs.PierpontAndPrimePowerProthFlux
import Strategy.Proofs.SigmaQROrientation
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cubic Reciprocity `Φ₃` Obstructions, `σ`-Digraph Orientation, and Descartes Anti-Spoof Filter

Pure-Mathlib (zero `ℂ`, zero `ℝ`, zero global `instance` [`IMP-06`]) downstream applications of
`Strategy.Proofs.CubicReciprocityEisensteinCore`:
- `phi3_forced_cubic_nonresidue_two` (`Odd q`, `modQ 2` descent, kills `IsQ1Prime`),
- `phi3_forced_cubic_nonresidue_three` (`psi3` descent via the 3 exact primary associates),
- `phi3_pure_cube_obstruction` (`Φ₃(q) = z³ → q % 9 = 8` and `Φ₃(q) = 3 z³ → q % 27 = 1`),
- `opn_sigma_three_out_neighborhood_cubic_law` (`r ≡ 1 [12]`, `4 r = L₀² + 243 M₀²`, `61 ≤ r`),
- `opn_cubic_disjointness_three_out_neighborhood` (disjointness from the `3`-out-neighborhood),
- `opn_not_three_dvd_williams_orientation` (Williams rational cubic orientation for `3 ∤ n`),
- `descartesSpoof_cubic_reciprocity_filter` (`¬ Nat.Prime 22021` via uniqueness, `q = 37, 43`, `61`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset Strategy
open scoped ArithmeticFunction.sigma

/-! ### Private Eisenstein descent and OPN `σ`-divisibility helpers -/

private theorem primary_four_mul_eq' {p : ℕ} {π : CubicEis} (hπ : π.norm = (p : ℤ)) {m : ℤ}
    (hm : π.im = 3 * m) : 4 * p = (2 * π.re - π.im).natAbs ^ 2 + 27 * m.natAbs ^ 2 := by
  have h4 := four_mul_norm_eq π; rw [hπ, hm] at h4; zify; rw [sq_abs, sq_abs, hm]; linarith

private theorem eis_prim_of_bezout {z : CubicEis} {c₁ c₂ : ℤ} (h : c₁ * z.re + c₂ * z.im = 1) :
    ∀ r : ℕ, r.Prime → ¬ ∃ w : CubicEis, z = (r : CubicEis) * w := fun r hr ⟨w, hw⟩ =>
  hr.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨c₁ * w.re + c₂ * w.im, by
    have h1 := congrArg QuadraticAlgebra.re hw; have h2 := congrArg QuadraticAlgebra.im hw
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast, zero_mul, add_zero] at h1 h2
    calc ((1 : ℕ) : ℤ) = c₁ * z.re + c₂ * z.im := by rw [Nat.cast_one, h]
      _ = (r : ℤ) * (c₁ * w.re + c₂ * w.im) := by rw [h1, h2]; ring⟩)

private theorem isThreePrimary_mul {z w : CubicEis} (hz : isThreePrimary z) (hw : isThreePrimary w) :
    isThreePrimary (z * w) ∧ psi3 (z * w) = psi3 z + psi3 w := by
  obtain ⟨hzr, ⟨m, hm⟩⟩ := hz; obtain ⟨hwr, ⟨n, hn⟩⟩ := hw
  have him : (z * w).im = 3 * (z.re * n + m * w.re - 3 * m * n) := by simp only [QuadraticAlgebra.im_mul, hm, hn]; ring
  have hre : (z * w).re = z.re * w.re - 9 * m * n := by simp only [QuadraticAlgebra.re_mul, hm, hn]; ring
  have hnd : ¬ 3 ∣ (z * w).re := fun ⟨k, hk⟩ =>
    ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd (⟨k + 3 * m * n, by linarith⟩ : (3 : ℤ) ∣ z.re * w.re)).elim hzr hwr
  refine ⟨⟨hnd, ⟨_, him⟩⟩, ?_⟩
  unfold psi3; rw [hre, him, hm, hn, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]; push_cast
  have hsq1 : ∀ x : ℤ, ¬ (3 : ℤ) ∣ x → (x : ZMod 3) ^ 2 = 1 := fun x hx => by
    have hne : (x : ZMod 3) ≠ 0 := fun h0 => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h0)
    rcases (by decide : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2) (x : ZMod 3) with h | h | h <;> [exact absurd h hne; (rw [h]; decide); (rw [h]; decide)]
  rw [show (9 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide]
  linear_combination (w.re : ZMod 3) * n * hsq1 z.re hzr + (z.re : ZMod 3) * m * hsq1 w.re hwr

private theorem isThreePrimary_pow {z : CubicEis} (hz : isThreePrimary z) (k : ℕ) :
    isThreePrimary (z ^ k) ∧ psi3 (z ^ k) = (k : ZMod 3) * psi3 z := by
  induction k with
  | zero => rw [pow_zero]; exact ⟨⟨by decide, dvd_zero 3⟩, by unfold psi3; rw [Nat.cast_zero, zero_mul]; decide⟩
  | succ k ih => obtain ⟨ht, hp⟩ := isThreePrimary_mul ih.1 hz; exact ⟨by rw [pow_succ]; exact ht, by rw [pow_succ, hp, ih.2, Nat.cast_succ]; ring⟩

private theorem primary_dvd_or_star_dvd {r : ℕ} (hr : r.Prime) {π z : CubicEis}
    (hπ : π.norm = (r : ℤ)) (hdvd : (r : ℤ) ∣ z.norm) :
    (∃ w : CubicEis, z = π * w) ∨ (∃ w : CubicEis, z = star π * w) := by
  obtain ⟨rfl, hπ0⟩ : r = π.norm.toNat ∧ 0 ≤ π.norm := ⟨by omega, by omega⟩; have : Fact π.norm.toNat.Prime := ⟨hr⟩
  have hzz : phiPi π z * phiPi π (star z) = 0 := by
    rw [← phiPi_mul hr hπ0, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    simp only [phiPi, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, Int.cast_zero, zero_mul, add_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  rcases mul_eq_zero.mp hzz with h1 | h2
  · exact Or.inl ((phiPi_eq_zero_iff_dvd hr hπ z).mp h1)
  · obtain ⟨w, hw⟩ := (phiPi_eq_zero_iff_dvd hr hπ (star z)).mp h2; exact Or.inr ⟨star w, by rw [← star_star z, hw, star_mul, mul_comm]⟩

private theorem threePrimary_extract_primary_pow {M r e : ℕ} {z π : CubicEis} (hr : r.Prime)
    (hre : r ^ e ∣ M) (he1 : 1 ≤ e) (hz3 : isThreePrimary z) (hzn : z.norm = (M : ℤ))
    (hπp : isPrimary π) (hπn : π.norm = (r : ℤ)) (hw1 : ∃ w : CubicEis, z = π * w)
    (hprim : ∀ s : ℕ, s.Prime → ¬ ∃ u : CubicEis, z = (s : CubicEis) * u) :
    ∃ w : CubicEis, z = π ^ e * w ∧ isThreePrimary w ∧ w.norm = ((M / r ^ e : ℕ) : ℤ) := by
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ e → ∃ w : CubicEis, z = π ^ k * w := fun k hk1 hke => by
    induction k with
    | zero => omega
    | succ k ihk =>
      by_cases hk0 : k = 0; · subst hk0; simp only [zero_add, pow_one]; exact hw1
      obtain ⟨w, hw⟩ := ihk (by omega) (by omega)
      have hr_wn : (r : ℤ) ∣ w.norm := by
        obtain ⟨q, hq⟩ := (pow_dvd_pow r hke).trans hre
        have hn := congrArg QuadraticAlgebra.norm hw; rw [map_mul, map_pow, hπn, hzn] at hn
        refine ⟨(q : ℤ), mul_left_cancel₀ (pow_ne_zero k (by exact_mod_cast hr.ne_zero : (r : ℤ) ≠ 0)) ?_⟩
        have hqz : (M : ℤ) = (r : ℤ) ^ (k + 1) * q := by exact_mod_cast hq
        rw [← hn, hqz, pow_succ]; ring
      rcases primary_dvd_or_star_dvd hr hπn hr_wn with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨u, by rw [hw, hu, pow_succ, mul_assoc]⟩
      · exfalso; refine hprim r hr ⟨π ^ (k - 1) * u, ?_⟩
        have hsp : π * star π = (r : CubicEis) := by have h1 := QuadraticAlgebra.algebraMap_norm_eq_mul_star π; rw [hπn] at h1; exact h1.symm
        rw [hw, hu, show π ^ k = π ^ (k - 1) * π by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)], ← hsp]; ring
  obtain ⟨w, hw⟩ := hpow e he1 le_rfl
  have hwn : w.norm = ((M / r ^ e : ℕ) : ℤ) := by
    have hn := congrArg QuadraticAlgebra.norm hw
    rw [map_mul, map_pow, hπn, hzn, ← Nat.mul_div_cancel' hre, Nat.cast_mul, Nat.cast_pow] at hn
    exact mul_left_cancel₀ (pow_ne_zero e (by exact_mod_cast hr.ne_zero : (r : ℤ) ≠ 0)) hn.symm
  obtain ⟨⟨hπer, ⟨b, hb⟩⟩, -⟩ := isThreePrimary_pow (⟨by have := hπp.1; omega, hπp.2⟩ : isThreePrimary π) e
  obtain ⟨hzr, ⟨c, hc⟩⟩ := hz3
  refine ⟨w, hw, ⟨fun ⟨a, ha⟩ => hzr <| by have h1 := congrArg QuadraticAlgebra.re hw; rw [QuadraticAlgebra.re_mul, ha, hb] at h1; exact ⟨(π ^ e).re * a - b * w.im, by linarith⟩,
    by have h1 := congrArg QuadraticAlgebra.im hw; rw [QuadraticAlgebra.im_mul, hc, hb] at h1
       exact ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd (⟨c - b * w.re + b * w.im, by linarith⟩ : (3 : ℤ) ∣ (π ^ e).re * w.im)).resolve_left hπer⟩, hwn⟩

private theorem threePrimary_factorization : ∀ (M : ℕ) (z : CubicEis),
    0 < M → isThreePrimary z → z.norm = (M : ℤ) → (∀ r : ℕ, r.Prime → r ∣ M → r % 3 = 1) →
    (∀ r : ℕ, r.Prime → ¬ ∃ w : CubicEis, z = (r : CubicEis) * w) →
    ∃ f : ℕ → CubicEis, (∀ r ∈ M.primeFactors, isPrimary (f r) ∧ (f r).norm = (r : ℤ)) ∧
      (z = ∏ r ∈ M.primeFactors, f r ^ M.factorization r ∨ z = -(∏ r ∈ M.primeFactors, f r ^ M.factorization r)) := by
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro z hM hz3 hzn hpf hprim
    by_cases hM1 : M = 1
    · subst hM1; refine ⟨fun _ => 1, fun r hr => absurd hr (by simp only [Nat.primeFactors_one, Finset.notMem_empty]; exact not_false), ?_⟩
      simp only [Nat.primeFactors_one, Finset.prod_empty]
      obtain ⟨-, ⟨m, hm⟩⟩ := hz3; have h4 := four_mul_norm_eq z; rw [hzn, Nat.cast_one, mul_one, hm] at h4
      have hm0 : m = 0 := by_contra fun h => by
        have : 1 ≤ m ^ 2 := by rcases (by omega : m ≤ -1 ∨ 1 ≤ m) with h' | h' <;> nlinarith
        nlinarith [sq_nonneg (2 * z.re - 3 * m)]
      rcases sq_eq_one_iff.mp (by rw [hm0] at h4; linarith : z.re ^ 2 = 1) with h | h <;>
        [left; right] <;> ext <;> simp only [h, hm, hm0, mul_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, neg_zero]
    · set r := M.minFac; have hr : r.Prime := Nat.minFac_prime hM1; have hrM : r ∣ M := Nat.minFac_dvd M
      set e := M.factorization r; have he1 : 1 ≤ e := hr.factorization_pos_of_dvd hM.ne' hrM
      have hre_dvd : r ^ e ∣ M := Nat.ordProj_dvd M r; set M' := M / r ^ e; have hM_eq : r ^ e * M' = M := Nat.mul_div_cancel' hre_dvd
      have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM hre_dvd) (pow_pos hr.pos e)
      have hr_ndvd : ¬ r ∣ M' := fun h => by have := (hr.pow_dvd_iff_le_factorization hM.ne').mp (show r ^ (e + 1) ∣ M by rw [← hM_eq, pow_succ]; exact Nat.mul_dvd_mul_left (r ^ e) h); omega
      obtain ⟨π₀, hπ₀p, hπ₀n⟩ := prime_exists_primary_eisenstein hr (hpf r hr hrM)
      obtain ⟨π, hπp, hπn, hw1⟩ : ∃ π : CubicEis, isPrimary π ∧ π.norm = (r : ℤ) ∧ ∃ w : CubicEis, z = π * w := by
        rcases primary_dvd_or_star_dvd hr hπ₀n (by rw [hzn]; exact Int.natCast_dvd_natCast.mpr hrM) with h | h
        · exact ⟨π₀, hπ₀p, hπ₀n, h⟩
        · exact ⟨star π₀, isPrimary_star hπ₀p, by rw [QuadraticAlgebra.norm_star, hπ₀n], h⟩
      obtain ⟨w, hw, hw3, hwn⟩ := threePrimary_extract_primary_pow hr hre_dvd he1 hz3 hzn hπp hπn hw1 hprim
      obtain ⟨f', hf'spec, hf'eq⟩ := ih M' (Nat.div_lt_self hM (one_lt_pow₀ hr.one_lt (by omega))) w hM'_pos hw3 hwn
        (fun s hs hd => hpf s hs (hd.trans ⟨r ^ e, by rw [← hM_eq, mul_comm]⟩)) (fun s hs ⟨u, hu⟩ => hprim s hs ⟨π ^ e * u, by rw [hw, hu]; ring⟩)
      classical
      let f : ℕ → CubicEis := fun s => if s = r then π else f' s
      have hpf_eq : M.primeFactors = insert r M'.primeFactors := by
        rw [← hM_eq, Nat.primeFactors_mul (pow_ne_zero e hr.ne_zero) hM'_pos.ne', Nat.primeFactors_pow r (by omega), hr.primeFactors]
        ext s; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      have hr_not_mem : r ∉ M'.primeFactors := fun h => hr_ndvd (Nat.dvd_of_mem_primeFactors h)
      have hfac_ne : ∀ s ∈ M'.primeFactors, M.factorization s = M'.factorization s := fun s hs => by
        rw [← hM_eq, Nat.factorization_mul (pow_ne_zero e hr.ne_zero) hM'_pos.ne', add_apply, hr.factorization_pow, Finsupp.single_eq_of_ne (by rintro rfl; exact hr_not_mem hs), zero_add]
      have hprod_eq : ∏ s ∈ M.primeFactors, f s ^ M.factorization s = π ^ e * ∏ s ∈ M'.primeFactors, f' s ^ M'.factorization s := by
        rw [hpf_eq, Finset.prod_insert hr_not_mem]; congr 1
        · dsimp only [f]; simp only [↓reduceIte, e]
        · exact Finset.prod_congr rfl fun s hs => by have hne : s ≠ r := fun h => hr_not_mem (h ▸ hs); dsimp only [f]; simp only [hne, ↓reduceIte, hfac_ne s hs]
      refine ⟨f, fun s hs => ?_, ?_⟩
      · rw [hpf_eq, Finset.mem_insert] at hs; rcases hs with rfl | hs'
        · dsimp only [f]; simp only [↓reduceIte]; exact ⟨hπp, hπn⟩
        · have hne : s ≠ r := fun h => hr_not_mem (h ▸ hs'); dsimp only [f]; simp only [hne, ↓reduceIte]; exact hf'spec s hs'
      · rcases hf'eq with h | h <;> [exact Or.inl (by rw [hw, h, hprod_eq]); exact Or.inr (by rw [hw, h, hprod_eq]; ring)]

/-- The 3 exact primary associates of `β = ⟨2t + 1, t⟩` (`q = 3t + 1`) witnessing both `modQ 2` and `psi3`. -/
private theorem phi3_div3_primary_witness {q : ℕ} (hq3 : q % 3 = 1) :
    let t : ℕ := q / 3; let M : ℕ := 3 * t ^ 2 + 3 * t + 1
    ∃ z : CubicEis, isPrimary z ∧ z.norm = (M : ℤ) ∧
      (∀ r : ℕ, r.Prime → ¬ ∃ w : CubicEis, z = (r : CubicEis) * w) ∧
      (Odd q → (q % 9 = 4 ∨ q % 9 = 7) → modQ 2 z ≠ 1) ∧
      (q % 27 ≠ 1 → q % 27 ≠ 13 → q % 27 ≠ 25 → psi3 z ≠ 0) := by
  intro t M
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with ht0 | ht1 | ht2
  · have hp : isPrimary ⟨-(2 * (t : ℤ) + 1), -(t : ℤ)⟩ := ⟨by dsimp only; omega, ⟨-(t / 3 : ℕ), by dsimp only; omega⟩⟩
    refine ⟨_, hp, by rw [eis_norm_eq]; dsimp only [M]; push_cast; ring, eis_prim_of_bezout (c₁ := -1) (c₂ := 2) (by dsimp only; ring),
      fun _ h9 => by omega, fun h1 _ _ => by rw [psi3_of_isPrimary hp, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only; omega⟩
  · have hp : isPrimary ⟨(t : ℤ) + 1, 2 * (t : ℤ) + 1⟩ := ⟨by dsimp only; omega, ⟨((2 * t + 1) / 3 : ℕ), by dsimp only; omega⟩⟩
    refine ⟨_, hp, by rw [eis_norm_eq]; dsimp only [M]; push_cast; ring, eis_prim_of_bezout (c₁ := 2) (c₂ := -1) (by dsimp only; ring),
      fun hodd _ h => absurd (congrArg QuadraticAlgebra.im h) (by
        obtain ⟨k, hk⟩ : Even t := by obtain ⟨c, hc⟩ := hodd; exact ⟨t / 2, by omega⟩
        change ((2 * (t : ℤ) + 1 : ℤ) : ZMod 2) ≠ 0; rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 by decide]; ring_nf; decide),
      fun _ h13 _ => by rw [psi3_of_isPrimary hp, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only; omega⟩
  · have hp : isPrimary ⟨(t : ℤ), -((t : ℤ) + 1)⟩ := ⟨by dsimp only; omega, ⟨-((t + 1) / 3 : ℕ), by dsimp only; omega⟩⟩
    refine ⟨_, hp, by rw [eis_norm_eq]; dsimp only [M]; push_cast; ring, eis_prim_of_bezout (c₁ := -1) (c₂ := -1) (by dsimp only; ring),
      fun hodd _ h => absurd (congrArg QuadraticAlgebra.im h) (by
        obtain ⟨k, hk⟩ : Even t := by obtain ⟨c, hc⟩ := hodd; exact ⟨t / 2, by omega⟩
        change ((-((t : ℤ) + 1) : ℤ) : ZMod 2) ≠ 0; rw [hk]; push_cast; rw [show (k : ZMod 2) + k = (2 : ZMod 2) * k by ring, show (2 : ZMod 2) = 0 by decide]; ring_nf; decide),
      fun _ _ h25 => by rw [psi3_of_isPrimary hp, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only; omega⟩

private theorem psi3_prod_primeFactors {M : ℕ} {f : ℕ → CubicEis} {z : CubicEis}
    (hf : ∀ r ∈ M.primeFactors, isPrimary (f r))
    (hfeq : z = ∏ r ∈ M.primeFactors, f r ^ M.factorization r ∨
            z = -(∏ r ∈ M.primeFactors, f r ^ M.factorization r)) :
    psi3 z = ∑ r ∈ M.primeFactors, (M.factorization r : ZMod 3) * psi3 (f r) := by
  have hprod : ∀ s : Finset ℕ, (∀ r ∈ s, isThreePrimary (f r)) →
      isThreePrimary (∏ r ∈ s, f r ^ M.factorization r) ∧
      psi3 (∏ r ∈ s, f r ^ M.factorization r) = ∑ r ∈ s, (M.factorization r : ZMod 3) * psi3 (f r) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty, Finset.sum_empty]; exact ⟨⟨by decide, dvd_zero 3⟩, by unfold psi3; decide⟩
    | insert a s ha ih =>
      intro hs; obtain ⟨hsa, hpa⟩ := isThreePrimary_pow (hs a (Finset.mem_insert_self a s)) (M.factorization a)
      obtain ⟨hss, hps⟩ := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
      obtain ⟨hm3, hmp⟩ := isThreePrimary_mul hsa hss
      exact ⟨by rw [Finset.prod_insert ha]; exact hm3, by rw [Finset.prod_insert ha, hmp, hpa, hps, Finset.sum_insert ha]⟩
  obtain ⟨hP3, hPp⟩ := hprod M.primeFactors fun r hr => ⟨by have := (hf r hr).1; omega, (hf r hr).2⟩
  rcases hfeq with h | h
  · rw [h, hPp]
  · rw [h, ← hPp]; obtain ⟨-, ⟨m, hm⟩⟩ := hP3
    unfold psi3; simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, hm]
    rw [show -(3 * m) = 3 * (-m) by ring, Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), neg_mul_neg]

private theorem odd_sigma_prime_pow_even' {q : ℕ} (hq : q.Prime) (e : ℕ) : Odd (σ 1 (q ^ (2 * e))) := by
  induction e with
  | zero => rw [mul_zero, pow_zero, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton]; exact odd_one
  | succ e ih =>
    rw [sigma_one_apply_prime_pow hq, show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ← sigma_one_apply_prime_pow hq, add_assoc]
    refine ih.add_even ?_
    rw [show q ^ (2 * e + 1) + q ^ (2 * e + 2) = q ^ (2 * e) * (q * (q + 1)) by ring]
    exact Even.mul_left (Nat.even_mul_succ_self q) _

private theorem params_odd_and_sigma {n : ℕ} (P : OddPerfectParams n) : 0 < n ∧ Odd n ∧ σ 1 n = 2 * n := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hn_pos : 0 < n := by rw [P.hn_eq]; exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)
  have hσ : σ 1 n = 2 * n := by
    conv_lhs => rw [P.hn_eq]
    rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow P.α 2), P.hsigma_p, P.hsigma_m]
    (conv_rhs => rw [P.hn_eq]); ring
  have hodd_σm : Odd (σ 1 (P.m ^ 2)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm_pos.ne')]
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun q hq => ?_
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact odd_sigma_prime_pow_even' (Nat.prime_of_mem_primeFactors (Nat.support_factorization (P.m ^ 2) ▸ hq)) _
  rw [P.hsigma_m] at hodd_σm
  have hodd_s : Odd P.s := (Nat.odd_mul.mp (Nat.odd_mul.mp hodd_σm).1).2
  have hodd_u : Odd P.u := (Nat.odd_mul.mp (by rw [← sq]; exact (Nat.odd_mul.mp hodd_σm).2)).1
  have hodd_p : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hodd_v : Odd P.v := by
    by_contra hnv; obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnv
    have h0 : ((σ 1 (P.p ^ P.α) : ℕ) : ZMod 4) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 4).mpr ⟨2 * P.s * k ^ 2, by rw [P.hsigma_p, hk]; ring⟩
    rw [sigma_one_apply_prime_pow P.hp_prime, Nat.cast_sum] at h0
    have hp1 : (P.p : ZMod 4) = 1 := by
      have hdiv := congrArg (Nat.cast (R := ZMod 4)) (Nat.div_add_mod P.p 4)
      rw [P.hp4, Nat.cast_add, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul, zero_add, Nat.cast_one] at hdiv
      exact hdiv.symm
    simp_rw [Nat.cast_pow, hp1, one_pow] at h0
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    have h4α : 4 ∣ P.α + 1 := (ZMod.natCast_eq_zero_iff (P.α + 1) 4).mp h0; have := P.hα4; omega
  exact ⟨hn_pos, by rw [P.hn_eq]; exact hodd_p.pow.mul ((hodd_s.mul hodd_u).mul hodd_v).pow, hσ⟩

private theorem sigma_prime_pow_dvd_two_mul {n q : ℕ} (P : OddPerfectParams n) (hq : q ∈ n.primeFactors) :
    σ 1 (q ^ n.factorization q) ∣ 2 * n := by
  obtain ⟨hn_pos, -, hσ⟩ := params_odd_and_sigma P
  rw [← hσ, isMultiplicative_sigma.multiplicative_factorization _ hn_pos.ne']
  exact Finset.dvd_prod_of_mem _ (by rwa [Nat.support_factorization])

private theorem phi3_dvd_sigma_of_three_dvd {q a : ℕ} (hq : q.Prime) (h3 : 3 ∣ a + 1) :
    q ^ 2 + q + 1 ∣ σ 1 (q ^ a) := by
  obtain ⟨k, hk⟩ := h3; rw [sigma_one_apply_prime_pow hq, hk, mul_comm 3 k, sum_range_mul_eq q 3 k]
  exact ⟨∑ i ∈ Finset.range k, (q ^ 3) ^ i, by rw [mul_comm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring⟩

/-! ### Block 1 — `Φ₃` forced cubic nonresidues (`2` and `3`) and pure-cube obstruction -/

/-- **Forced cubic nonresidue `2` in `Φ₃(q)`** (mandatory guard `Odd q`): for odd `q ≡ 4, 7 [MOD 9]`,
`q² + q + 1` has a prime factor `r ≡ 1 [MOD 3]` with `3 ∤ v_r(q² + q + 1)`, `2` a cubic nonresidue
mod `r`, and `¬ IsQ1Prime r`. -/
theorem phi3_forced_cubic_nonresidue_two {q : ℕ} (hq_odd : Odd q) (hq9 : q % 9 = 4 ∨ q % 9 = 7) :
    ∃ r : ℕ, r.Prime ∧ r ∣ q ^ 2 + q + 1 ∧ r % 3 = 1 ∧
      ¬ 3 ∣ (q ^ 2 + q + 1).factorization r ∧ ¬ (∃ y : ZMod r, y ^ 3 = (2 : ZMod r)) ∧ ¬ IsQ1Prime r := by
  set t := q / 3; set M := 3 * t ^ 2 + 3 * t + 1
  have h3M : q ^ 2 + q + 1 = 3 * M := by dsimp only [M]; rw [show q = 3 * t + 1 by omega]; ring
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hM3 : ¬ 3 ∣ M := by dsimp only [M]; omega
  obtain ⟨z, hzp, hzn, hz_prim, hz_mod2, -⟩ := phi3_div3_primary_witness (q := q) (by omega)
  have hpfM : ∀ r : ℕ, r.Prime → r ∣ M → r % 3 = 1 := fun r hr hd =>
    (phi3_prime_factor_mod_three hr (by rw [h3M]; exact dvd_mul_of_dvd_right hd 3)).resolve_left fun h3 => hM3 (h3 ▸ hd)
  obtain ⟨f, hfspec, hfeq⟩ := threePrimary_factorization M z hM_pos ⟨by have := hzp.1; omega, hzp.2⟩ hzn hpfM hz_prim
  have hmod2_prod : modQ 2 z = ∏ r ∈ M.primeFactors, modQ 2 (f r) ^ M.factorization r := by
    have hneg1 : modQ 2 (-1) = 1 := by ext <;> decide
    rcases hfeq with h | h <;> rw [h]
    · rw [map_prod]; exact Finset.prod_congr rfl fun r _ => map_pow _ _ _
    · rw [show -(∏ r ∈ M.primeFactors, f r ^ M.factorization r) =
          (-1) * ∏ r ∈ M.primeFactors, f r ^ M.factorization r by ring, map_mul, hneg1, one_mul, map_prod]
      exact Finset.prod_congr rfl fun r _ => map_pow _ _ _
  obtain ⟨r, hrM, hne1⟩ : ∃ r ∈ M.primeFactors, modQ 2 (f r) ^ M.factorization r ≠ 1 := by
    by_contra hall; push Not at hall; exact hz_mod2 hq_odd hq9 (hmod2_prod.trans (Finset.prod_eq_one hall))
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hrM
  have hr_dvdM : r ∣ M := Nat.dvd_of_mem_primeFactors hrM; have hr3 : r % 3 = 1 := hpfM r hr hr_dvdM
  have hval_eq : (q ^ 2 + q + 1).factorization r = M.factorization r := by
    rw [h3M, Nat.factorization_mul (by decide) hM_pos.ne', add_apply,
      Nat.prime_three.factorization, Finsupp.single_eq_of_ne (by omega : r ≠ 3), zero_add]
  obtain ⟨hfr_p, hfr_n⟩ := hfspec r hrM
  have hinert := eisenstein_cubic_reciprocity_inert hr Nat.prime_two hr3 (by decide) hfr_n hfr_p
  rw [show (2 ^ 2 - 1) / 3 = 1 by decide, pow_one, Nat.cast_ofNat] at hinert
  have h20 : (2 : ZMod (f r).norm.toNat) ≠ 0 := by
    have hnr_eq : (f r).norm.toNat = r := by omega
    have : Fact (f r).norm.toNat.Prime := ⟨by rwa [hnr_eq]⟩
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 _).mp (by simpa only [Nat.cast_ofNat] using h0))
    have := hr.two_le; omega
  have hnd3 : ¬ 3 ∣ M.factorization r := fun ⟨c, hc⟩ =>
    hne1 (by rw [hc, pow_mul, hinert, ← map_pow, chiPi_cube h20, map_one, one_pow])
  have hno2 : ¬ (∃ y : ZMod r, y ^ 3 = (2 : ZMod r)) := fun h2 => by
    obtain ⟨m, hm⟩ := hfr_p.2
    have hev : Even m.natAbs := (gauss_cubic_criterion_two hr hr3 (primary_four_mul_eq' hfr_n hm)).1.mp h2
    have h2im : (2 : ℤ) ∣ (f r).im := by rw [hm]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (even_iff_two_dvd.mp hev)) 3
    have h2re : ¬ (2 : ℤ) ∣ (f r).re := fun ⟨a, ha⟩ => by
      obtain ⟨b, hb⟩ := h2im
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Int.natCast_dvd_natCast.mp ⟨2 * a ^ 2 - 2 * a * b + 2 * b ^ 2, by rw [← hfr_n, eis_norm_eq, ha, hb]; ring⟩); omega
    exact hne1 (by
      rw [(QuadraticAlgebra.ext
        ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) _ |>.resolve_left fun h0 =>
          h2re ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2im) : modQ 2 (f r) = 1), one_pow])
  have hnoQ1 : ¬ IsQ1Prime r := fun ⟨_, b, hb, hb5, hb3, hbr⟩ => by
    obtain ⟨c, hc⟩ := hb.odd_of_ne_two (by omega); have h3b : 3 ∣ b + 1 := by omega
    have hrep : 4 * r = (b - 1) ^ 2 + 27 * ((b + 1) / 3) ^ 2 := by
      obtain ⟨u, hu⟩ := h3b; rw [hu, Nat.mul_div_cancel_left _ (by decide)]; zify [show 1 ≤ b by omega]
      rw [← hbr]; push_cast; have huz : (b : ℤ) + 1 = 3 * u := by exact_mod_cast hu
      linear_combination 3 * ((b : ℤ) + 1 + 3 * u) * huz
    exact hno2 ((gauss_cubic_criterion_two hr hr3 hrep).1.mpr ⟨((b + 1) / 3) / 2, by omega⟩)
  exact ⟨r, hr, by rw [h3M]; exact dvd_mul_of_dvd_right hr_dvdM 3, hr3, by rwa [hval_eq], hno2, hnoQ1⟩

/-- **Forced cubic nonresidue `3` in `Φ₃(q)`**: for `3 < q` with `q % 9 ∈ {2, 5}` or
`q % 3 = 1 ∧ q % 27 ∉ {1, 13, 25}`, `q² + q + 1` has a prime factor `r ≡ 1 [MOD 3]` with
`3 ∤ v_r(q² + q + 1)` and `3` a cubic nonresidue mod `r`. -/
theorem phi3_forced_cubic_nonresidue_three {q : ℕ} (_hq3 : 3 < q)
    (hcong : q % 9 = 2 ∨ q % 9 = 5 ∨ (q % 3 = 1 ∧ q % 27 ≠ 1 ∧ q % 27 ≠ 13 ∧ q % 27 ≠ 25)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ q ^ 2 + q + 1 ∧ r % 3 = 1 ∧
      ¬ 3 ∣ (q ^ 2 + q + 1).factorization r ∧ ¬ (∃ y : ZMod r, y ^ 3 = (3 : ZMod r)) := by
  obtain ⟨M, z, hM_pos, hM_dvd, hM3, hval_eq, hz3, hzn, hz_prim, hpsi⟩ :
      ∃ (M : ℕ) (z : CubicEis), 0 < M ∧ M ∣ q ^ 2 + q + 1 ∧ ¬ 3 ∣ M ∧
        (∀ r : ℕ, r.Prime → r ∣ M → (q ^ 2 + q + 1).factorization r = M.factorization r) ∧
        isThreePrimary z ∧ z.norm = (M : ℤ) ∧
        (∀ r : ℕ, r.Prime → ¬ ∃ w : CubicEis, z = (r : CubicEis) * w) ∧ psi3 z ≠ 0 := by
    rcases (hcong.elim (fun h => Or.inl (Or.inl h)) (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) with
      h25 | ⟨h1, h27_1, h27_13, h27_25⟩
    · refine ⟨q ^ 2 + q + 1, ⟨1, (q : ℤ) + 1⟩, by positivity, dvd_rfl,
        fun hd => by have := (three_dvd_phi3_iff q).mp hd; omega, fun _ _ _ => rfl,
        ⟨by dsimp only; decide, ⟨((q + 1) / 3 : ℕ), by dsimp only; omega⟩⟩,
        by rw [eis_norm_eq]; push_cast; ring, eis_prim_of_bezout (c₁ := 1) (c₂ := 0) (by dsimp only; ring),
        by unfold psi3; dsimp only; rw [one_mul, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega⟩
    · set t := q / 3; set M := 3 * t ^ 2 + 3 * t + 1
      have h3M : q ^ 2 + q + 1 = 3 * M := by dsimp only [M]; rw [show q = 3 * t + 1 by omega]; ring
      have hM_pos : 0 < M := by dsimp only [M]; omega
      have hM3 : ¬ 3 ∣ M := by dsimp only [M]; omega
      obtain ⟨z, hzp, hzn, hz_prim, -, hpsi⟩ := phi3_div3_primary_witness h1
      exact ⟨M, z, hM_pos, ⟨3, by linarith⟩, hM3, fun r _ hd => by
        rw [h3M, Nat.factorization_mul (by decide) hM_pos.ne', add_apply, Nat.prime_three.factorization,
          Finsupp.single_eq_of_ne (by rintro rfl; exact hM3 hd), zero_add],
        ⟨by have := hzp.1; omega, hzp.2⟩, hzn, hz_prim, hpsi h27_1 h27_13 h27_25⟩
  have hpfM : ∀ r : ℕ, r.Prime → r ∣ M → r % 3 = 1 := fun r hr hd =>
    (phi3_prime_factor_mod_three hr (hd.trans hM_dvd)).resolve_left fun h3 => hM3 (h3 ▸ hd)
  obtain ⟨f, hfspec, hfeq⟩ := threePrimary_factorization M z hM_pos hz3 hzn hpfM hz_prim
  have hpsi_eq := psi3_prod_primeFactors (fun r hr => (hfspec r hr).1) hfeq
  obtain ⟨r, hrM, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpsi_eq ▸ hpsi)
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hrM
  have hr_dvdM : r ∣ M := Nat.dvd_of_mem_primeFactors hrM; have hr3 : r % 3 = 1 := hpfM r hr hr_dvdM
  have hnd3 : ¬ 3 ∣ M.factorization r := fun hd => hterm (by rw [(ZMod.natCast_eq_zero_iff _ 3).mpr hd, zero_mul])
  obtain ⟨hfr_p, hfr_n⟩ := hfspec r hrM; obtain ⟨m, hm⟩ := hfr_p.2
  have hnd3m : ¬ 3 ∣ m.natAbs := fun hd => hterm <| by
    rw [psi3_of_isPrimary hfr_p, hm, Int.mul_ediv_cancel_left _ (by decide),
      (ZMod.intCast_zmod_eq_zero_iff_dvd (-m) 3).mpr (dvd_neg.mpr (Int.natCast_dvd.mpr hd)), mul_zero]
  exact ⟨r, hr, hr_dvdM.trans hM_dvd, hr3, by rwa [hval_eq r hr hr_dvdM],
    fun h3 => hnd3m ((gauss_cubic_criterion_three hr hr3 (primary_four_mul_eq' hfr_n hm)).1.mp h3)⟩

/-- **Pure-cube obstruction for `Φ₃(q)`**: for odd `q`, `q² + q + 1 = z³ → q % 9 = 8` (when
`q % 3 = 2`), and `q² + q + 1 = 3 z³ → q % 27 = 1` (when `q % 3 = 1`). -/
theorem phi3_pure_cube_obstruction {q z : ℕ} (hq_odd : Odd q) :
    (q % 3 = 2 → q ^ 2 + q + 1 = z ^ 3 → q % 9 = 8) ∧
    (q % 3 = 1 → q ^ 2 + q + 1 = 3 * z ^ 3 → q % 27 = 1) := by
  refine ⟨fun hq3 heq => by_contra fun hne => ?_, fun hq3 heq => by_contra fun hne => ?_⟩
  · have hqgt : 3 < q := by obtain ⟨k, hk⟩ := hq_odd; omega
    obtain ⟨r, -, -, -, hnd3, -⟩ := phi3_forced_cubic_nonresidue_three hqgt (by omega)
    exact hnd3 (by rw [heq, Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_right 3 _)
  · by_cases hq1 : q = 1; · subst hq1; exact hne (by decide)
    have hqgt : 3 < q := by obtain ⟨k, hk⟩ := hq_odd; omega
    have h3dvd : ∀ r : ℕ, r % 3 = 1 → 3 ∣ (q ^ 2 + q + 1).factorization r := fun r hr3 => by
      have hz0 : z ≠ 0 := fun h0 => by rw [h0] at heq; omega
      rw [heq, Nat.factorization_mul (by decide) (pow_ne_zero 3 hz0), add_apply,
        Nat.prime_three.factorization, Finsupp.single_eq_of_ne (by omega : r ≠ 3), zero_add,
        Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_right 3 _
    have hq9 : q % 9 = 1 := by_contra fun h9 => by
      obtain ⟨r, -, -, hr3, hnd3, -, -⟩ := phi3_forced_cubic_nonresidue_two hq_odd (by omega)
      exact hnd3 (h3dvd r hr3)
    obtain ⟨r, -, -, hr3, hnd3, -⟩ := phi3_forced_cubic_nonresidue_three hqgt (Or.inr (Or.inr ⟨hq3, hne, by omega, by omega⟩))
    exact hnd3 (h3dvd r hr3)

/-! ### Block 2 — Cubic `σ`-digraph laws (`3`-out-neighborhood, disjointness, Williams orientation) -/

/-- **Cubic law for the `3`-out-neighborhood**: for prime `r ≡ 1 [MOD 3]` dividing `σ 1 (3 ^ (2 * e))`,
`3 ∤ 2e + 1 → r ≡ 1 [MOD 12] ∧ (∃ L₀ M₀, 4 r = L₀² + 243 M₀²) ∧ 61 ≤ r`, and conversely failure of
`4 r = L₀² + 243 M₀²` forces `3 ^ (r - 1).factorization 3 ∣ 2 * e + 1`. -/
theorem opn_sigma_three_out_neighborhood_cubic_law {r e : ℕ} (hr : r.Prime) (hr3 : r % 3 = 1)
    (hdvd : r ∣ σ 1 (3 ^ (2 * e))) :
    (¬ 3 ∣ 2 * e + 1 → r % 12 = 1 ∧ (∃ L₀ M₀ : ℕ, 4 * r = L₀ ^ 2 + 243 * M₀ ^ 2) ∧ 61 ≤ r) ∧
    ((¬ ∃ L₀ M₀ : ℕ, 4 * r = L₀ ^ 2 + 243 * M₀ ^ 2) → 3 ^ (r - 1).factorization 3 ∣ 2 * e + 1) := by
  have : Fact r.Prime := ⟨hr⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨π, hπp, hπn⟩ := prime_exists_primary_eisenstein hr hr3; obtain ⟨m, hm⟩ := hπp.2
  have hcrit := gauss_cubic_criterion_three hr hr3 (primary_four_mul_eq' hπn hm)
  have hiff3 : (∃ y : ZMod r, y ^ 3 = (3 : ZMod r)) ↔ ∃ L₀ M₀ : ℕ, 4 * r = L₀ ^ 2 + 243 * M₀ ^ 2 :=
    hcrit.1.trans hcrit.2
  refine ⟨fun hno3 => ?_, fun hno243 => ?_⟩
  · have hr4 : r % 4 = 1 := by
      rcases (by obtain ⟨k, hk⟩ := hr.odd_of_ne_two (by omega); omega : r % 4 = 1 ∨ r % 4 = 3) with h1 | h3
      · exact h1
      · exfalso
        have hleg := legendreSym_eq_one_of_dvd_sigma_even (r := r) Nat.prime_three (by omega) hdvd
        have hqr := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := r) (by decide) h3
        have h3r : legendreSym 3 (r : ℤ) = 1 := by
          rw [legendreSym.mod 3, show ((r : ℤ) % (3 : ℕ)) = 1 by omega]; exact legendreSym.at_one 3
        rw [h3r, hleg] at hqr; exact absurd hqr (by decide)
    have hcube : ∃ y : ZMod r, y ^ 3 = (3 : ZMod r) := by
      simpa only [pow_one, Nat.cast_ofNat] using
        (sigma_edge_ell_power_residue Nat.prime_three hr Nat.prime_three hdvd).2.2 hno3 1
    obtain ⟨L₀, M₀, hLM⟩ := hiff3.mp hcube
    have hM0 : 1 ≤ M₀ := by_contra fun h0 => by
      have hM0' : M₀ = 0 := by omega
      rw [hM0', zero_pow two_ne_zero, mul_zero, add_zero] at hLM
      obtain ⟨k, hk⟩ : 2 ∣ L₀ := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * r, by omega⟩
      exact hr.not_isSquare ⟨k, by rw [hk] at hLM; nlinarith⟩
    exact ⟨by omega, ⟨L₀, M₀, hLM⟩, by nlinarith⟩
  · have hv1 : 1 ≤ (r - 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (Nat.sub_ne_zero_of_lt hr.one_lt) (by omega)
    have hnr : ¬ ∃ y : ZMod r, y ^ (3 ^ 1) = (3 : ZMod r) := by
      simpa only [pow_one, Nat.cast_ofNat] using fun h => hno243 (hiff3.mp h)
    simpa only [Nat.sub_add_cancel hv1] using
      ell_nonresidue_forces_pow_dvd Nat.prime_three hr Nat.prime_three hdvd le_rfl hv1 hnr

/-- **Cubic disjointness from the `3`-out-neighborhood in an OPN**: under `3 ∣ n ∧ 3 ∤ v_3(n) + 1`,
every `q ∈ n.primeFactors` with `3 ∣ v_q(n) + 1` in the `psi3`-obstructed congruence classes
admits a prime divisor `r ∈ n.primeFactors` of `q² + q + 1` with `sigmaEdge n q r` and
`¬ sigmaEdge n 3 r`. -/
theorem opn_cubic_disjointness_three_out_neighborhood {n q : ℕ} (P : OddPerfectParams n)
    (_h3n : 3 ∣ n) (hno3 : ¬ 3 ∣ n.factorization 3 + 1)
    (hq : q ∈ n.primeFactors) (h3q : 3 ∣ n.factorization q + 1)
    (hcong : q % 9 = 2 ∨ q % 9 = 5 ∨ (q % 3 = 1 ∧ q % 27 ≠ 1 ∧ q % 27 ≠ 13 ∧ q % 27 ≠ 25)) :
    ∃ r ∈ n.primeFactors, sigmaEdge n q r ∧ r ∣ q ^ 2 + q + 1 ∧ ¬ sigmaEdge n 3 r := by
  obtain ⟨hn_pos, hodd, -⟩ := params_odd_and_sigma P
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq)
  have hq_gt3 : 3 < q := by
    have := hqp.two_le; obtain ⟨c, hc⟩ := hq_odd; rcases hcong with h | h | ⟨h, -⟩ <;> omega
  obtain ⟨r, hr, hr_phi3, hr3, -, hno3r⟩ := phi3_forced_cubic_nonresidue_three hq_gt3 hcong
  have hr_sigq : r ∣ σ 1 (q ^ n.factorization q) := hr_phi3.trans (phi3_dvd_sigma_of_three_dvd hqp h3q)
  have hr_n : r ∣ n :=
    (hr.dvd_mul.mp (hr_sigq.trans (sigma_prime_pow_dvd_two_mul P hq))).resolve_left fun h => by
      have := Nat.le_of_dvd (by decide) h; have := hr.two_le; omega
  have hrS : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_n, hn_pos.ne'⟩
  refine ⟨r, hrS, ⟨hq, hrS, hr_sigq⟩, hr_phi3, fun hedge3 => ?_⟩
  obtain ⟨e, he⟩ := even_val_of_ne_euler P Nat.prime_three (by have := P.hp4; omega)
  rw [← two_mul] at he
  have hdvd3 : r ∣ σ 1 (3 ^ (2 * e)) := by have h := hedge3.2.2; rwa [he] at h
  obtain ⟨-, ⟨L₀, M₀, hLM⟩, -⟩ := (opn_sigma_three_out_neighborhood_cubic_law hr hr3 hdvd3).1 (by rwa [← he])
  exact hno3r ((gauss_cubic_criterion_three hr hr3 (by rw [hLM]; ring : 4 * r = L₀ ^ 2 + 27 * (3 * M₀) ^ 2)).1.mpr ⟨M₀, rfl⟩)

/-- **Williams rational cubic orientation on `σ`-edges when `3 ∤ n`**: for every `σ`-edge `q → r`
between primes `q, r ≡ 1 [MOD 3]` with `4 q = L_q² + 27 M_q²` and `4 r = L_r² + 27 M_r²`,
`(L_r M_q - M_r L_q) / (L_r M_q + M_r L_q)` is a cube modulo `q`. -/
theorem opn_not_three_dvd_williams_orientation {n q r L_q M_q L_r M_r : ℕ}
    (P : OddPerfectParams n) (hnot3 : ¬ 3 ∣ n) (hedge : sigmaEdge n q r)
    (hq3 : q % 3 = 1) (hr3 : r % 3 = 1)
    (hrepq : 4 * q = L_q ^ 2 + 27 * M_q ^ 2) (hrepr : 4 * r = L_r ^ 2 + 27 * M_r ^ 2) :
    ∃ y : ZMod q, y ^ 3 * ((L_r * M_q + M_r * L_q : ℤ) : ZMod q) =
      ((L_r * M_q - M_r * L_q : ℤ) : ZMod q) := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hedge.1
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hedge.2.1
  have hqr : q ≠ r := fun h => by
    subst h
    have hpos := hq.factorization_pos_of_dvd (sigma_pos _ _ (pow_ne_zero _ hq.ne_zero)).ne' hedge.2.2
    rw [valuation_sigma_self_pow hq] at hpos; omega
  have hno3q : ¬ 3 ∣ n.factorization q + 1 := fun h3q => hnot3 <|
    (Nat.prime_three.dvd_mul.mp ((((three_dvd_phi3_iff q).mpr hq3).trans
      (phi3_dvd_sigma_of_three_dvd hq h3q)).trans (sigma_prime_pow_dvd_two_mul P hedge.1))).resolve_left (by decide)
  have hcube : ∃ y : ZMod r, y ^ 3 = (q : ZMod r) := by
    simpa only [pow_one] using (sigma_edge_ell_power_residue hq hr Nat.prime_three hedge.2.2).2.2 hno3q 1
  obtain ⟨y, hy⟩ := (williams_rational_cubic_reciprocity hr hq hqr.symm hr3 hq3 hrepr hrepq).mp hcube
  refine ⟨y, ?_⟩; push_cast; exact hy

/-! ### Block 3 — Descartes anti-spoof cubic reciprocity filter (`22021`, `q = 37, 43`, `61`) -/

/-- **Descartes anti-spoof cubic reciprocity filter**: certifies three distinct representations
`4 * 22021 = L² + 27 M²`, deduces `¬ Nat.Prime 22021` via `prime_four_mul_eq_sq_add_27_sq_unique`,
certifies `q = 37, 43` passing `3 * 4 ^ 3 ≡ Φ₃(q) [MOD 243]` yet killed by
`phi3_pure_cube_obstruction`, and links `61` (`4 * 61 = 1² + 243 * 1²`) and `¬ Nat.Perfect D`. -/
theorem descartesSpoof_cubic_reciprocity_filter :
    (4 * 22021 = 19 ^ 2 + 27 * 57 ^ 2 ∧ 4 * 22021 = 278 ^ 2 + 27 * 20 ^ 2 ∧
      4 * 22021 = 289 ^ 2 + 27 * 13 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
    ((37 ^ 2 + 37 + 1) % 243 = (3 * 4 ^ 3) % 243 ∧ ∀ z : ℕ, 37 ^ 2 + 37 + 1 ≠ 3 * z ^ 3) ∧
    ((43 ^ 2 + 43 + 1) % 243 = (3 * 4 ^ 3) % 243 ∧ ∀ z : ℕ, 43 ^ 2 + 43 + 1 ≠ 3 * z ^ 3) ∧
    (4 * 61 = 1 ^ 2 + 243 * 1 ^ 2 ∧ (∃ y : ZMod 61, y ^ 3 = (3 : ZMod 61)) ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun hp => by
      have := (prime_four_mul_eq_sq_add_27_sq_unique hp
        (by norm_num : 4 * 22021 = 19 ^ 2 + 27 * 57 ^ 2)
        (by norm_num : 4 * 22021 = 278 ^ 2 + 27 * 20 ^ 2)).1; omega⟩,
    ⟨by norm_num, fun z hz => by have := (phi3_pure_cube_obstruction (q := 37) (z := z) ⟨18, rfl⟩).2 (by decide) hz; omega⟩,
    ⟨by norm_num, fun z hz => by have := (phi3_pure_cube_obstruction (q := 43) (z := z) ⟨21, rfl⟩).2 (by decide) hz; omega⟩,
    ⟨by norm_num, ⟨4, by decide⟩, descartesSpoof_true_radical_eq_and_not_perfect.2⟩⟩

end Strategy.Proofs
