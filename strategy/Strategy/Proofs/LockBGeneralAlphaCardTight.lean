module

public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
import Strategy.Proofs.LockBDrisDeepClosure
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockCEoThreeFourTight

/-!
# General Lock B Cardinality Tightening (0-`Poly`, `EffectiveABCConjectureStmt K` Alone)

Tightens both general-`α` Lock B residual locks at `ε = 1 / 96` alone (`0 sorry`, `0 axiom`,
`0 native_decide`, `0 instance` [`IMP-06`], anti-`IMP-12`).
-/

public section
namespace Strategy.Proofs
open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Shared Private Helpers (`_lbgct`) -/

private theorem m_pos_lbgct {n : ℕ} (P : OddPerfectParams n) : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
private theorem sigma_sq_eq_phi3_lbgct {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
private theorem ten_lt_K_96_lbgct (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : (10 : ℝ) < K (1 / 96) := by
  simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)

private theorem odd_prime_of_mem_m_lbgct {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hqm : q ∈ P.m.primeFactors) : q.Prime ∧ Odd q ∧ 3 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqn : q ∣ n := by conv_rhs => rw [P.hn_eq]
                         exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide : 2 ≠ 0)) _
  have hqodd : Odd q := hqp.odd_of_ne_two fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ hqn))
  have := hqp.two_le; have ⟨t, ht⟩ := hqodd; exact ⟨hqp, hqodd, by omega⟩

private theorem pow_lt_K96_pow_lbgct (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {a b c d e m : ℕ} (ha : 1 ≤ a) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : (a : ℝ) ^ b < (10 : ℝ) ^ c) (h1 : m ≤ b * d) (h2 : c * d = e) : (a : ℝ) ^ m < K (1 / 96) ^ e := calc
  (a : ℝ) ^ m ≤ ((a : ℝ) ^ b) ^ d := by rw [← pow_mul]; exact pow_le_pow_right₀ (by exact_mod_cast ha) h1
  _ < ((10 : ℝ) ^ c) ^ d := pow_lt_pow_left₀ hab (by positivity) hd
  _ < K (1 / 96) ^ e := by rw [← pow_mul, h2]; exact pow_lt_pow_left₀ (ten_lt_K_96_lbgct K hABC) (by positivity) he

private theorem abc_96_pow_lbgct {A B K96 : ℝ} {m k : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A < K96 * B ^ (1 + 1 / 96 : ℝ)) (hm : m ≠ 0) (hmk : 97 * m = 96 * k) : A ^ m < K96 ^ m * B ^ k := by
  have hpow := pow_lt_pow_left₀ h hA hm
  rwa [mul_pow, ← Real.rpow_natCast (B ^ (1 + 1 / 96 : ℝ)) m, ← Real.rpow_mul hB,
    show (1 + 1 / 96 : ℝ) * (m : ℝ) = (k : ℝ) by have : (97 : ℝ) * m = 96 * k := (by exact_mod_cast hmk); linarith, Real.rpow_natCast] at hpow

private theorem n_lt_K_of_p_pow_lt_lbgct (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n D E T : ℕ} (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) (hD : 0 < D) (hDET : 3 * P.α * E ≤ T * D) (hpD : (P.p : ℝ) ^ D < K (1 / 96) ^ E) : (n : ℝ) < K (1 / 96) ^ T := by
  have hK1 : 1 < K (1 / 96) := (by linarith [ten_lt_K_96_lbgct K hABC]); have hα_pos : 0 < P.α := (by have := P.hα4; omega)
  have hn3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by exact_mod_cast (show n < P.p ^ (3 * P.α) from calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos P.α)
    _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring)
  exact lt_of_pow_lt_pow_left₀ D (by positivity) (calc (n : ℝ) ^ D < ((P.p : ℝ) ^ D) ^ (3 * P.α) := by rw [← pow_mul, mul_comm D, pow_mul]; exact pow_lt_pow_left₀ hn3α (Nat.cast_nonneg _) hD.ne'
    _ < (K (1 / 96) ^ E) ^ (3 * P.α) := pow_lt_pow_left₀ hpD (by positivity) (by omega)
    _ ≤ (K (1 / 96) ^ T) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm E]; exact pow_le_pow_right₀ hK1.le hDET)

private theorem sigma_dvd_pow_sub_one_div_four_lbgct {p t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (ht : 1 ≤ t) :
    4 ∣ p ^ t - 1 ∧ σ 1 (p ^ (t - 1)) ∣ (p ^ t - 1) / 4 := by
  have h1 := Nat.one_le_pow t p hp.one_le; have h4 : 4 ∣ p ^ t - 1 := (by have : p ^ t % 4 = 1 := (by rw [Nat.pow_mod, hp4, one_pow]; decide); omega)
  have hg := one_add_pred_mul_sigma_one_prime_pow hp (t - 1); rw [show t - 1 + 1 = t by omega] at hg
  refine ⟨h4, ⟨(p - 1) / 4, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩⟩
  rw [Nat.mul_div_cancel' h4]; have h4p : 4 * ((p - 1) / 4) = p - 1 := Nat.mul_div_cancel' (by omega)
  linarith [show p ^ t - 1 = (p - 1) * σ 1 (p ^ (t - 1)) by omega, congrArg (· * σ 1 (p ^ (t - 1))) h4p.symm]

private theorem sv2_half_split_lbgct {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2; P.s * P.v ^ 2 = σ 1 (P.p ^ (k - 1)) * ((P.p ^ k + 1) / 2) ∧ σ 1 (P.p ^ (k - 1)) ∣ (P.p ^ k - 1) / 4 := by
  intro k; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hk_eq : 2 * k = P.α + 1 := (by have := P.hα4; omega)
  have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := (by obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega)
  have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α; have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1); rw [show k - 1 + 1 = k by omega] at hg2
  have hσ_split : 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.p - 1)
    have hpow : (P.p : ℤ) ^ (P.α + 1) = (P.p : ℤ) ^ k * (P.p : ℤ) ^ k := (by rw [← pow_add, show k + k = P.α + 1 by omega])
    rw [show 2 * (P.s * P.v ^ 2) = 2 * P.s * P.v ^ 2 by ring, ← P.hsigma_p]; zify [show 1 ≤ P.p by omega] at hg1 hg2 ⊢
    linear_combination hg1 - hg2 * ((P.p : ℤ) ^ k + 1) + hpow
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith [hσ_split, congrArg (σ 1 (P.p ^ (k - 1)) * ·) h2pk.symm]), (sigma_dvd_pow_sub_one_div_four_lbgct P.hp_prime P.hp4 (by omega)).2⟩

private theorem sv2_four_split_lbgct {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
    let r := (P.α + 1) / 6; let Q := P.p ^ r; P.s * P.v ^ 2 = σ 1 (P.p ^ (r - 1)) * ((Q + 1) / 2) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := by
  intro r Q; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega)
  have hr1 : 1 ≤ r := (by have := P.hα4; rcases hk3 with ⟨t, ht⟩; dsimp only [r]; omega); have hQ5 : 5 ≤ Q := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
  have h2Q1 : 2 * ((Q + 1) / 2) = Q + 1 := (by obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := r); omega)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (P.p - 1))
  have hg1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α; have hg2 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1); rw [show r - 1 + 1 = r by omega] at hg2
  have hpow6 : P.p ^ (P.α + 1) = Q ^ 6 := (by dsimp only [Q]; rw [← pow_mul]; congr 1; have := P.hα4; rcases hk3 with ⟨t, ht⟩; dsimp only [r]; omega)
  rw [show 2 * (P.p - 1) * (P.s * P.v ^ 2) = Q ^ 6 - 1 by rw [← hpow6, show 2 * (P.p - 1) * (P.s * P.v ^ 2) = (P.p - 1) * σ 1 (P.p ^ P.α) by rw [P.hsigma_p]; ring]; exact Nat.eq_sub_of_add_eq (by linarith [hg1])]
  have hQle : Q ≤ Q ^ 2 := (by nlinarith); have h1p : 1 ≤ P.p := (by omega); have h1Q6 : 1 ≤ Q ^ 6 := pow_pos (by omega : 0 < Q) 6
  have hQ1Z : ((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ) = (Q : ℤ) - 1 := (by dsimp only [Q]; zify [h1p] at hg2 ⊢; linarith)
  have h2Q1Z : 2 * (((Q + 1) / 2 : ℕ) : ℤ) = (Q : ℤ) + 1 := (by exact_mod_cast h2Q1); zify [hQle, h1p, h1Q6]
  calc (Q : ℤ) ^ 6 - 1 = ((Q : ℤ) - 1) * ((Q : ℤ) + 1) * ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by ring
    _ = (((P.p : ℤ) - 1) * (σ 1 (P.p ^ (r - 1)) : ℤ)) * (2 * (((Q + 1) / 2 : ℕ) : ℤ)) * ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1) := by rw [← hQ1Z, ← h2Q1Z]
    _ = 2 * ((P.p : ℤ) - 1) * ((σ 1 (P.p ^ (r - 1)) : ℤ) * (((Q + 1) / 2 : ℕ) : ℤ) * ((Q : ℤ) ^ 2 - (Q : ℤ) + 1) * ((Q : ℤ) ^ 2 + (Q : ℤ) + 1)) := by ring

private theorem prod_pow_dvd_lbgct {M : ℕ} (T : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) : (∏ q ∈ T, q ^ f q) ∣ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (Nat.Coprime.prod_right fun q hq ↦ ((Nat.coprime_primes (hpr a (Finset.mem_insert_self a s)) (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)).pow _ _).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s)) (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)) fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

private theorem euler_partition_and_B_bound_lbgct (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n T : ℕ} (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) (hn_ge : K (1 / 96) ^ T ≤ (n : ℝ)) :
    let S_sv1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v); let S_u1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ ¬ (q ∣ P.s * P.v))
    let S_ge2 := (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q); let B := 2 * eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2
    S_sv1.card + S_u1.card + S_ge2.card = (eulerPreimages P).card ∧ eulerPreimagesValSum P S_sv1 + eulerPreimagesValSum P S_u1 + eulerPreimagesValSum P S_ge2 = P.α ∧ T * (97 * B) < (4 * T + 1152) * P.α + 392 * T := by
  classical
  intro S_sv1 S_u1 S_ge2 B
  have hm_pos := m_pos_lbgct P; have hα1 : 1 ≤ P.α := (by have := P.hα4; omega)
  have hd_1u : Disjoint S_sv1 S_u1 := Finset.disjoint_left.mpr fun q h1 h2 ↦ (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hd_12 : Disjoint S_sv1 S_ge2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ (by have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega)
  have hd_u2 : Disjoint S_u1 S_ge2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ (by have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega)
  have hpart : S_sv1 ∪ (S_u1 ∪ S_ge2) = eulerPreimages P := by
    ext q; simp only [S_sv1, S_u1, S_ge2, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hq ↦ ?_⟩
    have hqm := (Finset.mem_filter.mp hq).1; have he1 := ((Nat.prime_of_mem_primeFactors hqm).dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    by_cases h2 : 2 ≤ P.m.factorization q
    · exact Or.inr (Or.inr ⟨hq, h2⟩)
    · by_cases hsv : q ∣ P.s * P.v <;> [exact Or.inl ⟨hq, by omega, hsv⟩; exact Or.inr (Or.inl ⟨hq, by omega, hsv⟩)]
  set W := P.u * Nat.gcd P.s P.v * (P.v / radical P.v); have hrad_m := radical_dvd_self hm_pos.ne'; have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkm_pos := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2; have hkv_pos := Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2; have hg_pos := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hW_lt : W < 2 * eulerVsq P := by
    have hp_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := (by rw [← P.hsigma_p, sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]; have := Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr hα1⟩; omega)
    have hu_lt : P.u < 2 * P.v := Nat.lt_of_mul_lt_mul_left (a := P.s * P.v) (by rw [show (P.s * P.v) * P.u = P.m by dsimp only [OddPerfectParams.m]; ring, show (P.s * P.v) * (2 * P.v) = 2 * P.s * P.v ^ 2 by ring]; exact lt_trans hm_lt hp_lt)
    unfold eulerVsq; exact (show 2 * (P.v * Nat.gcd P.s P.v * (P.v / radical P.v)) = (2 * P.v) * Nat.gcd P.s P.v * (P.v / radical P.v) by ring) ▸ Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hu_lt hg_pos) hkv_pos
  have hprod_le_W : (∏ q ∈ S_u1, q) * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ≤ W := by
    let f : ℕ → ℕ := fun q ↦ if q ∈ S_u1 then 1 else P.m.factorization q - 1
    rw [Finset.prod_congr rfl fun q hq ↦ (by simp only [f, hq, ↓reduceIte, pow_one] : q = q ^ f q), Finset.prod_congr rfl fun q hq ↦ (by simp only [f, Finset.disjoint_right.mp hd_u2 hq, ↓reduceIte] : q ^ (P.m.factorization q - 1) = q ^ f q), ← Finset.prod_union hd_u2]
    refine Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos P.hu_pos hg_pos) hkv_pos) (prod_pow_dvd_lbgct (S_u1 ∪ S_ge2) f
      (fun q hq ↦ (Finset.mem_union.mp hq).elim (fun h ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) (fun h ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1))
      fun q hq ↦ (Finset.mem_union.mp hq).elim
        (fun h ↦ by simp only [f, h, ↓reduceIte, pow_one]; have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
                    exact dvd_trans (((Nat.prime_of_mem_primeFactors hqm).dvd_mul.mp ((show P.m = (P.s * P.v) * P.u by dsimp only [OddPerfectParams.m]; ring) ▸ Nat.dvd_of_mem_primeFactors hqm)).resolve_left (Finset.mem_filter.mp h).2.2) ⟨Nat.gcd P.s P.v * (P.v / radical P.v), by dsimp only [W]; ring⟩)
        (fun h ↦ by simp only [f, Finset.disjoint_right.mp hd_u2 h, ↓reduceIte]; have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
                    have hrf : (radical P.m).factorization q = 1 := (by unfold radical; rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero, Finset.sum_congr rfl fun r hr ↦ by rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply], Finset.sum_ite_eq]; simp only [hqm, ↓reduceIte])
                    have hfac : (radical P.m).factorization q + (P.m / radical P.m).factorization q = P.m.factorization q := (by rw [← add_apply, ← Nat.factorization_mul hrad_m.2.ne' hkm_pos.ne', Nat.mul_div_cancel' hrad_m.1])
                    exact dvd_trans ((Nat.prime_of_mem_primeFactors hqm).pow_dvd_iff_le_factorization hkm_pos.ne' |>.mpr (by omega)) (radical_quotient_m_dvd_u_gcd_Kv P).1))
  have hSu1_sub : S_u1 ⊆ P.m.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _); have hSge2_sub : S_ge2 ⊆ P.m.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hm_u : P.p ^ (2 * eulerPreimagesValSum P S_u1) < 4 * (∏ q ∈ S_u1, q) ^ 4 := by
    have h1 := (eulerPreimages_product_miracle_pure_nat P S_u1 hSu1_sub).2; rw [Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.1, pow_one]] at h1
    have h2 := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0); rw [← pow_mul, mul_comm _ 2, mul_pow, ← pow_mul] at h2; simpa using h2
  have hm_2 : P.p ^ eulerPreimagesValSum P S_ge2 < 2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4 :=
    lt_of_lt_of_le (eulerPreimages_product_miracle_pure_nat P S_ge2 hSge2_sub).2 (Nat.mul_le_mul_left 2 (by rw [← Finset.prod_pow, ← Finset.prod_pow]; refine Finset.prod_le_prod fun q hq ↦ ?_; rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hSge2_sub hq)).pos (by have := (Finset.mem_filter.mp hq).2; omega)))
  have hpB : P.p ^ B < (4 * eulerVsq P) ^ 4 := calc
    P.p ^ B < (4 * (∏ q ∈ S_u1, q) ^ 4) * (2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4) := by rw [pow_add]; exact Nat.mul_lt_mul'' hm_u hm_2
    _ < 8 * (2 * eulerVsq P) ^ 4 := by rw [show (4 * (∏ q ∈ S_u1, q) ^ 4) * (2 * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1)) ^ 4) = 8 * ((∏ q ∈ S_u1, q) * (∏ q ∈ S_ge2, q ^ (P.m.factorization q - 1))) ^ 4 by ring]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (lt_of_le_of_lt hprod_le_W hW_lt) (by decide)) (by decide)
    _ ≤ (4 * eulerVsq P) ^ 4 := by ring_nf; omega
  refine ⟨by have h := congrArg Finset.card hpart; rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_1u, hd_12⟩), Finset.card_union_of_disjoint hd_u2] at h; omega,
    by unfold eulerPreimagesValSum; rw [← (eulerPreimages_sum_factorization_and_card_bounds P).1, ← hpart, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd_1u, hd_12⟩), Finset.sum_union hd_u2]; ring, ?_⟩
  by_contra hge; push Not at hge; have h97_gt : 4 * P.α + 392 < 97 * B := (by nlinarith only [hge, hα1])
  have hp97 : (P.p : ℝ) ^ (97 * B) < K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := calc
    (P.p : ℝ) ^ (97 * B) = ((P.p : ℝ) ^ B) ^ 97 := by rw [← pow_mul, mul_comm]
    _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ 97 := pow_lt_pow_left₀ (by exact_mod_cast hpB) (by positivity) (by decide)
    _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm 4 97]
    _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (96 + P.α + 2)) ^ 4 := pow_lt_pow_left₀ (by simpa only [Nat.cast_ofNat] using euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide)) (by positivity) (by decide)
    _ = K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  exact not_lt_of_ge hn_ge (n_lt_K_of_p_pow_lt_lbgct K hABC P hm_lt (D := 97 * B - (4 * P.α + 392)) (E := 384) (by omega)
    (by zify [h97_gt.le] at hge ⊢; nlinarith only [hge]) (lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (4 * P.α + 392)) (by rwa [← pow_add, Nat.sub_add_cancel h97_gt.le]) (by positivity)))

/-! ### Block 1 — Pure-`ℕ` Half-Factor Root-Pair Valuation Cap -/

private theorem half_factor_pair_pow_lt_lbgct {p k a q₁ q₂ c : ℕ} {sgn : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha1 : 1 ≤ a) (ha_le : a ≤ k)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₁3 : 3 ≤ q₁) (hlt : q₁ < q₂) (hd₁ : p ^ a ∣ q₁ ^ 2 + q₁ + 1) (hd₂ : p ^ a ∣ q₂ ^ 2 + q₂ + 1)
    (hc_even : 2 ∣ c) (hc_ge : 2 ≤ c) (hsgn : sgn = 1 ∨ (sgn = -1 ∧ 4 ≤ c)) (hceq : (c : ℤ) * (q₁ : ℤ) * (q₂ : ℤ) = (p : ℤ) ^ k + sgn) : 2 * a ≤ k - 1 := by
  set pa : ℕ := p ^ a; have hpa5 : 5 ≤ pa := le_trans hp5 (Nat.le_self_pow (by omega) p); have hpa_odd : Odd pa := (hp.odd_of_ne_two (by omega)).pow; have hpa_pk : pa ∣ p ^ k := pow_dvd_pow p ha_le
  have hdiff_dvd : pa ∣ (q₂ - q₁) * (q₁ + q₂ + 1) := (show (q₂ - q₁) * (q₁ + q₂ + 1) = (q₂ ^ 2 + q₂ + 1) - (q₁ ^ 2 + q₁ + 1) by zify [hlt.le, show q₁ ^ 2 + q₁ + 1 ≤ q₂ ^ 2 + q₂ + 1 by nlinarith]; ring) ▸ Nat.dvd_sub hd₂ hd₁
  have hnot_both : ¬ (p ∣ q₂ - q₁ ∧ p ∣ q₁ + q₂ + 1) := fun ⟨h1, h2⟩ ↦ by
    have h2q1 : p ∣ 2 * q₁ + 1 := (show (q₁ + q₂ + 1) - (q₂ - q₁) = 2 * q₁ + 1 by omega) ▸ Nat.dvd_sub h2 h1
    have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right (dvd_pow h2q1 (by decide : 2 ≠ 0))).mp ((show 4 * (q₁ ^ 2 + q₁ + 1) = (2 * q₁ + 1) ^ 2 + 3 by ring) ▸ dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self p (by omega)) hd₁) 4)); omega
  have hroot : pa ∣ q₂ - q₁ ∨ pa ∣ q₁ + q₂ + 1 := if h1 : p ∣ q₂ - q₁ then Or.inl (((hp.coprime_iff_not_dvd.mpr fun h2 ↦ hnot_both ⟨h1, h2⟩).pow_left a).dvd_of_dvd_mul_right hdiff_dvd) else Or.inr (((hp.coprime_iff_not_dvd.mpr h1).pow_left a).dvd_of_dvd_mul_left hdiff_dvd)
  have hpk_lt : pa * pa < p ^ k := by
    rcases hroot with hsame | hopp
    · have hq2_ge : q₁ + 2 * pa ≤ q₂ := (by have h2d : 2 ∣ q₂ - q₁ := (by obtain ⟨a1, rfl⟩ := hq₁_odd; obtain ⟨a2, rfl⟩ := hq₂_odd; omega)
                                            have := Nat.le_of_dvd (by omega) (((Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hpa_odd) (even_iff_two_dvd.mpr h))).mul_dvd_of_dvd_of_dvd h2d hsame); omega)
      have hdvdZ : (pa : ℤ) ∣ (c : ℤ) - sgn * (q₁ : ℤ) := by
        rw [show (c : ℤ) - sgn * (q₁ : ℤ) = (q₁ : ℤ) * (p : ℤ) ^ k - (c : ℤ) * (q₁ : ℤ) ^ 2 * ((q₂ - q₁ : ℕ) : ℤ) - (c : ℤ) * ((q₁ : ℤ) - 1) * ((q₁ ^ 2 + q₁ + 1 : ℕ) : ℤ) by zify [hlt.le]; linear_combination (q₁ : ℤ) * hceq]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hpa_pk) _) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hsame) _)) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd₁) _)
      rcases hsgn with rfl | ⟨rfl, hc4⟩
      · have hc_eqN : c * (q₁ * q₂) = p ^ k + 1 := (by exact_mod_cast (show (c : ℤ) * ((q₁ : ℤ) * (q₂ : ℤ)) = (p : ℤ) ^ k + 1 by linear_combination hceq))
        rcases lt_or_gt_of_ne (show c ≠ q₁ by obtain ⟨t, rfl⟩ := hq₁_odd; obtain ⟨u, rfl⟩ := hc_even; omega) with hltc | hgtc
        · have hge : pa + c ≤ q₁ := (by have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (pa : ℤ) ∣ ((q₁ - c : ℕ) : ℤ) by zify [hltc.le]; simpa only [neg_sub, one_mul] using dvd_neg.mpr hdvdZ)); omega)
          nlinarith only [Nat.mul_le_mul hc_ge (Nat.mul_le_mul (show pa + 2 ≤ q₁ by omega) (show 3 * pa + 2 ≤ q₂ by omega)), hc_eqN, hpa5]
        · have hge : pa + q₁ ≤ c := (by have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (pa : ℤ) ∣ ((c - q₁ : ℕ) : ℤ) by zify [hgtc.le]; simpa only [one_mul] using hdvdZ)); omega)
          nlinarith only [Nat.mul_le_mul (show pa + 3 ≤ c by omega) (Nat.mul_le_mul hq₁3 (show 2 * pa + 3 ≤ q₂ by omega)), hc_eqN, hpa5]
      · have hc_eqN : c * q₁ * q₂ + 1 = p ^ k := (by exact_mod_cast (show (c : ℤ) * (q₁ : ℤ) * (q₂ : ℤ) + 1 = (p : ℤ) ^ k by linarith))
        have hsum : pa ≤ c + q₁ := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (pa : ℤ) ∣ ((c + q₁ : ℕ) : ℤ) by push_cast; simpa only [neg_one_mul, sub_neg_eq_add] using hdvdZ))
        nlinarith only [Nat.mul_le_mul (show pa + 1 ≤ c * q₁ by nlinarith only [hc4, hq₁3, hsum]) (show 2 * pa + 3 ≤ q₂ by omega), hc_eqN, hpa5]
    · have hdvdZ : (pa : ℤ) ∣ (c : ℤ) - sgn := by
        rw [show (c : ℤ) - sgn = (p : ℤ) ^ k - (c : ℤ) * (q₁ : ℤ) * ((q₁ + q₂ + 1 : ℕ) : ℤ) + (c : ℤ) * ((q₁ ^ 2 + q₁ + 1 : ℕ) : ℤ) by push_cast; linear_combination hceq]
        exact dvd_add (dvd_sub (by exact_mod_cast hpa_pk) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hopp) _)) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd₁) _)
      have hc_pa : pa - 1 ≤ c := by
        rcases hsgn with rfl | ⟨rfl, _⟩
        · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (pa : ℤ) ∣ ((c - 1 : ℕ) : ℤ) by zify [show 1 ≤ c by omega]; exact hdvdZ)); omega
        · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (show (pa : ℤ) ∣ ((c + 1 : ℕ) : ℤ) by push_cast; simpa only [sub_neg_eq_add] using hdvdZ)); omega
      have h1Z : (((pa - 1) * (3 * pa) : ℕ) : ℤ) ≤ ((c * (q₁ * (2 * q₂)) : ℕ) : ℤ) := (by exact_mod_cast Nat.mul_le_mul hc_pa (Nat.mul_le_mul hq₁3 (show pa ≤ 2 * q₂ by have := Nat.le_of_dvd (by omega) hopp; omega)))
      have h2 : (c : ℤ) * ((q₁ : ℤ) * (2 * (q₂ : ℤ))) = 2 * ((p : ℤ) ^ k + sgn) := (by linear_combination 2 * hceq)
      have h3 : (2 : ℤ) * ((pa : ℤ) * (pa : ℤ) + 1) < ((pa - 1 : ℕ) : ℤ) * (3 * (pa : ℤ)) := (by zify [show 1 ≤ pa by omega]; nlinarith only [hpa5])
      push_cast at h1Z; rcases hsgn with rfl | ⟨rfl, _⟩ <;> exact_mod_cast (show ((pa * pa : ℕ) : ℤ) < ((p ^ k : ℕ) : ℤ) by push_cast; linarith)
  have h2a_lt : 2 * a < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rwa [show 2 * a = a + a by omega, pow_add]); omega

/-- **Block 1 (Pure `ℕ` Half-Factor Root-Pair Theorem)**: On each half-factor `σ 1 (P.p ^ (k - 1))` and `(P.p ^ k + 1) / 2`
(`k = (P.α + 1) / 2`), distinct primes in `eulerPreimagesSqfreeS P` satisfy `4 * min v₁ v₂ ≤ P.α - 1`, giving `≤ 1` per half-factor (`≤ 2` total). -/
theorem lock_b_half_factor_pair_val_cap_pure_nat {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    (∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
      ((q₁ ∣ σ 1 (P.p ^ (k - 1)) ∧ q₂ ∣ σ 1 (P.p ^ (k - 1))) ∨ (q₁ ∣ (P.p ^ k + 1) / 2 ∧ q₂ ∣ (P.p ^ k + 1) / 2)) →
      4 * min ((σ 1 (q₁ ^ 2)).factorization P.p) ((σ 1 (q₂ ^ 2)).factorization P.p) ≤ P.α - 1) ∧
    ((eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1)) ∧ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p)).card ≤ 1 ∧
    ((eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2 ∧ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p)).card ≤ 1 ∧
    ((eulerPreimagesSqfreeS P).filter (fun q ↦ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p)).card ≤ 2 := by
  classical
  intro k; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hk_eq : 2 * k = P.α + 1 := (by have := P.hα4; omega)
  have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := (by obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega)
  have hpair : ∀ q₁ ∈ eulerPreimagesSqfreeS P, ∀ q₂ ∈ eulerPreimagesSqfreeS P, q₁ ≠ q₂ →
      ((q₁ ∣ σ 1 (P.p ^ (k - 1)) ∧ q₂ ∣ σ 1 (P.p ^ (k - 1))) ∨ (q₁ ∣ (P.p ^ k + 1) / 2 ∧ q₂ ∣ (P.p ^ k + 1) / 2)) →
      4 * min ((σ 1 (q₁ ^ 2)).factorization P.p) ((σ 1 (q₂ ^ 2)).factorization P.p) ≤ P.α - 1 := fun q₁ hq₁ q₂ hq₂ hne hsame ↦ by
    obtain ⟨hq₁p, hq₁o, hq₁3⟩ := odd_prime_of_mem_m_lbgct hodd P (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1
    obtain ⟨hq₂p, hq₂o, hq₂3⟩ := odd_prime_of_mem_m_lbgct hodd P (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1
    set a := min ((σ 1 (q₁ ^ 2)).factorization P.p) ((σ 1 (q₂ ^ 2)).factorization P.p)
    by_cases ha0 : a = 0
    · rw [ha0]; omega
    · set a₀ := min a k; have hcop := (Nat.coprime_primes hq₁p hq₂p).mpr hne
      have hd₁ : P.p ^ a₀ ∣ q₁ ^ 2 + q₁ + 1 := dvd_trans (pow_dvd_pow P.p (le_trans (min_le_left _ _) (min_le_left _ _))) (sigma_sq_eq_phi3_lbgct hq₁p ▸ Nat.ordProj_dvd _ P.p)
      have hd₂ : P.p ^ a₀ ∣ q₂ ^ 2 + q₂ + 1 := dvd_trans (pow_dvd_pow P.p (le_trans (min_le_left _ _) (min_le_right _ _))) (sigma_sq_eq_phi3_lbgct hq₂p ▸ Nat.ordProj_dvd _ P.p)
      have haux : ∀ (u v : ℕ), Odd u → Odd v → 3 ≤ u → u < v → P.p ^ a₀ ∣ u ^ 2 + u + 1 → P.p ^ a₀ ∣ v ^ 2 + v + 1 →
          (u * v ∣ σ 1 (P.p ^ (k - 1)) ∨ u * v ∣ (P.p ^ k + 1) / 2) → 2 * a₀ ≤ k - 1 := fun u v huo hvo hu3 huv hdu hdv hdiv ↦ by
        rcases hdiv with ⟨M, hM⟩ | ⟨M, hM⟩
        · have hg := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1); rw [show k - 1 + 1 = k by omega, hM] at hg; have hpk5 : 5 ≤ P.p ^ k := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
          have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero, mul_zero, add_zero] at hg; omega); have h4M : 4 ≤ (P.p - 1) * M := le_trans (by omega : 4 ≤ P.p - 1) (Nat.le_mul_of_pos_right _ hM1)
          have hZ : (((P.p - 1) * M : ℕ) : ℤ) * (u : ℤ) * (v : ℤ) + 1 = (P.p : ℤ) ^ k := (by exact_mod_cast (show ((P.p - 1) * M) * u * v + 1 = P.p ^ k by linarith))
          exact half_factor_pair_pow_lt_lbgct P.hp_prime hp5 (by omega) (min_le_right _ _) huo hvo hu3 huv hdu hdv (dvd_mul_of_dvd_left (by have := P.hp4; omega : 2 ∣ P.p - 1) M) (by omega) (Or.inr ⟨rfl, h4M⟩) (by linarith)
        · have h2M : 2 * M * u * v = P.p ^ k + 1 := (by rw [show 2 * M * u * v = 2 * (u * v * M) by ring, ← hM, h2pk]); have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero, zero_mul, zero_mul] at h2M; omega)
          exact half_factor_pair_pow_lt_lbgct P.hp_prime hp5 (by omega) (min_le_right _ _) huo hvo hu3 huv hdu hdv ⟨M, rfl⟩ (by omega) (Or.inl rfl) (by exact_mod_cast h2M)
      have h2a₀ : 2 * a₀ ≤ k - 1 := (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ haux q₁ q₂ hq₁o hq₂o hq₁3 hlt hd₁ hd₂ (hsame.elim (fun ⟨h1, h2⟩ ↦ Or.inl (hcop.mul_dvd_of_dvd_of_dvd h1 h2)) (fun ⟨h1, h2⟩ ↦ Or.inr (hcop.mul_dvd_of_dvd_of_dvd h1 h2))))
        (fun hgt ↦ haux q₂ q₁ hq₂o hq₁o hq₂3 hgt hd₂ hd₁ (hsame.elim (fun ⟨h1, h2⟩ ↦ Or.inl (hcop.symm.mul_dvd_of_dvd_of_dvd h2 h1)) (fun ⟨h1, h2⟩ ↦ Or.inr (hcop.symm.mul_dvd_of_dvd_of_dvd h2 h1))))
      have : a = a₀ := (by dsimp only [a₀]; omega); omega
  set TA := (eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1)) ∧ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p); set TB := (eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2 ∧ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p)
  have hcard1 : ∀ D, (∀ q₁ q₂, q₁ ∣ D ∧ q₂ ∣ D → (q₁ ∣ σ 1 (P.p ^ (k - 1)) ∧ q₂ ∣ σ 1 (P.p ^ (k - 1))) ∨ (q₁ ∣ (P.p ^ k + 1) / 2 ∧ q₂ ∣ (P.p ^ k + 1) / 2)) → ((eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ D ∧ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p)).card ≤ 1 := fun D hD ↦ by
    by_contra hgt; obtain ⟨q₁, h1, q₂, h2, hne⟩ := Finset.one_lt_card.mp (show 1 < ((eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ D ∧ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p)).card by omega)
    have := hpair q₁ (Finset.mem_filter.mp h1).1 q₂ (Finset.mem_filter.mp h2).1 hne (hD q₁ q₂ ⟨(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1⟩); have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hTA : TA.card ≤ 1 := hcard1 _ fun _ _ h ↦ Or.inl h; have hTB : TB.card ≤ 1 := hcard1 _ fun _ _ h ↦ Or.inr h
  have hsub : (eulerPreimagesSqfreeS P).filter (fun q ↦ k + 1 ≤ 2 * (σ 1 (q ^ 2)).factorization P.p) ⊆ TA ∪ TB := fun q hq ↦ by
    have hqS := (Finset.mem_filter.mp hq).1; have hkv := (Finset.mem_filter.mp hq).2
    exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hqS).1).1).dvd_mul.mp ((sv2_half_split_lbgct P hα5).1 ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hqS).2.1 (P.v ^ 2))).elim
      (fun hA ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, hA, hkv⟩)) (fun hB ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, hB, hkv⟩))
  exact ⟨hpair, hTA, hTB, le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le TA TB) (by omega))⟩

/-! ### Block 2 — `ResLockBAlphaGe17`: Vieta Halving at `1 / 96` & `4 → 7 ≤ |S_p|` -/

/-- **Block 2 (FIX 1: Vieta Valuation-Cap Halving Directly at `ε = 1 / 96`)**:
Re-proves `1 + c * u ^ 2 = Q` at `ε = 1 / 96` alone (`(P.p : ℝ) ^ (95 * r - 194) < K (1 / 96) ^ 252`). -/
theorem lock_b_general_alpha_vieta_val_cap_halving_96 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {a b R S n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hB : ResLockBAlphaGe17 a b R S n P) :
    let r := (P.α + 1) / 6; let Q := P.p ^ r
    ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v →
      (q ∣ Q ^ 2 + Q + 1 → (q ^ 2 + q + 1).factorization P.p ≤ r) ∧
      (q ∣ Q ^ 2 - Q + 1 → (q ^ 2 + q + 1).factorization P.p ≤ r - 1 ∨ (P.p : ℝ) ^ (95 * r - 194) < K (1 / 96) ^ 252) := by
  intro r Q q hq he1 hq_sv
  have hr3 : 3 ≤ r := (by have := hB.hα17; have := hB.hk3; have := P.hα4; dsimp only [r]; omega)
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow r P.p P.hp_prime.one_le; have hQ2 : 2 ≤ Q := le_trans P.hp_prime.two_le (Nat.le_self_pow (by omega) P.p)
  have hqm := (Finset.mem_filter.mp hq).1; have hq_pr := Nat.prime_of_mem_primeFactors hqm
  have hcop_Qq : Nat.Coprime Q q := (P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans h (Nat.dvd_of_mem_primeFactors hqm)))).pow_left r
  refine ⟨(lock_b_general_alpha_vieta_val_cap_halving K hABC hodd hperf P hB q hq he1 hq_sv).1, fun hq_minus ↦ ?_⟩
  by_cases hle : (q ^ 2 + q + 1).factorization P.p ≤ r - 1
  · exact Or.inl hle
  · right
    have h3 := ((reciprocal_phi3_vieta_jumping_pure_nat hQ_pos hq_pr.one_le hcop_Qq ((P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))).2 hq_minus).1
    have h3Z : (Q : ℤ) ^ 2 + (q : ℤ) ^ 2 - (Q : ℤ) + (q : ℤ) + 1 = 3 * (Q : ℤ) * (q : ℤ) := (by zify [show Q ≤ Q ^ 2 + q ^ 2 by nlinarith only [hQ_pos]] at h3; linarith)
    set A := (2 * (q : ℤ) - (3 * (Q : ℤ) - 1)).natAbs; set g := Nat.gcd (Q - 1) (5 * Q + 3); set a₁ := (Q - 1) / g; set b₁ := (5 * Q + 3) / g
    have hdisc : (Q - 1) * (5 * Q + 3) = A ^ 2 := by exact_mod_cast (show (((Q - 1) * (5 * Q + 3) : ℕ) : ℤ) = ((A ^ 2 : ℕ) : ℤ) by rw [show ((A ^ 2 : ℕ) : ℤ) = (2 * (q : ℤ) - (3 * (Q : ℤ) - 1)) ^ 2 by dsimp only [A]; rw [Nat.cast_pow, Int.natAbs_sq]]; push_cast [Nat.cast_sub hQ_pos]; linear_combination -4 * h3Z)
    have hQ4 : Q % 4 = 1 := (by dsimp only [Q]; rw [Nat.pow_mod, P.hp4, one_pow]; decide); have h4_g : 4 ∣ g := Nat.dvd_gcd (by omega) (by omega)
    have hg_8 : g ∣ 8 := (show (5 * Q + 3) - 5 * (Q - 1) = 8 by omega) ▸ Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 5); have hg_pos := Nat.pos_of_dvd_of_pos hg_8 (by decide)
    have ha1_eq : g * a₁ = Q - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _); have hb1_eq : g * b₁ = 5 * Q + 3 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    obtain ⟨A', hA'⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (⟨a₁ * b₁, by rw [← hdisc, ← ha1_eq, ← hb1_eq]; ring⟩ : g ^ 2 ∣ A ^ 2)
    have hab_sq : a₁ * b₁ = A' ^ 2 := Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (by rw [show g ^ 2 * (a₁ * b₁) = (g * a₁) * (g * b₁) by ring, ha1_eq, hb1_eq, hdisc, hA']; ring)
    obtain ⟨u₀, hu₀⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd a₁ b₁) by change IsUnit (Nat.gcd a₁ b₁); rw [(Nat.coprime_div_gcd_div_gcd hg_pos).gcd_eq_one]; exact isUnit_one) hab_sq
    have hQ1 : Q - 1 = g * u₀ ^ 2 := (by rw [← ha1_eq, hu₀]); have hu₀_pos : 1 ≤ u₀ := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, zero_pow (by decide), mul_zero] at hQ1; omega)
    obtain ⟨c, u, hc_pos, hc_le2, hu1, hcu⟩ : ∃ c u : ℕ, 0 < c ∧ c ≤ 2 ∧ 1 ≤ u ∧ Q - 1 = c * u ^ 2 := (show g = 4 ∨ g = 8 by have := Nat.le_of_dvd (by decide) hg_8; rcases h4_g with ⟨m, hm⟩; omega).elim (fun hg4 ↦ ⟨1, 2 * u₀, by decide, by decide, by omega, by rw [hQ1, hg4]; ring⟩) (fun hg8 ↦ ⟨2, 2 * u₀, by decide, by decide, by omega, by rw [hQ1, hg8]; ring⟩)
    obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num)
    have hrad_le : radical (1 * (c * u ^ 2) * Q) ≤ 2 * u * P.p := le_trans (radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos hc_pos hu1) P.hp_prime.pos) fun t ht ↦ by
        have htp := Nat.prime_of_mem_primeFactors ht; have htd : t ∣ c * u ^ 2 * P.p ^ r := (by simpa only [one_mul, Q] using Nat.dvd_of_mem_primeFactors ht)
        exact (htp.dvd_mul.mp htd).elim (fun h1 ↦ (htp.dvd_mul.mp h1).elim (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h u) P.p) (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (htp.dvd_of_dvd_pow h) c) P.p)) (fun h ↦ dvd_mul_of_dvd_right (htp.dvd_of_dvd_pow h) (c * u))) (Nat.mul_le_mul_right P.p (Nat.mul_le_mul_right u hc_le2))
    have hpow192 : ((P.p : ℝ) ^ r) ^ 192 < K (1 / 96) ^ 192 * (2 * (u : ℝ) * (P.p : ℝ)) ^ 194 := abc_96_pow_lbgct (by positivity) (by positivity) (lt_of_lt_of_le (by simpa only [Q, Nat.cast_pow] using hK 1 (c * u ^ 2) Q Nat.zero_lt_one (Nat.mul_pos hc_pos (pow_pos hu1 2)) (by omega) (Nat.coprime_one_left _)) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)) hK_pos.le)) (by decide) (by decide)
    have hu2_lt : (u : ℝ) ^ 2 < (P.p : ℝ) ^ r := (by simpa only [Q, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr (show u ^ 2 < Q by have := Nat.le_mul_of_pos_left (u ^ 2) hc_pos; omega)); have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hp_95 : (P.p : ℝ) ^ (95 * r - 194) < (2 : ℝ) ^ 194 * K (1 / 96) ^ 192 := lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (97 * r + 194)) (calc
      (P.p : ℝ) ^ (95 * r - 194) * (P.p : ℝ) ^ (97 * r + 194) = ((P.p : ℝ) ^ r) ^ 192 := by rw [← pow_add, ← pow_mul, show 95 * r - 194 + (97 * r + 194) = r * 192 by omega]
      _ < K (1 / 96) ^ 192 * (2 * (u : ℝ) * (P.p : ℝ)) ^ 194 := hpow192
      _ = K (1 / 96) ^ 192 * (2 : ℝ) ^ 194 * (P.p : ℝ) ^ 194 * ((u : ℝ) ^ 2) ^ 97 := by rw [mul_pow, mul_pow, show (u : ℝ) ^ 194 = ((u : ℝ) ^ 2) ^ 97 by rw [show (194 : ℕ) = 2 * 97 by decide, pow_mul], mul_right_comm ((2 : ℝ) ^ 194), ← mul_assoc, ← mul_assoc]
      _ < K (1 / 96) ^ 192 * (2 : ℝ) ^ 194 * (P.p : ℝ) ^ 194 * ((P.p : ℝ) ^ r) ^ 97 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu2_lt (by positivity) (by decide)) (by positivity)
      _ = ((2 : ℝ) ^ 194 * K (1 / 96) ^ 192) * (P.p : ℝ) ^ (97 * r + 194) := by rw [← pow_mul, mul_comm r 97, pow_add, mul_comm (K (1 / 96) ^ 192), mul_assoc, mul_comm ((P.p : ℝ) ^ 194)]) (by positivity)
    calc (P.p : ℝ) ^ (95 * r - 194) < (2 : ℝ) ^ 194 * K (1 / 96) ^ 192 := hp_95
      _ < K (1 / 96) ^ 252 := by rw [show (252 : ℕ) = 60 + 192 by decide, pow_add]; exact mul_lt_mul_of_pos_right (pow_lt_K96_pow_lbgct K hABC (a := 2) (b := 13) (c := 4) (d := 15) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)) (pow_pos hK_pos 192)

private theorem nagell_ljunggren_r_abc_96_lbgct (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (heq : q ^ 2 + q + 1 = p ^ r) : (p : ℝ) ^ (47 * r - 97) < K (1 / 96) ^ 111 := by
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num); have htri : 1 + (q - 1) * p ^ r = q ^ 3 := (by have h1 := one_add_pred_mul_sigma_one_prime_pow hq 2; rwa [sigma_sq_eq_phi3_lbgct hq, heq] at h1)
  have hrad_lt : radical (1 * ((q - 1) * p ^ r) * q ^ 3) < q ^ 2 * p := lt_of_le_of_lt (radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (show 0 < q - 1 by omega) hp.pos) hq.pos) fun t ht ↦ by
      have htp := Nat.prime_of_mem_primeFactors ht; have htd : t ∣ ((q - 1) * p ^ r) * q ^ 3 := (by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors ht)
      exact (htp.dvd_mul.mp htd).elim (fun h1 ↦ (htp.dvd_mul.mp h1).elim (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h p) q) (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (htp.dvd_of_dvd_pow h) (q - 1)) q)) (fun h ↦ dvd_mul_of_dvd_right (htp.dvd_of_dvd_pow h) ((q - 1) * p)))
    (by rw [show (q - 1) * p * q = ((q - 1) * q) * p by ring]; exact Nat.mul_lt_mul_of_pos_right (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos) hp.pos)
  have hq288 : ((q : ℝ) ^ 3) ^ 96 < K (1 / 96) ^ 96 * ((q : ℝ) ^ 2 * (p : ℝ)) ^ 97 := abc_96_pow_lbgct (by positivity) (by positivity) (lt_of_lt_of_le (by simpa only [Nat.cast_pow] using hK 1 ((q - 1) * p ^ r) (q ^ 3) Nat.zero_lt_one (Nat.mul_pos (show 0 < q - 1 by omega) (pow_pos hp.pos r)) htri (Nat.coprime_one_left _)) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_lt.le) (by norm_num)) hK_pos.le)) (by decide) (by decide)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos; have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq94 : (q : ℝ) ^ 94 < K (1 / 96) ^ 96 * (p : ℝ) ^ 97 := lt_of_mul_lt_mul_right (a := (q : ℝ) ^ 194) (calc
    (q : ℝ) ^ 94 * (q : ℝ) ^ 194 = ((q : ℝ) ^ 3) ^ 96 := by rw [← pow_add, ← pow_mul, show (94 + 194 : ℕ) = 3 * 96 by decide]
    _ < K (1 / 96) ^ 96 * ((q : ℝ) ^ 2 * (p : ℝ)) ^ 97 := hq288
    _ = (K (1 / 96) ^ 96 * (p : ℝ) ^ 97) * (q : ℝ) ^ 194 := by rw [mul_pow, ← pow_mul, show (2 * 97 : ℕ) = 194 by decide, mul_comm ((q : ℝ) ^ 194), ← mul_assoc]) (by positivity)
  have hp47 : (p : ℝ) ^ (47 * r - 97) < (2 : ℝ) ^ 47 * K (1 / 96) ^ 96 := lt_of_mul_lt_mul_right (a := (p : ℝ) ^ 97) (calc
    (p : ℝ) ^ (47 * r - 97) * (p : ℝ) ^ 97 = ((p : ℝ) ^ r) ^ 47 := by rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm]
    _ < (2 * (q : ℝ) ^ 2) ^ 47 := pow_lt_pow_left₀ (by exact_mod_cast (show p ^ r < 2 * q ^ 2 by rw [← heq]; nlinarith only [hq3])) (by positivity) (by decide)
    _ = (2 : ℝ) ^ 47 * (q : ℝ) ^ 94 := by rw [mul_pow, ← pow_mul]
    _ < ((2 : ℝ) ^ 47 * K (1 / 96) ^ 96) * (p : ℝ) ^ 97 := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hq94 (by positivity)) (by positivity)
  calc (p : ℝ) ^ (47 * r - 97) < (2 : ℝ) ^ 47 * K (1 / 96) ^ 96 := hp47
    _ < K (1 / 96) ^ 111 := by rw [show (111 : ℕ) = 15 + 96 by decide, pow_add]; exact mul_lt_mul_of_pos_right (pow_lt_K96_pow_lbgct K hABC (a := 2) (b := 16) (c := 5) (d := 3) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)) (pow_pos hK_pos 96)

/-- **Block 2 (Headline `ResLockBAlphaGe17`: `4 → 7 ≤ |S_p|`, 0-`Poly`, `K (1 / 96) ^ 350`)**:
Every `ResLockBAlphaGe17` odd perfect number with `K (1 / 96) ^ 350 ≤ (n : ℝ)` satisfies `7 ≤ (eulerPreimages P).card`. -/
theorem resLockBAlphaGe17_card_ge_seven_zero_poly (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {a b R S n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hB : ResLockBAlphaGe17 a b R S n P) (hn_ge : K (1 / 96) ^ 350 ≤ (n : ℝ)) : 7 ≤ (eulerPreimages P).card := by
  classical
  by_contra hlt; have hcard6 : (eulerPreimages P).card ≤ 6 := (by omega); set r := (P.α + 1) / 6; set Q := P.p ^ r
  have hα_eq : P.α = 6 * r - 1 := (by have := P.hα4; rcases hB.hk3 with ⟨t, ht⟩; dsimp only [r]; omega); have hr3 : 3 ≤ r := (by have := hB.hα17; omega); have hr_odd : r = 3 ∨ 5 ≤ r := (by have := P.hα4; omega)
  have hQ_ge : 13 ^ 3 ≤ Q := le_trans (Nat.pow_le_pow_left hB.hp13 3) (Nat.pow_le_pow_right P.hp_prime.pos hr3); have hpart := euler_partition_and_B_bound_lbgct K hABC P hB.hm_lt (T := 350) hn_ge
  set S_sv1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v); set S_u1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ ¬ (q ∣ P.s * P.v)); set S_ge2 := (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)
  have hsv_cap : ∀ q ∈ S_sv1, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ r ∧
      ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = r → q ∣ Q ^ 2 + Q + 1) := fun q hq ↦ by
    have hqE := (Finset.mem_filter.mp hq).1; have he1 := (Finset.mem_filter.mp hq).2.1; have hq_sv := (Finset.mem_filter.mp hq).2.2
    obtain ⟨hqp, hqo, hq3⟩ := odd_prime_of_mem_m_lbgct hodd P (Finset.mem_filter.mp hqE).1
    rw [show σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 by rw [he1, mul_one, sigma_sq_eq_phi3_lbgct hqp]]
    have hhalv := lock_b_general_alpha_vieta_val_cap_halving_96 K hABC hodd hperf P hB q hqE he1 hq_sv
    have hq_f4 : q ∣ σ 1 (P.p ^ (r - 1)) * ((Q + 1) / 2) * (Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1) := (by rw [← sv2_four_split_lbgct P (by omega) hB.hk3, sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v)
    have hrecQ := odd_div_half_add_one_and_sub_one_phi3_reciprocity Q q ((P.hp_prime.odd_of_ne_two (by have := hB.hp13; omega)).pow) (by omega) hqo hq3
    have hQ4d := sigma_dvd_pow_sub_one_div_four_lbgct P.hp_prime P.hp4 (by omega : 1 ≤ r)
    have hlt_r : q ∣ σ 1 (P.p ^ (r - 1)) ∨ q ∣ (Q + 1) / 2 ∨ q ∣ Q ^ 2 - Q + 1 → (q ^ 2 + q + 1).factorization P.p ≤ r - 1 := by
      rintro (hqσ | hq0 | hq1)
      · by_contra hgt; exact not_lt_of_ge hn_ge (n_lt_K_of_p_pow_lt_lbgct K hABC P hB.hm_lt (by omega) (by omega) (nagell_ljunggren_r_abc_96_lbgct K hABC P.hp_prime hqp hq3 hr3 ((hrecQ.2 hQ4d.1 (dvd_trans hqσ hQ4d.2)).mp ((P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)))))
      · by_contra hgt; exact hrecQ.1 hq0 ((P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
      · exact (hhalv.2 hq1).elim id fun habc ↦ absurd (n_lt_K_of_p_pow_lt_lbgct K hABC P hB.hm_lt (by omega) (by omega) habc) (not_lt_of_ge hn_ge)
    rcases hqp.dvd_mul.mp hq_f4 with h123 | hq2
    · have hle := hlt_r ((hqp.dvd_mul.mp h123).elim (fun h12 ↦ (hqp.dvd_mul.mp h12).elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)); exact ⟨by omega, fun h ↦ absurd h (by omega)⟩
    · exact ⟨hhalv.1 hq2, fun _ ↦ hq2⟩
  set H := S_sv1.filter (fun q ↦ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = r)
  have hH_le1 : H.card ≤ 1 := by
    by_contra hgt; obtain ⟨q₁, h1, q₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    have hvieta : ∀ q ∈ H, q.Prime ∧ q ≠ 3 ∧ (Q : ℤ) ^ 2 + (q : ℤ) ^ 2 + (Q : ℤ) + (q : ℤ) + 1 = 5 * (Q : ℤ) * (q : ℤ) := fun q hq ↦ by
      have hq1 := (Finset.mem_filter.mp hq).1; have hvr := (Finset.mem_filter.mp hq).2; have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1; have hqp := Nat.prime_of_mem_primeFactors hqm
      have hQ_dvd : Q ∣ q ^ 2 + q + 1 := (P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by rw [← (show σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 by rw [(Finset.mem_filter.mp hq1).2.1, mul_one, sigma_sq_eq_phi3_lbgct hqp]), hvr])
      have hcop : Nat.Coprime Q q := (P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans h (Nat.dvd_of_mem_primeFactors hqm)))).pow_left r
      exact ⟨hqp, by rintro rfl; have := Nat.le_of_dvd (by decide) hQ_dvd; omega, by exact_mod_cast ((reciprocal_phi3_vieta_jumping_pure_nat (by omega) hqp.one_le hcop hQ_dvd).1 ((hsv_cap q hq1).2 hvr)).1⟩
    obtain ⟨hq₁p, hne3₁, hfa⟩ := hvieta q₁ h1; obtain ⟨hq₂p, hne3₂, hfb⟩ := hvieta q₂ h2
    have hsumZ : (q₁ : ℤ) + (q₂ : ℤ) = 5 * (Q : ℤ) - 1 := (mul_eq_zero.mp (show ((q₁ : ℤ) - (q₂ : ℤ)) * ((q₁ : ℤ) + (q₂ : ℤ) - (5 * (Q : ℤ) - 1)) = 0 by linear_combination hfa - hfb)).elim (fun h ↦ absurd (by omega) hne) (fun h ↦ by linarith)
    have hprod : q₁ * q₂ = Q ^ 2 + Q + 1 := (by exact_mod_cast (show (q₁ : ℤ) * (q₂ : ℤ) = (Q : ℤ) ^ 2 + (Q : ℤ) + 1 by linear_combination -hfa + (q₁ : ℤ) * hsumZ))
    have h3_dvd : 3 ∣ q₁ * q₂ := (by have hQ3 : Q % 3 = 1 := (by dsimp only [Q]; rw [Nat.pow_mod, show P.p % 3 = 1 by have := hB.hp_mod12_dom.1; omega, one_pow]; rfl)
                                     obtain ⟨m, hm⟩ : ∃ m, Q = 3 * m + 1 := ⟨Q / 3, by omega⟩; exact hprod.symm ▸ ⟨3 * m ^ 2 + 3 * m + 1, by rw [hm]; ring⟩)
    exact (Nat.prime_three.dvd_mul.mp h3_dvd).elim (fun h ↦ hne3₁ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₁p).mp h).symm) (fun h ↦ hne3₂ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₂p).mp h).symm)
  have hA_sv1 : eulerPreimagesValSum P S_sv1 ≤ S_sv1.card * (r - 1) + 1 := by
    have hsplit : eulerPreimagesValSum P S_sv1 = eulerPreimagesValSum P H + eulerPreimagesValSum P (S_sv1 \ H) := (by unfold eulerPreimagesValSum; rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)])
    have h1 : eulerPreimagesValSum P H ≤ H.card * r := (by unfold eulerPreimagesValSum; exact le_trans (Finset.sum_le_sum fun q hq ↦ (Finset.mem_filter.mp hq).2.le) (by simp only [Finset.sum_const, smul_eq_mul, le_refl]))
    have h2 : eulerPreimagesValSum P (S_sv1 \ H) ≤ (S_sv1.card - H.card) * (r - 1) := by
      unfold eulerPreimagesValSum
      exact le_trans (Finset.sum_le_sum (g := fun _ ↦ r - 1) fun q hq ↦ by have hq1 := (Finset.mem_sdiff.mp hq).1; have := (hsv_cap q hq1).1; have : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≠ r := fun heq ↦ (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hq1, heq⟩); omega)
        (by rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)])
    have hH_le_S : H.card ≤ S_sv1.card := Finset.card_le_card (Finset.filter_subset _ _)
    zify [hH_le_S, show 1 ≤ r by omega] at h1 h2 hsplit hH_le1 ⊢; nlinarith only [h1, h2, hsplit, hH_le1]
  have hB_lin := hpart.2.2; have hcsum := hpart.1; have hvsum := hpart.2.1
  rcases (by omega : S_sv1.card = 6 ∨ S_sv1.card ≤ 5) with hc6 | hc5
  · have hAu : eulerPreimagesValSum P S_u1 = 0 := (by unfold eulerPreimagesValSum; rw [Finset.card_eq_zero.mp (show S_u1.card = 0 by omega), Finset.sum_empty])
    have hA2 : eulerPreimagesValSum P S_ge2 = 0 := (by unfold eulerPreimagesValSum; rw [Finset.card_eq_zero.mp (show S_ge2.card = 0 by omega), Finset.sum_empty])
    rw [hc6] at hA_sv1; omega
  · have hA_sv1_5 : eulerPreimagesValSum P S_sv1 ≤ 5 * (r - 1) + 1 := le_trans hA_sv1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc5) 1)
    rcases hr_odd with hrc | hrc <;> (clear * - hA_sv1_5 hB_lin hvsum hα_eq hrc; omega)

/-! ### Block 3 — Dual `(t, L)` Reciprocity-*abc* at `1 / 96` & `ResLockBNot3`: `4 ≤ |S_p|` -/

private theorem rad_3_sq_4_pow_le_lbgct {A B p a : ℕ} (hA : 0 < A) (hB : 0 < B) (hp : p.Prime) :
    radical (3 * A ^ 2 * (4 * B * p ^ a)) ≤ 6 * A * B * p :=
  radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hB) hp.pos) fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr
    exact (hrp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr)).elim
      (fun h1 ↦ (hrp.dvd_mul.mp h1).elim (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h (by decide)) A) B) p) (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow h) 6) B) p))
      (fun h2 ↦ (hrp.dvd_mul.mp h2).elim (fun h3 ↦ (hrp.dvd_mul.mp h3).elim (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (hrp.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using h)) (by decide)) A) B) p) (fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (6 * A)) p)) (fun h ↦ dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow h) (6 * A * B)))

private theorem ternary_abc_96_lbgct (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {p a Z X : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hZ : 0 < Z) (hX : 0 < X) (heq : 3 + X ^ 2 = 4 * Z * p ^ a) :
    (p : ℝ) ^ (192 * a) < K (1 / 96) ^ 192 * 16 * 3 ^ 194 * (Z : ℝ) ^ 99 * (p : ℝ) ^ (97 * a + 194) := by
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num)
  have hstep : ((4 * Z * p ^ a : ℕ) : ℝ) < K (1 / 96) * ((6 * X * Z * p : ℕ) : ℝ) ^ (1 + 1 / 96 : ℝ) := by
    by_cases h3X : 3 ∣ X
    · obtain ⟨W, hW⟩ := h3X; have hW_pos : 0 < W := (by omega); have h3_ndvd_p : ¬ (3 ∣ p) := fun h ↦ (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega)
      obtain ⟨Z', hZ'⟩ : 3 ∣ Z := ((by decide : Nat.Coprime 3 4).mul_right ((Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_p).pow_right a)).dvd_of_dvd_mul_left (by simpa only [mul_comm, mul_left_comm, mul_assoc] using (show 3 ∣ 4 * Z * p ^ a by rw [← heq, hW]; exact ⟨1 + 3 * W ^ 2, by ring⟩))
      have hZ'_pos : 0 < Z' := (by omega); have heq' : 1 + 3 * W ^ 2 = 4 * Z' * p ^ a := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [show 3 * (1 + 3 * W ^ 2) = 3 + (3 * W) ^ 2 by ring, ← hW, heq, hZ']; ring)
      have habc := hK 1 (3 * W ^ 2) (4 * Z' * p ^ a) Nat.zero_lt_one (by positivity) heq' (Nat.coprime_one_left _)
      have h3R' : 3 * radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) ≤ 6 * X * Z * p := (by have hR' : radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) ≤ 6 * W * Z' * p := (by simpa only [one_mul] using rad_3_sq_4_pow_le_lbgct hW_pos hZ'_pos hp (a := a)); have : 3 * (6 * W * Z' * p) = 2 * X * Z * p := (by rw [hW, hZ']; ring); nlinarith only [hR', this])
      have h3le : (3 : ℝ) ≤ (3 : ℝ) ^ (1 + 1 / 96 : ℝ) := (Real.rpow_one 3).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      rw [show ((4 * Z * p ^ a : ℕ) : ℝ) = 3 * ((4 * Z' * p ^ a : ℕ) : ℝ) by rw [hZ']; push_cast; ring]
      calc 3 * ((4 * Z' * p ^ a : ℕ) : ℝ) < K (1 / 96) * (3 * (radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) : ℝ) ^ (1 + 1 / 96 : ℝ)) := by linarith [mul_lt_mul_of_pos_left habc (by norm_num : (0 : ℝ) < 3)]
        _ ≤ K (1 / 96) * ((3 : ℝ) ^ (1 + 1 / 96 : ℝ) * (radical (1 * (3 * W ^ 2) * (4 * Z' * p ^ a)) : ℝ) ^ (1 + 1 / 96 : ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3le (by positivity)) hK_pos.le
        _ ≤ K (1 / 96) * ((6 * X * Z * p : ℕ) : ℝ) ^ (1 + 1 / 96 : ℝ) := by rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h3R') (by norm_num)) hK_pos.le
    · exact lt_of_lt_of_le (hK 3 (X ^ 2) (4 * Z * p ^ a) (by decide) (by positivity) heq ((Nat.prime_three.coprime_iff_not_dvd.mpr h3X).pow_right 2))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast rad_3_sq_4_pow_le_lbgct hX hZ hp (a := a)) (by norm_num)) hK_pos.le)
  have hpow192 := abc_96_pow_lbgct (by positivity) (by positivity) hstep (by decide : 192 ≠ 0) (by decide : 97 * 192 = 96 * 194)
  have hsq : (((6 * X * Z * p : ℕ) : ℝ)) ^ 194 < (144 * (Z : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ 97 := by
    rw [show (194 : ℕ) = 2 * 97 by decide, pow_mul]; refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
    have hX2 : (X : ℝ) ^ 2 < 4 * (Z : ℝ) * (p : ℝ) ^ a := (by exact_mod_cast (show X ^ 2 < 4 * Z * p ^ a by omega))
    calc (((6 * X * Z * p : ℕ) : ℝ)) ^ 2 = 36 * (X : ℝ) ^ 2 * ((Z : ℝ) ^ 2 * (p : ℝ) ^ 2) := by push_cast; ring
      _ < 36 * (4 * (Z : ℝ) * (p : ℝ) ^ a) * ((Z : ℝ) ^ 2 * (p : ℝ) ^ 2) := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hX2 (by norm_num)) (by positivity)
      _ = 144 * (Z : ℝ) ^ 3 * (p : ℝ) ^ (a + 2) := by rw [pow_add]; ring
  have hcomb := lt_trans hpow192 (mul_lt_mul_of_pos_left hsq (by positivity))
  refine lt_of_mul_lt_mul_right (a := (4 : ℝ) ^ 192 * (Z : ℝ) ^ 192) ?_ (by positivity)
  have h144 : (144 : ℝ) ^ 97 = 16 * 3 ^ 194 * 4 ^ 192 := (by rw [show (144 : ℝ) = 16 * 9 by norm_num, mul_pow, show (16 : ℝ) ^ 97 = 16 * (4 : ℝ) ^ 192 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, show (2 * 97 : ℕ) = 2 + 192 by decide, pow_add], show (9 : ℝ) ^ 97 = (3 : ℝ) ^ 194 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]]; ac_rfl)
  have hL : (p : ℝ) ^ (192 * a) * ((4 : ℝ) ^ 192 * (Z : ℝ) ^ 192) = (((4 * Z * p ^ a : ℕ) : ℝ)) ^ 192 := (by push_cast; rw [mul_pow, mul_pow, ← pow_mul, mul_comm a 192]; ac_rfl)
  have hR : K (1 / 96) ^ 192 * (144 * (Z : ℝ) ^ 3 * (p : ℝ) ^ (a + 2)) ^ 97 = (K (1 / 96) ^ 192 * 16 * 3 ^ 194 * (Z : ℝ) ^ 99 * (p : ℝ) ^ (97 * a + 194)) * ((4 : ℝ) ^ 192 * (Z : ℝ) ^ 192) := (by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, h144, show (3 * 97 : ℕ) = 99 + 192 by decide, pow_add, show (a + 2) * 97 = 97 * a + 194 by ring]; ac_rfl)
  rwa [hL, ← hR]

/-- **Block 3 (Dual `(t, L)` Reciprocity-*abc* at `ε = 1 / 96`)**:
Combines `3 + (2q + 1)² = 4 t p^a` and `3 + X² = 4 L p^a` via `min(t, L) < 2 p^(k - a)` (`k = (P.α + 1) / 2`). -/
theorem lock_b_dual_reciprocity_abc_96 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n q a : ℕ}
    (hodd : Odd n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hq : q.Prime) (hq_sv : q ∣ P.s * P.v)
    (ha_le : a ≤ (P.α + 1) / 2) (ha_dvd : P.p ^ a ∣ q ^ 2 + q + 1) : (P.p : ℝ) ^ (194 * a) < K (1 / 96) ^ 324 * (P.p : ℝ) ^ (99 * ((P.α + 1) / 2) + 194) := by
  set k := (P.α + 1) / 2; have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hk3 : 3 ≤ k := (by have := P.hα4; dsimp only [k]; omega)
  have hq3 : 3 ≤ q := (odd_prime_of_mem_m_lbgct hodd P (Nat.mem_primeFactors.mpr ⟨hq, (show P.m = (P.s * P.v) * P.u by dsimp only [OddPerfectParams.m]; ring) ▸ dvd_mul_of_dvd_left hq_sv P.u, (m_pos_lbgct P).ne'⟩)).2.2
  have hpk5 : 5 ≤ P.p ^ k := le_trans hp5 (Nat.le_self_pow (by omega) P.p); have hpa_pk : P.p ^ a ∣ P.p ^ k := pow_dvd_pow P.p ha_le
  obtain ⟨t, ht⟩ := ha_dvd; have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero] at ht; omega)
  have ht_eq : 3 + (2 * q + 1) ^ 2 = 4 * t * P.p ^ a := (by rw [show 3 + (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q + 1) by ring, ht]; ring); have hsplit := sv2_half_split_lbgct P hα5
  have hq_sv2 : q ∣ σ 1 (P.p ^ (k - 1)) * ((P.p ^ k + 1) / 2) := hsplit.1 ▸ (by rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_left hq_sv P.v)
  obtain ⟨L0, sgn, hsgn, hL02, hL0q⟩ : ∃ (L0 : ℕ) (sgn : ℤ), (sgn = -1 ∨ sgn = 1) ∧ 2 ≤ L0 ∧ (L0 : ℤ) * (q : ℤ) = (P.p : ℤ) ^ k + sgn := by
    rcases hq.dvd_mul.mp hq_sv2 with hqA | hqB
    · obtain ⟨M, hM⟩ := dvd_trans hqA hsplit.2; have h4Mq : 4 * M * q = P.p ^ k - 1 := (by rw [show 4 * M * q = 4 * (q * M) by ring, ← hM, Nat.mul_div_cancel' (sigma_dvd_pow_sub_one_div_four_lbgct P.hp_prime P.hp4 (by omega : 1 ≤ k)).1])
      have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero, zero_mul] at h4Mq; omega)
      exact ⟨4 * M, -1, Or.inl rfl, by omega, by have : 4 * M * q + 1 = P.p ^ k := (by omega); zify at this; push_cast; linarith⟩
    · obtain ⟨M, hM⟩ := hqB; have h2pk : 2 * ((P.p ^ k + 1) / 2) = P.p ^ k + 1 := (by obtain ⟨s, hs⟩ := (P.hp_prime.odd_of_ne_two (by omega)).pow (n := k); omega)
      have h2Mq : 2 * M * q = P.p ^ k + 1 := (by rw [show 2 * M * q = 2 * (q * M) by ring, ← hM, h2pk]); have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero, zero_mul] at h2Mq; omega)
      exact ⟨2 * M, 1, Or.inr rfl, by omega, by exact_mod_cast h2Mq⟩
  set N : ℕ := ((L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1).natAbs; have hN_pos : (0 : ℤ) < (L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1 := (by rcases hsgn with rfl | rfl <;> nlinarith only [hL02])
  have hNZ : (N : ℤ) = (L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1 := Int.natAbs_of_nonneg hN_pos.le
  obtain ⟨L, hL⟩ : P.p ^ a ∣ N := Int.natCast_dvd_natCast.mp (by
    rw [hNZ]; have htZ : (q : ℤ) ^ 2 + (q : ℤ) + 1 = (P.p ^ a : ℤ) * (t : ℤ) := (by exact_mod_cast ht)
    have hd : (P.p ^ a : ℤ) ∣ (P.p : ℤ) ^ k * ((P.p : ℤ) ^ k + 2 * sgn + (L0 : ℤ)) + ((L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1) := by
      rw [show (P.p : ℤ) ^ k * ((P.p : ℤ) ^ k + 2 * sgn + (L0 : ℤ)) + ((L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1) = (L0 : ℤ) ^ 2 * ((q : ℤ) ^ 2 + (q : ℤ) + 1) by
        rcases hsgn with rfl | rfl; · linear_combination -((L0 : ℤ) * (q : ℤ) + (P.p : ℤ) ^ k + (L0 : ℤ) - 1) * hL0q
        · linear_combination -((L0 : ℤ) * (q : ℤ) + (P.p : ℤ) ^ k + (L0 : ℤ) + 1) * hL0q]
      exact ⟨(L0 : ℤ) ^ 2 * (t : ℤ), by rw [htZ]; ring⟩
    exact (Int.dvd_add_right (dvd_mul_of_dvd_left (by exact_mod_cast hpa_pk) _)).mp hd)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ (by rw [h0, mul_zero] at hL; omega); set X : ℕ := (2 * (L0 : ℤ) + sgn).natAbs; have hX_pos : 0 < X := Int.natAbs_pos.mpr (by rcases hsgn with rfl | rfl <;> omega)
  have hL_eq : 3 + X ^ 2 = 4 * L * P.p ^ a := by exact_mod_cast (show ((3 + X ^ 2 : ℕ) : ℤ) = ((4 * L * P.p ^ a : ℕ) : ℤ) by push_cast; rw [show (X : ℤ) ^ 2 = (2 * (L0 : ℤ) + sgn) ^ 2 by dsimp only [X]; rw [Int.natAbs_sq]]; have hLZ : (P.p : ℤ) ^ a * (L : ℤ) = (L0 : ℤ) ^ 2 + sgn * (L0 : ℤ) + 1 := (by rw [← hNZ]; exact_mod_cast hL.symm); rcases hsgn with rfl | rfl <;> linear_combination -4 * hLZ)
  have htl : t * L < 4 * P.p ^ (2 * (k - a)) := Nat.lt_of_mul_lt_mul_right (a := P.p ^ (2 * a)) (by
    rw [mul_assoc 4, ← pow_add, show 2 * (k - a) + 2 * a = 2 * k by omega]
    have hN_ub : 4 * N ≤ 7 * L0 ^ 2 := (by zify; rw [hNZ]; rcases hsgn with rfl | rfl <;> nlinarith only [hL02]); have hLq_ub : L0 * q ≤ P.p ^ k + 1 := (by zify; rw [hL0q]; rcases hsgn with rfl | rfl <;> omega)
    exact Nat.lt_of_mul_lt_mul_left (a := 36) (calc
      36 * (t * L * P.p ^ (2 * a)) = (9 * (q ^ 2 + q + 1)) * (4 * N) := by rw [ht, hL, show 2 * a = a + a by omega, pow_add]; ring
      _ ≤ (13 * q ^ 2) * (7 * L0 ^ 2) := Nat.mul_le_mul (by nlinarith only [hq3]) hN_ub
      _ ≤ 91 * (P.p ^ k + 1) ^ 2 := by rw [show (13 * q ^ 2) * (7 * L0 ^ 2) = 91 * (L0 * q) ^ 2 by ring]; exact Nat.mul_le_mul_left 91 (Nat.pow_le_pow_left hLq_ub 2)
      _ < 36 * (4 * P.p ^ (2 * k)) := by rw [show 2 * k = k * 2 by ring, pow_mul]; nlinarith only [hpk5]))
  have hmin_lt : min t L < 2 * P.p ^ (k - a) := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (calc
    (min t L) ^ 2 ≤ t * L := by rw [sq]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    _ < (2 * P.p ^ (k - a)) ^ 2 := by rwa [mul_pow, ← pow_mul, mul_comm (k - a) 2, show (2 : ℕ) ^ 2 = 4 by decide])
  obtain ⟨Z, X', hZ_pos, hX'_pos, hZ_eq, hZ_lt⟩ : ∃ Z X' : ℕ, 0 < Z ∧ 0 < X' ∧ 3 + X' ^ 2 = 4 * Z * P.p ^ a ∧ Z < 2 * P.p ^ (k - a) :=
    (le_total t L).elim (fun h ↦ ⟨t, 2 * q + 1, ht_pos, by omega, ht_eq, by rwa [min_eq_left h] at hmin_lt⟩) (fun h ↦ ⟨L, X, hL_pos, hX_pos, hL_eq, by rwa [min_eq_right h] at hmin_lt⟩)
  have hcore := ternary_abc_96_lbgct K hABC P.hp_prime hp5 hZ_pos hX'_pos hZ_eq
  have hZ99 : (Z : ℝ) ^ 99 < (2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * (k - a)) := (by have h := pow_lt_pow_left₀ (by exact_mod_cast hZ_lt : (Z : ℝ) < 2 * (P.p : ℝ) ^ (k - a)) (by positivity) (by decide : 99 ≠ 0); rwa [mul_pow, ← pow_mul, mul_comm (k - a) 99] at h)
  have hc132 : (16 : ℝ) * 3 ^ 194 * 2 ^ 99 < K (1 / 96) ^ 132 := calc
    (16 : ℝ) * 3 ^ 194 * 2 ^ 99 = (2 : ℝ) ^ 103 * (3 : ℝ) ^ 194 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (103 : ℕ) = 4 + 99 by decide, pow_add]; ac_rfl
    _ < K (1 / 96) ^ 132 := by rw [show (132 : ℕ) = 32 + 100 by decide, pow_add]; exact mul_lt_mul'' (pow_lt_K96_pow_lbgct K hABC (a := 2) (b := 13) (c := 4) (d := 8) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)) (pow_lt_K96_pow_lbgct K hABC (a := 3) (b := 10) (c := 5) (d := 20) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)) (by positivity) (by positivity)
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos; have hK_pos := (hABC (1 / 96) (by norm_num)).1
  refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (97 * a)) ?_ (by positivity)
  rw [show (P.p : ℝ) ^ (194 * a) * (P.p : ℝ) ^ (97 * a) = (P.p : ℝ) ^ (192 * a) * (P.p : ℝ) ^ (99 * a) by rw [← pow_add, ← pow_add]; congr 1; omega]
  calc (P.p : ℝ) ^ (192 * a) * (P.p : ℝ) ^ (99 * a)
      < (K (1 / 96) ^ 192 * 16 * 3 ^ 194 * (Z : ℝ) ^ 99 * (P.p : ℝ) ^ (97 * a + 194)) * (P.p : ℝ) ^ (99 * a) := mul_lt_mul_of_pos_right hcore (by positivity)
    _ < (K (1 / 96) ^ 192 * ((16 : ℝ) * 3 ^ 194 * 2 ^ 99)) * ((P.p : ℝ) ^ (99 * (k - a)) * (P.p : ℝ) ^ (97 * a + 194) * (P.p : ℝ) ^ (99 * a)) := by rw [show (K (1 / 96) ^ 192 * ((16 : ℝ) * 3 ^ 194 * 2 ^ 99)) * ((P.p : ℝ) ^ (99 * (k - a)) * (P.p : ℝ) ^ (97 * a + 194) * (P.p : ℝ) ^ (99 * a)) = (K (1 / 96) ^ 192 * 16 * 3 ^ 194 * ((2 : ℝ) ^ 99 * (P.p : ℝ) ^ (99 * (k - a))) * (P.p : ℝ) ^ (97 * a + 194)) * (P.p : ℝ) ^ (99 * a) by ac_rfl]; exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hZ99 (by positivity)) (by positivity)) (by positivity)
    _ < (K (1 / 96) ^ 192 * K (1 / 96) ^ 132) * ((P.p : ℝ) ^ (99 * (k - a)) * (P.p : ℝ) ^ (97 * a + 194) * (P.p : ℝ) ^ (99 * a)) := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc132 (pow_pos hK_pos 192)) (by positivity)
    _ = (K (1 / 96) ^ 324 * (P.p : ℝ) ^ (99 * k + 194)) * (P.p : ℝ) ^ (97 * a) := by rw [show K (1 / 96) ^ 192 * K (1 / 96) ^ 132 = K (1 / 96) ^ 324 by rw [show (324 : ℕ) = 192 + 132 by decide, pow_add], ← pow_add (P.p : ℝ), ← pow_add (P.p : ℝ), show 99 * (k - a) + (97 * a + 194) + 99 * a = (99 * k + 194) + 97 * a by omega, pow_add, mul_assoc]

/-- **Block 3 (Sharp `ResLockBNot3`: `13 ≤ P.α → 4 ≤ |S_p|` at `K (1 / 96) ^ 366`)**:
Every `ResLockBNot3` odd perfect number with `13 ≤ P.α` and `K (1 / 96) ^ 366 ≤ (n : ℝ)` satisfies `4 ≤ (eulerPreimages P).card`. -/
theorem resLockBNot3_alpha_ge_13_card_ge_four_zero_poly (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {a b R S n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hB : ResLockBNot3 a b R S n P) (hα13 : 13 ≤ P.α) (hn_ge : K (1 / 96) ^ 366 ≤ (n : ℝ)) : 4 ≤ (eulerPreimages P).card := by
  classical
  have _ := hperf; by_contra hlt; have hcard3 : (eulerPreimages P).card ≤ 3 := (by omega); have hpart := euler_partition_and_B_bound_lbgct K hABC P hB.hm_lt (T := 366) hn_ge
  set S_sv1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v); set S_u1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ ¬ (q ∣ P.s * P.v)); set S_ge2 := (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)
  have hsv_lin : ∀ q ∈ S_sv1, 366 * (388 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) < (366 * 99 + 1944) * P.α + 366 * 487 := fun q hq ↦ by
    have hqE := (Finset.mem_filter.mp hq).1; have he1 := (Finset.mem_filter.mp hq).2.1; have hq_sv := (Finset.mem_filter.mp hq).2.2
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqE).1; set v := (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
    have hσ_eq : σ 1 (q ^ (2 * P.m.factorization q)) = q ^ 2 + q + 1 := (by rw [he1, mul_one, sigma_sq_eq_phi3_lbgct hqp]); have hv_dvd : P.p ^ v ∣ q ^ 2 + q + 1 := hσ_eq ▸ Nat.ordProj_dvd _ P.p
    have hv_le : v ≤ (P.α + 1) / 2 := (by by_contra hgt; exact (alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P (by omega) hqp hq_sv).2.2.2 (dvd_trans (pow_dvd_pow P.p (by omega)) hv_dvd))
    have hsq := pow_lt_pow_left₀ (lock_b_dual_reciprocity_abc_96 K hABC hodd P (by omega) hqp hq_sv hv_le hv_dvd) (by positivity) (by decide : 2 ≠ 0); have h2k : 2 * ((P.α + 1) / 2) = P.α + 1 := (by have := P.hα4; omega)
    have h388 : (P.p : ℝ) ^ (388 * v) < K (1 / 96) ^ 648 * (P.p : ℝ) ^ (99 * P.α + 487) := (by rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hsq; simpa only [show 194 * v * 2 = 388 * v by ring, show 324 * 2 = 648 by decide, show (99 * ((P.α + 1) / 2) + 194) * 2 = 99 * P.α + 487 by omega] using hsq)
    by_contra hge; push Not at hge; have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    exact not_lt_of_ge hn_ge (n_lt_K_of_p_pow_lt_lbgct K hABC P hB.hm_lt (D := 388 * v - (99 * P.α + 487)) (E := 648) (by omega) (by zify [show 99 * P.α + 487 ≤ 388 * v by omega] at hge ⊢; omega) (lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (99 * P.α + 487)) (by rwa [← pow_add, Nat.sub_add_cancel (by omega)]) (by positivity)))
  have hB_lin := hpart.2.2; have hcsum := hpart.1; have hvsum := hpart.2.1
  have hc3z : S_sv1.card = 3 → eulerPreimagesValSum P S_u1 = 0 ∧ eulerPreimagesValSum P S_ge2 = 0 := fun hc3 ↦
    ⟨by unfold eulerPreimagesValSum; rw [Finset.card_eq_zero.mp (show S_u1.card = 0 by omega), Finset.sum_empty], by unfold eulerPreimagesValSum; rw [Finset.card_eq_zero.mp (show S_ge2.card = 0 by omega), Finset.sum_empty]⟩
  have hsum_ub : ∀ C M : ℕ, (∀ q ∈ S_sv1, C * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ M) → C * eulerPreimagesValSum P S_sv1 ≤ S_sv1.card * M := fun C M hM ↦ by
    unfold eulerPreimagesValSum; rw [Finset.mul_sum]; exact le_trans (Finset.sum_le_sum hM) (by simp only [Finset.sum_const, smul_eq_mul, le_refl])
  rcases (by have := P.hα4; omega : P.α = 13 ∨ P.α = 17 ∨ 21 ≤ P.α) with h13 | h17 | h21
  · have hA := hsum_ub 1 4 fun q hq ↦ (by have := hsv_lin q hq; rw [h13] at this; omega); rw [one_mul] at hA; rw [h13] at hB_lin hvsum
    rcases (by omega : S_sv1.card = 3 ∨ S_sv1.card ≤ 2) with hc3 | hc2
    · obtain ⟨hAu, hA2⟩ := hc3z hc3; rw [hc3] at hA; omega
    · have := le_trans hA (Nat.mul_le_mul_right 4 hc2); clear * - this hB_lin hvsum; omega
  · have hA := hsum_ub 1 5 fun q hq ↦ (by have := hsv_lin q hq; rw [h17] at this; omega); rw [one_mul] at hA; rw [h17] at hB_lin hvsum
    rcases (by omega : S_sv1.card = 3 ∨ S_sv1.card ≤ 2) with hc3 | hc2
    · obtain ⟨hAu, hA2⟩ := hc3z hc3; rw [hc3] at hA; omega
    · have := le_trans hA (Nat.mul_le_mul_right 5 hc2); clear * - this hB_lin hvsum; omega
  · have hA := hsum_ub (366 * 388) ((366 * 99 + 1944) * P.α + 366 * 487) fun q hq ↦ (by have := hsv_lin q hq; omega)
    rcases (by omega : S_sv1.card = 3 ∨ S_sv1.card ≤ 2) with hc3 | hc2
    · obtain ⟨hAu, hA2⟩ := hc3z hc3; rw [hc3] at hA; clear * - hA hAu hA2 hvsum h21; omega
    · have := le_trans hA (Nat.mul_le_mul_right _ hc2); clear * - this hB_lin hvsum h21; omega

/-- **Block 3 (Headline `ResLockBNot3`: `21 ≤ P.α → 4 ≤ |S_p|` at `K (1 / 96) ^ 2688`)**:
Every `ResLockBNot3` odd perfect number with `21 ≤ P.α` and `K (1 / 96) ^ 2688 ≤ (n : ℝ)` satisfies **`4 ≤ (eulerPreimages P).card`**. -/
theorem resLockBNot3_alpha_ge_21_card_ge_four_zero_poly (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {a b R S n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hB : ResLockBNot3 a b R S n P) (hα21 : 21 ≤ P.α) (hn_ge : K (1 / 96) ^ 2688 ≤ (n : ℝ)) : 4 ≤ (eulerPreimages P).card :=
  resLockBNot3_alpha_ge_13_card_ge_four_zero_poly K hABC hodd hperf P hB (by omega) (le_trans (pow_le_pow_right₀ (by linarith [ten_lt_K_96_lbgct K hABC]) (by decide : 366 ≤ 2688)) hn_ge)

/-! ### Block 4 — Anti-Spoof Filter (`100% ℕ`) -/

/-- **Block 4 (Anti-Spoof Filter)**: Certifies Descartes' spoof `198585576189` (`α = 1`,
non-prime base `22021 = 19 ^ 2 * 61`, `¬ Nat.Perfect 198585576189`) and `ε = 1 / 96` witnesses. -/
theorem descartesSpoof_lockB_general_alpha_card_tight_filter :
    IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (22021, 1) ∈ descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    (2 ^ 13 < 10 ^ 4 ∧ 2 ^ 16 < 10 ^ 5 ∧ 3 ^ 10 < 10 ^ 5) :=
  ⟨descartesSpoof_isSpoofPerfect, by decide, by decide, by norm_num,
   descartesSpoof_true_radical_eq_and_not_perfect.2, ⟨by decide, by decide, by decide⟩⟩

end Strategy.Proofs
