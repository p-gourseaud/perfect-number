module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Strategy.CanonicalForm
import Strategy.Proofs.AlphaOneNarrowBandAndLargestPrimeRecord
import Strategy.Proofs.CanonicalForm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-2 Sylvester–Fermat Totient Gap, Global Dichotomy, and Exponent Barrier

Unconditional Lean 4 formalization over pure `ℕ`/`ℚ` (zero `ℝ`, zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance`):
- **Block 1**: `sub_two_prod_last_step_gap`, `sub_two_prod_sylvester_gap` (universal bound + sharp
  Fermat bounds `1/2`, `1/8`, `1/128`).
- **Block 2**: `odd_totient_prod_ne_two`, `odd_cube_inv_telescoping_bound`, and
  `opn_global_sub_super_two_dichotomy` (Regime I beats Nielsen's `2^(4^ω)` on `p`; Regime II gives
  Weierstrass reciprocal sum and the `ω(m)`-independent minimal-exponent barrier).
- **Block 3**: `opn_forced_sub_two_small_euler_and_minFac` (`p = minFac n`, `p ∈ {5, 13, 17}`,
  `¬ (3 ∣ m) ∧ p ≤ 73`, beyond-Sylvester exclusions `13, 19, 23 ∤ m` for `p = 17, 3·7·11 ∣ m`)
  and `descartesSpoof_totient_dichotomy_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private `ℚ`-product and order helpers -/

private theorem rat_one_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, le_refl]
  | insert a s ha ih => rw [prod_insert ha]; exact one_le_mul_of_one_le_of_one_le (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem rat_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, le_refl]
  | insert a s ha ih =>
    rw [prod_insert ha]; exact le_trans (mul_le_mul_of_nonneg_right (h1 a (mem_insert_self a s)) (prod_nonneg fun i hi ↦ h0 i (mem_insert_of_mem hi)))
      (by rw [one_mul]; exact ih (fun i hi ↦ h0 i (mem_insert_of_mem hi)) (fun i hi ↦ h1 i (mem_insert_of_mem hi)))

private theorem rat_prod_le_prod_of_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℚ)
    (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← prod_sdiff hst]; exact le_mul_of_one_le_left (le_trans zero_le_one (rat_one_le_prod s f fun i hi ↦ hf i (hst hi)))
    (rat_one_le_prod (t \ s) f fun i hi ↦ hf i (mem_sdiff.mp hi).1)

private theorem list_getD_eq : ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length), L.getD i 2 = L[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: t, i + 1, hi => list_getD_eq t i (Nat.lt_of_succ_lt_succ hi)

private theorem finset_prod_eq_sort_range (S : Finset ℕ) (g : ℕ → ℚ) :
    ∏ x ∈ S, g x = ∏ i ∈ range S.card, g ((S.sort (· ≤ ·)).getD i 2) := by
  have hlist : ∀ L : List ℕ, (L.map g).prod = ∏ i ∈ range L.length, g (L.getD i 2) := fun L ↦ by
    induction L with
    | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, range_zero, prod_empty]
    | cons a t ih => rw [List.map_cons, List.prod_cons, List.length_cons, prod_range_succ', ih, mul_comm]; rfl
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList S, Multiset.map_coe, Multiset.prod_coe,
    ← ((Finset.sort_perm_toList S (· ≤ ·)).map g).prod_eq, hlist, Finset.length_sort]

private theorem prod_range_mul_prod_Ico_st {α : Type*} [CommMonoid α] (h : ℕ → α) {j k : ℕ} (hjk : j ≤ k) :
    (∏ i ∈ range j, h i) * (∏ i ∈ Ico j k, h i) = ∏ i ∈ range k, h i := by
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]; exact Finset.prod_Ico_consecutive h (Nat.zero_le j) hjk

private theorem totient_ratio_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have haq : (2 : ℚ) ≤ a := (by exact_mod_cast ha); have habq : (a : ℚ) ≤ b := (by exact_mod_cast hab)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private theorem totient_ratio_gt_one {a : ℕ} (ha : 2 ≤ a) : (1 : ℚ) < (a : ℚ) / ((a : ℚ) - 1) := by
  have haq : (2 : ℚ) ≤ a := (by exact_mod_cast ha); rw [one_lt_div (by linarith)]; linarith

/-! ### Block 1 — Exact last-step identity and Sylvester–Fermat gap over `ℕ`/`ℚ` -/

/-- **[Block 1 — T1]** Exact natural-number last-step gap for a sub-2 totient product. -/
theorem sub_two_prod_last_step_gap {N D x : ℕ} (hD : 1 ≤ D) (hx : 2 ≤ x) (hND : N < 2 * D)
    (hstep : N * x < 2 * D * (x - 1)) : D * (x - 1) ≤ 2 * D ^ 2 * (2 * D * (x - 1) - N * x) := by
  set g : ℕ := 2 * D - N; set r : ℕ := 2 * D * (x - 1) - N * x
  have hg : 1 ≤ g := (by omega); have hr : 1 ≤ r := (by omega)
  have h1 : g * (x - 1) + g = g * x := (by rw [← mul_add_one, Nat.sub_add_cancel (by omega)])
  have h2 : g * x + N * x = 2 * D * x := (by rw [← add_mul]; exact congrArg (· * x) (by omega))
  have h3 : 2 * D * x = 2 * D * (x - 1) + 2 * D := (by rw [← mul_add_one, Nat.sub_add_cancel (by omega)])
  have hr_mul : r - 1 ≤ 2 * D * (r - 1) := Nat.le_mul_of_pos_left (r - 1) (by omega)
  have h2Dr : 2 * D * (r - 1) + 2 * D = 2 * D * r := (by rw [← mul_add_one, Nat.sub_add_cancel hr])
  have hstep2 : 2 * D * r ≤ g * (2 * D * r) := Nat.le_mul_of_pos_left (2 * D * r) hg
  calc D * (x - 1) ≤ D * (2 * D * r) := Nat.mul_le_mul_left D (Nat.le_of_mul_le_mul_left (by omega) hg)
    _ = 2 * D ^ 2 * r := by ring

private theorem sub_two_prod_fermat_exact_three {a b c : ℕ} (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hlt : ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) * ((c : ℚ) / ((c : ℚ) - 1)) < 2) :
    (1 / 128 : ℚ) ≤ 2 - ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) * ((c : ℚ) / ((c : ℚ) - 1)) := by
  have hclose : ∀ x₀ y₀ z₀ : ℕ, 2 ≤ x₀ → 2 ≤ y₀ → 2 ≤ z₀ → x₀ ≤ a → y₀ ≤ b → z₀ ≤ c →
      ((x₀ : ℚ) / ((x₀ : ℚ) - 1)) * ((y₀ : ℚ) / ((y₀ : ℚ) - 1)) * ((z₀ : ℚ) / ((z₀ : ℚ) - 1)) ≤ 255 / 128 →
      (1 / 128 : ℚ) ≤ 2 - ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) * ((c : ℚ) / ((c : ℚ) - 1)) := fun x₀ y₀ z₀ hx₀ hy₀ hz₀ hxa hyb hzc h255 ↦ by
    have h1 := totient_ratio_anti hx₀ hxa; have h2 := totient_ratio_anti hy₀ hyb; have h3 := totient_ratio_anti hz₀ hzc
    have ha0 := le_trans zero_le_one (totient_ratio_gt_one ha).le; have hb0 := le_trans zero_le_one (totient_ratio_gt_one (show 2 ≤ b by omega)).le
    have hc0 := le_trans zero_le_one (totient_ratio_gt_one (show 2 ≤ c by omega)).le
    have := mul_le_mul (mul_le_mul h1 h2 hb0 (le_trans ha0 h1)) h3 hc0 (mul_nonneg (le_trans ha0 h1) (le_trans hb0 h2)); linarith
  have ha3 : 3 ≤ a := by
    by_contra hlt3; have ha2 : a = 2 := (by omega); subst ha2
    have hb1 := totient_ratio_gt_one (show 2 ≤ b by omega); have hc1 := totient_ratio_gt_one (show 2 ≤ c by omega); norm_num at hlt; nlinarith
  have hc_ge : ∀ (r : ℚ) (c₀ : ℕ), 0 < r → r * ((c : ℚ) / ((c : ℚ) - 1)) < 2 → 2 ≤ r * ((c₀ : ℚ) / ((c₀ : ℚ) - 1)) → c₀ + 1 ≤ c := fun r c₀ hr hltc hge2 ↦ by
    by_contra hle; have := mul_le_mul_of_nonneg_left (totient_ratio_anti (show 2 ≤ c by omega) (show c ≤ c₀ by omega)) hr.le; linarith
  by_cases ha5 : 5 ≤ a
  · exact hclose 5 5 5 (by decide) (by decide) (by decide) ha5 (by omega) (by omega) (by norm_num)
  · rcases (show a = 3 ∨ a = 4 by omega) with rfl | rfl
    · have hb5 : 5 ≤ b := by by_contra hlt5; have hb4 : b = 4 := (by omega); subst hb4; have := totient_ratio_gt_one (show 2 ≤ c by omega); norm_num at hlt; linarith
      by_cases hb9 : 9 ≤ b
      · exact hclose 3 9 9 (by decide) (by decide) (by decide) le_rfl hb9 (by omega) (by norm_num)
      · rcases (show b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 by omega) with rfl | rfl | rfl | rfl
        · exact hclose 3 5 17 (by decide) (by decide) (by decide) le_rfl le_rfl (hc_ge (15 / 8) 16 (by norm_num) (by norm_num at hlt; linarith) (by norm_num)) (by norm_num)
        · exact hclose 3 6 11 (by decide) (by decide) (by decide) le_rfl le_rfl (hc_ge (9 / 5) 10 (by norm_num) (by norm_num at hlt; linarith) (by norm_num)) (by norm_num)
        · exact hclose 3 7 9 (by decide) (by decide) (by decide) le_rfl le_rfl (hc_ge (7 / 4) 8 (by norm_num) (by norm_num at hlt; linarith) (by norm_num)) (by norm_num)
        · exact hclose 3 8 9 (by decide) (by decide) (by decide) le_rfl le_rfl (by omega) (by norm_num)
    · by_cases hb6 : 6 ≤ b
      · exact hclose 4 6 6 (by decide) (by decide) (by decide) le_rfl hb6 (by omega) (by norm_num)
      · have hb5 : b = 5 := (by omega); subst hb5
        exact hclose 4 5 7 (by decide) (by decide) (by decide) le_rfl le_rfl (hc_ge (5 / 3) 6 (by norm_num) (by norm_num at hlt; linarith) (by norm_num)) (by norm_num)

/-- **[Block 1 — T2]** Universal Sylvester–Fermat sub-2 gap over pure `ℕ`/`ℚ` for any nonempty
`Finset ℕ` with elements `≥ 2` and totient product `< 2`, together with the sharp Fermat bounds
`1/2`, `1/8`, `1/128` for cardinalities `1, 2, 3`. -/
theorem sub_two_prod_sylvester_gap {S : Finset ℕ} (hk : 1 ≤ S.card) (hx : ∀ x ∈ S, 2 ≤ x)
    (hlt : ∏ x ∈ S, (x : ℚ) / ((x : ℚ) - 1) < 2) :
    (1 : ℚ) / (2 * (4 * (S.card : ℚ)) ^ (2 ^ S.card - 2)) ≤ 2 - ∏ x ∈ S, (x : ℚ) / ((x : ℚ) - 1) ∧
    (S.card = 1 → (1 / 2 : ℚ) ≤ 2 - ∏ x ∈ S, (x : ℚ) / ((x : ℚ) - 1)) ∧
    (S.card = 2 → (1 / 8 : ℚ) ≤ 2 - ∏ x ∈ S, (x : ℚ) / ((x : ℚ) - 1)) ∧
    (S.card = 3 → (1 / 128 : ℚ) ≤ 2 - ∏ x ∈ S, (x : ℚ) / ((x : ℚ) - 1)) := by
  classical
  set k : ℕ := S.card; set L : List ℕ := S.sort (· ≤ ·); have hL_len : L.length = k := Finset.length_sort (· ≤ ·)
  set f : ℕ → ℕ := fun i ↦ L.getD i 2; set g : ℕ → ℚ := fun x ↦ (x : ℚ) / ((x : ℚ) - 1)
  have hP_eq : ∏ x ∈ S, g x = ∏ i ∈ range k, g (f i) := finset_prod_eq_sort_range S g
  have hf_ge2 : ∀ i < k, 2 ≤ f i := fun i hi ↦ by
    have hiL : i < L.length := (by omega); rw [show f i = L[i]'hiL from list_getD_eq L i hiL]
    exact hx _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiL))
  have hf_lt : ∀ i j, i < j → j < k → f i < f j := fun i j hij hjk ↦ by
    have hiL : i < L.length := (by omega); have hjL : j < L.length := (by omega)
    rw [show f i = L[i]'hiL from list_getD_eq L i hiL, show f j = L[j]'hjL from list_getD_eq L j hjL]
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hiL hjL hij)
      (List.pairwise_iff_getElem.mp (Finset.sort_nodup S (· ≤ ·)) i j hiL hjL hij)
  set N : ℕ → ℕ := fun j ↦ ∏ i ∈ range j, f i; set D : ℕ → ℕ := fun j ↦ ∏ i ∈ range j, (f i - 1)
  have hD_pos : ∀ j ≤ k, 1 ≤ D j := fun j hj ↦ Finset.one_le_prod fun i hi ↦ by have := hf_ge2 i (by rw [mem_range] at hi; omega); omega
  have hND_eq : ∀ j ≤ k, ((N j : ℚ) / (D j : ℚ)) = ∏ i ∈ range j, g (f i) := fun j hj ↦ by
    dsimp only [N, D, g]; rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    exact prod_congr rfl fun i hi ↦ by have := hf_ge2 i (by rw [mem_range] at hi; omega); rw [Nat.cast_sub (by omega : 1 ≤ f i), Nat.cast_one]
  have htail_ge1 : ∀ j ≤ k, (1 : ℚ) ≤ ∏ i ∈ Ico j k, g (f i) := fun j _ ↦
    rat_one_le_prod (Ico j k) (fun i ↦ g (f i)) fun i hi ↦ (totient_ratio_gt_one (hf_ge2 i (mem_Ico.mp hi).2)).le
  have hN_lt_2D : ∀ j ≤ k, N j < 2 * D j := fun j hj ↦ by
    have hDq : (0 : ℚ) < D j := (by exact_mod_cast hD_pos j hj)
    have hleP : (N j : ℚ) / (D j : ℚ) ≤ ∏ x ∈ S, g x := by
      rw [hP_eq, ← prod_range_mul_prod_Ico_st (fun i ↦ g (f i)) hj, ← hND_eq j hj]
      exact le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) hDq.le) (htail_ge1 j hj)
    have hlt2 : (N j : ℚ) / (D j : ℚ) < 2 := lt_of_le_of_lt hleP hlt; rw [div_lt_iff₀ hDq] at hlt2; exact_mod_cast hlt2
  have hD_ind : ∀ m ≤ k, (∀ i < m, f i < 4 * (k - i) * D i) → ∀ j ≤ m, D j ≤ (4 * k) ^ (2 ^ j - 1) := by
    intro m hm hsmall j hj; induction j with
    | zero => dsimp only [D]; simp only [range_zero, prod_empty, pow_zero, Nat.sub_self, le_refl]
    | succ j ih =>
      have hDj := ih (by omega); have hfj := hsmall j (by omega)
      have hstep_f : f j - 1 ≤ 4 * k * D j := (by have := Nat.mul_le_mul_right (D j) (Nat.mul_le_mul_left 4 (Nat.sub_le k j)); omega)
      have hexp : 2 * (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := (by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; rw [pow_succ']; omega)
      calc D (j + 1) = D j * (f j - 1) := prod_range_succ (fun i ↦ f i - 1) j
        _ ≤ D j * (4 * k * D j) := Nat.mul_le_mul_left (D j) hstep_f
        _ = D j ^ 2 * (4 * k) := by ring
        _ ≤ ((4 * k) ^ (2 ^ j - 1)) ^ 2 * (4 * k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hDj 2)
        _ = (4 * k) ^ (2 ^ (j + 1) - 1) := by rw [← pow_mul, mul_comm (2 ^ j - 1) 2, ← pow_succ, hexp]
  have huniv : (1 : ℚ) / (2 * (4 * (k : ℚ)) ^ (2 ^ k - 2)) ≤ 2 - ∏ x ∈ S, g x := by
    have hexp_k : 2 * (2 ^ (k - 1) - 1) = 2 ^ k - 2 := by
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; have : 2 ^ k = 2 * 2 ^ (k - 1) := (by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']); omega
    by_cases hbranch : ∃ j < k - 1, 4 * (k - j) * D j ≤ f j
    · set j := Nat.find hbranch; have hj_spec := Nat.find_spec hbranch; have hj_le : j ≤ k := (by omega)
      have hDj_le_M : D j ≤ (4 * k) ^ (2 ^ k - 2) := by
        have hbd := hD_ind j hj_le (fun i hi ↦ not_le.mp fun hle ↦ Nat.find_min hbranch hi ⟨lt_trans hi hj_spec.1, hle⟩) j le_rfl
        have : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega); have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
        exact le_trans hbd (Nat.pow_le_pow_right (by omega) (by omega))
      set Q : ℚ := ∏ i ∈ Ico j k, g (f i); set Qinv : ℚ := ∏ i ∈ Ico j k, (1 - (1 : ℚ) / (f i : ℚ))
      have hW := weierstrass_prod_ge (Ico j k) (fun i ↦ (1 : ℚ) / (f i : ℚ)) fun i hi ↦ by
        have hi2 : (2 : ℚ) ≤ f i := (by exact_mod_cast hf_ge2 i (mem_Ico.mp hi).2); exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
      have hkj_pos : (0 : ℚ) < ((k - j : ℕ) : ℚ) := (by exact_mod_cast (show 0 < k - j by omega))
      have hDj_ge1 : (1 : ℚ) ≤ (D j : ℚ) := (by exact_mod_cast hD_pos j hj_le)
      have hDj_pos : (0 : ℚ) < (D j : ℚ) := (by linarith); have h4D1_pos : (0 : ℚ) < 4 * (D j : ℚ) - 1 := (by linarith)
      have hsum_le : ∑ i ∈ Ico j k, (1 : ℚ) / (f i : ℚ) ≤ 1 / (4 * (D j : ℚ)) := by
        calc ∑ i ∈ Ico j k, (1 : ℚ) / (f i : ℚ)
            ≤ ∑ _i ∈ Ico j k, (1 : ℚ) / (4 * ((k - j : ℕ) : ℚ) * (D j : ℚ)) := sum_le_sum fun i hi ↦
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_trans hj_spec.2 ((eq_or_lt_of_le (mem_Ico.mp hi).1).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hf_lt j i h (mem_Ico.mp hi).2).le)))
          _ = ((k - j : ℕ) : ℚ) * (1 / (4 * ((k - j : ℕ) : ℚ) * (D j : ℚ))) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ = 1 / (4 * (D j : ℚ)) := by field_simp [hkj_pos.ne', hDj_pos.ne']
      have hQinv_ge : (4 * (D j : ℚ) - 1) / (4 * (D j : ℚ)) ≤ Qinv := (by have : 1 - 1 / (4 * (D j : ℚ)) = (4 * (D j : ℚ) - 1) / (4 * (D j : ℚ)) := (by field_simp [hDj_pos.ne']); linarith)
      have hQinv_mul : Qinv * Q = 1 := by
        dsimp only [Qinv, Q, g]; rw [← prod_mul_distrib]; exact prod_eq_one fun i hi ↦ by
          have hi2 : (2 : ℚ) ≤ f i := (by exact_mod_cast hf_ge2 i (mem_Ico.mp hi).2); field_simp [show (f i : ℚ) ≠ 0 by linarith, show (f i : ℚ) - 1 ≠ 0 by linarith]
      have hQ_le : Q ≤ (4 * (D j : ℚ)) / (4 * (D j : ℚ) - 1) := by
        rw [le_div_iff₀ h4D1_pos]; have hmul := mul_le_mul_of_nonneg_right hQinv_ge (le_trans zero_le_one (htail_ge1 j hj_le))
        rw [hQinv_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℚ) < 4 * (D j : ℚ))] at hmul; linarith
      have hP_le : ∏ x ∈ S, g x ≤ (4 * (2 * (D j : ℚ) - 1)) / (4 * (D j : ℚ) - 1) := by
        have hNj_le : (N j : ℚ) ≤ 2 * (D j : ℚ) - 1 := (by have : (N j : ℚ) + 1 ≤ 2 * (D j : ℚ) := (by exact_mod_cast hN_lt_2D j hj_le); linarith)
        have h1 : ∏ x ∈ S, g x ≤ ((2 * (D j : ℚ) - 1) / (D j : ℚ)) * ((4 * (D j : ℚ)) / (4 * (D j : ℚ) - 1)) := by
          rw [hP_eq, ← prod_range_mul_prod_Ico_st (fun i ↦ g (f i)) hj_le, ← hND_eq j hj_le]
          exact mul_le_mul (div_le_div_of_nonneg_right hNj_le hDj_pos.le) hQ_le (le_trans zero_le_one (htail_ge1 j hj_le)) (div_nonneg (by linarith) hDj_pos.le)
        have h2 : ((2 * (D j : ℚ) - 1) / (D j : ℚ)) * ((4 * (D j : ℚ)) / (4 * (D j : ℚ) - 1)) = (4 * (2 * (D j : ℚ) - 1)) / (4 * (D j : ℚ) - 1) := by
          rw [div_mul_div_comm, show (2 * (D j : ℚ) - 1) * (4 * (D j : ℚ)) = (4 * (2 * (D j : ℚ) - 1)) * (D j : ℚ) by ring, mul_comm (D j : ℚ), mul_div_mul_right _ _ hDj_pos.ne']
        linarith
      have hgap_Dj : (1 : ℚ) / (2 * (D j : ℚ)) ≤ 2 - ∏ x ∈ S, g x := by
        have hsimp : 2 - (4 * (2 * (D j : ℚ) - 1)) / (4 * (D j : ℚ) - 1) = 2 / (4 * (D j : ℚ) - 1) := (by rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff h4D1_pos.ne']; ring)
        have h2sub : (1 : ℚ) / (2 * (D j : ℚ)) ≤ 2 / (4 * (D j : ℚ) - 1) := (by rw [div_le_div_iff₀ (by positivity) h4D1_pos]; linarith)
        linarith
      exact le_trans (one_div_le_one_div_of_le (by positivity) (by have : (D j : ℚ) ≤ (4 * (k : ℚ)) ^ (2 ^ k - 2) := (by exact_mod_cast hDj_le_M); linarith)) hgap_Dj
    · have hDk1_sq : D (k - 1) ^ 2 ≤ (4 * k) ^ (2 ^ k - 2) := by
        have hDk1 := hD_ind (k - 1) (by omega) (fun i hi ↦ not_le.mp fun hle ↦ hbranch ⟨i, hi, hle⟩) (k - 1) le_rfl
        calc D (k - 1) ^ 2 ≤ ((4 * k) ^ (2 ^ (k - 1) - 1)) ^ 2 := Nat.pow_le_pow_left hDk1 2
          _ = (4 * k) ^ (2 ^ k - 2) := by rw [← pow_mul, mul_comm (2 ^ (k - 1) - 1) 2, hexp_k]
      set N₀ := N (k - 1); set D₀ := D (k - 1); set x₀ := f (k - 1)
      have hD₀_ge1 : 1 ≤ D₀ := hD_pos (k - 1) (by omega); have hx₀_ge2 : 2 ≤ x₀ := hf_ge2 (k - 1) (by omega)
      have hD₀q : (1 : ℚ) ≤ D₀ := (by exact_mod_cast hD₀_ge1); have hx₀q : (2 : ℚ) ≤ x₀ := (by exact_mod_cast hx₀_ge2)
      have hden_pos : (0 : ℚ) < (D₀ : ℚ) * ((x₀ : ℚ) - 1) := mul_pos (by linarith) (by linarith)
      have hP_last : ∏ x ∈ S, g x = ((N₀ : ℚ) * (x₀ : ℚ)) / ((D₀ : ℚ) * ((x₀ : ℚ) - 1)) := by
        rw [hP_eq, show k = (k - 1) + 1 by omega, prod_range_succ, ← hND_eq (k - 1) (by omega)]; dsimp only [g, N₀, D₀, x₀]; rw [div_mul_div_comm]
      have hstep_nat : N₀ * x₀ < 2 * D₀ * (x₀ - 1) := by
        have hlt_q : ((N₀ : ℚ) * (x₀ : ℚ)) / ((D₀ : ℚ) * ((x₀ : ℚ) - 1)) < 2 := hP_last ▸ hlt; rw [div_lt_iff₀ hden_pos] at hlt_q
        have hsub : ((x₀ - 1 : ℕ) : ℚ) = (x₀ : ℚ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ x₀), Nat.cast_one])
        exact_mod_cast (show ((N₀ * x₀ : ℕ) : ℚ) < ((2 * D₀ * (x₀ - 1) : ℕ) : ℚ) by push_cast; rw [hsub]; linarith)
      have hgap_q : ((D₀ : ℚ) * ((x₀ : ℚ) - 1)) ≤ 2 * (D₀ : ℚ) ^ 2 * (2 * (D₀ : ℚ) * ((x₀ : ℚ) - 1) - (N₀ : ℚ) * (x₀ : ℚ)) := by
        have hcast : ((D₀ * (x₀ - 1) : ℕ) : ℚ) ≤ ((2 * D₀ ^ 2 * (2 * D₀ * (x₀ - 1) - N₀ * x₀) : ℕ) : ℚ) := by
          exact_mod_cast sub_two_prod_last_step_gap hD₀_ge1 hx₀_ge2 (hN_lt_2D (k - 1) (by omega)) hstep_nat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hstep_nat.le,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ x₀), Nat.cast_one] at hcast; exact hcast
      have hgap_D₀ : (1 : ℚ) / (2 * (D₀ : ℚ) ^ 2) ≤ 2 - ∏ x ∈ S, g x := by
        have hsub_eq : 2 - ((N₀ : ℚ) * (x₀ : ℚ)) / ((D₀ : ℚ) * ((x₀ : ℚ) - 1)) = (2 * (D₀ : ℚ) * ((x₀ : ℚ) - 1) - (N₀ : ℚ) * (x₀ : ℚ)) / ((D₀ : ℚ) * ((x₀ : ℚ) - 1)) := (by rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden_pos.ne']; ring)
        rw [hP_last, hsub_eq, div_le_div_iff₀ (by positivity) hden_pos]; linarith
      exact le_trans (one_div_le_one_div_of_le (by positivity) (by have : (D₀ : ℚ) ^ 2 ≤ (4 * (k : ℚ)) ^ (2 ^ k - 2) := (by exact_mod_cast hDk1_sq); linarith)) hgap_D₀
  refine ⟨huniv, fun hc1 ↦ by have : (1 : ℚ) / (2 * (4 * (k : ℚ)) ^ (2 ^ k - 2)) = 1 / 2 := (by rw [hc1]; norm_num); linarith, ?_, ?_⟩
  · intro hc2; rw [hP_eq, hc2, prod_range_succ, prod_range_one] at hlt ⊢
    set a := f 0; set b := f 1; have ha2 : 2 ≤ a := hf_ge2 0 (by omega); have hab : a < b := hf_lt 0 1 (by decide) (by omega)
    have ha3 : 3 ≤ a := by by_contra hlt3; have ha_eq2 : a = 2 := (by omega); have := totient_ratio_gt_one (show 2 ≤ b by omega); dsimp only [g] at hlt; rw [ha_eq2] at hlt; norm_num at hlt; linarith
    by_cases ha4 : 4 ≤ a
    · have hmul := mul_le_mul (totient_ratio_anti (by decide : 2 ≤ 4) ha4) (totient_ratio_anti (by decide : 2 ≤ 5) (show 5 ≤ b by omega)) (le_trans zero_le_one (totient_ratio_gt_one (by omega)).le) (by norm_num)
      dsimp only [g] at hmul ⊢; norm_num at hmul; linarith
    · have ha_eq3 : a = 3 := (by omega)
      have hb5 : 5 ≤ b := by by_contra hlt5; have hb_eq4 : b = 4 := (by omega); dsimp only [g] at hlt; rw [ha_eq3, hb_eq4] at hlt; norm_num at hlt
      have h2 := totient_ratio_anti (by decide : 2 ≤ 5) hb5; dsimp only [g] at h2 ⊢; rw [ha_eq3]; norm_num at h2 ⊢; linarith
  · intro hc3; rw [hP_eq, hc3, prod_range_succ, prod_range_succ, prod_range_one] at hlt ⊢
    exact sub_two_prod_fermat_exact_three (hf_ge2 0 (by omega)) (hf_lt 0 1 (by decide) (by omega)) (hf_lt 1 2 (by decide) (by omega)) hlt

/-! ### Block 2 — Global Sub-2 / Super-2 dichotomy and `ω(m)`-independent exponent barrier -/

private theorem odd_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ S, Odd (f i)) :
    Odd (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact odd_one
  | insert a s ha ih => rw [prod_insert ha]; exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **[Block 2 — T1]** Parity non-attainment: `∏ q ∈ S, q / (q - 1) ≠ 2` for odd integers `q ≥ 3`. -/
theorem odd_totient_prod_ne_two {S : Finset ℕ} (hS : ∀ q ∈ S, Odd q ∧ 3 ≤ q) : ∏ q ∈ S, (q : ℚ) / ((q : ℚ) - 1) ≠ 2 := by
  intro heq
  have hden_pos : (0 : ℚ) < ∏ q ∈ S, ((q : ℚ) - 1) := prod_pos fun q hq ↦ by have : (3 : ℚ) ≤ q := (by exact_mod_cast (hS q hq).2); linarith
  rw [prod_div_distrib, div_eq_iff hden_pos.ne'] at heq
  have hden_cast : ∏ q ∈ S, ((q : ℚ) - 1) = ((∏ q ∈ S, (q - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun q hq ↦ by rw [Nat.cast_sub (by have := (hS q hq).2; omega : 1 ≤ q), Nat.cast_one]
  rw [← Nat.cast_prod, hden_cast] at heq; have hnat : ∏ q ∈ S, q = 2 * ∏ q ∈ S, (q - 1) := (by exact_mod_cast heq)
  exact (Nat.not_even_iff_odd.mpr (odd_finset_prod S id fun q hq ↦ (hS q hq).1)) (hnat ▸ even_two_mul _)

private theorem odd_cube_inv_tail_lt {b : ℕ} (hb_odd : Odd b) (hb1 : 1 ≤ b) {S : Finset ℕ} (hS : ∀ q ∈ S, Odd q ∧ b + 2 ≤ q) :
    ∑ q ∈ S, (1 : ℚ) / (q : ℚ) ^ 3 < 1 / (4 * (b : ℚ) ^ 2) := by
  set M : ℕ := (S.sup id - b) / 2 + 1
  have hsub : S ⊆ (range M).image (fun j ↦ b + 2 * (j + 1)) := fun q hq ↦ by
    obtain ⟨hq_odd, hq_ge⟩ := hS q hq; have hq_le : q ≤ S.sup id := Finset.le_sup (f := id) hq
    have := Nat.odd_iff.mp hb_odd; have := Nat.odd_iff.mp hq_odd; exact mem_image.mpr ⟨(q - b - 2) / 2, mem_range.mpr (by omega), by omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℚ) / (q : ℚ) ^ 3) hsub fun _ _ _ ↦ by positivity
  rw [sum_image (fun _ _ _ _ h ↦ by omega)] at h1
  have htel : ∑ j ∈ range M, ((1 : ℚ) / ((b + 2 * j : ℕ) : ℚ) ^ 2 - (1 : ℚ) / ((b + 2 * (j + 1) : ℕ) : ℚ) ^ 2) =
      (1 : ℚ) / (b : ℚ) ^ 2 - (1 : ℚ) / ((b + 2 * M : ℕ) : ℚ) ^ 2 := by
    induction M with | zero => simp only [range_zero, sum_empty, mul_zero, add_zero, sub_self] | succ M ih => rw [sum_range_succ, ih]; ring
  have h2 : ∑ j ∈ range M, (1 : ℚ) / ((b + 2 * (j + 1) : ℕ) : ℚ) ^ 3 ≤ (1 / 4 : ℚ) * ((1 : ℚ) / (b : ℚ) ^ 2 - (1 : ℚ) / ((b + 2 * M : ℕ) : ℚ) ^ 2) := by
    rw [← htel, mul_sum]; refine sum_le_sum fun j _ ↦ ?_
    set x : ℚ := ((b + 2 * j : ℕ) : ℚ); have hx1 : (1 : ℚ) ≤ x := (by dsimp only [x]; exact_mod_cast (show 1 ≤ b + 2 * j by omega))
    rw [show ((b + 2 * (j + 1) : ℕ) : ℚ) = x + 2 by dsimp only [x]; push_cast; ring]
    have hdiff : (1 / 4 : ℚ) * (1 / x ^ 2 - 1 / (x + 2) ^ 2) - 1 / (x + 2) ^ 3 = (3 * x + 2) / (x ^ 2 * (x + 2) ^ 3) := (by have hx0 : x ≠ 0 := (by linarith); have hx20 : x + 2 ≠ 0 := (by linarith); field_simp; ring)
    have hnn : (0 : ℚ) ≤ (3 * x + 2) / (x ^ 2 * (x + 2) ^ 3) := (by positivity); linarith
  have htail_pos : (0 : ℚ) < (1 : ℚ) / ((b + 2 * M : ℕ) : ℚ) ^ 2 := (by have : (1 : ℚ) ≤ ((b + 2 * M : ℕ) : ℚ) := (by exact_mod_cast (show 1 ≤ b + 2 * M by omega)); positivity)
  have heq : (1 / 4 : ℚ) * ((1 : ℚ) / (b : ℚ) ^ 2) = 1 / (4 * (b : ℚ) ^ 2) := (by ring); linarith

/-- **[Block 2 — T2]** Exact telescoping upper bound for odd inverse cubes. -/
theorem odd_cube_inv_telescoping_bound {a : ℕ} (ha_odd : Odd a) (ha3 : 3 ≤ a) {S : Finset ℕ} (hS : ∀ q ∈ S, Odd q ∧ a ≤ q) :
    ∑ q ∈ S, (1 : ℚ) / (q : ℚ) ^ 3 < (a + 4 : ℚ) / (4 * (a : ℚ) ^ 3) := by
  have htail := odd_cube_inv_tail_lt ha_odd (by omega) (S := S.erase a) fun q hq ↦ by
    obtain ⟨hne, hqS⟩ := mem_erase.mp hq; obtain ⟨hq_odd, hqa⟩ := hS q hqS; have := Nat.odd_iff.mp ha_odd; have := Nat.odd_iff.mp hq_odd; exact ⟨hq_odd, by omega⟩
  have hsum_le : ∑ q ∈ S, (1 : ℚ) / (q : ℚ) ^ 3 ≤ (1 : ℚ) / (a : ℚ) ^ 3 + ∑ q ∈ S.erase a, (1 : ℚ) / (q : ℚ) ^ 3 := by
    by_cases haS : a ∈ S
    · rw [add_sum_erase S (fun q : ℕ ↦ (1 : ℚ) / (q : ℚ) ^ 3) haS]
    · rw [erase_eq_of_notMem haS]; linarith [show (0 : ℚ) ≤ 1 / (a : ℚ) ^ 3 by positivity]
  have haq : (3 : ℚ) ≤ a := (by exact_mod_cast ha3)
  have hrhs : (1 : ℚ) / (a : ℚ) ^ 3 + 1 / (4 * (a : ℚ) ^ 2) = (a + 4 : ℚ) / (4 * (a : ℚ) ^ 3) := (by have ha0 : (a : ℚ) ≠ 0 := (by linarith); field_simp; ring); linarith

private theorem params_basic_facts {n : ℕ} (P : OddPerfectParams n) :
    1 < P.m ∧ Odd P.m ∧ Odd n ∧ (∀ q ∈ P.m.primeFactors, q.Prime ∧ Odd q ∧ 3 ≤ q ∧ 1 ≤ P.m.factorization q) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hα1 : 1 ≤ P.α := (by have := P.hα4; omega)
  have hm_gt1 : 1 < P.m := by
    by_contra hle; have hm1 : P.m = 1 := (by omega); have hσ1 : σ 1 (P.m ^ 2) = 1 := (by rw [hm1]; decide)
    have hsm : σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 := P.hsigma_m
    have hpα : 5 ≤ P.p ^ P.α := le_trans hp5 (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right P.hp_prime.pos hα1))
    have : 5 ≤ P.p ^ P.α * P.s * P.u ^ 2 := by
      calc 5 = 5 * 1 := (mul_one 5).symm
        _ ≤ P.p ^ P.α * (P.s * P.u ^ 2) := Nat.mul_le_mul hpα (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
        _ = P.p ^ P.α * P.s * P.u ^ 2 := by ring
    omega
  have hmod4_sum : ∀ k : ℕ, (∑ i ∈ range (k + 1), P.p ^ i) % 4 = (k + 1) % 4 := by
    have hp4 : ∀ i : ℕ, P.p ^ i % 4 = 1 := fun i ↦ by induction i with | zero => rfl | succ i ih => rw [pow_succ, Nat.mul_mod, ih, P.hp4]
    intro k; induction k with | zero => rw [range_one, sum_singleton, pow_zero]; rfl | succ k ih => rw [sum_range_succ, Nat.add_mod, ih, hp4]; omega
  have hσp_mod4 : (2 * P.s * P.v ^ 2) % 4 = 2 := (by rw [← P.hsigma_p, sigma_one_prime_pow P.hp_prime, hmod4_sum P.α]; have := P.hα4; omega)
  have hs_odd : Odd P.s := by rw [Nat.odd_iff]; by_contra hs2; rcases Nat.dvd_of_mod_eq_zero (by omega : P.s % 2 = 0) with ⟨a, ha⟩; have : 2 * P.s * P.v ^ 2 = 4 * (a * P.v ^ 2) := (by rw [ha]; ring); omega
  have hv_odd : Odd P.v := by rw [Nat.odd_iff]; by_contra hv2; rcases Nat.dvd_of_mod_eq_zero (by omega : P.v % 2 = 0) with ⟨b, hb⟩; have : 2 * P.s * P.v ^ 2 = 4 * (2 * P.s * b ^ 2) := (by rw [hb]; ring); omega
  have hgeom_odd : ∀ q e : ℕ, Odd (∑ i ∈ range (2 * e + 1), q ^ i) := fun q e ↦ by
    induction e with
    | zero => simp only [mul_zero, zero_add, range_one, sum_singleton, pow_zero]; exact odd_one
    | succ e ih =>
      rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc, show q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1) = q ^ (2 * e + 1) * (1 + q) by rw [pow_succ]; ring]
      exact (Nat.even_or_odd q).elim (fun hq ↦ ih.add_even ((hq.pow_of_ne_zero (by omega)).mul_right _)) (fun hq ↦ ih.add_even ((odd_one.add_odd hq).mul_left _))
  have hσm_odd : Odd (σ 1 (P.m ^ 2)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne')]; refine odd_finset_prod _ _ fun q hq ↦ ?_
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sigma_one_prime_pow (Nat.prime_of_mem_primeFactors hq)]; exact hgeom_odd q (P.m.factorization q)
  have hu_odd : Odd P.u := by rw [Nat.odd_iff]; by_contra hu2; exact (Nat.not_even_iff_odd.mpr hσm_odd) (even_iff_two_dvd.mpr (by rw [P.hsigma_m]; exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero (by omega)) (by decide : 2 ≠ 0)) _))
  have hm_odd : Odd P.m := (hs_odd.mul hu_odd).mul hv_odd
  refine ⟨hm_gt1, hm_odd, by rw [P.hn_eq]; exact ((Nat.odd_iff.mpr (by have := P.hp4; omega)).pow).mul hm_odd.pow, fun q hq ↦ ?_⟩
  have hq_pr := Nat.prime_of_mem_primeFactors hq; have hq_odd := Odd.of_dvd_nat hm_odd (Nat.dvd_of_mem_primeFactors hq)
  exact ⟨hq_pr, hq_odd, by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega, (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)⟩

/-- **[Block 2 — T3]** Global Sub-2 / Super-2 dichotomy for EVERY odd perfect number (all `α`,
both `p < m` and `m < p`), combining the Sylvester–Fermat gap in Regime I with the Weierstrass
and `ω(m)`-independent minimal-exponent barrier in Regime II. -/
theorem opn_global_sub_super_two_dichotomy (n : ℕ) (P : OddPerfectParams n) :
    let T : ℚ := ∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
    T ≠ 2 ∧
    (T < 2 → (P.p : ℚ) < 4 * (4 * (P.m.primeFactors.card : ℚ)) ^ (2 ^ P.m.primeFactors.card - 2)) ∧
    (2 < T →
      (1 : ℚ) / ((P.p : ℚ) + 1) < ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) ∧
      (∃ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q + 1) < P.m.primeFactors.card * (P.p + 1)) ∧
      (∀ e_min : ℕ, 1 ≤ e_min → (∀ q ∈ P.m.primeFactors, e_min ≤ P.m.factorization q) →
        4 * P.m.minFac ^ (2 * e_min + 1) < (P.m.minFac + 4) * (P.p + 1))) := by
  obtain ⟨hm_gt1, _, _, hq_info⟩ := params_basic_facts P
  have hm_pos : 0 < P.m := (by omega); have hne_m := Nat.nonempty_primeFactors.mpr hm_gt1
  have hk1 : 1 ≤ P.m.primeFactors.card := Finset.Nonempty.card_pos hne_m
  have hp5 : 5 ≤ P.p := (by have := P.hp_prime.two_le; have := P.hp4; omega); have hα1 : 1 ≤ P.α := (by have := P.hα4; omega)
  have hpq : (5 : ℚ) ≤ P.p := (by exact_mod_cast hp5); have hpα_pos : (0 : ℚ) < ((P.p ^ P.α : ℕ) : ℚ) := (by exact_mod_cast pow_pos P.hp_prime.pos P.α)
  set T : ℚ := ∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
  set F : ℚ := ∏ q ∈ P.m.primeFactors, (1 - (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1))
  set Ip : ℚ := (σ 1 (P.p ^ P.α) : ℚ) / ((P.p ^ P.α : ℕ) : ℚ); set Im : ℚ := (σ 1 (P.m ^ 2) : ℚ) / ((P.m ^ 2 : ℕ) : ℚ)
  have hT_ne2 : T ≠ 2 := odd_totient_prod_ne_two fun q hq ↦ ⟨(hq_info q hq).2.1, (hq_info q hq).2.2.1⟩
  have hIpIm : Ip * Im = 2 := by
    have hσ_nat : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * P.p ^ P.α * P.m ^ 2 := (by rw [P.hsigma_p, P.hsigma_m]; dsimp only [OddPerfectParams.m]; ring)
    have hm2_pos : (0 : ℚ) < ((P.m ^ 2 : ℕ) : ℚ) := (by exact_mod_cast pow_pos hm_pos 2)
    have hq_eq : (σ 1 (P.p ^ P.α) : ℚ) * (σ 1 (P.m ^ 2) : ℚ) = 2 * ((P.p ^ P.α : ℕ) : ℚ) * ((P.m ^ 2 : ℕ) : ℚ) := (by exact_mod_cast hσ_nat)
    dsimp only [Ip, Im]; field_simp [hpα_pos.ne', hm2_pos.ne']; linarith
  have hIm_eq : Im = T * F := by
    have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'; have hpf2 : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
    have hfact2 : ∀ q, (P.m ^ 2).factorization q = 2 * P.m.factorization q := fun q ↦ by rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hσm : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := (by rw [sigma_one_eq_prod_primeFactors hm20, hpf2]; exact prod_congr rfl fun q _ ↦ by rw [hfact2])
    have hm2_prod : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm20]
      rw [Finsupp.prod, Nat.support_factorization, hpf2]; exact prod_congr rfl fun q _ ↦ by rw [hfact2]
    dsimp only [Im, T, F]; rw [hσm, hm2_prod, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun q hq ↦ ?_
    obtain ⟨hq_pr, _, hq3, _⟩ := hq_info q hq; set e := P.m.factorization q
    have hgeom_q : ((q : ℚ) - 1) * (σ 1 (q ^ (2 * e)) : ℚ) = (q : ℚ) ^ (2 * e + 1) - 1 := by
      have hc : ((1 + (q - 1) * σ 1 (q ^ (2 * e)) : ℕ) : ℚ) = ((q ^ (2 * e + 1) : ℕ) : ℚ) := (by exact_mod_cast one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e))
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hq_pr.one_le, Nat.cast_one, Nat.cast_pow] at hc; linarith
    have hqq : (3 : ℚ) ≤ q := (by exact_mod_cast hq3); have hq0 : (q : ℚ) ≠ 0 := (by linarith); have hq1 : (q : ℚ) - 1 ≠ 0 := (by linarith)
    rw [Nat.cast_pow]; field_simp
    calc (σ 1 (q ^ (2 * e)) : ℚ) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * e + 1) = (((q : ℚ) - 1) * (σ 1 (q ^ (2 * e)) : ℚ)) * (q : ℚ) ^ (2 * e + 1) := by ring
      _ = ((q : ℚ) ^ (2 * e + 1) - 1) * (q : ℚ) ^ (2 * e + 1) := by rw [hgeom_q]
      _ = (q : ℚ) ^ (2 * e) * (q : ℚ) * ((q : ℚ) ^ (2 * e + 1) - 1) := by rw [pow_succ]; ring
  have hF_bounds : 0 < F ∧ F < 1 := by
    have hterm : ∀ q ∈ P.m.primeFactors, 0 < 1 - (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) ∧ 1 - (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) < 1 := fun q hq ↦ by
      have hq3 : (3 : ℚ) ≤ q := (by exact_mod_cast (hq_info q hq).2.2.1); exact ⟨by rw [sub_pos, div_lt_one (by positivity)]; exact one_lt_pow₀ (by linarith) (by omega), by rw [sub_lt_self_iff]; positivity⟩
    refine ⟨prod_pos fun q hq ↦ (hterm q hq).1, ?_⟩; obtain ⟨q₀, hq₀⟩ := hne_m; dsimp only [F]; rw [← mul_prod_erase _ _ hq₀]
    have hrest := rat_prod_le_one (P.m.primeFactors.erase q₀) _ (fun q hq ↦ (hterm q (mem_of_mem_erase hq)).1.le) (fun q hq ↦ (hterm q (mem_of_mem_erase hq)).2.le)
    nlinarith [(hterm q₀ hq₀).1, (hterm q₀ hq₀).2]
  have hIp_ub : Ip < (P.p : ℚ) / ((P.p : ℚ) - 1) := by
    have hc : (((P.p - 1) * σ 1 (P.p ^ P.α) : ℕ) : ℚ) < ((P.p * P.p ^ P.α : ℕ) : ℚ) := (by exact_mod_cast (show (P.p - 1) * σ 1 (P.p ^ P.α) < P.p * P.p ^ P.α by have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α; rw [pow_succ'] at h; omega))
    rw [Nat.cast_mul, Nat.cast_sub P.hp_prime.one_le, Nat.cast_one, Nat.cast_mul] at hc; dsimp only [Ip]; rw [div_lt_div_iff₀ hpα_pos (by linarith)]; linarith
  have hIp_lb : ((P.p : ℚ) + 1) / (P.p : ℚ) ≤ Ip := by
    have hsum_ge : P.p ^ (P.α - 1) + P.p ^ P.α ≤ σ 1 (P.p ^ P.α) := by
      rw [sigma_one_prime_pow P.hp_prime]
      have hle := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ P.p ^ i) (show ({P.α - 1, P.α} : Finset ℕ) ⊆ range (P.α + 1) from fun i hi ↦ by simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega) fun _ _ _ ↦ Nat.zero_le _
      rwa [sum_pair (by omega : P.α - 1 ≠ P.α)] at hle
    have hnat : (P.p + 1) * P.p ^ P.α ≤ P.p * σ 1 (P.p ^ P.α) := by
      calc (P.p + 1) * P.p ^ P.α = P.p * (P.p ^ (P.α - 1) + P.p ^ P.α) := by rw [mul_add, ← pow_succ', Nat.sub_add_cancel hα1]; ring
        _ ≤ P.p * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_left P.p hsum_ge
    have hq : ((P.p : ℚ) + 1) * ((P.p ^ P.α : ℕ) : ℚ) ≤ (P.p : ℚ) * (σ 1 (P.p ^ P.α) : ℚ) := (by exact_mod_cast hnat)
    dsimp only [Ip]; rw [div_le_div_iff₀ (by linarith) hpα_pos]; linarith
  refine ⟨hT_ne2, ?_, ?_⟩
  · intro hT_lt2
    have hT_pos : (0 : ℚ) < T := prod_pos fun q hq ↦ lt_trans zero_lt_one (totient_ratio_gt_one (by have := (hq_info q hq).2.2.1; omega))
    have h2_lt : (2 : ℚ) < ((P.p : ℚ) / ((P.p : ℚ) - 1)) * T := (by rw [← hIpIm]; exact mul_lt_mul'' hIp_ub (by rw [hIm_eq]; nlinarith [hF_bounds.2]) (by positivity) (by rw [hIm_eq]; exact (mul_pos hT_pos hF_bounds.1).le))
    have hp_gap : (P.p : ℚ) * (2 - T) < 2 := (by rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at h2_lt; linarith)
    have hsylv := (sub_two_prod_sylvester_gap hk1 (fun q hq ↦ by have := (hq_info q hq).2.2.1; omega) hT_lt2).1
    set M : ℚ := (4 * (P.m.primeFactors.card : ℚ)) ^ (2 ^ P.m.primeFactors.card - 2)
    have hM_pos : (0 : ℚ) < M := (by have : (1 : ℚ) ≤ P.m.primeFactors.card := (by exact_mod_cast hk1); dsimp only [M]; positivity)
    have hmul : (P.p : ℚ) * (1 / (2 * M)) < 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsylv (by linarith)) hp_gap
    rw [mul_one_div, div_lt_iff₀ (by positivity)] at hmul; linarith
  · intro hT_gt2
    have hF_lt : F < (P.p : ℚ) / ((P.p : ℚ) + 1) := by
      have h1 : (((P.p : ℚ) + 1) / (P.p : ℚ)) * (2 * F) < 2 := by
        have : (0 : ℚ) < (((P.p : ℚ) + 1) / (P.p : ℚ)) * F := (by have := hF_bounds.1; positivity)
        have hstep1 : (((P.p : ℚ) + 1) / (P.p : ℚ)) * (2 * F) < (((P.p : ℚ) + 1) / (P.p : ℚ)) * (T * F) := (by nlinarith)
        have hstep2 : (((P.p : ℚ) + 1) / (P.p : ℚ)) * (T * F) ≤ Ip * Im := (by rw [← hIm_eq]; exact mul_le_mul_of_nonneg_right hIp_lb (by rw [hIm_eq]; nlinarith [hF_bounds.1]))
        linarith
      rw [lt_div_iff₀ (by linarith)]; have h2 := mul_lt_mul_of_pos_right h1 (show (0 : ℚ) < P.p by linarith)
      have hsimp : (((P.p : ℚ) + 1) / (P.p : ℚ)) * (2 * F) * (P.p : ℚ) = 2 * (F * ((P.p : ℚ) + 1)) := (by have hp0 : (P.p : ℚ) ≠ 0 := (by linarith); field_simp); rw [hsimp] at h2; linarith
    have hW := weierstrass_prod_ge P.m.primeFactors (fun q ↦ (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1)) fun q hq ↦ by
      have hq3 : (3 : ℚ) ≤ q := (by exact_mod_cast (hq_info q hq).2.2.1); exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by linarith) (by omega)⟩
    have hsum_gt : (1 : ℚ) / ((P.p : ℚ) + 1) < ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) := by
      have heq : 1 - (1 : ℚ) / ((P.p : ℚ) + 1) = (P.p : ℚ) / ((P.p : ℚ) + 1) := (by have hp1 : (P.p : ℚ) + 1 ≠ 0 := (by linarith); field_simp; ring); linarith
    refine ⟨hsum_gt, ?_, ?_⟩
    · by_contra hno
      have hall : ∀ q ∈ P.m.primeFactors, P.m.primeFactors.card * (P.p + 1) ≤ q ^ (2 * P.m.factorization q + 1) := fun q hq ↦ not_lt.mp fun hlt ↦ hno ⟨q, hq, hlt⟩
      have hkq : (1 : ℚ) ≤ P.m.primeFactors.card := (by exact_mod_cast hk1)
      have hle_sum : ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) ≤ (1 : ℚ) / ((P.p : ℚ) + 1) := by
        calc ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1)
            ≤ ∑ _q ∈ P.m.primeFactors, (1 : ℚ) / ((P.m.primeFactors.card : ℚ) * ((P.p : ℚ) + 1)) := sum_le_sum fun q hq ↦ one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hall q hq)
          _ = (P.m.primeFactors.card : ℚ) * (1 / ((P.m.primeFactors.card : ℚ) * ((P.p : ℚ) + 1))) := by rw [sum_const, nsmul_eq_mul]
          _ = (1 : ℚ) / ((P.p : ℚ) + 1) := by have hk0 : (P.m.primeFactors.card : ℚ) ≠ 0 := (by linarith); have hp1 : (P.p : ℚ) + 1 ≠ 0 := (by linarith); field_simp
      linarith
    · intro e_min he_min hall_e; set a := P.m.minFac
      have ha_mem : a ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd P.m, hm_pos.ne'⟩
      obtain ⟨_, ha_odd, ha3, _⟩ := hq_info a ha_mem; have haq : (3 : ℚ) ≤ a := (by exact_mod_cast ha3)
      have ha_le : ∀ q ∈ P.m.primeFactors, a ≤ q := fun q hq ↦ Nat.minFac_le_of_dvd (hq_info q hq).1.two_le (Nat.dvd_of_mem_primeFactors hq)
      have hsum_factor : ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) ≤ (1 / (a : ℚ) ^ (2 * e_min - 2)) * ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ 3 := by
        rw [mul_sum]; refine sum_le_sum fun q hq ↦ ?_
        have hq3 := (hq_info q hq).2.2.1; have hqq : (3 : ℚ) ≤ q := (by exact_mod_cast hq3)
        have hpow_nat : a ^ (2 * e_min - 2) * q ^ 3 ≤ q ^ (2 * P.m.factorization q + 1) := by
          calc a ^ (2 * e_min - 2) * q ^ 3 ≤ q ^ (2 * e_min - 2) * q ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (ha_le q hq) _)
            _ = q ^ (2 * e_min + 1) := by rw [← pow_add, show 2 * e_min - 2 + 3 = 2 * e_min + 1 by omega]
            _ ≤ q ^ (2 * P.m.factorization q + 1) := Nat.pow_le_pow_right (by omega) (by have := hall_e q hq; omega)
        rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow_nat)
      have htele := odd_cube_inv_telescoping_bound ha_odd ha3 fun q hq ↦ ⟨(hq_info q hq).2.1, ha_le q hq⟩
      have hcomb : (1 : ℚ) / ((P.p : ℚ) + 1) < (a + 4 : ℚ) / (4 * (a : ℚ) ^ (2 * e_min + 1)) := by
        have hstep := mul_lt_mul_of_pos_left htele (show (0 : ℚ) < 1 / (a : ℚ) ^ (2 * e_min - 2) by positivity)
        have hadd : (a : ℚ) ^ (2 * e_min - 2) * (a : ℚ) ^ 3 = (a : ℚ) ^ (2 * e_min + 1) := (by rw [← pow_add, show 2 * e_min - 2 + 3 = 2 * e_min + 1 by omega])
        have hpow_eq : (1 / (a : ℚ) ^ (2 * e_min - 2)) * ((a + 4 : ℚ) / (4 * (a : ℚ) ^ 3)) = (a + 4 : ℚ) / (4 * (a : ℚ) ^ (2 * e_min + 1)) := by
          rw [one_div_mul_eq_div, div_div, show 4 * (a : ℚ) ^ 3 * (a : ℚ) ^ (2 * e_min - 2) = 4 * ((a : ℚ) ^ (2 * e_min - 2) * (a : ℚ) ^ 3) by ring, hadd]
        linarith
      rw [div_lt_div_iff₀ (by linarith) (by positivity)] at hcomb
      exact_mod_cast (show ((4 * a ^ (2 * e_min + 1) : ℕ) : ℚ) < (((a + 4) * (P.p + 1) : ℕ) : ℚ) by push_cast; linarith)

/-! ### Block 3 — Optimal Sub-2 forcing, beyond-Sylvester exclusions, and anti-spoof filter -/

/-- **[Block 3 — T1]** Optimal unconditional Sub-2 forcing and beyond-Sylvester prime exclusions. -/
theorem opn_forced_sub_two_small_euler_and_minFac (n : ℕ) (P : OddPerfectParams n) :
    let T : ℚ := ∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
    (P.p = n.minFac → T < 2) ∧ (P.p ∈ ({5, 13, 17} : Finset ℕ) → T < 2) ∧
    (¬ (3 ∣ P.m) → P.p ≤ 73 → T < 2) ∧
    (P.p = 17 → 3 ∣ P.m → 7 ∣ P.m → 11 ∣ P.m → ¬ (13 ∣ P.m) ∧ ¬ (19 ∣ P.m) ∧ ¬ (23 ∣ P.m)) := by
  obtain ⟨hm_gt1, _, _, hq_info⟩ := params_basic_facts P; have hm_pos : 0 < P.m := (by omega)
  obtain ⟨hT_ne2, _, hRegII⟩ := opn_global_sub_super_two_dichotomy n P
  set T : ℚ := ∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
  have hsplit_sub2 : ∀ (B b : ℕ) (A : Finset ℕ), P.p + 1 ≤ B → Odd b → 1 ≤ b →
      (∀ q ∈ P.m.primeFactors, q < b + 2 → q ∈ A) → (∑ q ∈ A, (1 : ℚ) / (q : ℚ) ^ 3) + 1 / (4 * (b : ℚ) ^ 2) ≤ 1 / (B : ℚ) → T < 2 := by
    intro B b A hpB hb_odd hb1 hA hbd; by_contra hnot
    have hcube_le : ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) ≤ ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ 3 :=
      sum_le_sum fun q hq ↦ by obtain ⟨_, _, hq3, he1⟩ := hq_info q hq; have hqq : (3 : ℚ) ≤ q := (by exact_mod_cast hq3); exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by omega) (show 3 ≤ 2 * P.m.factorization q + 1 by omega))
    have hsum_gt := lt_of_lt_of_le (hRegII (lt_of_le_of_ne (not_lt.mp hnot) hT_ne2.symm)).1 hcube_le
    have hlb : (1 : ℚ) / (B : ℚ) ≤ 1 / ((P.p : ℚ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpB)
    set St := P.m.primeFactors.filter (fun q ↦ b + 2 ≤ q)
    have hsub : P.m.primeFactors ⊆ A ∪ St := fun q hq ↦ (le_or_gt (b + 2) q).elim (fun h ↦ mem_union_right A (mem_filter.mpr ⟨hq, h⟩)) (fun h ↦ mem_union_left St (hA q hq h))
    have htail := odd_cube_inv_tail_lt hb_odd hb1 (S := St) fun q hq ↦ by obtain ⟨hqm, hge⟩ := mem_filter.mp hq; exact ⟨(hq_info q hqm).2.1, hge⟩
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℚ) / (q : ℚ) ^ 3) hsub fun _ _ _ ↦ by positivity
    have h2 := sum_union_inter (s₁ := A) (s₂ := St) (f := fun q : ℕ ↦ (1 : ℚ) / (q : ℚ) ^ 3)
    have hnn : (0 : ℚ) ≤ ∑ q ∈ A ∩ St, (1 : ℚ) / (q : ℚ) ^ 3 := sum_nonneg (fun _ _ ↦ by positivity); linarith
  have hcase_minFac : P.p = n.minFac → T < 2 := fun hmin ↦ by
    by_contra hnot; have hbar := (hRegII (lt_of_le_of_ne (not_lt.mp hnot) hT_ne2.symm)).2.2 1 le_rfl fun q hq ↦ (hq_info q hq).2.2.2
    set a := P.m.minFac; have ha_pr := Nat.minFac_prime (by omega : P.m ≠ 1); have ha_dvd_m := Nat.minFac_dvd P.m
    have ha_dvd_n : a ∣ n := by conv_rhs => rw [P.hn_eq]
                                exact dvd_mul_of_dvd_right (dvd_pow ha_dvd_m (by decide : 2 ≠ 0)) _
    have hp_le_a : P.p ≤ a := (by rw [hmin]; exact Nat.minFac_le_of_dvd ha_pr.two_le ha_dvd_n)
    have hp_ne_a : P.p ≠ a := fun h ↦ P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (h ▸ ha_dvd_m))
    have ha5 : 5 ≤ a := (by have := P.hp_prime.two_le; have := P.hp4; omega)
    have hge : (a + 4) * (P.p + 1) ≤ 4 * a ^ 3 := by
      calc (a + 4) * (P.p + 1) ≤ (a + 4) * a := Nat.mul_le_mul_left (a + 4) (by omega)
        _ ≤ (4 * a) * a := Nat.mul_le_mul_right a (by omega)
        _ = 4 * a ^ 2 := by ring
        _ ≤ 4 * a ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by decide))
    change 4 * a ^ 3 < (a + 4) * (P.p + 1) at hbar; omega
  have hcase_small_p : P.p ∈ ({5, 13, 17} : Finset ℕ) → T < 2 := fun hp_mem ↦
    hsplit_sub2 18 9 {3, 5, 7} (by simp only [mem_insert, mem_singleton] at hp_mem; rcases hp_mem with h | h | h <;> omega) (by decide) (by decide)
      (fun q hq hlt ↦ by obtain ⟨hq_pr, hq_odd, hq3, _⟩ := hq_info q hq; have h9 : q ≠ 9 := fun h ↦ (by norm_num : ¬ Nat.Prime 9) (h ▸ hq_pr); have := Nat.odd_iff.mp hq_odd; simp only [mem_insert, mem_singleton]; omega) (by norm_num)
  have hcase_no3_73 : ¬ (3 ∣ P.m) → P.p ≤ 73 → T < 2 := fun h3 hp73 ↦
    hsplit_sub2 74 15 {5, 7, 11, 13} (by omega) (by decide) (by decide)
      (fun q hq hlt ↦ by
        obtain ⟨hq_pr, hq_odd, hq3, _⟩ := hq_info q hq; have hne3 : q ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have h9 : q ≠ 9 := fun h ↦ (by norm_num : ¬ Nat.Prime 9) (h ▸ hq_pr); have h15 : q ≠ 15 := fun h ↦ (by norm_num : ¬ Nat.Prime 15) (h ▸ hq_pr)
        have := Nat.odd_iff.mp hq_odd; simp only [mem_insert, mem_singleton]; omega) (by norm_num)
  have hcase_17 : P.p = 17 → 3 ∣ P.m → 7 ∣ P.m → 11 ∣ P.m → ¬ (13 ∣ P.m) ∧ ¬ (19 ∣ P.m) ∧ ¬ (23 ∣ P.m) := fun hp17 h3 h7 h11 ↦ by
    have hT_lt2 : T < 2 := hcase_small_p (by rw [hp17]; decide)
    have hkill : ∀ r : ℕ, r.Prime → r ∣ P.m → (2 : ℚ) ≤ ∏ q ∈ ({3, 7, 11, r} : Finset ℕ), (q : ℚ) / ((q : ℚ) - 1) → False := fun r hr hr_dvd hge2 ↦ by
      have hsub : ({3, 7, 11, r} : Finset ℕ) ⊆ P.m.primeFactors := fun q hq ↦ by
        simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hm_pos.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hm_pos.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hm_pos.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨hr, hr_dvd, hm_pos.ne'⟩
      have := rat_prod_le_prod_of_subset hsub (fun q : ℕ ↦ (q : ℚ) / ((q : ℚ) - 1)) fun q hq ↦ (totient_ratio_gt_one (by have := (hq_info q hq).2.2.1; omega)).le; linarith
    exact ⟨fun h13 ↦ hkill 13 (by norm_num) h13 (by norm_num), fun h19 ↦ hkill 19 (by norm_num) h19 (by norm_num), fun h23 ↦ hkill 23 (by norm_num) h23 (by norm_num)⟩
  exact ⟨hcase_minFac, hcase_small_p, hcase_no3_73, hcase_17⟩

/-- **[Block 3 — T2]** Anti-spoof certification on Descartes' spoof
(`3² · 7² · 11² · 13² · 22021¹ = 198585576189`, `22021 = 19² · 61`). -/
theorem descartesSpoof_totient_dichotomy_filter :
    IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 198585576189 ∧ 22021 = 19 ^ 2 * 61 ∧
    ∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) = 1001 / 480 ∧
    (2 : ℚ) < ∏ r ∈ ({3, 7, 11, 13} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) ∧
    (1 : ℚ) / 22022 ≤ ∑ r ∈ ({3, 7, 11, 13} : Finset ℕ), (1 : ℚ) / (r : ℚ) ^ 3 ∧
    ∏ r ∈ ({3, 7, 11} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) = 77 / 40 ∧
    2 - ∏ r ∈ ({3, 7, 11} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) = 3 / 40 ∧
    (1 / 128 : ℚ) ≤ 2 - ∏ r ∈ ({3, 7, 11} : Finset ℕ), (r : ℚ) / ((r : ℚ) - 1) := by
  refine ⟨descartesSpoof_isSpoofPerfect, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  unfold descartesSpoof spoofValue; norm_num

end Strategy.Proofs
