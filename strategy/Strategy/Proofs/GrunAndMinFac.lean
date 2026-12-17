module

public import Assumptions.Proofs.SylvesterOmega
public import Strategy.Proofs.SteuerwaldExtended
public import Strategy.Proofs.MultiComponentABC
import Mathlib.Tactic.NormNum.Prime

/-!
# Théorème de Grün (1952), minorations de `ω(n)` (Sylvester–Norton) et renforcements via Brauer

Démontre intégralement en Lean 4 (**100 % inconditionnel sur `ℕ`**, zéro `ℝ`, zéro `sorry`,
zéro `axiom`) :

## Bloc 1 — Théorème de Grün (1952) et borne cubique modulo `6` sur `n.minFac`
- `grun_minFac_bound` : `3 * n.minFac < 2 * omega n + 6` ;
- `minFac_lt_omega` : `n.minFac < omega n` ;
- `grun_minFac_cubic_bound` : `7 * n.minFac < 3 * omega n + 21` et, si `n.minFac % 6 = 1`,
  `7 * n.minFac < 3 * omega n + 14`.

## Bloc 2 — Bornes de Sylvester (`¬ (3 ∣ n) → 8 ≤ ω(n)`) et de Norton (`15 ≤ ω(n)`, `27 ≤ ω(n)`)
- `eight_le_omega_of_not_three_dvd` : `¬ (3 ∣ n) → 8 ≤ omega n` ;
- `fifteen_le_omega_of_not_three_five_dvd` : `¬ (3 ∣ n) → ¬ (5 ∣ n) → 15 ≤ omega n` ;
- `twentyseven_le_omega_of_not_three_five_seven_dvd` :
  `¬ (3 ∣ n) → ¬ (5 ∣ n) → ¬ (7 ∣ n) → 27 ≤ omega n`.

## Bloc 3 — Radical via Brauer (1943), `m ≥ 19305`, `d ≥ 22291` (`α = 1`) et `n ≥ 48885890625`
- `seven_mul_radical_m_le` : `7 * radical P.m ≤ P.m`, `49 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2`,
  `49 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n` ;
- `nine_mul_radical_m_le_of_not_seven_dvd` : `¬ (7 ∣ n) → 9 * radical P.m ≤ P.m` ;
- `twentyfive_mul_radical_m_le_of_not_three_dvd` : `¬ (3 ∣ n) → 25 * radical P.m ≤ P.m` ;
- `m_ge_19305` : `19305 ≤ P.m` ;
- `alpha_one_index_ge_22291` : `P.α = 1 → 22291 ≤ P.index ∧ 22291 * P.p < 2 * P.m ^ 2` ;
- `no_odd_perfect_below_48885890625` et `instance : GoalNoOddPerfectBelow 48885890625`.

## Bloc 4 — Filtre anti-*spoof* sur `descartesSpoof`
- `descartesSpoof_grun_and_brauer_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_gm`) -/

private theorem odd_of_dvd_odd_gm {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem m_pos_gm {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_mul_eq_two_mul_gm {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_m_sq_dvd_two_mul_gm {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) ∣ 2 * n :=
  ⟨σ 1 (P.p ^ P.α), by rw [← sigma_mul_eq_two_mul_gm P, mul_comm]⟩

private theorem sigma_p_dvd_two_mul_gm {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) ∣ 2 * n :=
  ⟨σ 1 (P.m ^ 2), (sigma_mul_eq_two_mul_gm P).symm⟩

private theorem pairwise_lt_sort_gm (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem sorted_primeFactors_spec_gm {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let L := n.primeFactors.sort (· ≤ ·)
    L.length = omega n ∧
    1 ≤ L.length ∧
    L.Pairwise (· < ·) ∧
    (∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n) ∧
    ∀ (h0 : 0 < L.length), L[0]'h0 = n.minFac := by
  intro L
  have hlen : L.length = omega n := Finset.length_sort (· ≤ ·)
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hlen1 : 1 ≤ L.length := by omega
  have hlt : L.Pairwise (· < ·) := pairwise_lt_sort_gm n.primeFactors
  have hinfo : ∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n := by
    intro i hi
    have hmem : L[i] ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hp : L[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : L[i] ∣ n := Nat.dvd_of_mem_primeFactors hmem
    have hod : Odd L[i] := odd_of_dvd_odd_gm hodd hdvd
    have := hp.two_le
    have := Nat.odd_iff.mp hod
    exact ⟨hp, hod, by omega, hdvd⟩
  have hfirst : ∀ (h0 : 0 < L.length), L[0]'h0 = n.minFac := by
    intro h0
    have h0_info := hinfo 0 h0
    have hmin_le : n.minFac ≤ L[0]'h0 := Nat.minFac_le_of_dvd h0_info.1.two_le h0_info.2.2.2
    have hn_ne1 : n ≠ 1 := by
      intro h1
      rw [h1] at hω5
      unfold omega at hω5
      rw [Nat.primeFactors_one, Finset.card_empty] at hω5
      omega
    have hmin_mem_pf : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn_ne1, Nat.minFac_dvd n, hperf.2.ne'⟩
    have hmin_mem_L : n.minFac ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmin_mem_pf
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmin_mem_L
    by_cases hi0 : i = 0
    · subst hi0
      exact hi_eq
    · exfalso
      have h0i : L[0]'h0 < L[i]'hi :=
        (List.pairwise_iff_getElem.mp hlt) 0 i h0 hi (by omega)
      omega
  exact ⟨hlen, hlen1, hlt, hinfo, hfirst⟩

private theorem finset_prod_eq_sort_prod_gm (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ((S.sort (· ≤ ·)).map f).prod := by
  have hperm : (S.sort (· ≤ ·)).Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
  rw [(hperm.map f).prod_eq, Finset.prod_eq_multiset_prod]
  have hcoe : (S.toList : Multiset ℕ) = S.val := Finset.coe_toList S
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]

private theorem list_map_prod_eq_range_prod_gm (l : List ℕ) (f : ℕ → ℕ) :
    (l.map f).prod = ∏ j ∈ Finset.range l.length, f (l.getD j 1) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, Finset.range_zero, Finset.prod_empty]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Finset.prod_range_succ', mul_comm, ih]
    rfl

private theorem finset_prod_eq_range_sort_prod_gm (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ∏ j ∈ Finset.range (S.sort (· ≤ ·)).length, f ((S.sort (· ≤ ·)).getD j 1) := by
  rw [finset_prod_eq_sort_prod_gm, list_map_prod_eq_range_prod_gm]

private theorem mul_pred_le_of_le_gm {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ (b - 1) * a := by
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have h1 : b * (a - 1) + b = b * a := by
    calc
      b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = b * a := by rw [ha1]
  have h2 : (b - 1) * a + a = b * a := by
    calc
      (b - 1) * a + a = (b - 1 + 1) * a := by ring
      _ = b * a := by rw [hb1]
  omega

private theorem prod_range_abundancy_mono_gm (k : ℕ) (f g : ℕ → ℕ)
    (h : ∀ j < k, 2 ≤ g j ∧ g j ≤ f j) :
    (∏ j ∈ Finset.range k, f j) * (∏ j ∈ Finset.range k, (g j - 1)) ≤
      (∏ j ∈ Finset.range k, (f j - 1)) * (∏ j ∈ Finset.range k, g j) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, le_refl]
  | succ k ih =>
    have hih := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    have hstep : f k * (g k - 1) ≤ (f k - 1) * g k := mul_pred_le_of_le_gm hk.1 hk.2
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ]
    calc
      (∏ j ∈ Finset.range k, f j) * f k * ((∏ j ∈ Finset.range k, (g j - 1)) * (g k - 1))
        = ((∏ j ∈ Finset.range k, f j) * (∏ j ∈ Finset.range k, (g j - 1))) *
            (f k * (g k - 1)) := by ring
      _ ≤ ((∏ j ∈ Finset.range k, (f j - 1)) * (∏ j ∈ Finset.range k, g j)) *
            ((f k - 1) * g k) := Nat.mul_le_mul hih hstep
      _ = (∏ j ∈ Finset.range k, (f j - 1)) * (f k - 1) *
            ((∏ j ∈ Finset.range k, g j) * g k) := by ring

private theorem abundancy_lower_seq_gm {n : ℕ} (hperf : Nat.Perfect n) (g : ℕ → ℕ)
    (hg : ∀ j (hj : j < omega n),
      2 ≤ g j ∧ g j ≤ (n.primeFactors.sort (· ≤ ·))[j]'(by rw [Finset.length_sort]; exact hj)) :
    2 * (∏ j ∈ Finset.range (omega n), (g j - 1)) < ∏ j ∈ Finset.range (omega n), g j := by
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = omega n := Finset.length_sort (· ≤ ·)
  have hab : 2 * ∏ q ∈ n.primeFactors, (q - 1) < ∏ q ∈ n.primeFactors, q :=
    (abundancy_radical_totient_bound n hperf).2
  have hP : ∏ q ∈ n.primeFactors, q = ∏ j ∈ Finset.range (omega n), L.getD j 1 := by
    rw [← hL_len]
    exact finset_prod_eq_range_sort_prod_gm n.primeFactors id
  have hR : ∏ q ∈ n.primeFactors, (q - 1) = ∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1) := by
    rw [← hL_len]
    exact finset_prod_eq_range_sort_prod_gm n.primeFactors (· - 1)
  rw [hP, hR] at hab
  have hdom : ∀ j < omega n, 2 ≤ g j ∧ g j ≤ L.getD j 1 := by
    intro j hj
    have hget : L.getD j 1 = L[j]'(by rw [hL_len]; exact hj) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hL_len]; exact hj),
        Option.getD_some]
    rw [hget]
    exact hg j hj
  have hmono := prod_range_abundancy_mono_gm (omega n) (fun j ↦ L.getD j 1) g hdom
  have hRg_pos : 0 < ∏ j ∈ Finset.range (omega n), (g j - 1) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have := (hg j (Finset.mem_range.mp hj)).1
    omega
  have hmul :
      (2 * ∏ j ∈ Finset.range (omega n), (g j - 1)) *
          (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) <
        (∏ j ∈ Finset.range (omega n), g j) *
          (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) := by
    calc
      (2 * ∏ j ∈ Finset.range (omega n), (g j - 1)) *
          (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1))
        = (2 * ∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) *
            (∏ j ∈ Finset.range (omega n), (g j - 1)) := by ring
      _ < (∏ j ∈ Finset.range (omega n), L.getD j 1) *
            (∏ j ∈ Finset.range (omega n), (g j - 1)) :=
          Nat.mul_lt_mul_of_pos_right hab hRg_pos
      _ ≤ (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) *
            (∏ j ∈ Finset.range (omega n), g j) := hmono
      _ = (∏ j ∈ Finset.range (omega n), g j) *
            (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-! ### Bloc 1 — Théorème de Grün (1952) et borne cubique modulo `6` -/

private theorem grun_step2_telescoping_gm {a k : ℕ} (ha : 1 ≤ a)
    (h : 2 * (∏ j ∈ Finset.range k, (a + 2 * j + 1)) <
      ∏ j ∈ Finset.range k, (a + 2 * j + 2)) :
    3 * a < 2 * k := by
  set P : ℕ := ∏ j ∈ Finset.range k, (a + 2 * j + 2)
  set R : ℕ := ∏ j ∈ Finset.range k, (a + 2 * j + 1)
  set Q : ℕ := ∏ j ∈ Finset.range k, (a + 2 * j)
  have htelesc : a * P = (a + 2 * k) * Q := by
    dsimp only [P, Q]
    clear h
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, mul_zero, add_zero]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc
        a * ((∏ j ∈ Finset.range m, (a + 2 * j + 2)) * (a + 2 * m + 2))
          = (a * ∏ j ∈ Finset.range m, (a + 2 * j + 2)) * (a + 2 * m + 2) := by ring
        _ = ((a + 2 * m) * ∏ j ∈ Finset.range m, (a + 2 * j)) * (a + 2 * m + 2) := by rw [ih]
        _ = (a + 2 * (m + 1)) * ((∏ j ∈ Finset.range m, (a + 2 * j)) * (a + 2 * m)) := by ring
  have hPQ_le : P * Q ≤ R ^ 2 := by
    dsimp only [P, R, Q]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have hexp : (a + 2 * j + 1) ^ 2 = (a + 2 * j + 2) * (a + 2 * j) + 1 := by ring
    omega
  have hsq : (2 * R) ^ 2 < P ^ 2 := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  have h4QP : (4 * Q) * P < P * P := by
    calc
      (4 * Q) * P = 4 * (P * Q) := by ring
      _ ≤ 4 * R ^ 2 := Nat.mul_le_mul_left 4 hPQ_le
      _ = (2 * R) ^ 2 := by ring
      _ < P ^ 2 := hsq
      _ = P * P := by ring
  have h4Q_lt_P : 4 * Q < P := Nat.lt_of_mul_lt_mul_right h4QP
  have h4aQ : (4 * a) * Q < (a + 2 * k) * Q := by
    calc
      (4 * a) * Q = a * (4 * Q) := by ring
      _ < a * P := Nat.mul_lt_mul_of_pos_left h4Q_lt_P (by omega)
      _ = (a + 2 * k) * Q := htelesc
  have h4a_lt : 4 * a < a + 2 * k := Nat.lt_of_mul_lt_mul_right h4aQ
  omega

/-- **[Bloc 1 — Théorème 1 (Théorème de Grün, 1952)]** :
Pour tout nombre parfait impair `n`, `3 * n.minFac < 2 * omega n + 6`. -/
theorem grun_minFac_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 * n.minFac < 2 * omega n + 6 := by
  obtain ⟨hL_len, hL_len1, hL_lt, hL_info, hL_first⟩ := sorted_primeFactors_spec_gm hodd hperf
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hmin_ge3 : 3 ≤ n.minFac := by
    have h0 := (hL_info 0 (by omega)).2.2.1
    rwa [hL_first (by omega)] at h0
  set a : ℕ := n.minFac - 2
  have ha1 : 1 ≤ a := by omega
  have hstep : ∀ j (hj : j < omega n), a + 2 * j + 2 ≤ L[j]'(by rw [hL_len]; exact hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [hL_first (by rw [hL_len]; exact hj)]
      omega
    | succ m ih =>
      intro hj
      have hm_lt : m < omega n := by omega
      have hih := ih hm_lt
      have hlt_m : L[m]'(by rw [hL_len]; exact hm_lt) < L[m + 1]'(by rw [hL_len]; exact hj) :=
        (List.pairwise_iff_getElem.mp hL_lt) m (m + 1) (by rw [hL_len]; exact hm_lt)
          (by rw [hL_len]; exact hj) (by omega)
      have hod_m := Nat.odd_iff.mp (hL_info m (by rw [hL_len]; exact hm_lt)).2.1
      have hod_m1 := Nat.odd_iff.mp (hL_info (m + 1) (by rw [hL_len]; exact hj)).2.1
      omega
  have hab := abundancy_lower_seq_gm hperf (fun j ↦ a + 2 * j + 2)
    (fun j hj ↦ ⟨by omega, hstep j hj⟩)
  have hab' : 2 * (∏ j ∈ Finset.range (omega n), (a + 2 * j + 1)) <
      ∏ j ∈ Finset.range (omega n), (a + 2 * j + 2) := by
    have hcongr : (∏ j ∈ Finset.range (omega n), (a + 2 * j + 2 - 1)) =
        ∏ j ∈ Finset.range (omega n), (a + 2 * j + 1) :=
      Finset.prod_congr rfl fun j _ ↦ by omega
    rwa [hcongr] at hab
  have hgrun : 3 * a < 2 * omega n := grun_step2_telescoping_gm ha1 hab'
  omega

/-- **[Bloc 1 — Théorème 2 (Corollaire classique de Grün, 1952)]** :
Pour tout nombre parfait impair `n`, le plus petit facteur premier est strictement inférieur au
nombre de facteurs premiers distincts : `n.minFac < omega n`. -/
theorem minFac_lt_omega (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    n.minFac < omega n := by
  obtain ⟨_, hL_len1, _, hL_info, hL_first⟩ := sorted_primeFactors_spec_gm hodd hperf
  have hmin_info := hL_info 0 (by omega)
  rw [hL_first (by omega)] at hmin_info
  have hmin_odd := Nat.odd_iff.mp hmin_info.2.1
  have hmin_ge3 : 3 ≤ n.minFac := hmin_info.2.2.1
  have hcases : n.minFac = 3 ∨ n.minFac = 5 ∨ 7 ≤ n.minFac := by omega
  rcases hcases with h3 | h5 | h7
  · have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    omega
  · have hnot3 : ¬ (3 ∣ n) := by
      intro h3_dvd
      have hle : n.minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h3_dvd
      omega
    have hω7 : 7 ≤ omega n := seven_le_omega_of_not_three_dvd n hodd hperf hnot3
    omega
  · have hgrun : 3 * n.minFac < 2 * omega n + 6 := grun_minFac_bound n hodd hperf
    omega

private theorem grun_step3_telescoping_gm {c k : ℕ} (hc : 1 ≤ c)
    (h : 2 * (∏ j ∈ Finset.range k, (c + 3 * j + 1)) <
      ∏ j ∈ Finset.range k, (c + 3 * j + 2)) :
    7 * c < 3 * k := by
  set P3 : ℕ := ∏ j ∈ Finset.range k, (c + 3 * j + 2)
  set R3 : ℕ := ∏ j ∈ Finset.range k, (c + 3 * j + 1)
  set U3 : ℕ := ∏ j ∈ Finset.range k, (c + 3 * j + 3)
  set Q3 : ℕ := ∏ j ∈ Finset.range k, (c + 3 * j)
  have htelesc : c * U3 = (c + 3 * k) * Q3 := by
    dsimp only [U3, Q3]
    clear h
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, mul_zero, add_zero]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc
        c * ((∏ j ∈ Finset.range m, (c + 3 * j + 3)) * (c + 3 * m + 3))
          = (c * ∏ j ∈ Finset.range m, (c + 3 * j + 3)) * (c + 3 * m + 3) := by ring
        _ = ((c + 3 * m) * ∏ j ∈ Finset.range m, (c + 3 * j)) * (c + 3 * m + 3) := by rw [ih]
        _ = (c + 3 * (m + 1)) * ((∏ j ∈ Finset.range m, (c + 3 * j)) * (c + 3 * m)) := by ring
  have hP3Q3_le : P3 ^ 3 * Q3 ≤ U3 * R3 ^ 3 := by
    dsimp only [P3, R3, U3, Q3]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have hexp : (c + 3 * j + 3) * (c + 3 * j + 1) ^ 3 =
        (c + 3 * j + 2) ^ 3 * (c + 3 * j) + (2 * (c + 3 * j) + 3) := by ring
    omega
  have hU3_pos : 0 < U3 := Finset.prod_pos fun j _ ↦ by omega
  have hcube : (2 * R3) ^ 3 < P3 ^ 3 := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  have h8Q3 : (8 * Q3) * P3 ^ 3 < U3 * P3 ^ 3 := by
    calc
      (8 * Q3) * P3 ^ 3 = 8 * (P3 ^ 3 * Q3) := by ring
      _ ≤ 8 * (U3 * R3 ^ 3) := Nat.mul_le_mul_left 8 hP3Q3_le
      _ = U3 * (2 * R3) ^ 3 := by ring
      _ < U3 * P3 ^ 3 := Nat.mul_lt_mul_of_pos_left hcube hU3_pos
  have h8Q3_lt_U3 : 8 * Q3 < U3 := Nat.lt_of_mul_lt_mul_right h8Q3
  have h8cQ3 : (8 * c) * Q3 < (c + 3 * k) * Q3 := by
    calc
      (8 * c) * Q3 = c * (8 * Q3) := by ring
      _ < c * U3 := Nat.mul_lt_mul_of_pos_left h8Q3_lt_U3 (by omega)
      _ = (c + 3 * k) * Q3 := htelesc
  have h8c_lt : 8 * c < c + 3 * k := Nat.lt_of_mul_lt_mul_right h8cQ3
  omega

private theorem prime_ge_five_mod_six_step_gm {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have h2 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h3 : q % 3 ≠ 0 := by
    intro h0
    have h3_dvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have h3_eq : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3_dvd
    omega
  omega

/-- **[Bloc 1 — Théorème 3 (Renforcement cubique modulo `6` du théorème de Grün)]** :
Pour tout nombre parfait impair `n`, on a `7 * n.minFac < 3 * omega n + 21`, et si
`n.minFac % 6 = 1`, alors `7 * n.minFac < 3 * omega n + 14`. -/
theorem grun_minFac_cubic_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    7 * n.minFac < 3 * omega n + 21 ∧
    (n.minFac % 6 = 1 → 7 * n.minFac < 3 * omega n + 14) := by
  obtain ⟨hL_len, hL_len1, hL_lt, hL_info, hL_first⟩ := sorted_primeFactors_spec_gm hodd hperf
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hmin_info := hL_info 0 (by omega)
  rw [hL_first (by omega)] at hmin_info
  have hmin_odd := Nat.odd_iff.mp hmin_info.2.1
  have hmin_ge3 : 3 ≤ n.minFac := hmin_info.2.2.1
  by_cases hmin3 : n.minFac = 3
  · have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    rw [hmin3]
    exact ⟨by omega, fun h1 ↦ by omega⟩
  · have hmin5 : 5 ≤ n.minFac := by omega
    have hL_ge5 : ∀ j (hj : j < omega n), 5 ≤ L[j]'(by rw [hL_len]; exact hj) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [hL_first (by rw [hL_len]; exact hj)]
        exact hmin5
      · have h0j : L[0]'(by omega) < L[j]'(by rw [hL_len]; exact hj) :=
          (List.pairwise_iff_getElem.mp hL_lt) 0 j (by omega) (by rw [hL_len]; exact hj) (by omega)
        rw [hL_first (by omega)] at h0j
        omega
    have hL_mod6 : ∀ j (hj : j < omega n),
        L[j]'(by rw [hL_len]; exact hj) % 6 = 1 ∨ L[j]'(by rw [hL_len]; exact hj) % 6 = 5 :=
      fun j hj ↦ prime_ge_five_mod_six_step_gm (hL_info j (by rw [hL_len]; exact hj)).1 (hL_ge5 j hj)
    have hstep_from_c : ∀ c : ℕ, 1 ≤ c →
        (n.minFac % 6 = 1 → c + 2 ≤ n.minFac) →
        (n.minFac % 6 = 5 → c + 3 ≤ n.minFac) →
        7 * c < 3 * omega n := by
      intro c hc h1 h5
      have hinv : ∀ j (hj : j < omega n),
          (L[j]'(by rw [hL_len]; exact hj) % 6 = 1 → c + 3 * j + 2 ≤ L[j]'(by rw [hL_len]; exact hj)) ∧
          (L[j]'(by rw [hL_len]; exact hj) % 6 = 5 → c + 3 * j + 3 ≤ L[j]'(by rw [hL_len]; exact hj)) := by
        intro j
        induction j with
        | zero =>
          intro hj
          rw [hL_first (by rw [hL_len]; exact hj)]
          exact ⟨fun hm ↦ by have := h1 hm; omega, fun hm ↦ by have := h5 hm; omega⟩
        | succ m ih =>
          intro hj
          have hm_lt : m < omega n := by omega
          have hih := ih hm_lt
          have hlt_m : L[m]'(by rw [hL_len]; exact hm_lt) < L[m + 1]'(by rw [hL_len]; exact hj) :=
            (List.pairwise_iff_getElem.mp hL_lt) m (m + 1) (by rw [hL_len]; exact hm_lt)
              (by rw [hL_len]; exact hj) (by omega)
          rcases hL_mod6 m hm_lt with hm1 | hm5
          · have hbm := hih.1 hm1
            exact ⟨fun h1' ↦ by omega, fun h5' ↦ by omega⟩
          · have hbm := hih.2 hm5
            exact ⟨fun h1' ↦ by omega, fun h5' ↦ by omega⟩
      have hdom : ∀ j (hj : j < omega n),
          2 ≤ c + 3 * j + 2 ∧ c + 3 * j + 2 ≤ L[j]'(by rw [hL_len]; exact hj) := by
        intro j hj
        refine ⟨by omega, ?_⟩
        rcases hL_mod6 j hj with hj1 | hj5
        · exact (hinv j hj).1 hj1
        · have := (hinv j hj).2 hj5
          omega
      have hab := abundancy_lower_seq_gm hperf (fun j ↦ c + 3 * j + 2) hdom
      have hab' : 2 * (∏ j ∈ Finset.range (omega n), (c + 3 * j + 1)) <
          ∏ j ∈ Finset.range (omega n), (c + 3 * j + 2) := by
        have hcongr : (∏ j ∈ Finset.range (omega n), (c + 3 * j + 2 - 1)) =
            ∏ j ∈ Finset.range (omega n), (c + 3 * j + 1) :=
          Finset.prod_congr rfl fun j _ ↦ by omega
        rwa [hcongr] at hab
      exact grun_step3_telescoping_gm hc hab'
    have hgen : 7 * n.minFac < 3 * omega n + 21 := by
      have h7c := hstep_from_c (n.minFac - 3) (by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
      omega
    refine ⟨hgen, fun hmod1 ↦ ?_⟩
    have h7c := hstep_from_c (n.minFac - 2) (by omega) (fun _ ↦ by omega) (fun h5 ↦ by omega)
    omega

/-! ### Bloc 2 — Bornes de Sylvester (`¬ (3 ∣ n) → 8 ≤ ω(n)`) et de Norton (`15 ≤ ω(n)`, `27 ≤ ω(n)`) -/

private theorem prod_sub_one_le_prod_gm : ∀ (l : List ℕ), (l.map (· - 1)).prod ≤ l.prod
  | [] => by simp only [List.map_nil, List.prod_nil, le_refl]
  | b :: t => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le b 1) (prod_sub_one_le_prod_gm t)

private theorem prod_abundancy_mono_list_gm : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length ≤ l₂.length),
    (∀ i (h : i < l₁.length), l₂[i]'(lt_of_lt_of_le h hlen) ≤ l₁[i]) →
    (∀ x ∈ l₂, 2 ≤ x) →
    l₁.prod * (l₂.map (· - 1)).prod ≤ (l₁.map (· - 1)).prod * l₂.prod
  | [], l₂, _, _, _ => by
    simp only [List.prod_nil, List.map_nil, one_mul]
    exact prod_sub_one_le_prod_gm l₂
  | _ :: _, [], hlen, _, _ => by
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | a :: t₁, b :: t₂, hlen, hle, hb2 => by
    have hlen' : t₁.length ≤ t₂.length := by
      simp only [List.length_cons] at hlen
      omega
    have hb_ge2 : 2 ≤ b := hb2 b List.mem_cons_self
    have hba : b ≤ a := hle 0 (by simp only [List.length_cons]; omega)
    have hstep : a * (b - 1) ≤ (a - 1) * b := mul_pred_le_of_le_gm hb_ge2 hba
    have hih := prod_abundancy_mono_list_gm t₁ t₂ hlen'
      (fun i hi ↦ hle (i + 1) (by simp only [List.length_cons]; omega))
      (fun x hx ↦ hb2 x (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, List.prod_cons]
    calc
      a * t₁.prod * ((b - 1) * (t₂.map (· - 1)).prod)
        = (a * (b - 1)) * (t₁.prod * (t₂.map (· - 1)).prod) := by ring
      _ ≤ ((a - 1) * b) * ((t₁.map (· - 1)).prod * t₂.prod) := Nat.mul_le_mul hstep hih
      _ = (a - 1) * (t₁.map (· - 1)).prod * (b * t₂.prod) := by ring

private theorem list_prod_pos_gm : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp only [List.prod_nil]; decide
  | a :: t, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h a List.mem_cons_self)
      (list_prod_pos_gm t fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem abundancy_list_contradiction_gm {n : ℕ} (hperf : Nat.Perfect n) (B : List ℕ)
    (hlen : (n.primeFactors.sort (· ≤ ·)).length ≤ B.length)
    (hdom : ∀ i (hi : i < (n.primeFactors.sort (· ≤ ·)).length),
      B[i]'(lt_of_lt_of_le hi hlen) ≤ (n.primeFactors.sort (· ≤ ·))[i])
    (hB2 : ∀ x ∈ B, 2 ≤ x)
    (hB_rat : B.prod ≤ 2 * (B.map (· - 1)).prod) : False := by
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hab : 2 * (L.map (· - 1)).prod < L.prod := by
    have h := (abundancy_radical_totient_bound n hperf).2
    have hP : ∏ q ∈ n.primeFactors, q = L.prod := by
      have h' := finset_prod_eq_sort_prod_gm n.primeFactors (fun q ↦ q)
      simpa only [List.map_id'] using h'
    have hR : ∏ q ∈ n.primeFactors, (q - 1) = (L.map (· - 1)).prod :=
      finset_prod_eq_sort_prod_gm n.primeFactors (· - 1)
    rwa [hP, hR] at h
  have hmono : L.prod * (B.map (· - 1)).prod ≤ (L.map (· - 1)).prod * B.prod :=
    prod_abundancy_mono_list_gm L B hlen hdom hB2
  have hB_pred_pos : 0 < (B.map (· - 1)).prod := by
    refine list_prod_pos_gm _ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hB2 x hx
    omega
  have hcontra : L.prod * (B.map (· - 1)).prod < L.prod * (B.map (· - 1)).prod := by
    calc
      L.prod * (B.map (· - 1)).prod
        ≤ (L.map (· - 1)).prod * B.prod := hmono
      _ ≤ (L.map (· - 1)).prod * (2 * (B.map (· - 1)).prod) := Nat.mul_le_mul_left _ hB_rat
      _ = (2 * (L.map (· - 1)).prod) * (B.map (· - 1)).prod := by ring
      _ < L.prod * (B.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hab hB_pred_pos
  exact lt_irrefl _ hcontra

private def gapFree : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      ((List.range (b - a - 1)).all fun k ↦ !(a + 1 + k).Prime) && gapFree (b :: rest)

private theorem gapFree_spec_gm : ∀ (B : List ℕ), gapFree B = true →
    ∀ i (hi : i + 1 < B.length) {x : ℕ}, x.Prime → B[i]'(by omega) < x → B[i + 1]'hi ≤ x
  | [], _, _, hi, _, _, _ => by simp only [List.length_nil] at hi; omega
  | [_], _, _, hi, _, _, _ => by simp only [List.length_singleton] at hi; omega
  | a :: b :: rest, hgap, i, hi, x, hx_prime, hlt => by
    simp only [gapFree, Bool.and_eq_true] at hgap
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt ⊢
      by_contra hlt_b
      have hxb : x < b := by omega
      have ha_lt_x : a < x := hlt
      have hk_lt : x - a - 1 < b - a - 1 := by omega
      have hall := List.all_eq_true.mp hgap.1 (x - a - 1) (List.mem_range.mpr hk_lt)
      have heq : a + 1 + (x - a - 1) = x := by omega
      rw [heq] at hall
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hall
      exact hall hx_prime
    | succ j =>
      exact gapFree_spec_gm (b :: rest) hgap.2 j (by simp only [List.length_cons] at hi ⊢; omega)
        hx_prime hlt

private theorem prime_list_dom_of_gapFree_gm {L B : List ℕ}
    (hL_lt : L.Pairwise (· < ·)) (hL_prime : ∀ x ∈ L, x.Prime)
    (hlen : L.length ≤ B.length) (hgap : gapFree B = true)
    (h0 : ∀ (hL0 : 0 < L.length), B[(0 : ℕ)]'(lt_of_lt_of_le hL0 hlen) ≤ L[0]'hL0) :
    ∀ i (hi : i < L.length), B[i]'(lt_of_lt_of_le hi hlen) ≤ L[i]'hi := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact h0 hi
  | succ j ih =>
    intro hi
    have hj : j < L.length := by omega
    have hih := ih hj
    have hlt_j : L[j]'hj < L[j + 1]'hi :=
      (List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj hi (by omega)
    have hBj_lt : B[j]'(by omega) < L[j + 1]'hi := lt_of_le_of_lt hih hlt_j
    exact gapFree_spec_gm B hgap j (lt_of_lt_of_le hi hlen)
      (hL_prime L[j + 1] (List.getElem_mem hi)) hBj_lt

private theorem seven_primes_not_three_dvd_subset_gm {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (h3 : ¬ (3 ∣ n)) (hω7 : omega n = 7) :
    17 ∈ n.primeFactors ∧ n.primeFactors ⊆ {5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by
  obtain ⟨hL_len, _, hL_lt, hL_info, _⟩ := sorted_primeFactors_spec_gm hodd hperf
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hL7 : L.length = 7 := by omega
  have hL_prime : ∀ x ∈ L, x.Prime := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hL_info i hi).1
  have hL_ge5 : ∀ i (hi : i < L.length), 5 ≤ L[i]'hi := by
    intro i hi
    have hinfo := hL_info i hi
    have hne3 : L[i]'hi ≠ 3 := fun heq ↦ h3 (heq ▸ hinfo.2.2.2)
    have hod := Nat.odd_iff.mp hinfo.2.1
    omega
  have hbase : ∀ i (hi : i < L.length),
      ([5, 7, 11, 13, 17, 19, 23] : List ℕ)[i]'(by simp only [List.length_cons, List.length_nil]; omega) ≤
        L[i]'hi :=
    prime_list_dom_of_gapFree_gm hL_lt hL_prime
      (by simp only [List.length_cons, List.length_nil]; omega)
      (by decide) (fun h0 ↦ hL_ge5 0 h0)
  have h17_mem : 17 ∈ n.primeFactors := by
    by_contra h17_not
    have hL4_gt17 : 17 < L[4]'(by omega) := by
      have hge := hbase 4 (by omega)
      have hne17 : L[4]'(by omega) ≠ 17 := fun heq ↦
        h17_not (heq ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : 4 < L.length)))
      change 17 ≤ L[4]'(by omega) at hge
      omega
    have hgap_tail : gapFree [17, 19, 23, 29] = true := by decide
    have hL4_ge19 : 19 ≤ L[4]'(by omega) :=
      gapFree_spec_gm [17, 19, 23, 29] hgap_tail 0 (by decide) (hL_info 4 (by omega)).1 hL4_gt17
    have hL5_ge23 : 23 ≤ L[5]'(by omega) := by
      have h45 : L[4]'(by omega) < L[5]'(by omega) :=
        (List.pairwise_iff_getElem.mp hL_lt) 4 5 (by omega) (by omega) (by omega)
      exact gapFree_spec_gm [17, 19, 23, 29] hgap_tail 1 (by decide) (hL_info 5 (by omega)).1
        (lt_of_le_of_lt hL4_ge19 h45)
    have hL6_ge29 : 29 ≤ L[6]'(by omega) := by
      have h56 : L[5]'(by omega) < L[6]'(by omega) :=
        (List.pairwise_iff_getElem.mp hL_lt) 5 6 (by omega) (by omega) (by omega)
      exact gapFree_spec_gm [17, 19, 23, 29] hgap_tail 2 (by decide) (hL_info 6 (by omega)).1
        (lt_of_le_of_lt hL5_ge23 h56)
    refine abundancy_list_contradiction_gm hperf [5, 7, 11, 13, 17, 23, 29]
      (by show L.length ≤ _; simp only [List.length_cons, List.length_nil]; omega) ?_
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega) ?_
    · intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      · exact hbase 0 hi
      · exact hbase 1 hi
      · exact hbase 2 hi
      · exact hbase 3 hi
      · exact hbase 4 hi
      · exact hL5_ge23
      · exact hL6_ge29
      · change _ < L.length at hi; omega
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      norm_num
  have hL6_le40 : L[6]'(by omega) ≤ 40 := by
    by_contra hgt
    have hL6_ge41 : 41 ≤ L[6]'(by omega) := by omega
    refine abundancy_list_contradiction_gm hperf [5, 7, 11, 13, 17, 19, 41]
      (by show L.length ≤ _; simp only [List.length_cons, List.length_nil]; omega) ?_
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega) ?_
    · intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      · exact hbase 0 hi
      · exact hbase 1 hi
      · exact hbase 2 hi
      · exact hbase 3 hi
      · exact hbase 4 hi
      · exact hbase 5 hi
      · exact hL6_ge41
      · change _ < L.length at hi; omega
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      norm_num
  have hsub : n.primeFactors ⊆ {5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by
    have hdec : ∀ q ∈ Finset.Icc 5 40,
        q.Prime → q ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by decide
    intro q hq
    have hq_L : q ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq_L
    have hq_ge5 : 5 ≤ L[i]'hi := hL_ge5 i hi
    have hq_le40 : L[i]'hi ≤ 40 := by
      by_cases hi6 : i = 6
      · subst hi6; exact hL6_le40
      · have hlt_i6 : L[i]'hi < L[6]'(by omega) :=
          (List.pairwise_iff_getElem.mp hL_lt) i 6 hi (by omega) (by omega)
        omega
    exact hdec (L[i]'hi) (Finset.mem_Icc.mpr ⟨hq_ge5, hq_le40⟩) (hL_info i hi).1
  exact ⟨h17_mem, hsub⟩

private theorem not_odd_prime_dvd_pow_two_gm {d a : ℕ} (hd : d.Prime) (hd_odd : Odd d)
    (hdvd : d ∣ 2 ^ a) : False := by
  have hd2 : d ∣ 2 := hd.dvd_of_dvd_pow hdvd
  have heq : d = 2 := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp hd2
  have := Nat.odd_iff.mp hd_odd
  omega

private theorem odd_prime_dvd_pow_two_mul_prime_pow_gm {d q a b : ℕ}
    (hd : d.Prime) (hd_odd : Odd d) (hq : q.Prime) (hdvd : d ∣ 2 ^ a * q ^ b) : d = q := by
  rcases hd.dvd_mul.mp hdvd with h2 | hqb
  · exact absurd h2 (not_odd_prime_dvd_pow_two_gm hd hd_odd)
  · exact (Nat.prime_dvd_prime_iff_eq hd hq).mp (hd.dvd_of_dvd_pow hqb)

/-- **[Bloc 2 — Théorème 4 (Renforcement de Sylvester, 1888)]** :
Tout nombre parfait impair non divisible par `3` possède au moins `8` facteurs premiers distincts. -/
theorem eight_le_omega_of_not_three_dvd (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h3 : ¬ (3 ∣ n)) : 8 ≤ omega n := by
  have hω7_ge : 7 ≤ omega n := seven_le_omega_of_not_three_dvd n hodd hperf h3
  by_contra hlt
  have hω7 : omega n = 7 := by omega
  obtain ⟨h17_mem, hsub⟩ := seven_primes_not_three_dvd_subset_gm hodd hperf h3 hω7
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hp_ne17 : P.p ≠ 17 := by
    intro hp17
    have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
    have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
      one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
    have h3_dvd_2n : 3 ∣ 2 * n := by
      have h3_18 : 3 ∣ P.p + 1 := by rw [hp17]; decide
      exact dvd_trans (dvd_trans h3_18 hp1_dvd) (sigma_p_dvd_two_mul_gm P)
    rcases Nat.prime_three.dvd_mul.mp h3_dvd_2n with h32 | h3n
    · exact absurd h32 (by decide)
    · exact h3 h3n
  have h17_fact_even : Even (n.factorization 17) ∧ 2 ≤ n.factorization 17 := by
    have hm_pos := m_pos_gm P
    have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
    have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    have hp_17 : P.p.factorization 17 = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hd
      exact hp_ne17 ((Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp hd).symm
    have hn_17 : n.factorization 17 = 2 * P.m.factorization 17 := by
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
        smul_apply, smul_apply, hp_17, smul_zero, zero_add, smul_eq_mul]
    have hne0 : n.factorization 17 ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact h17_mem
    exact ⟨⟨P.m.factorization 17, by omega⟩, by omega⟩
  set e : ℕ := n.factorization 17
  have he1_odd : Odd (e + 1) := by
    rcases h17_fact_even.1 with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have he1_ge3 : 3 ≤ e + 1 := by omega
  set d : ℕ := (e + 1).minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd_e1 : d ∣ e + 1 := Nat.minFac_dvd (e + 1)
  have hd_odd : Odd d := odd_of_dvd_odd_gm he1_odd hd_dvd_e1
  have hd3 : 3 ≤ d := by
    have := hd_prime.two_le
    have := Nat.odd_iff.mp hd_odd
    omega
  obtain ⟨r, hr_prime, hr_dvd_phi, hr_mod⟩ :=
    zsigmondy_primitive_divisor 17 d (by norm_num) (by decide) hd3
  have hr_ne2 : r ≠ 2 := by
    intro h2
    rw [h2, Nat.mod_eq_of_lt (by omega : 2 < d)] at hr_mod
    omega
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have hr_dvd_σe : r ∣ σ 1 (17 ^ e) := by
    have hphi_dvd : (Polynomial.cyclotomic d ℤ).eval (17 : ℤ) ∣ (σ 1 (17 ^ e) : ℤ) := by
      rw [cyclotomic_sigma_factorization 17 e (by norm_num)]
      refine Finset.dvd_prod_of_mem _ ?_
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨by omega, hd_dvd_e1, by omega⟩
    exact Int.natCast_dvd_natCast.mp (dvd_trans hr_dvd_phi hphi_dvd)
  have hr_mem : r ∈ n.primeFactors :=
    (graph_closure n 17 r hodd hperf h17_mem hr_prime hr_odd hr_dvd_σe).2.1
  have hr_ne17 : r ≠ 17 := by
    intro hreq
    rw [hreq] at hr_dvd_σe
    have hcop := coprime_prime_sigma_one_prime_pow (by norm_num : Nat.Prime 17) e
    exact (by norm_num : Nat.Prime 17).not_dvd_one
      (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd_σe)
  have hr_dvd_σd : r ∣ σ 1 (17 ^ (d - 1)) := by
    have hphi_dvd : (Polynomial.cyclotomic d ℤ).eval (17 : ℤ) ∣ (σ 1 (17 ^ (d - 1)) : ℤ) := by
      rw [cyclotomic_sigma_factorization 17 (d - 1) (by norm_num)]
      refine Finset.dvd_prod_of_mem _ ?_
      rw [Finset.mem_erase, Nat.mem_divisors]
      have hsub_eq : d - 1 + 1 = d := by omega
      rw [hsub_eq]
      exact ⟨by omega, dvd_rfl, by omega⟩
    exact Int.natCast_dvd_natCast.mp (dvd_trans hr_dvd_phi hphi_dvd)
  have hpow_mod : 17 ^ d % r = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 17) (d - 1)
    have hsub_eq : d - 1 + 1 = d := by omega
    rw [hsub_eq] at hgeom
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right hr_dvd_σd (17 - 1)
    rw [← hgeom, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_prime.one_lt]
  have hd_dvd_r1 : d ∣ r - 1 := by
    refine ⟨r / d, ?_⟩
    have hdiv := Nat.div_add_mod r d
    have := hr_prime.two_le
    omega
  have hr_in := hsub hr_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
  rcases hr_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_odd_prime_dvd_pow_two_gm (a := 2) hd_prime hd_odd hd_dvd_r1
  · have hd3_eq : d = 3 :=
      odd_prime_dvd_pow_two_mul_prime_pow_gm (a := 1) (b := 1) hd_prime hd_odd Nat.prime_three
        hd_dvd_r1
    rw [hd3_eq] at hpow_mod
    norm_num at hpow_mod
  · have hd5_eq : d = 5 :=
      odd_prime_dvd_pow_two_mul_prime_pow_gm (a := 1) (b := 1) hd_prime hd_odd (by norm_num)
        hd_dvd_r1
    rw [hd5_eq] at hpow_mod
    norm_num at hpow_mod
  · have hd3_eq : d = 3 :=
      odd_prime_dvd_pow_two_mul_prime_pow_gm (a := 2) (b := 1) hd_prime hd_odd Nat.prime_three
        hd_dvd_r1
    rw [hd3_eq] at hpow_mod
    norm_num at hpow_mod
  · exact hr_ne17 rfl
  · have hd3_eq : d = 3 :=
      odd_prime_dvd_pow_two_mul_prime_pow_gm (a := 1) (b := 2) hd_prime hd_odd Nat.prime_three
        hd_dvd_r1
    rw [hd3_eq] at hpow_mod
    norm_num at hpow_mod
  · have hd11_eq : d = 11 :=
      odd_prime_dvd_pow_two_mul_prime_pow_gm (a := 1) (b := 1) hd_prime hd_odd (by norm_num)
        hd_dvd_r1
    rw [hd11_eq] at hpow_mod
    norm_num at hpow_mod
  · have hd7_eq : d = 7 :=
      odd_prime_dvd_pow_two_mul_prime_pow_gm (a := 2) (b := 1) hd_prime hd_odd (by norm_num)
        hd_dvd_r1
    rw [hd7_eq] at hpow_mod
    norm_num at hpow_mod
  · have hd30 : d ∣ 2 * (3 * 5) := hd_dvd_r1
    rcases hd_prime.dvd_mul.mp hd30 with h2 | h15
    · exact not_odd_prime_dvd_pow_two_gm (a := 1) hd_prime hd_odd (by simpa only [pow_one] using h2)
    · rcases hd_prime.dvd_mul.mp h15 with h3d | h5d
      · have hd3_eq : d = 3 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_three).mp h3d
        rw [hd3_eq] at hpow_mod
        norm_num at hpow_mod
      · have hd5_eq : d = 5 := (Nat.prime_dvd_prime_iff_eq hd_prime (by norm_num)).mp h5d
        rw [hd5_eq] at hpow_mod
        norm_num at hpow_mod
  · have hd3_eq : d = 3 :=
      odd_prime_dvd_pow_two_mul_prime_pow_gm (a := 2) (b := 2) hd_prime hd_odd Nat.prime_three
        hd_dvd_r1
    rw [hd3_eq] at hpow_mod
    norm_num at hpow_mod

private theorem list_abundancy_chunk_mul_gm {A B : List ℕ} {N₁ D₁ N₂ D₂ : ℕ}
    (hA : A.prod * D₁ ≤ N₁ * (A.map (· - 1)).prod)
    (hB : B.prod * D₂ ≤ N₂ * (B.map (· - 1)).prod) :
    (A ++ B).prod * (D₁ * D₂) ≤ (N₁ * N₂) * ((A ++ B).map (· - 1)).prod := by
  rw [List.prod_append, List.map_append, List.prod_append]
  calc
    A.prod * B.prod * (D₁ * D₂)
      = (A.prod * D₁) * (B.prod * D₂) := by ring
    _ ≤ (N₁ * (A.map (· - 1)).prod) * (N₂ * (B.map (· - 1)).prod) := Nat.mul_le_mul hA hB
    _ = (N₁ * N₂) * ((A.map (· - 1)).prod * (B.map (· - 1)).prod) := by ring

private theorem list_abundancy_of_chunk_bound_gm {B : List ℕ} {N D : ℕ}
    (hD_pos : 0 < D) (hchunk : B.prod * D ≤ N * (B.map (· - 1)).prod) (hND : N ≤ 2 * D) :
    B.prod ≤ 2 * (B.map (· - 1)).prod := by
  have hmul : B.prod * D ≤ (2 * (B.map (· - 1)).prod) * D := by
    calc
      B.prod * D ≤ N * (B.map (· - 1)).prod := hchunk
      _ ≤ (2 * D) * (B.map (· - 1)).prod := Nat.mul_le_mul_right _ hND
      _ = (2 * (B.map (· - 1)).prod) * D := by ring
  exact Nat.le_of_mul_le_mul_right hmul hD_pos

/-- **[Bloc 2 — Théorème 5 (Borne de Norton, 1961 — `3, 5 ∤ n`)]** :
Tout nombre parfait impair non divisible par `3` ni par `5` possède au moins `15` facteurs
premiers distincts. -/
theorem fifteen_le_omega_of_not_three_five_dvd (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h3 : ¬ (3 ∣ n)) (h5 : ¬ (5 ∣ n)) : 15 ≤ omega n := by
  by_contra hlt
  obtain ⟨hL_len, _, hL_lt, hL_info, _⟩ := sorted_primeFactors_spec_gm hodd hperf
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  let C₁ : List ℕ := [7, 11, 13, 17, 19, 23, 29]
  let C₂ : List ℕ := [31, 37, 41, 43, 47, 53, 59]
  let B : List ℕ := C₁ ++ C₂
  have hlen : L.length ≤ B.length := by
    have hBlen : B.length = 14 := by decide
    omega
  have hgap : gapFree B = true := by decide
  have hL_prime : ∀ x ∈ L, x.Prime := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hL_info i hi).1
  have h0 : ∀ (hL0 : 0 < L.length), B[(0 : ℕ)]'(lt_of_lt_of_le hL0 hlen) ≤ L[0]'hL0 := by
    intro hL0
    have hinfo := hL_info 0 hL0
    have hne3 : L[0]'hL0 ≠ 3 := fun heq ↦ h3 (heq ▸ hinfo.2.2.2)
    have hne5 : L[0]'hL0 ≠ 5 := fun heq ↦ h5 (heq ▸ hinfo.2.2.2)
    have hod := Nat.odd_iff.mp hinfo.2.1
    change 7 ≤ L[0]'hL0
    omega
  have hdom := prime_list_dom_of_gapFree_gm hL_lt hL_prime hlen hgap h0
  have hB2 : ∀ x ∈ B, 2 ≤ x := by decide
  have hC₁ : C₁.prod * 1000 ≤ 1689 * (C₁.map (· - 1)).prod := by
    dsimp only [C₁]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
  have hC₂ : C₂.prod * 1000 ≤ 1181 * (C₂.map (· - 1)).prod := by
    dsimp only [C₂]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
  have hB_rat : B.prod ≤ 2 * (B.map (· - 1)).prod :=
    list_abundancy_of_chunk_bound_gm (by norm_num : 0 < 1000 * 1000)
      (list_abundancy_chunk_mul_gm hC₁ hC₂) (by norm_num)
  exact abundancy_list_contradiction_gm hperf B hlen hdom hB2 hB_rat

/-- **[Bloc 2 — Théorème 6 (Borne de Norton, 1961 — `3, 5, 7 ∤ n`)]** :
Tout nombre parfait impair non divisible par `3`, `5`, ni `7` possède au moins `27` facteurs
premiers distincts. -/
theorem twentyseven_le_omega_of_not_three_five_seven_dvd (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n)) (h5 : ¬ (5 ∣ n)) (h7 : ¬ (7 ∣ n)) :
    27 ≤ omega n := by
  by_contra hlt
  obtain ⟨hL_len, _, hL_lt, hL_info, _⟩ := sorted_primeFactors_spec_gm hodd hperf
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  let C₁ : List ℕ := [11, 13, 17, 19, 23, 29]
  let C₂ : List ℕ := [31, 37, 41, 43, 47, 53, 59]
  let C₃ : List ℕ := [61, 67, 71, 73, 79, 83, 89]
  let C₄ : List ℕ := [97, 101, 103, 107, 109, 113]
  let B : List ℕ := (C₁ ++ C₂) ++ (C₃ ++ C₄)
  have hlen : L.length ≤ B.length := by
    have hBlen : B.length = 26 := by decide
    omega
  have hgap : gapFree B = true := by decide
  have hL_prime : ∀ x ∈ L, x.Prime := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hL_info i hi).1
  have h0 : ∀ (hL0 : 0 < L.length), B[(0 : ℕ)]'(lt_of_lt_of_le hL0 hlen) ≤ L[0]'hL0 := by
    intro hL0
    have hinfo := hL_info 0 hL0
    have hne3 : L[0]'hL0 ≠ 3 := fun heq ↦ h3 (heq ▸ hinfo.2.2.2)
    have hne5 : L[0]'hL0 ≠ 5 := fun heq ↦ h5 (heq ▸ hinfo.2.2.2)
    have hne7 : L[0]'hL0 ≠ 7 := fun heq ↦ h7 (heq ▸ hinfo.2.2.2)
    have hne9 : L[0]'hL0 ≠ 9 := fun heq ↦ absurd (heq ▸ hinfo.1) (by norm_num)
    have hod := Nat.odd_iff.mp hinfo.2.1
    change 11 ≤ L[0]'hL0
    omega
  have hdom := prime_list_dom_of_gapFree_gm hL_lt hL_prime hlen hgap h0
  have hB2 : ∀ x ∈ B, 2 ≤ x := by decide
  have hC₁ : C₁.prod * 1000 ≤ 1448 * (C₁.map (· - 1)).prod := by
    dsimp only [C₁]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
  have hC₂ : C₂.prod * 1000 ≤ 1181 * (C₂.map (· - 1)).prod := by
    dsimp only [C₂]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
  have hC₃ : C₃.prod * 1000 ≤ 1101 * (C₃.map (· - 1)).prod := by
    dsimp only [C₃]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
  have hC₄ : C₄.prod * 1000 ≤ 1060 * (C₄.map (· - 1)).prod := by
    dsimp only [C₄]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
  have h12 := list_abundancy_chunk_mul_gm hC₁ hC₂
  have h34 := list_abundancy_chunk_mul_gm hC₃ hC₄
  have hB_rat : B.prod ≤ 2 * (B.map (· - 1)).prod :=
    list_abundancy_of_chunk_bound_gm (by norm_num : 0 < (1000 * 1000) * (1000 * 1000))
      (list_abundancy_chunk_mul_gm h12 h34) (by norm_num)
  exact abundancy_list_contradiction_gm hperf B hlen hdom hB2 hB_rat

/-! ### Bloc 3 — Radical via Brauer (1943), `m ≥ 19305`, `d ≥ 22291` (`α = 1`) et `n ≥ 48885890625` -/

private theorem radical_factorization_eq_gm (m q : ℕ) :
    (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hsum : ∑ p ∈ m.primeFactors, p.factorization q =
      ∑ p ∈ m.primeFactors, if q = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem div_radical_m_spec_gm {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    let k := P.m / radical P.m
    k * radical P.m = P.m ∧
    0 < k ∧
    Odd k ∧
    k ∣ n ∧
    (∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1) ∧
    k ≠ 1 ∧
    (k.Prime → 3 ∣ n ∧ k % 3 = 1) := by
  intro k
  have hm_pos : 0 < P.m := m_pos_gm P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hz : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, zero_mul] at hm_eq
    omega
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hk_dvd_m (by decide)) _
  have hk_odd : Odd k := odd_of_dvd_odd_gm hodd hk_dvd_n
  have hfact : ∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1 := by
    intro q hq
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', add_apply,
      radical_factorization_eq_gm P.m q]
    simp only [hq, ↓reduceIte]
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    apply no_odd_perfect_squarefree_m n hodd hperf P
    intro q hq
    rw [hfact q hq, hk1, Nat.factorization_one, zero_apply]
  have hk_prime_spec : k.Prime → 3 ∣ n ∧ k % 3 = 1 := by
    intro hk_prime
    have hk_mem : k ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk_prime, hk_dvd_m, hm0⟩
    have hk_e : P.m.factorization k = 2 := by
      rw [hfact k hk_mem, hk_prime.factorization_self]
    have hrest : ∀ q ∈ P.m.primeFactors, q ≠ k → P.m.factorization q = 1 := by
      intro q hq hqk
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hkq : k.factorization q = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hqk ((Nat.prime_dvd_prime_iff_eq hq_prime hk_prime).mp hdvd)
      rw [hfact q hq, hkq, zero_add]
    have h3 : 3 ∣ n := brauer_three_dvd n hodd hperf P hk_mem hk_e hrest
    have hmod : k % 3 = 1 := by
      by_contra hne1
      exact no_odd_perfect_brauer_of_not_mod_three_eq_one n hodd hperf P hk_mem hk_e hrest hne1
    exact ⟨h3, hmod⟩
  exact ⟨hm_eq, hk_pos, hk_odd, hk_dvd_n, hfact, hk_ne1, hk_prime_spec⟩

private theorem composite_odd_min_prod_gm {k : ℕ} (hk_odd : Odd k) (hk_ne1 : k ≠ 1)
    (hk_np : ¬ k.Prime) :
    ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ Odd r₁ ∧ Odd r₂ ∧ r₁ ∣ k ∧ r₂ ∣ k ∧ r₁ * r₂ ≤ k := by
  have hk_pos : 0 < k := by
    rcases hk_odd with ⟨t, rfl⟩
    omega
  set r₁ : ℕ := k.minFac
  have hr₁_prime : r₁.Prime := Nat.minFac_prime hk_ne1
  have hr₁_dvd : r₁ ∣ k := Nat.minFac_dvd k
  have hr₁_odd : Odd r₁ := odd_of_dvd_odd_gm hk_odd hr₁_dvd
  set q : ℕ := k / r₁
  have hmul : r₁ * q = k := Nat.mul_div_cancel' hr₁_dvd
  have hq_dvd : q ∣ k := ⟨r₁, by rw [← hmul, mul_comm]⟩
  have hq_pos : 0 < q := by
    by_contra hq0
    have hz : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hz, mul_zero] at hmul
    omega
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    rw [hq1, mul_one] at hmul
    exact hk_np (hmul ▸ hr₁_prime)
  set r₂ : ℕ := q.minFac
  have hr₂_prime : r₂.Prime := Nat.minFac_prime hq_ne1
  have hr₂_dvd_q : r₂ ∣ q := Nat.minFac_dvd q
  have hr₂_dvd : r₂ ∣ k := dvd_trans hr₂_dvd_q hq_dvd
  have hr₂_odd : Odd r₂ := odd_of_dvd_odd_gm hk_odd hr₂_dvd
  have hr₂_le_q : r₂ ≤ q := Nat.le_of_dvd hq_pos hr₂_dvd_q
  refine ⟨r₁, r₂, hr₁_prime, hr₂_prime, hr₁_odd, hr₂_odd, hr₁_dvd, hr₂_dvd, ?_⟩
  calc
    r₁ * r₂ ≤ r₁ * q := Nat.mul_le_mul_left r₁ hr₂_le_q
    _ = k := hmul

/-- **[Bloc 3 — Théorème 7 (Renforcement du radical via Brauer, 1943)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n` :
- `7 * radical P.m ≤ P.m` ;
- `49 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2` ;
- `49 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n`. -/
theorem seven_mul_radical_m_le (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    7 * radical P.m ≤ P.m ∧
    49 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 ∧
    49 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n := by
  obtain ⟨hm_eq, _, hk_odd, _, _, hk_ne1, hk_prime_spec⟩ := div_radical_m_spec_gm hodd hperf P
  set k : ℕ := P.m / radical P.m
  have hk_ge7 : 7 ≤ k := by
    by_cases hkp : k.Prime
    · have hmod3 : k % 3 = 1 := (hk_prime_spec hkp).2
      have hmod2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
      have hk2 : 2 ≤ k := hkp.two_le
      omega
    · obtain ⟨r₁, r₂, hr₁, hr₂, hr₁_odd, hr₂_odd, _, _, hprod_le⟩ :=
        composite_odd_min_prod_gm hk_odd hk_ne1 hkp
      have hr₁_ge3 : 3 ≤ r₁ := by
        have := hr₁.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
      have hr₂_ge3 : 3 ≤ r₂ := by
        have := hr₂.two_le; have := Nat.odd_iff.mp hr₂_odd; omega
      have h9 : 9 ≤ r₁ * r₂ := Nat.mul_le_mul hr₁_ge3 hr₂_ge3
      omega
  have h7rad : 7 * radical P.m ≤ P.m := by
    calc
      7 * radical P.m ≤ k * radical P.m := Nat.mul_le_mul_right _ hk_ge7
      _ = P.m := hm_eq
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have h49sq : 49 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 := by
    have hsq : (7 * radical P.m) ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left h7rad 2
    calc
      49 * (radical n) ^ 2 = P.p ^ 2 * (7 * radical P.m) ^ 2 := by rw [hrad_eq]; ring
      _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ hsq
  have h49n : 49 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpα : P.p ^ (P.α - 1) * P.p ^ 2 = P.p * P.p ^ P.α := by
      have hpow : P.p ^ (P.α - 1) * P.p = P.p ^ P.α := by
        rw [← pow_succ, Nat.sub_add_cancel hα1]
      calc
        P.p ^ (P.α - 1) * P.p ^ 2 = (P.p ^ (P.α - 1) * P.p) * P.p := by ring
        _ = P.p ^ P.α * P.p := by rw [hpow]
        _ = P.p * P.p ^ P.α := by ring
    calc
      49 * P.p ^ (P.α - 1) * (radical n) ^ 2
        = P.p ^ (P.α - 1) * (49 * (radical n) ^ 2) := by ring
      _ ≤ P.p ^ (P.α - 1) * (P.p ^ 2 * P.m ^ 2) := Nat.mul_le_mul_left _ h49sq
      _ = (P.p ^ (P.α - 1) * P.p ^ 2) * P.m ^ 2 := by ring
      _ = P.p * (P.p ^ P.α * P.m ^ 2) := by rw [hpα]; ring
      _ = P.p * n := congrArg (P.p * ·) P.hn_eq.symm
  exact ⟨h7rad, h49sq, h49n⟩

/-- **[Bloc 3 — Théorème 8 (Radical sous `7 ∤ n`)]** :
Si `7 ∤ n`, alors `9 * radical P.m ≤ P.m`. -/
theorem nine_mul_radical_m_le_of_not_seven_dvd (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h7 : ¬ (7 ∣ n)) : 9 * radical P.m ≤ P.m := by
  obtain ⟨hm_eq, _, hk_odd, hk_dvd_n, _, _, _⟩ := div_radical_m_spec_gm hodd hperf P
  set k : ℕ := P.m / radical P.m
  have hrad_pos : 0 < radical P.m := (radical_dvd_self (m_pos_gm P).ne').2
  have hk_ge7 : 7 ≤ k := by
    have h7rad : 7 * radical P.m ≤ k * radical P.m := by
      rw [hm_eq]
      exact (seven_mul_radical_m_le n hodd hperf P).1
    exact Nat.le_of_mul_le_mul_right h7rad hrad_pos
  have hk_ne7 : k ≠ 7 := fun heq ↦ h7 (heq ▸ hk_dvd_n)
  have hk_mod2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
  have hk_ge9 : 9 ≤ k := by omega
  calc
    9 * radical P.m ≤ k * radical P.m := Nat.mul_le_mul_right _ hk_ge9
    _ = P.m := hm_eq

/-- **[Bloc 3 — Théorème 9 (Radical sous `3 ∤ n` via Brauer)]** :
Si `3 ∤ n`, alors `25 * radical P.m ≤ P.m`. -/
theorem twentyfive_mul_radical_m_le_of_not_three_dvd (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : ¬ (3 ∣ n)) : 25 * radical P.m ≤ P.m := by
  obtain ⟨hm_eq, _, hk_odd, hk_dvd_n, _, hk_ne1, hk_prime_spec⟩ := div_radical_m_spec_gm hodd hperf P
  set k : ℕ := P.m / radical P.m
  have hk_np : ¬ k.Prime := fun hkp ↦ h3 (hk_prime_spec hkp).1
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁_odd, hr₂_odd, hr₁_dvd, hr₂_dvd, hprod_le⟩ :=
    composite_odd_min_prod_gm hk_odd hk_ne1 hk_np
  have hr₁_ne3 : r₁ ≠ 3 := fun heq ↦ h3 (dvd_trans (heq ▸ hr₁_dvd) hk_dvd_n)
  have hr₂_ne3 : r₂ ≠ 3 := fun heq ↦ h3 (dvd_trans (heq ▸ hr₂_dvd) hk_dvd_n)
  have hr₁_ge5 : 5 ≤ r₁ := by
    have := hr₁.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
  have hr₂_ge5 : 5 ≤ r₂ := by
    have := hr₂.two_le; have := Nat.odd_iff.mp hr₂_odd; omega
  have hk_ge25 : 25 ≤ k := le_trans (Nat.mul_le_mul hr₁_ge5 hr₂_ge5) hprod_le
  calc
    25 * radical P.m ≤ k * radical P.m := Nat.mul_le_mul_right _ hk_ge25
    _ = P.m := hm_eq

private theorem radical_m_ge_branches_gm {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    (3 ∣ n ∧ 5 ∣ n ∧ ¬ (7 ∣ n) ∧ P.p = 5 ∧ 7293 ≤ radical P.m) ∨
    (3 ∣ n ∧ 5 ∣ n ∧ ¬ (7 ∣ n) ∧ 17 ≤ P.p ∧ 2145 ≤ radical P.m) ∨
    (3 ∣ n ∧ ¬ (5 ∣ n) ∧ 13 ≤ P.p ∧ 3003 ≤ radical P.m) ∨
    (¬ (3 ∣ n) ∧ 5 ≤ P.p ∧ 5005 ≤ radical P.m) := by
  have hωn5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hm_card4 : 4 ≤ P.m.primeFactors.card := by
    change 4 ≤ omega P.m
    omega
  set Lm : List ℕ := P.m.primeFactors.sort (· ≤ ·)
  have hLm_len : 4 ≤ Lm.length := by
    rw [Finset.length_sort]
    exact hm_card4
  have hLm_lt : Lm.Pairwise (· < ·) := pairwise_lt_sort_gm P.m.primeFactors
  have hLm_info : ∀ i (hi : i < Lm.length), Lm[i].Prime ∧ Odd Lm[i] ∧ 3 ≤ Lm[i] ∧ Lm[i] ∣ n := by
    intro i hi
    have hmem : Lm[i] ∈ P.m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hp : Lm[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd_m : Lm[i] ∣ P.m := Nat.dvd_of_mem_primeFactors hmem
    have hdvd_n : Lm[i] ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hdvd_m (by decide)) _
    have hod : Odd Lm[i] := odd_of_dvd_odd_gm hodd hdvd_n
    have := hp.two_le
    have := Nat.odd_iff.mp hod
    exact ⟨hp, hod, by omega, hdvd_n⟩
  set a : ℕ := Lm[0]'(by omega)
  set b : ℕ := Lm[1]'(by omega)
  set c : ℕ := Lm[2]'(by omega)
  set d : ℕ := Lm[3]'(by omega)
  have hab : a < b := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
  have hbc : b < c := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
  have hcd : c < d := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
  have ha := hLm_info 0 (by omega)
  have hb := hLm_info 1 (by omega)
  have hc := hLm_info 2 (by omega)
  have hd := hLm_info 3 (by omega)
  have habcd_le_rad : a * b * c * d ≤ radical P.m := by
    unfold radical
    have hsub : ({a, b, c, d} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hprod_eq : ∏ q ∈ ({a, b, c, d} : Finset ℕ), q = a * b * c * d := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_pair (by omega)]
      ring
    rw [← hprod_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
  have hgap : gapFree [3, 5, 7, 11, 13, 17] = true := by decide
  have h5_of_gt3 : ∀ {x : ℕ}, x.Prime → 3 < x → 5 ≤ x := fun hx h ↦
    gapFree_spec_gm [3, 5, 7, 11, 13, 17] hgap 0 (by decide) hx h
  have h7_of_gt5 : ∀ {x : ℕ}, x.Prime → 5 < x → 7 ≤ x := fun hx h ↦
    gapFree_spec_gm [3, 5, 7, 11, 13, 17] hgap 1 (by decide) hx h
  have h11_of_gt7 : ∀ {x : ℕ}, x.Prime → 7 < x → 11 ≤ x := fun hx h ↦
    gapFree_spec_gm [3, 5, 7, 11, 13, 17] hgap 2 (by decide) hx h
  have h13_of_gt11 : ∀ {x : ℕ}, x.Prime → 11 < x → 13 ≤ x := fun hx h ↦
    gapFree_spec_gm [3, 5, 7, 11, 13, 17] hgap 3 (by decide) hx h
  have h17_of_gt13 : ∀ {x : ℕ}, x.Prime → 13 < x → 17 ≤ x := fun hx h ↦
    gapFree_spec_gm [3, 5, 7, 11, 13, 17] hgap 4 (by decide) hx h
  have hp5_ge : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_ge13_of_ne5 : P.p ≠ 5 → 13 ≤ P.p := by
    intro hne5
    by_contra hlt13
    have := P.hp4
    have hcases : P.p = 1 ∨ P.p = 5 ∨ P.p = 9 := by omega
    rcases hcases with h1 | h5 | h9
    · exact P.hp_prime.ne_one h1
    · exact hne5 h5
    · exact absurd (h9 ▸ P.hp_prime) (by norm_num)
  by_cases h3 : 3 ∣ n
  · by_cases h5 : 5 ∣ n
    · have h7 : ¬ (7 ∣ n) := by
        intro h7_dvd
        have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
        have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_dvd
        exact sylvester_not_dvd_105 n hodd hperf h105
      by_cases hp5 : P.p = 5
      · left
        have ha3 : 3 ≤ a := ha.2.2.1
        have hb_ne5 : b ≠ 5 := by
          intro hb5
          have h5m : 5 ∈ P.m.primeFactors := by
            rw [← hb5]
            exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : 1 < Lm.length))
          exact (omega_and_radical_eq_of_params n P).2.1 (hp5 ▸ h5m)
        have hb_ne7 : b ≠ 7 := fun hb7 ↦ h7 (hb7 ▸ hb.2.2.2)
        have hb5 : 5 ≤ b := h5_of_gt3 hb.1 (by omega)
        have hb7 : 7 ≤ b := h7_of_gt5 hb.1 (by omega)
        have hb11 : 11 ≤ b := h11_of_gt7 hb.1 (by omega)
        have hc13 : 13 ≤ c := h13_of_gt11 hc.1 (by omega)
        have hd17 : 17 ≤ d := h17_of_gt13 hd.1 (by omega)
        have hprod : 7293 ≤ a * b * c * d :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha3 hb11) hc13) hd17
        exact ⟨h3, h5, h7, hp5, le_trans hprod habcd_le_rad⟩
      · right; left
        have hp13 : 13 ≤ P.p := hp_ge13_of_ne5 hp5
        have hp_ne13 : P.p ≠ 13 := by
          intro hp13_eq
          have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
          have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
            one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
          have h7_2n : 7 ∣ 2 * n := by
            have h7_14 : 7 ∣ P.p + 1 := by rw [hp13_eq]; decide
            exact dvd_trans (dvd_trans h7_14 hp1_dvd) (sigma_p_dvd_two_mul_gm P)
          rcases (by norm_num : Nat.Prime 7).dvd_mul.mp h7_2n with h72 | h7n
          · exact absurd h72 (by decide)
          · exact h7 h7n
        have hp17 : 17 ≤ P.p := by have := P.hp4; omega
        have ha3 : 3 ≤ a := ha.2.2.1
        have hb5 : 5 ≤ b := h5_of_gt3 hb.1 (by omega)
        have hc_ne7 : c ≠ 7 := fun hc7 ↦ h7 (hc7 ▸ hc.2.2.2)
        have hc7 : 7 ≤ c := h7_of_gt5 hc.1 (by omega)
        have hc11 : 11 ≤ c := h11_of_gt7 hc.1 (by omega)
        have hd13 : 13 ≤ d := h13_of_gt11 hd.1 (by omega)
        have hprod : 2145 ≤ a * b * c * d :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha3 hb5) hc11) hd13
        exact ⟨h3, h5, h7, hp17, le_trans hprod habcd_le_rad⟩
    · right; right; left
      have hp13 : 13 ≤ P.p := hp_ge13_of_ne5 fun hp5 ↦ h5 (by
        rw [← hp5]
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _)
      have ha3 : 3 ≤ a := ha.2.2.1
      have hb_ne5 : b ≠ 5 := fun hb5 ↦ h5 (hb5 ▸ hb.2.2.2)
      have hb5 : 5 ≤ b := h5_of_gt3 hb.1 (by omega)
      have hb7 : 7 ≤ b := h7_of_gt5 hb.1 (by omega)
      have hc11 : 11 ≤ c := h11_of_gt7 hc.1 (by omega)
      have hd13 : 13 ≤ d := h13_of_gt11 hd.1 (by omega)
      have hprod : 3003 ≤ a * b * c * d :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha3 hb7) hc11) hd13
      exact ⟨h3, h5, hp13, le_trans hprod habcd_le_rad⟩
  · right; right; right
    have ha_ne3 : a ≠ 3 := fun ha3 ↦ h3 (ha3 ▸ ha.2.2.2)
    have ha5 : 5 ≤ a := h5_of_gt3 ha.1 (by have := ha.2.2.1; omega)
    have hb7 : 7 ≤ b := h7_of_gt5 hb.1 (by omega)
    have hc11 : 11 ≤ c := h11_of_gt7 hc.1 (by omega)
    have hd13 : 13 ≤ d := h13_of_gt11 hd.1 (by omega)
    have hprod : 5005 ≤ a * b * c * d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha5 hb7) hc11) hd13
    exact ⟨h3, hp5_ge, le_trans hprod habcd_le_rad⟩

/-- **[Bloc 3 — Théorème 10 (Minoration inconditionnelle `19305 ≤ P.m`)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n`,
`19305 ≤ P.m`. -/
theorem m_ge_19305 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 19305 ≤ P.m := by
  rcases radical_m_ge_branches_gm hodd hperf P with
    ⟨_, _, h7, _, hrad⟩ | ⟨_, _, h7, _, hrad⟩ | ⟨_, _, _, hrad⟩ | ⟨h3, _, hrad⟩
  · have h9 := nine_mul_radical_m_le_of_not_seven_dvd n hodd hperf P h7
    omega
  · have h9 := nine_mul_radical_m_le_of_not_seven_dvd n hodd hperf P h7
    omega
  · have h7 := (seven_mul_radical_m_le n hodd hperf P).1
    omega
  · have h25 := twentyfive_mul_radical_m_le_of_not_three_dvd n hodd hperf P h3
    omega

private theorem index_odd_gm {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_gm hodd hd_dvd_n

private theorem two_mul_m_sq_eq_index_mul_sigma_p_gm {n : ℕ} (P : OddPerfectParams n) :
    2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
  rw [P.hsigma_p]
  dsimp only [OddPerfectParams.m, OddPerfectParams.index]
  ring

private theorem prime_pow_lt_sigma_gm {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

/-- **[Bloc 3 — Théorème 11 (Minoration forte de l'indice pour `α = 1`)]** :
Pour tout nombre parfait impair avec `P.α = 1`, on a inconditionnellement `22291 ≤ P.index` et
`22291 * P.p < 2 * P.m ^ 2`. -/
theorem alpha_one_index_ge_22291 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    22291 ≤ P.index ∧ 22291 * P.p < 2 * P.m ^ 2 := by
  have hm_ge : 19305 ≤ P.m := m_ge_19305 n hodd hperf P
  have h4sv2 := (alpha_one_dris_window_unconditional n hodd hperf P hα1).2.1
  have h4m2_eq : 4 * P.m ^ 2 = (4 * P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have h4sv2' : 4 * P.s * P.v ^ 2 ≤ 3 * P.index + 3 := by
    dsimp only [OddPerfectParams.index]
    linarith
  have hlb : 4 * 19305 ^ 2 ≤ 3 * P.index ^ 2 + 3 * P.index := by
    calc
      4 * 19305 ^ 2 ≤ 4 * P.m ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm_ge 2)
      _ = (4 * P.s * P.v ^ 2) * P.index := h4m2_eq
      _ ≤ (3 * P.index + 3) * P.index := Nat.mul_le_mul_right P.index h4sv2'
      _ = 3 * P.index ^ 2 + 3 * P.index := by ring
  have hd_odd : Odd P.index := index_odd_gm hodd P
  have hd_ge : 22291 ≤ P.index := by
    by_contra hlt
    have hmod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
    have hd_le : P.index ≤ 22289 := by omega
    have hsq_le : P.index ^ 2 ≤ 22289 ^ 2 := Nat.pow_le_pow_left hd_le 2
    have hub : 3 * P.index ^ 2 + 3 * P.index ≤ 3 * 22289 ^ 2 + 3 * 22289 :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 hsq_le) (Nat.mul_le_mul_left 3 hd_le)
    have hnum : 3 * 22289 ^ 2 + 3 * 22289 < 4 * 19305 ^ 2 := by norm_num
    exact absurd (le_trans hlb hub) (not_le_of_gt hnum)
  have hp_lt_σp : P.p < σ 1 (P.p ^ P.α) := by
    have h := prime_pow_lt_sigma_gm P.hp_prime (by omega : 1 ≤ P.α)
    conv_lhs at h => rw [hα1, pow_one]
    exact h
  have hprod_lt : 22291 * P.p < 2 * P.m ^ 2 := by
    rw [two_mul_m_sq_eq_index_mul_sigma_p_gm P]
    calc
      22291 * P.p < 22291 * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hp_lt_σp (by decide)
      _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ hd_ge
  exact ⟨hd_ge, hprod_lt⟩

private theorem euler_mul_m_sq_le_n_gm {n : ℕ} (P : OddPerfectParams n) :
    P.p * P.m ^ 2 ≤ n := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_le : P.p ≤ P.p ^ P.α := by
    calc
      P.p = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα1
  calc
    P.p * P.m ^ 2 ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hp_le
    _ = n := P.hn_eq.symm

private theorem large_prime_forces_n_ge_gm {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hr : r.Prime) (hr151 : 151 ≤ r) (hr_dvd : r ∣ n) :
    48885890625 ≤ n := by
  have hn_ge : P.p * P.m ^ 2 ≤ n := euler_mul_m_sq_le_n_gm P
  have hr_split : r = P.p ∨ r ∈ P.m.primeFactors := by
    rw [P.hn_eq] at hr_dvd
    rcases hr.dvd_mul.mp hr_dvd with hrp | hrm2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_gm P).ne'⟩)
  rcases hr_split with rfl | hr_mem
  · have hm_ge : 19305 ≤ P.m := m_ge_19305 n hodd hperf P
    calc
      48885890625 ≤ 151 * 19305 ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hr151 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := hn_ge
  · have hωn5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hcard_er : 3 ≤ (P.m.primeFactors.erase r).card := by
      rw [Finset.card_erase_of_mem hr_mem]
      change 3 ≤ omega P.m - 1
      omega
    set L' : List ℕ := (P.m.primeFactors.erase r).sort (· ≤ ·)
    have hL'_len : 3 ≤ L'.length := by rw [Finset.length_sort]; exact hcard_er
    have hL'_lt : L'.Pairwise (· < ·) := pairwise_lt_sort_gm (P.m.primeFactors.erase r)
    have hL'_info : ∀ i (hi : i < L'.length), L'[i].Prime ∧ Odd L'[i] ∧ 3 ≤ L'[i] := by
      intro i hi
      have hmem_er : L'[i] ∈ P.m.primeFactors.erase r :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
      have hmem : L'[i] ∈ P.m.primeFactors := Finset.mem_of_mem_erase hmem_er
      have hp : L'[i].Prime := Nat.prime_of_mem_primeFactors hmem
      have hdvd_n : L'[i] ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hmem) (by decide)) _
      have hod : Odd L'[i] := odd_of_dvd_odd_gm hodd hdvd_n
      have := hp.two_le; have := Nat.odd_iff.mp hod
      exact ⟨hp, hod, by omega⟩
    set a : ℕ := L'[0]'(by omega)
    set b : ℕ := L'[1]'(by omega)
    set c : ℕ := L'[2]'(by omega)
    have hab : a < b := (List.pairwise_iff_getElem.mp hL'_lt) 0 1 (by omega) (by omega) (by omega)
    have hbc : b < c := (List.pairwise_iff_getElem.mp hL'_lt) 1 2 (by omega) (by omega) (by omega)
    have ha := hL'_info 0 (by omega)
    have hb := hL'_info 1 (by omega)
    have hc := hL'_info 2 (by omega)
    have hgap : gapFree [3, 5, 7] = true := by decide
    have h5_of_gt3 : ∀ {x : ℕ}, x.Prime → 3 < x → 5 ≤ x := fun hx h ↦
      gapFree_spec_gm [3, 5, 7] hgap 0 (by decide) hx h
    have h7_of_gt5 : ∀ {x : ℕ}, x.Prime → 5 < x → 7 ≤ x := fun hx h ↦
      gapFree_spec_gm [3, 5, 7] hgap 1 (by decide) hx h
    have ha3 : 3 ≤ a := ha.2.2
    have hb5 : 5 ≤ b := h5_of_gt3 hb.1 (by omega)
    have hc7 : 7 ≤ c := h7_of_gt5 hc.1 (by omega)
    have habc_le : a * b * c ≤ ∏ q ∈ P.m.primeFactors.erase r, q := by
      have hsub : ({a, b, c} : Finset ℕ) ⊆ P.m.primeFactors.erase r := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have hprod_eq : ∏ q ∈ ({a, b, c} : Finset ℕ), q = a * b * c := by
        rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_pair (by omega)]
        ring
      rw [← hprod_eq]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_le)
    have hrad_ge : 105 * 151 ≤ radical P.m := by
      have hrad_split : radical P.m = r * ∏ q ∈ P.m.primeFactors.erase r, q := by
        unfold radical
        exact (Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q) hr_mem).symm
      rw [hrad_split]
      have h105 : 105 ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha3 hb5) hc7
      calc
        105 * 151 = 151 * 105 := by ring
        _ ≤ r * (a * b * c) := Nat.mul_le_mul hr151 h105
        _ ≤ r * ∏ q ∈ P.m.primeFactors.erase r, q := Nat.mul_le_mul_left r habc_le
    have hm_ge : 7 * (105 * 151) ≤ P.m :=
      le_trans (Nat.mul_le_mul_left 7 hrad_ge) (seven_mul_radical_m_le n hodd hperf P).1
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    calc
      48885890625 ≤ 5 * (7 * (105 * 151)) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := hn_ge

private theorem sigma_m_component_dvd_two_mul_gm {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : σ 1 (q ^ (2 * P.m.factorization q)) ∣ 2 * n := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_gm P).ne'
  have hprod : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd_σm : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [hprod]
    exact Finset.dvd_prod_of_mem _ hq
  exact dvd_trans hdvd_σm (sigma_m_sq_dvd_two_mul_gm P)

private theorem odd_prime_dvd_n_of_dvd_two_mul_gm {n r : ℕ} (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hdvd : r ∣ 2 * n) : r ∣ n := by
  rcases hr.dvd_mul.mp hdvd with h2 | hn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2) hr_ne2
  · exact hn

private theorem twentyfive_mul_radical_m_or_large_n_gm {n : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    25 * radical P.m ≤ P.m ∨ 48885890625 ≤ n := by
  obtain ⟨hm_eq, _, hk_odd, _, hfact, _, hk_prime_spec⟩ := div_radical_m_spec_gm hodd hperf P
  set k : ℕ := P.m / radical P.m
  have hm0 : P.m ≠ 0 := (m_pos_gm P).ne'
  have hrad_pos : 0 < radical P.m := (radical_dvd_self hm0).2
  by_cases hk25 : 25 ≤ k
  · left
    calc
      25 * radical P.m ≤ k * radical P.m := Nat.mul_le_mul_right _ hk25
      _ = P.m := hm_eq
  · right
    have hk_ge7 : 7 ≤ k := by
      have h7rad : 7 * radical P.m ≤ k * radical P.m := by
        rw [hm_eq]
        exact (seven_mul_radical_m_le n hodd hperf P).1
      exact Nat.le_of_mul_le_mul_right h7rad hrad_pos
    have hk_mod2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hk_cases : k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 := by
      omega
    have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
    rcases hk_cases with hk | hk | hk | hk | hk | hk | hk | hk | hk
    · have h7_mem : 7 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, hk ▸ hk_dvd_m, hm0⟩
      have h7_e : P.m.factorization 7 = 2 := by
        rw [hfact 7 h7_mem, hk, (by norm_num : Nat.Prime 7).factorization_self]
      have hσ : σ 1 (7 ^ (2 * P.m.factorization 7)) = 2801 := by
        rw [h7_e, sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        norm_num
      have h2801_dvd : 2801 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_gm (by norm_num) (by decide)
          (hσ ▸ sigma_m_component_dvd_two_mul_gm P h7_mem)
      exact large_prime_forces_n_ge_gm hodd hperf P (by norm_num) (by decide) h2801_dvd
    · have h3_mem : 3 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 9) (hk ▸ hk_dvd_m), hm0⟩
      have h3_e : P.m.factorization 3 = 3 := by
        rw [hfact 3 h3_mem, hk, show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.prime_three.factorization_pow,
          Finsupp.single_eq_same]
      have hσ : σ 1 (3 ^ (2 * P.m.factorization 3)) = 1093 := by
        rw [h3_e, sigma_one_prime_pow Nat.prime_three]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        norm_num
      have h1093_dvd : 1093 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_gm (by norm_num) (by decide)
          (hσ ▸ sigma_m_component_dvd_two_mul_gm P h3_mem)
      exact large_prime_forces_n_ge_gm hodd hperf P (by norm_num) (by decide) h1093_dvd
    · have hmod := (hk_prime_spec (hk ▸ (by norm_num : Nat.Prime 11))).2
      omega
    · have h13_mem : 13 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, hk ▸ hk_dvd_m, hm0⟩
      have h13_e : P.m.factorization 13 = 2 := by
        rw [hfact 13 h13_mem, hk, (by norm_num : Nat.Prime 13).factorization_self]
      have hσ : σ 1 (13 ^ (2 * P.m.factorization 13)) = 30941 := by
        rw [h13_e, sigma_one_prime_pow (by norm_num : Nat.Prime 13)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        norm_num
      have h30941_dvd : 30941 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_gm (by norm_num) (by decide)
          (hσ ▸ sigma_m_component_dvd_two_mul_gm P h13_mem)
      exact large_prime_forces_n_ge_gm hodd hperf P (by norm_num) (by decide) h30941_dvd
    · have h3_mem : 3 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 15) (hk ▸ hk_dvd_m), hm0⟩
      have h5_mem : 5 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by decide : 5 ∣ 15) (hk ▸ hk_dvd_m), hm0⟩
      have h5_e : P.m.factorization 5 = 2 := by
        rw [hfact 5 h5_mem, hk, show (15 : ℕ) = 3 * 5 by norm_num,
          Nat.factorization_mul (by decide) (by decide), add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 ∣ 3)),
          (by norm_num : Nat.Prime 5).factorization_self, zero_add]
      have hσ : σ 1 (5 ^ (2 * P.m.factorization 5)) = 781 := by
        rw [h5_e, sigma_one_prime_pow (by norm_num : Nat.Prime 5)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        norm_num
      have h781_2n : 781 ∣ 2 * n := hσ ▸ sigma_m_component_dvd_two_mul_gm P h5_mem
      have h11_n : 11 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_gm (by norm_num) (by decide)
          (dvd_trans (by decide : 11 ∣ 781) h781_2n)
      have h71_n : 71 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_gm (by norm_num) (by decide)
          (dvd_trans (by decide : 71 ∣ 781) h781_2n)
      have h11_mem : 11 ∈ P.m.primeFactors := by
        rw [P.hn_eq] at h11_n
        rcases (by norm_num : Nat.Prime 11).dvd_mul.mp h11_n with h11p | h11m
        · exfalso
          have heq : 11 = P.p :=
            (Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp
              ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow h11p)
          have := P.hp4
          omega
        · exact Nat.mem_primeFactors.mpr
            ⟨by norm_num, (by norm_num : Nat.Prime 11).dvd_of_dvd_pow h11m, hm0⟩
      have h71_mem : 71 ∈ P.m.primeFactors := by
        rw [P.hn_eq] at h71_n
        rcases (by norm_num : Nat.Prime 71).dvd_mul.mp h71_n with h71p | h71m
        · exfalso
          have heq : 71 = P.p :=
            (Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp
              ((by norm_num : Nat.Prime 71).dvd_of_dvd_pow h71p)
          have := P.hp4
          omega
        · exact Nat.mem_primeFactors.mpr
            ⟨by norm_num, (by norm_num : Nat.Prime 71).dvd_of_dvd_pow h71m, hm0⟩
      have hrad_ge : 11715 ≤ radical P.m := by
        unfold radical
        have hsub : ({3, 5, 11, 71} : Finset ℕ) ⊆ P.m.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hprod_eq : ∏ q ∈ ({3, 5, 11, 71} : Finset ℕ), q = 11715 := by decide
        rw [← hprod_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
      have hm_ge : 15 * 11715 ≤ P.m := by
        rw [← hm_eq, hk]
        exact Nat.mul_le_mul_left 15 hrad_ge
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      calc
        48885890625 ≤ 5 * (15 * 11715) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_gm P
    · have hmod := (hk_prime_spec (hk ▸ (by norm_num : Nat.Prime 17))).2
      omega
    · have h19_mem : 19 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, hk ▸ hk_dvd_m, hm0⟩
      have h19_e : P.m.factorization 19 = 2 := by
        rw [hfact 19 h19_mem, hk, (by norm_num : Nat.Prime 19).factorization_self]
      have hσ : σ 1 (19 ^ (2 * P.m.factorization 19)) = 137561 := by
        rw [h19_e, sigma_one_prime_pow (by norm_num : Nat.Prime 19)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        norm_num
      have h151_dvd : 151 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_gm (by norm_num) (by decide)
          (dvd_trans (by decide : 151 ∣ 137561) (hσ ▸ sigma_m_component_dvd_two_mul_gm P h19_mem))
      exact large_prime_forces_n_ge_gm hodd hperf P (by norm_num) (by decide) h151_dvd
    · have h7_mem : 7 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by decide : 7 ∣ 21) (hk ▸ hk_dvd_m), hm0⟩
      have h7_e : P.m.factorization 7 = 2 := by
        rw [hfact 7 h7_mem, hk, show (21 : ℕ) = 3 * 7 by norm_num,
          Nat.factorization_mul (by decide) (by decide), add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (7 ∣ 3)),
          (by norm_num : Nat.Prime 7).factorization_self, zero_add]
      have hσ : σ 1 (7 ^ (2 * P.m.factorization 7)) = 2801 := by
        rw [h7_e, sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        norm_num
      have h2801_dvd : 2801 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_gm (by norm_num) (by decide)
          (hσ ▸ sigma_m_component_dvd_two_mul_gm P h7_mem)
      exact large_prime_forces_n_ge_gm hodd hperf P (by norm_num) (by decide) h2801_dvd
    · have hmod := (hk_prime_spec (hk ▸ (by norm_num : Nat.Prime 23))).2
      omega

/-- **[Bloc 3 — Théorème 12 (Borne inférieure inconditionnelle `48885890625 ≤ n`)]** :
Tout nombre parfait impair vérifie inconditionnellement `48885890625 ≤ n` (amélioration de
`90×` par rapport à `538319925` par voie purement algébrique via Brauer, sans recherche
exhaustive). -/
theorem no_odd_perfect_below_48885890625 : GoalNoOddPerfectBelowStmt 48885890625 := by
  intro n hlt hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hge : 48885890625 ≤ n := by
    rcases twentyfive_mul_radical_m_or_large_n_gm hodd hperf P with h25 | hbig
    · have hn_ge : P.p * P.m ^ 2 ≤ n := euler_mul_m_sq_le_n_gm P
      rcases radical_m_ge_branches_gm hodd hperf P with
        ⟨_, _, _, hp5, hrad⟩ | ⟨_, _, _, hp17, hrad⟩ | ⟨_, _, hp13, hrad⟩ | ⟨_, hp5, hrad⟩
      · have hm_ge : 25 * 7293 ≤ P.m := le_trans (Nat.mul_le_mul_left 25 hrad) h25
        calc
          48885890625 ≤ 5 * (25 * 7293) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := hn_ge
      · have hm_ge : 25 * 2145 ≤ P.m := le_trans (Nat.mul_le_mul_left 25 hrad) h25
        calc
          48885890625 ≤ 17 * (25 * 2145) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp17 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := hn_ge
      · have hm_ge : 25 * 3003 ≤ P.m := le_trans (Nat.mul_le_mul_left 25 hrad) h25
        calc
          48885890625 ≤ 13 * (25 * 3003) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp13 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := hn_ge
      · have hm_ge : 25 * 5005 ≤ P.m := le_trans (Nat.mul_le_mul_left 25 hrad) h25
        calc
          48885890625 ≤ 5 * (25 * 5005) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := hn_ge
    · exact hbig
  exact absurd hlt (not_lt_of_ge hge)

instance instGoalNoOddPerfectBelow_48885890625 : GoalNoOddPerfectBelow 48885890625 :=
  ⟨no_odd_perfect_below_48885890625⟩

/-! ### Bloc 4 — Filtre anti-*spoof* sur `descartesSpoof` -/

/-- **[Bloc 4 — Filtre anti-*spoof* sur le *spoof* de Descartes]** :
Le *spoof* formel `3² · 7² · 11² · 13² · 22021¹ = 198585576189` satisfait les bornes d'abondance
et de Grün (`minFac = 3 < ω = 5`, `48885890625 ≤ 198585576189`), mais échoue précisément aux
obstacles structurels de Brauer (`m_formel = 3003 < 7 * 3003`, `3003 < 19305`, `d_formel = 819 < 22291`)
et à la primalité de sa base d'Euler (`¬ Nat.Prime 22021`). -/
theorem descartesSpoof_grun_and_brauer_filter :
    (3 * 3 < 2 * 5 + 6 ∧ 3 < 5 ∧ 7 * 3 < 3 * 5 + 21) ∧
    2 * (([3, 7, 11, 13, 22021] : List ℕ).map (· - 1)).prod <
      ([3, 7, 11, 13, 22021] : List ℕ).prod ∧
    (3003 < 7 * 3003 ∧ 3003 < 19305 ∧ 819 < 22291) ∧
    48885890625 ≤ (spoofValue descartesSpoof).natAbs ∧
    ¬ Nat.Prime 22021 := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue
    norm_num
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
  · rw [hval]
    norm_num

end Strategy.Proofs
