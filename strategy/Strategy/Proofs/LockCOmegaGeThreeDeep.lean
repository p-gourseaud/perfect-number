module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.Nielsen
public import Strategy.Proofs.AssemblyStatusV3
public import Strategy.Proofs.LockCOmegaTwoDeep
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou C résiduel profond (`3 ≤ ω(d)` & `5 ≤ α ∧ p^α < m`, `T9` — Passe 1)

Formalisation incrémentale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`,
zéro `instance` [`IMP-06`]) :

- **Bloc 0** : auxiliaires privés (`_lc3`) ;
- **Bloc 1 (`T1–T2`)** :
  - `nielsen_bridge_and_alpha_ge_five_small_euler_bounds` : pont de Nielsen universel, relèvement
    inconditionnel `1575289 ≤ P.index` sur `hResC_alpha_ge5`, et couplages *abc* + Nielsen sans
    `P.m < P.p ^ P.α` ni `1 ≤ K` ;
  - `alpha_one_universal_m0_and_omega_ge_three_radical_bounds` : relèvements inconditionnels
    universels `3315 ≤ m₀`, `10989227 ≤ P.index`, spécialisations `e₀ = 1` (`49725 ≤ m₀`),
    `e₀ = 2` (`9945 ≤ m₀`), et `3 ≤ ω(d) → 345 ≤ rad(d)` (100 % `ℕ`) ;
- **Bloc 2 (`T3`)** :
  - `alpha_one_cofactor_lte_decomposition_and_small_rigidity` : décomposition LTE exacte
    `g = g_ram * g_unram` par la coupe `q₀ % r = 1`, obstruction universelle `e₀ = 1`, et rigidité
    complète des premiers de Fermat `g = 3` et `g = 5` (100 % `ℕ / ZMod`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_lc3`) -/

private theorem m_pos_lc3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_lc3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem m_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm_dvd_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
  exact odd_of_dvd_odd_lc3 hodd hm_dvd_n

private theorem index_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_lc3 hodd hd_dvd_n

private theorem u_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.u := by
  apply odd_of_dvd_odd_lc3 (m_odd_lc3 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.v, by ring⟩

private theorem v_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.v := by
  apply odd_of_dvd_odd_lc3 (m_odd_lc3 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.u, by ring⟩

private theorem s_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.s := by
  apply odd_of_dvd_odd_lc3 (m_odd_lc3 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.u * P.v, by ring⟩

private theorem sigma_prime_pow_pos_lc3 {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_lc3 {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem three_pow_omega_le_of_odd_lc3 {v : ℕ} (hv_odd : Odd v) (hv_pos : 0 < v) :
    3 ^ omega v ≤ radical v ∧ radical v ≤ v := by
  have hrad_le : radical v ≤ v := Nat.le_of_dvd hv_pos (radical_dvd_self hv_pos.ne').1
  have h3_le : 3 ^ omega v ≤ radical v := by
    unfold omega radical
    calc
      3 ^ v.primeFactors.card = ∏ _ ∈ v.primeFactors, 3 := (Finset.prod_const 3).symm
      _ ≤ ∏ q ∈ v.primeFactors, q := Finset.prod_le_prod fun q hq ↦ by
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_odd : Odd q := odd_of_dvd_odd_lc3 hv_odd (Nat.dvd_of_mem_primeFactors hq)
        have hq2 := hq_prime.two_le
        have hqm := Nat.odd_iff.mp hq_odd
        omega
  exact ⟨h3_le, hrad_le⟩

private theorem radical_prod_ge_of_subset_avoiding_lc3
    {m₀ : ℕ} (hm₀_pos : 0 < m₀) (A : Finset ℕ) (p_next : ℕ)
    (hp_next : 1 ≤ p_next)
    (hA_le : ∀ x ∈ A, x ≤ p_next)
    (hcard : A.card + 1 ≤ omega m₀)
    (havoid : ∀ r ∈ m₀.primeFactors, r ∈ A ∨ p_next ≤ r) :
    (∏ x ∈ A, x) * p_next ≤ radical m₀ ∧ radical m₀ ≤ m₀ := by
  have hrad_le_m₀ : radical m₀ ≤ m₀ := Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1
  set S : Finset ℕ := m₀.primeFactors
  change A.card + 1 ≤ S.card at hcard
  have hS_prod : (∏ r ∈ S \ A, r) * (∏ r ∈ S ∩ A, r) = ∏ r ∈ S, r := by
    have h := Finset.prod_sdiff (Finset.inter_subset_left : S ∩ A ⊆ S) (f := fun x ↦ x)
    rwa [Finset.sdiff_inter_self_left] at h
  have hA_prod : (∏ x ∈ A \ S, x) * (∏ x ∈ S ∩ A, x) = ∏ x ∈ A, x := by
    have h := Finset.prod_sdiff (Finset.inter_subset_right : S ∩ A ⊆ A) (f := fun x ↦ x)
    rwa [Finset.inter_comm S A, Finset.sdiff_inter_self_left, Finset.inter_comm A S] at h
  have hS_card : (S \ A).card + (S ∩ A).card = S.card := Finset.card_sdiff_add_card_inter S A
  have hA_card : (A \ S).card + (S ∩ A).card = A.card := by
    rw [Finset.inter_comm S A]
    exact Finset.card_sdiff_add_card_inter A S
  have hcard_diff : (A \ S).card + 1 ≤ (S \ A).card := by omega
  have hA_diff_le : ∏ x ∈ A \ S, x ≤ p_next ^ (A \ S).card := by
    calc
      ∏ x ∈ A \ S, x ≤ ∏ _ ∈ A \ S, p_next :=
        Finset.prod_le_prod fun x hx ↦ hA_le x (Finset.mem_sdiff.mp hx).1
      _ = p_next ^ (A \ S).card := Finset.prod_const p_next
  have hS_diff_ge : p_next ^ (S \ A).card ≤ ∏ r ∈ S \ A, r := by
    calc
      p_next ^ (S \ A).card = ∏ _ ∈ S \ A, p_next := (Finset.prod_const p_next).symm
      _ ≤ ∏ r ∈ S \ A, r := Finset.prod_le_prod fun r hr ↦ by
        rcases Finset.mem_sdiff.mp hr with ⟨hrS, hrA⟩
        exact (havoid r hrS).resolve_left hrA
  have hpow_le : p_next ^ (A \ S).card * p_next ≤ ∏ r ∈ S \ A, r := by
    calc
      p_next ^ (A \ S).card * p_next = p_next ^ ((A \ S).card + 1) := (pow_succ p_next _).symm
      _ ≤ p_next ^ (S \ A).card := Nat.pow_le_pow_right hp_next hcard_diff
      _ ≤ ∏ r ∈ S \ A, r := hS_diff_ge
  have hprod_le : (∏ x ∈ A, x) * p_next ≤ radical m₀ := by
    unfold radical
    change (∏ x ∈ A, x) * p_next ≤ ∏ r ∈ S, r
    rw [← hA_prod, ← hS_prod]
    calc
      (∏ x ∈ A \ S, x) * (∏ x ∈ S ∩ A, x) * p_next
        = ((∏ x ∈ A \ S, x) * p_next) * (∏ x ∈ S ∩ A, x) := by ring
      _ ≤ (p_next ^ (A \ S).card * p_next) * (∏ x ∈ S ∩ A, x) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p_next hA_diff_le)
      _ ≤ (∏ r ∈ S \ A, r) * (∏ r ∈ S ∩ A, r) :=
          Nat.mul_le_mul_right _ hpow_le
  exact ⟨hprod_le, hrad_le_m₀⟩

/-! ### Bloc 1 — Pont de Nielsen (`hResC_alpha_ge5`) & Minorations inconditionnelles -/

/-- **[Bloc 1 — Thm 1]** Pont universel de Nielsen sur `P.v`, relèvement inconditionnel
`1575289 ≤ P.index` dans `hResC_alpha_ge5`, et couplages *abc* + Nielsen sans `P.m < P.p ^ P.α`
ni hypothèse parasite `1 ≤ K`. -/
theorem nielsen_bridge_and_alpha_ge_five_small_euler_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    -- (1) Pont de Nielsen universel (100 % ℕ, tous α)
    (P.s * P.v ^ 2 < P.p ^ P.α ∧ P.v ^ 2 < P.p ^ P.α ∧
      3 ^ omega P.v ≤ P.v ∧ 9 ^ omega P.v < P.p ^ P.α ∧
      omega n ≤ 1 + omega P.index + omega P.v ∧
      (∀ K_d V : ℕ, omega P.index ≤ K_d → P.v < V →
        omega P.v ≤ Nat.log 3 V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ∧
      (∀ K_d X : ℕ, omega P.index ≤ K_d → P.p ^ P.α < X →
        omega P.v ≤ Nat.log 9 X ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)))) ∧
    -- (2) Relèvement inconditionnel sur hResC_alpha_ge5 (×51 sur 30889)
    (5 ≤ P.α → P.p ^ P.α < P.m → 8 * P.m < 5 * P.index ∧ 1575289 ≤ P.index) ∧
    -- (3) Couplages abc + Nielsen sans P.m < P.p ^ P.α ni 1 ≤ K
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ (a b K_d X_s : ℕ), 5 ≤ P.α → 0 < b → 5 * a < 3 * b →
        omega P.index ≤ K_d →
        K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ) →
        P.s ^ b ≤ (P.p ^ P.α) ^ a →
        P.p ^ P.α < X_s ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s))) ∧
      (∀ (K_d S X_S : ℕ), 5 ≤ P.α → omega P.index ≤ K_d →
        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ) →
        ((∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
         (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
         (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
           ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
               (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
            (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
               (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
               s₁ ≤ S) ∨
            (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
               (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
               s₂ ≤ S)))) →
        P.p ^ P.α < X_S ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S))) ∧
      (∀ (K_d M V : ℕ), P.α = 1 → omega P.index ≤ K_d →
        K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ) →
        ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        3 ≤ P.m.factorization q₀ → eulerGeneratorCofactor P q₀ * P.s ≤ M →
        P.v < V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V)))) := by
  have hsv2 : P.s * P.v ^ 2 < P.p ^ P.α := by
    have h4σ := (dris_abundancy_inequality n P).1
    rw [P.hsigma_p] at h4σ
    have hmul : 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) := by ring
    rw [hmul] at h4σ
    omega
  have hv2 : P.v ^ 2 < P.p ^ P.α := by
    have hs1 : 1 ≤ P.s := P.hs_pos
    calc
      P.v ^ 2 = 1 * P.v ^ 2 := (one_mul _).symm
      _ ≤ P.s * P.v ^ 2 := Nat.mul_le_mul_right _ hs1
      _ < P.p ^ P.α := hsv2
  have h3v : 3 ^ omega P.v ≤ P.v := by
    have h3v_rad := three_pow_omega_le_of_odd_lc3 (v_odd_lc3 hodd P) P.hv_pos
    exact le_trans h3v_rad.1 h3v_rad.2
  have h9v : 9 ^ omega P.v < P.p ^ P.α := by
    calc
      9 ^ omega P.v = (3 ^ omega P.v) ^ 2 := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ P.v ^ 2 := Nat.pow_le_pow_left h3v 2
      _ < P.p ^ P.α := hv2
  have hωn : omega n ≤ 1 + omega P.index + omega P.v := by
    have hω_eq := (omega_and_radical_eq_of_params n P).2.2.1
    have hsub : P.m.primeFactors ⊆ P.index.primeFactors ∪ P.v.primeFactors := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hq
      rw [Finset.mem_union]
      rcases hq_prime.dvd_mul.mp hq_dvd with hsu | hv
      · left
        have hq_d : q ∣ P.index := by
          dsimp only [OddPerfectParams.index]
          rcases hq_prime.dvd_mul.mp hsu with hs | hu
          · exact dvd_mul_of_dvd_left hs (P.u ^ 2)
          · exact dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) P.s
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_d, (index_pos_lc3 P).ne'⟩
      · right
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, hv, P.hv_pos.ne'⟩
    have hcard : omega P.m ≤ omega P.index + omega P.v := by
      unfold omega
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hn_nielsen : n < 2 ^ (4 ^ omega n) := nielsen_upper_bound n hodd hperf
  have hV_bridge : ∀ K_d V : ℕ, omega P.index ≤ K_d → P.v < V →
      omega P.v ≤ Nat.log 3 V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V)) := by
    intro K_d V hKd hV
    have hlog : omega P.v ≤ Nat.log 3 V :=
      Nat.le_log_of_pow_le (by decide : 1 < 3) (le_trans h3v (le_of_lt hV))
    have hω_le : omega n ≤ 1 + K_d + Nat.log 3 V := by omega
    have hpow4 : 4 ^ omega n ≤ 4 ^ (1 + K_d + Nat.log 3 V) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 4) hω_le
    have hpow2 : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ (1 + K_d + Nat.log 3 V)) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpow4
    exact ⟨hlog, lt_of_lt_of_le hn_nielsen hpow2⟩
  have hX_bridge : ∀ K_d X : ℕ, omega P.index ≤ K_d → P.p ^ P.α < X →
      omega P.v ≤ Nat.log 9 X ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)) := by
    intro K_d X hKd hX
    have hlog : omega P.v ≤ Nat.log 9 X :=
      Nat.le_log_of_pow_le (by decide : 1 < 9) (le_trans (le_of_lt h9v) (le_of_lt hX))
    have hω_le : omega n ≤ 1 + K_d + Nat.log 9 X := by omega
    have hpow4 : 4 ^ omega n ≤ 4 ^ (1 + K_d + Nat.log 9 X) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 4) hω_le
    have hpow2 : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpow4
    exact ⟨hlog, lt_of_lt_of_le hn_nielsen hpow2⟩
  refine ⟨⟨hsv2, hv2, h3v, h9v, hωn, hV_bridge, hX_bridge⟩, ?_, ?_⟩
  · intro _ hlt
    have h8m : 8 * P.m < 5 * P.index :=
      (small_euler_power_unconditional_structure n hodd hperf P hlt).2.2.1
    have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
    have hd_odd : Odd P.index := index_odd_lc3 hodd P
    have hd_mod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
    exact ⟨h8m, by omega⟩
  · intro K hABC
    refine ⟨?_, ?_, ?_⟩
    · intro a b K_d X_s hα5 hb_pos hab hKd hXs hs_le
      have hfam := (alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
        5 a b (by decide : 5 ≤ 5) hα5 hb_pos hab hs_le
      dsimp only at hfam
      have hε_eq : ((5 - 2) * b - 5 * a : ℕ) = 3 * b - 5 * a := by rfl
      have hden_eq : 5 * a + (5 + 4) * b = 5 * a + 9 * b := by ring
      have hexp_eq : 3 * 5 * b = 15 * b := by ring
      have hpa_lt_r : ((P.p ^ P.α : ℕ) : ℝ) < (X_s : ℝ) := by
        have hlt := hfam.2.1
        rw [hε_eq, hden_eq, hexp_eq] at hlt
        exact lt_of_lt_of_le hlt hXs
      have hpa_lt : P.p ^ P.α < X_s := Nat.cast_lt.mp hpa_lt_r
      exact ⟨hpa_lt, (hX_bridge K_d X_s hKd hpa_lt).2⟩
    · intro K_d S X_S hα5 hKd hXS hcases
      have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
      have hpα_ge1 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_pow P.α P.p P.hp_prime.pos)
      set M_S : ℝ := (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25
      have hpa_lt_MS : ((P.p ^ P.α : ℕ) : ℝ) < M_S := by
        have hT5 := alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5
        dsimp only at hT5
        rcases hcases with ⟨sB, y, hsB_pos, hy_pos, hB_eq, hsB_le⟩ |
          ⟨hα9, sA, x, hsA_pos, hx_pos, hA_eq, hsA_le⟩ |
          ⟨hα17, hk3, h17_cases⟩
        · have hpa3 := (hT5.1 sB y hsB_pos hy_pos hB_eq).2.2.1
          have hsB_r : (sB : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans hsB_le (le_max_left S 1))
          have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 :=
            le_self_pow₀ hpα_ge1 (by decide)
          calc
            ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := hpa_le
            _ < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := hpa3
            _ ≤ M_S := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg sB) hsB_r 25) (by positivity)
        · have hpa4 := ((hT5.2 sA x hsA_pos hx_pos hA_eq).2 hα9).2.1
          have hsA_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans hsA_le (le_max_left S 1))
          have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
            le_self_pow₀ hpα_ge1 (by decide)
          have hK_le : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤ M_S := by
            calc
              K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 = 1 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by ring
              _ ≤ 3 ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                    (pow_le_pow_left₀ (Nat.cast_nonneg sA) hsA_r 25) (by positivity) (by positivity)
          exact lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) hK_le
        · have hT6 :=
            alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds K hABC n P hα17 hk3
          dsimp only at hT6
          rcases h17_cases with ⟨s₀, y₀, hs₀_pos, hy₀_pos, hF0, hs₀_le⟩ |
            ⟨s₁, z₁, hs₁_pos, hz₁_pos, hF1, hs₁_le⟩ |
            ⟨s₂, z₂, hs₂_pos, hz₂_pos, hF2, hs₂_le⟩
          · have hpa1 := (hT6.2.2.2.1 s₀ y₀ hs₀_pos hy₀_pos hF0).2.2.1
            have hs₀_r : (s₀ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_trans hs₀_le (le_max_left S 1))
            exact lt_of_lt_of_le hpa1
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg s₀) hs₀_r 25)
                (by positivity))
          · have hpa4 := (hT6.2.2.2.2.1 s₁ z₁ hs₁_pos hz₁_pos hF1).2.2.1
            have hs₁_r : (s₁ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_trans hs₁_le (le_max_left S 1))
            have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
              le_self_pow₀ hpα_ge1 (by decide)
            have h2_le : 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤ M_S :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                (pow_le_pow_left₀ (Nat.cast_nonneg s₁) hs₁_r 25) (by positivity) (by positivity)
            exact lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) h2_le
          · have hpa4 := (hT6.2.2.2.2.2 s₂ z₂ hs₂_pos hz₂_pos hF2).2.2.1
            have hs₂_r : (s₂ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_trans hs₂_le (le_max_left S 1))
            have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
              calc
                ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
                _ ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
                    mul_le_mul (by norm_num) (le_self_pow₀ hpα_ge1 (by decide))
                      (by positivity) (by positivity)
            have hK_le : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤ M_S := by
              calc
                K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 = 1 * K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by ring
                _ ≤ 3 ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                      (pow_le_pow_left₀ (Nat.cast_nonneg s₂) hs₂_r 25) (by positivity) (by positivity)
            exact lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) hK_le
      have hpa_lt : P.p ^ P.α < X_S := Nat.cast_lt.mp (lt_of_lt_of_le hpa_lt_MS hXS)
      exact ⟨hpa_lt, (hX_bridge K_d X_S hKd hpa_lt).2⟩
    · intro K_d M V hα1 hKd hV q₀ hq₀ hp_dvd he₀3 hgs_le
      have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
      have hcof := (alpha_one_generator_cofactor_abc_bounds K hABC n hodd hperf P hα1 q₀ hq₀
        hp_dvd).2.1 he₀3
      have hv4 : (P.v : ℝ) ^ 4 < K (1 / 12) ^ 24 * ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13 :=
        hcof.2.2.2
      have hv_ge1 : (1 : ℝ) ≤ (P.v : ℝ) := Nat.one_le_cast.mpr P.hv_pos
      have hv_le_v4 : (P.v : ℝ) ≤ (P.v : ℝ) ^ 4 := le_self_pow₀ hv_ge1 (by decide)
      have hgs_nat : eulerGeneratorCofactor P q₀ ^ 3 * P.s ≤ (max M 1) ^ 3 := by
        have h1 : eulerGeneratorCofactor P q₀ ^ 3 * P.s ≤ (eulerGeneratorCofactor P q₀ * P.s) ^ 3 := by
          have hs1 : 1 ≤ P.s := P.hs_pos
          calc
            eulerGeneratorCofactor P q₀ ^ 3 * P.s
              ≤ eulerGeneratorCofactor P q₀ ^ 3 * P.s ^ 3 :=
                Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) P.s)
            _ = (eulerGeneratorCofactor P q₀ * P.s) ^ 3 := by ring
        exact le_trans h1 (Nat.pow_le_pow_left (le_trans hgs_le (le_max_left M 1)) 3)
      have hgs_r : ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13 ≤ ((max M 1 : ℕ) : ℝ) ^ 39 := by
        have hcast : ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ≤
            (((max M 1) ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hgs_nat
        rw [Nat.cast_pow] at hcast
        calc
          ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13
            ≤ (((max M 1 : ℕ) : ℝ) ^ 3) ^ 13 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 13
          _ = ((max M 1 : ℕ) : ℝ) ^ 39 := by ring
      have hv_lt_V_r : (P.v : ℝ) < (V : ℝ) := by
        calc
          (P.v : ℝ) ≤ (P.v : ℝ) ^ 4 := hv_le_v4
          _ < K (1 / 12) ^ 24 * ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13 := hv4
          _ ≤ K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 :=
              mul_le_mul_of_nonneg_left hgs_r (pow_nonneg hK12_pos.le 24)
          _ ≤ (V : ℝ) := hV
      have hv_lt : P.v < V := Nat.cast_lt.mp hv_lt_V_r
      exact ⟨hv_lt, (hV_bridge K_d V hKd hv_lt).2⟩

private theorem sigma_one_sq_ge_add_two_lc3 {m₀ : ℕ} (hm₀_odd : Odd m₀)
    (hlt : m₀ ^ 2 < σ 1 (m₀ ^ 2)) (hσ_odd : Odd (σ 1 (m₀ ^ 2))) :
    m₀ ^ 2 + 2 ≤ σ 1 (m₀ ^ 2) := by
  have hsq_odd : Odd (m₀ ^ 2) := hm₀_odd.pow
  have h1 := Nat.odd_iff.mp hsq_odd
  have h2 := Nat.odd_iff.mp hσ_odd
  omega

private theorem sigma_prime_pow_dvd_sigma_sq_lc3 {M r : ℕ} (hM_pos : 0 < M)
    (hr : r ∈ M.primeFactors) :
    σ 1 (r ^ (2 * M.factorization r)) ∣ σ 1 (M ^ 2) := by
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  set e := M.factorization r
  set M' := M / r ^ e
  have hr_pow_dvd : r ^ e ∣ M := Nat.ordProj_dvd M r
  have hM_eq : r ^ e * M' = M := by rw [mul_comm]; exact Nat.div_mul_cancel hr_pow_dvd
  have hcop : Nat.Coprime r M' := Nat.coprime_ordCompl hr_prime hM_pos.ne'
  have hcop_sq : Nat.Coprime (r ^ (2 * e)) (M' ^ 2) := (hcop.pow_left (2 * e)).pow_right 2
  have hM2_eq : M ^ 2 = r ^ (2 * e) * M' ^ 2 := by
    rw [← hM_eq, mul_pow, ← pow_mul, mul_comm e 2]
  rw [hM2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
  exact dvd_mul_right _ _

private theorem radical_ge_2145_of_four_omega_lc3 {d : ℕ} (hd_pos : 0 < d) (hd_odd : Odd d)
    (h105 : ¬ (105 ∣ d)) (hω4 : 4 ≤ omega d) :
    2145 ≤ radical d := by
  have hprop : ∀ r ∈ d.primeFactors, r.Prime ∧ Odd r := fun r hr ↦
    ⟨Nat.prime_of_mem_primeFactors hr, odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors hr)⟩
  by_cases h3 : 3 ∈ d.primeFactors
  · by_cases h5 : 5 ∈ d.primeFactors
    · have h7 : 7 ∉ d.primeFactors := fun h7 ↦ by
        apply h105
        have h3d : 3 ∣ d := Nat.dvd_of_mem_primeFactors h3
        have h5d : 5 ∣ d := Nat.dvd_of_mem_primeFactors h5
        have h7d : 7 ∣ d := Nat.dvd_of_mem_primeFactors h7
        have h15d : 15 ∣ d := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3d h5d
        exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15d h7d
      have hrad := radical_prod_ge_of_subset_avoiding_lc3 hd_pos ({3, 5, 11} : Finset ℕ) 13
        (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
        (by rw [show ({3, 5, 11} : Finset ℕ).card = 3 by decide]; exact hω4)
        (fun r hr ↦ by
          obtain ⟨hr_prime, hr_odd⟩ := hprop r hr
          have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
          by_cases h13 : 13 ≤ r
          · exact Or.inr h13
          · left
            have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
              have := Nat.odd_iff.mp hr_odd; omega
            rcases hr_cases with rfl | rfl | rfl | rfl | rfl
            · decide
            · decide
            · exact absurd hr h7
            · exact absurd hr_prime (by decide)
            · decide)
      have hprod_eq : (∏ x ∈ ({3, 5, 11} : Finset ℕ), x) * 13 = 2145 := by decide
      rw [hprod_eq] at hrad
      exact hrad.1
    · have hrad := radical_prod_ge_of_subset_avoiding_lc3 hd_pos ({3, 7, 11} : Finset ℕ) 13
        (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
        (by rw [show ({3, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω4)
        (fun r hr ↦ by
          obtain ⟨hr_prime, hr_odd⟩ := hprop r hr
          have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
          by_cases h13 : 13 ≤ r
          · exact Or.inr h13
          · left
            have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
              have := Nat.odd_iff.mp hr_odd; omega
            rcases hr_cases with rfl | rfl | rfl | rfl | rfl
            · decide
            · exact absurd hr h5
            · decide
            · exact absurd hr_prime (by decide)
            · decide)
      have hprod_eq : (∏ x ∈ ({3, 7, 11} : Finset ℕ), x) * 13 = 3003 := by decide
      rw [hprod_eq] at hrad
      exact le_trans (by decide : 2145 ≤ 3003) hrad.1
  · have hrad := radical_prod_ge_of_subset_avoiding_lc3 hd_pos ({5, 7, 11} : Finset ℕ) 13
      (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
      (by rw [show ({5, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω4)
      (fun r hr ↦ by
        obtain ⟨hr_prime, hr_odd⟩ := hprop r hr
        have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        by_cases h13 : 13 ≤ r
        · exact Or.inr h13
        · left
          have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
            have := Nat.odd_iff.mp hr_odd; omega
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl
          · exact absurd hr h3
          · decide
          · decide
          · exact absurd hr_prime (by decide)
          · decide)
    have hprod_eq : (∏ x ∈ ({5, 7, 11} : Finset ℕ), x) * 13 = 5005 := by decide
    rw [hprod_eq] at hrad
    exact le_trans (by decide : 2145 ≤ 5005) hrad.1

private theorem m0_ge_3315_and_e0_spec_lc3
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    4 ≤ omega (nonGeneratorPart P q₀) ∧
    2145 ≤ radical (nonGeneratorPart P q₀) ∧
    3315 ≤ nonGeneratorPart P q₀ ∧
    (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀) ∧
    (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀) := by
  set m₀ := nonGeneratorPart P q₀
  set e₀ := P.m.factorization q₀
  have hm_pos := m_pos_lc3 P
  have hm_odd := m_odd_lc3 hodd P
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, hm₀_pf, hm₀_ω, _, hm₀_fact, hσm₀_dvd_d, _, _, _⟩ :=
    hm₀_spec
  change 0 < m₀ at hm₀_pos
  change m₀ * q₀ ^ e₀ = P.m at hm₀_mul
  change Nat.Coprime q₀ m₀ at hcop_q₀_m₀
  change m₀.primeFactors = P.m.primeFactors.erase q₀ at hm₀_pf
  change omega m₀ = omega P.m - 1 at hm₀_ω
  change ∀ q ∈ m₀.primeFactors, m₀.factorization q = P.m.factorization q at hm₀_fact
  have hω_m₀ : 4 ≤ omega m₀ := by
    have h6 := kuhnel_omega_ge_six n hodd hperf
    have hω_n := (omega_and_radical_eq_of_params n P).2.2.1
    omega
  have hm₀_dvd_m : m₀ ∣ P.m := ⟨q₀ ^ e₀, hm₀_mul.symm⟩
  have hm₀_dvd_n : m₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hm₀_dvd_m (by decide : 2 ≠ 0)) _
  have hm₀_odd : Odd m₀ := odd_of_dvd_odd_lc3 hodd hm₀_dvd_n
  have h105_n : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  have h105_m₀ : ¬ (105 ∣ m₀) := fun h ↦ h105_n (dvd_trans h hm₀_dvd_n)
  have hrad_2145 : 2145 ≤ radical m₀ :=
    radical_ge_2145_of_four_omega_lc3 hm₀_pos hm₀_odd h105_m₀ hω_m₀
  obtain ⟨hrad_m₀_dvd, hrad_m₀_pos⟩ := radical_dvd_self hm₀_pos.ne'
  set k₀ : ℕ := m₀ / radical m₀
  have hm₀_eq : k₀ * radical m₀ = m₀ := Nat.div_mul_cancel hrad_m₀_dvd
  have hk₀_pos : 0 < k₀ := Nat.div_pos (Nat.le_of_dvd hm₀_pos hrad_m₀_dvd) hrad_m₀_pos
  have hk₀_dvd_m₀ : k₀ ∣ m₀ := ⟨radical m₀, hm₀_eq.symm⟩
  have hk₀_odd : Odd k₀ := odd_of_dvd_odd_lc3 hm₀_odd hk₀_dvd_m₀
  have hrad_m₀_odd : Odd (radical m₀) := odd_of_dvd_odd_lc3 hm₀_odd hrad_m₀_dvd
  have hrad_m_eq : radical P.m = radical m₀ * q₀ := by
    unfold radical
    have hpf_ins : P.m.primeFactors = insert q₀ m₀.primeFactors := by
      ext q
      rw [Finset.mem_insert, hm₀_pf, Finset.mem_erase]
      constructor
      · intro hq
        by_cases hqq₀ : q = q₀
        · exact Or.inl hqq₀
        · exact Or.inr ⟨hqq₀, hq⟩
      · rintro (rfl | ⟨_, hq⟩) <;> assumption
    have hq₀_not_m₀ : q₀ ∉ m₀.primeFactors := by
      rw [hm₀_pf]
      exact Finset.notMem_erase q₀ P.m.primeFactors
    rw [hpf_ins, Finset.prod_insert hq₀_not_m₀, mul_comm]
  have hk_fact_rel : ∀ q ∈ m₀.primeFactors,
      m₀.factorization q = k₀.factorization q + 1 := by
    intro q hq
    have hrad_q : (radical m₀).factorization q = 1 := by
      have hsf : Squarefree (radical m₀) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        unfold radical at hp2
        have hndvd : ¬ (p ^ 2 ∣ ∏ r ∈ m₀.primeFactors, r) := by
          intro hp2_pow
          rw [sq] at hp2_pow
          have hmem : p ∈ m₀.primeFactors := by
            by_contra hnot
            have hcop : Nat.Coprime p (∏ r ∈ m₀.primeFactors, r) :=
              Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes hp
                (Nat.prime_of_mem_primeFactors hr)).mpr (fun heq ↦ hnot (heq ▸ hr))
            have hp_dvd : p ∣ ∏ r ∈ m₀.primeFactors, r := dvd_trans ⟨p, rfl⟩ hp2_pow
            exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd)
          have hprod : ∏ r ∈ m₀.primeFactors, r = p * ∏ r ∈ m₀.primeFactors.erase p, r :=
            (Finset.mul_prod_erase m₀.primeFactors (fun r ↦ r) hmem).symm
          rw [hprod] at hp2_pow
          have hp_dvd_er : p ∣ ∏ r ∈ m₀.primeFactors.erase p, r :=
            Nat.dvd_of_mul_dvd_mul_left hp.pos hp2_pow
          have hcop : Nat.Coprime p (∏ r ∈ m₀.primeFactors.erase p, r) :=
            Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes hp
              (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr))).mpr
              (fun heq ↦ (Finset.mem_erase.mp hr).1 heq.symm)
          exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_er)
        exact hndvd (by rw [sq]; exact hp2)
      have hq_dvd_rad : q ∣ radical m₀ :=
        Finset.dvd_prod_of_mem (fun r ↦ r) hq
      have hge1 : 1 ≤ (radical m₀).factorization q :=
        ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hrad_m₀_pos.ne').mp
          hq_dvd_rad
      have hle1 : (radical m₀).factorization q ≤ 1 := by
        by_contra h2
        have hq2 : q ^ 2 ∣ radical m₀ :=
          ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hrad_m₀_pos.ne').mpr
            (by omega)
        rw [sq] at hq2
        exact (Nat.prime_of_mem_primeFactors hq).not_isUnit (hsf q hq2)
      exact Nat.le_antisymm hle1 hge1
    rw [← hm₀_eq, Nat.factorization_mul hk₀_pos.ne' hrad_m₀_pos.ne', add_apply, hrad_q]
  have hk_div_m_e1 : e₀ = 1 → P.m / radical P.m = k₀ := by
    intro he1
    have hm_eq : P.m = k₀ * (radical m₀ * q₀) := by
      rw [← hm₀_mul, he1, pow_one]
      conv_lhs => arg 1; rw [← hm₀_eq]
      ring
    rw [hrad_m_eq]
    conv_lhs => arg 1; rw [hm_eq]
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hrad_m₀_pos hq₀_prime.pos)]
  have he1_k₀_ge15 : e₀ = 1 → 15 ≤ k₀ ∧ ¬ k₀.Prime := by
    intro he1
    have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
    obtain ⟨hrad_m_dvd, hrad_m_pos⟩ := radical_dvd_self hm_pos.ne'
    have h15_div : 15 ≤ P.m / radical P.m := by
      have hmul : 15 * radical P.m ≤ (P.m / radical P.m) * radical P.m := by
        rwa [Nat.div_mul_cancel hrad_m_dvd]
      exact Nat.le_of_mul_le_mul_right hmul hrad_m_pos
    rw [hk_div_m_e1 he1] at h15_div
    have hnot_prime : ¬ k₀.Prime := by
      intro hk_prime
      have hk_mem_m₀ : k₀ ∈ m₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hk_prime, hk₀_dvd_m₀, hm₀_pos.ne'⟩
      have hk_mem_m : k₀ ∈ P.m.primeFactors := by
        rw [hm₀_pf] at hk_mem_m₀
        exact Finset.mem_of_mem_erase hk_mem_m₀
      have hk_e : P.m.factorization k₀ = 2 := by
        rw [← hm₀_fact k₀ hk_mem_m₀, hk_fact_rel k₀ hk_mem_m₀, hk_prime.factorization_self]
      have hrest : ∀ q ∈ P.m.primeFactors, q ≠ k₀ → P.m.factorization q = 1 := by
        intro q hq hqk
        by_cases hqq₀ : q = q₀
        · rwa [hqq₀]
        · have hq_m₀ : q ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨hqq₀, hq⟩
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hkq : k₀.factorization q = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            right; left
            intro hdvd
            exact hqk ((Nat.prime_dvd_prime_iff_eq hq_prime hk_prime).mp hdvd)
          rw [← hm₀_fact q hq_m₀, hk_fact_rel q hq_m₀, hkq, zero_add]
      exact no_odd_perfect_brauer n hodd hperf P hk_mem_m hk_e hrest
    exact ⟨h15_div, hnot_prime⟩
  have he2_k₀_ge3 : e₀ = 2 → 3 ≤ k₀ := by
    intro he2
    have hk_ne1 : k₀ ≠ 1 := by
      intro hk1
      have hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1 := by
        intro q hq hqq₀
        have hq_m₀ : q ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨hqq₀, hq⟩
        rw [← hm₀_fact q hq_m₀, hk_fact_rel q hq_m₀, hk1, Nat.factorization_one, zero_apply]
      exact no_odd_perfect_brauer n hodd hperf P hq₀ he2 hrest
    have hmod := Nat.odd_iff.mp hk₀_odd
    omega
  have h11_dvd_k₀_of : 3 ∈ m₀.primeFactors → 5 ∈ m₀.primeFactors → 11 ∈ m₀.primeFactors →
      11 ∣ k₀ := by
    intro h3 h5 h11
    by_contra h11_ndvd
    have hk11 : k₀.factorization 11 = 0 := Nat.factorization_eq_zero_of_not_dvd h11_ndvd
    have hm₀_11 : m₀.factorization 11 = 1 := by rw [hk_fact_rel 11 h11, hk11]
    have hσ11_dvd : σ 1 (11 ^ (2 * m₀.factorization 11)) ∣ σ 1 (m₀ ^ 2) :=
      sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos h11
    rw [hm₀_11, mul_one] at hσ11_dvd
    have h7_dvd_σ : 7 ∣ σ 1 (11 ^ 2) := by decide
    have h7_dvd_d : 7 ∣ P.index := dvd_trans h7_dvd_σ (dvd_trans hσ11_dvd hσm₀_dvd_d)
    have h7_dvd_n : 7 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]
        exact ⟨P.s * P.v ^ 2, by ring⟩
      exact dvd_mul_of_dvd_right (dvd_trans h7_dvd_d hd_dvd_m2) _
    have h3_dvd_n : 3 ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors h3) hm₀_dvd_n
    have h5_dvd_n : 5 ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors h5) hm₀_dvd_n
    have h15_dvd_n : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd_n h5_dvd_n
    exact h105_n ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd_n h7_dvd_n)
  have hprop_m₀ : ∀ r ∈ m₀.primeFactors, r.Prime ∧ Odd r := fun r hr ↦
    ⟨Nat.prime_of_mem_primeFactors hr, odd_of_dvd_odd_lc3 hm₀_odd (Nat.dvd_of_mem_primeFactors hr)⟩
  have hbranch_not3 : 3 ∉ m₀.primeFactors → 5005 ≤ radical m₀ := by
    intro h3
    have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({5, 7, 11} : Finset ℕ) 13
      (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
      (by rw [show ({5, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
      (fun r hr ↦ by
        obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
        have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        by_cases h13 : 13 ≤ r
        · exact Or.inr h13
        · left
          have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
            have := Nat.odd_iff.mp hr_odd; omega
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl
          · exact absurd hr h3
          · decide
          · decide
          · exact absurd hr_prime (by decide)
          · decide)
    have hprod_eq : (∏ x ∈ ({5, 7, 11} : Finset ℕ), x) * 13 = 5005 := by decide
    rw [hprod_eq] at hrad
    exact hrad.1
  have hbranch_35_not11 : 3 ∈ m₀.primeFactors → 5 ∈ m₀.primeFactors → 11 ∉ m₀.primeFactors →
      3315 ≤ radical m₀ := by
    intro h3 h5 h11
    have h7 : 7 ∉ m₀.primeFactors := fun h7 ↦ by
      apply h105_m₀
      have h15 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors h3) (Nat.dvd_of_mem_primeFactors h5)
      exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (Nat.dvd_of_mem_primeFactors h7)
    have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 5, 13} : Finset ℕ) 17
      (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
      (by rw [show ({3, 5, 13} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
      (fun r hr ↦ by
        obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
        have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        by_cases h17 : 17 ≤ r
        · exact Or.inr h17
        · left
          have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
            have := Nat.odd_iff.mp hr_odd; omega
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · exact absurd hr h7
          · exact absurd hr_prime (by decide)
          · exact absurd hr h11
          · decide
          · exact absurd hr_prime (by decide))
    have hprod_eq : (∏ x ∈ ({3, 5, 13} : Finset ℕ), x) * 17 = 3315 := by decide
    rw [hprod_eq] at hrad
    exact hrad.1
  have hbranch_3_not5 : 3 ∈ m₀.primeFactors → 5 ∉ m₀.primeFactors →
      3927 ≤ radical m₀ ∨ m₀.primeFactors = {3, 7, 11, 13} := by
    intro h3 h5
    by_cases h7 : 7 ∈ m₀.primeFactors
    · by_cases h11 : 11 ∈ m₀.primeFactors
      · by_cases h13 : 13 ∈ m₀.primeFactors
        · by_cases hpf_eq : m₀.primeFactors = {3, 7, 11, 13}
          · exact Or.inr hpf_eq
          · left
            have hω5 : 5 ≤ omega m₀ := by
              have hsub : ({3, 7, 11, 13} : Finset ℕ) ⊂ m₀.primeFactors := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun x hx ↦ ?_, fun heq ↦ hpf_eq heq.symm⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              have hcard := Finset.card_lt_card hsub
              rw [show ({3, 7, 11, 13} : Finset ℕ).card = 4 by decide] at hcard
              exact hcard
            have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 7, 11, 13} : Finset ℕ) 17
              (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
              (by rw [show ({3, 7, 11, 13} : Finset ℕ).card = 4 by decide]; exact hω5)
              (fun r hr ↦ by
                obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
                have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
                by_cases h17 : 17 ≤ r
                · exact Or.inr h17
                · left
                  have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
                    have := Nat.odd_iff.mp hr_odd; omega
                  rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · decide
                  · exact absurd hr h5
                  · decide
                  · exact absurd hr_prime (by decide)
                  · decide
                  · decide
                  · exact absurd hr_prime (by decide))
            have hprod_eq : (∏ x ∈ ({3, 7, 11, 13} : Finset ℕ), x) * 17 = 51051 := by decide
            rw [hprod_eq] at hrad
            exact le_trans (by decide : 3927 ≤ 51051) hrad.1
        · left
          have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 7, 11} : Finset ℕ) 17
            (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
            (by rw [show ({3, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
            (fun r hr ↦ by
              obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
              have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
              by_cases h17 : 17 ≤ r
              · exact Or.inr h17
              · left
                have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
                  have := Nat.odd_iff.mp hr_odd; omega
                rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · decide
                · exact absurd hr h5
                · decide
                · exact absurd hr_prime (by decide)
                · decide
                · exact absurd hr h13
                · exact absurd hr_prime (by decide))
          have hprod_eq : (∏ x ∈ ({3, 7, 11} : Finset ℕ), x) * 17 = 3927 := by decide
          rw [hprod_eq] at hrad
          exact hrad.1
      · left
        have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 7, 13} : Finset ℕ) 17
          (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
          (by rw [show ({3, 7, 13} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
          (fun r hr ↦ by
            obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
            have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
            by_cases h17 : 17 ≤ r
            · exact Or.inr h17
            · left
              have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
                have := Nat.odd_iff.mp hr_odd; omega
              rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · decide
              · exact absurd hr h5
              · decide
              · exact absurd hr_prime (by decide)
              · exact absurd hr h11
              · decide
              · exact absurd hr_prime (by decide))
        have hprod_eq : (∏ x ∈ ({3, 7, 13} : Finset ℕ), x) * 17 = 4641 := by decide
        rw [hprod_eq] at hrad
        exact le_trans (by decide : 3927 ≤ 4641) hrad.1
    · left
      have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 11, 13} : Finset ℕ) 17
        (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
        (by rw [show ({3, 11, 13} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
        (fun r hr ↦ by
          obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
          have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
          by_cases h17 : 17 ≤ r
          · exact Or.inr h17
          · left
            have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
              have := Nat.odd_iff.mp hr_odd; omega
            rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · decide
            · exact absurd hr h5
            · exact absurd hr h7
            · exact absurd hr_prime (by decide)
            · decide
            · decide
            · exact absurd hr_prime (by decide))
      have hprod_eq : (∏ x ∈ ({3, 11, 13} : Finset ℕ), x) * 17 = 7293 := by decide
      rw [hprod_eq] at hrad
      exact le_trans (by decide : 3927 ≤ 7293) hrad.1
  have hexact_371113 : m₀.primeFactors = {3, 7, 11, 13} →
      3003 ≤ radical m₀ ∧ (7 ∣ k₀ ∨ 13 ∣ k₀) := by
    intro hpf
    have hrad_eq : radical m₀ = 3003 := by
      unfold radical
      rw [hpf]
      decide
    refine ⟨le_of_eq hrad_eq.symm, ?_⟩
    by_contra hneither
    have h7_ndvd : ¬ (7 ∣ k₀) := fun h ↦ hneither (Or.inl h)
    have h13_ndvd : ¬ (13 ∣ k₀) := fun h ↦ hneither (Or.inr h)
    have h7_mem : 7 ∈ m₀.primeFactors := by rw [hpf]; decide
    have h13_mem : 13 ∈ m₀.primeFactors := by rw [hpf]; decide
    have hm₀_7 : m₀.factorization 7 = 1 := by
      rw [hk_fact_rel 7 h7_mem, Nat.factorization_eq_zero_of_not_dvd h7_ndvd]
    have hm₀_13 : m₀.factorization 13 = 1 := by
      rw [hk_fact_rel 13 h13_mem, Nat.factorization_eq_zero_of_not_dvd h13_ndvd]
    have hσ7 : σ 1 (7 ^ 2) ∣ P.index := by
      have hdvd := sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos h7_mem
      rw [hm₀_7, mul_one] at hdvd
      exact dvd_trans hdvd hσm₀_dvd_d
    have hσ13 : σ 1 (13 ^ 2) ∣ P.index := by
      have hdvd := sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos h13_mem
      rw [hm₀_13, mul_one] at hdvd
      exact dvd_trans hdvd hσm₀_dvd_d
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    have h19_m : 19 ∈ P.m.primeFactors := by
      have h19_dvd : 19 ∣ P.m ^ 2 := dvd_trans (by decide : 19 ∣ σ 1 (7 ^ 2)) (dvd_trans hσ7 hd_dvd_m2)
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : Nat.Prime 19).dvd_of_dvd_pow h19_dvd, hm_pos.ne'⟩
    have h61_m : 61 ∈ P.m.primeFactors := by
      have h61_dvd : 61 ∣ P.m ^ 2 := dvd_trans (by decide : 61 ∣ σ 1 (13 ^ 2)) (dvd_trans hσ13 hd_dvd_m2)
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61_dvd, hm_pos.ne'⟩
    have h19_not_m₀ : 19 ∉ m₀.primeFactors := by rw [hpf]; decide
    have h61_not_m₀ : 61 ∉ m₀.primeFactors := by rw [hpf]; decide
    have h19_eq : 19 = q₀ := by
      rw [hm₀_pf, Finset.mem_erase] at h19_not_m₀
      by_contra hne
      exact h19_not_m₀ ⟨hne, h19_m⟩
    have h61_eq : 61 = q₀ := by
      rw [hm₀_pf, Finset.mem_erase] at h61_not_m₀
      by_contra hne
      exact h61_not_m₀ ⟨hne, h61_m⟩
    omega
  have hm₀_3315 : 3315 ≤ m₀ := by
    by_cases h3 : 3 ∈ m₀.primeFactors
    · by_cases h5 : 5 ∈ m₀.primeFactors
      · by_cases h11 : 11 ∈ m₀.primeFactors
        · have h11_dvd := h11_dvd_k₀_of h3 h5 h11
          have h11_le : 11 ≤ k₀ := Nat.le_of_dvd hk₀_pos h11_dvd
          calc
            3315 ≤ 11 * 2145 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h11_le hrad_2145
            _ = m₀ := hm₀_eq
        · exact le_trans (hbranch_35_not11 h3 h5 h11)
            (Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1)
      · rcases hbranch_3_not5 h3 h5 with hrad | hpf
        · exact le_trans (le_trans (by decide : 3315 ≤ 3927) hrad)
            (Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1)
        · obtain ⟨hrad3003, h7or13⟩ := hexact_371113 hpf
          have h7_le : 7 ≤ k₀ := by
            rcases h7or13 with h7 | h13
            · exact Nat.le_of_dvd hk₀_pos h7
            · exact le_trans (by decide : 7 ≤ 13) (Nat.le_of_dvd hk₀_pos h13)
          calc
            3315 ≤ 7 * 3003 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h7_le hrad3003
            _ = m₀ := hm₀_eq
    · exact le_trans (le_trans (by decide : 3315 ≤ 5005) (hbranch_not3 h3))
        (Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1)
  have hm₀_e1 : e₀ = 1 → 49725 ≤ m₀ := by
    intro he1
    obtain ⟨hk15, hk_np⟩ := he1_k₀_ge15 he1
    by_cases h3 : 3 ∈ m₀.primeFactors
    · by_cases h5 : 5 ∈ m₀.primeFactors
      · by_cases h11 : 11 ∈ m₀.primeFactors
        · have h11_dvd := h11_dvd_k₀_of h3 h5 h11
          obtain ⟨t, ht⟩ := h11_dvd
          have ht_ne1 : t ≠ 1 := fun ht1 ↦ hk_np (by rw [ht, ht1, mul_one]; norm_num)
          have ht_odd : Odd t := by
            have hk_m := Nat.odd_iff.mp hk₀_odd
            rw [ht] at hk_m
            have ht2 : t % 2 = 1 := by omega
            exact Nat.odd_iff.mpr ht2
          have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
          have hk33 : 33 ≤ k₀ := by rw [ht]; omega
          calc
            49725 ≤ 33 * 2145 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk33 hrad_2145
            _ = m₀ := hm₀_eq
        · have hrad := hbranch_35_not11 h3 h5 h11
          calc
            49725 = 15 * 3315 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk15 hrad
            _ = m₀ := hm₀_eq
      · rcases hbranch_3_not5 h3 h5 with hrad | hpf
        · calc
            49725 ≤ 15 * 3927 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk15 hrad
            _ = m₀ := hm₀_eq
        · obtain ⟨hrad3003, _⟩ := hexact_371113 hpf
          have h5_ndvd_k₀ : ¬ (5 ∣ k₀) := fun h5k ↦ h5 (by
            have h5_m₀ : 5 ∣ m₀ := dvd_trans h5k hk₀_dvd_m₀
            exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5_m₀, hm₀_pos.ne'⟩)
          have hk_ne15 : k₀ ≠ 15 := fun h ↦ h5_ndvd_k₀ (h ▸ (by decide : 5 ∣ 15))
          have hk_ne17 : k₀ ≠ 17 := fun h ↦ hk_np (h ▸ by norm_num)
          have hk_ne19 : k₀ ≠ 19 := fun h ↦ hk_np (h ▸ by norm_num)
          have hk_mod : k₀ % 2 = 1 := Nat.odd_iff.mp hk₀_odd
          have hk21 : 21 ≤ k₀ := by omega
          calc
            49725 ≤ 21 * 3003 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk21 hrad3003
            _ = m₀ := hm₀_eq
    · have hrad := hbranch_not3 h3
      calc
        49725 ≤ 15 * 5005 := by norm_num
        _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk15 hrad
        _ = m₀ := hm₀_eq
  have hm₀_e2 : e₀ = 2 → 9945 ≤ m₀ := by
    intro he2
    have hk3 := he2_k₀_ge3 he2
    by_cases h3 : 3 ∈ m₀.primeFactors
    · by_cases h5 : 5 ∈ m₀.primeFactors
      · by_cases h11 : 11 ∈ m₀.primeFactors
        · have h11_dvd := h11_dvd_k₀_of h3 h5 h11
          have h11_le : 11 ≤ k₀ := Nat.le_of_dvd hk₀_pos h11_dvd
          calc
            9945 ≤ 11 * 2145 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h11_le hrad_2145
            _ = m₀ := hm₀_eq
        · have hrad := hbranch_35_not11 h3 h5 h11
          calc
            9945 = 3 * 3315 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk3 hrad
            _ = m₀ := hm₀_eq
      · rcases hbranch_3_not5 h3 h5 with hrad | hpf
        · calc
            9945 ≤ 3 * 3927 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk3 hrad
            _ = m₀ := hm₀_eq
        · obtain ⟨hrad3003, h7or13⟩ := hexact_371113 hpf
          have h7_le : 7 ≤ k₀ := by
            rcases h7or13 with h7 | h13
            · exact Nat.le_of_dvd hk₀_pos h7
            · exact le_trans (by decide : 7 ≤ 13) (Nat.le_of_dvd hk₀_pos h13)
          calc
            9945 ≤ 7 * 3003 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h7_le hrad3003
            _ = m₀ := hm₀_eq
    · have hrad := hbranch_not3 h3
      calc
        9945 ≤ 3 * 5005 := by norm_num
        _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk3 hrad
        _ = m₀ := hm₀_eq
  exact ⟨hω_m₀, hrad_2145, hm₀_3315, hm₀_e1, hm₀_e2⟩

private theorem finset_card_three_sorted_lc3 {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ q₁ q₂ q₃ : ℕ, q₁ < q₂ ∧ q₂ < q₃ ∧ S = {q₁, q₂, q₃} := by
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := hcard
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
  · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · exact ⟨a, b, c, hab_lt, hbc_lt, hS⟩
    · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · refine ⟨a, c, b, hac_lt, hcb_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨c, a, b, hca_lt, hab_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
    · refine ⟨b, a, c, hba_lt, hac_lt, ?_⟩
      rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
      · refine ⟨b, c, a, hbc_lt, hca_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨c, b, a, hcb_lt, hba_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem lt_three_pow_pred_lc3 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : ℓ < 3 ^ (ℓ - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 3 - 1 = (k + 3 - 1) + 1 by omega, pow_succ]
    omega

private theorem m0_prime_sigma_minFac_edge_lc3
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hr_m₀ : r ∈ (nonGeneratorPart P q₀).primeFactors) :
    let ℓ := (2 * P.m.factorization r + 1).minFac
    ℓ.Prime ∧ Odd ℓ ∧ 3 ≤ ℓ ∧ ℓ ∣ 2 * P.m.factorization r + 1 ∧
    σ 1 (r ^ (ℓ - 1)) ∣ P.index ∧
    ∃ t ∈ P.index.primeFactors, t ≠ ℓ ∧ (2 * ℓ) ∣ (t - 1) := by
  intro ℓ
  set m₀ := nonGeneratorPart P q₀
  have hm_pos := m_pos_lc3 P
  have hd_pos := index_pos_lc3 P
  have hd_odd := index_odd_lc3 hodd P
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hm₀_pos, hm₀_mul, _, _, _, _, hm₀_fact, hσm₀_dvd_d, _, _, _⟩ := hm₀_spec
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_m₀
  have hr_dvd_n : r ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hr_dvd_m : r ∣ P.m := dvd_trans (Nat.dvd_of_mem_primeFactors hr_m₀) ⟨q₀ ^ P.m.factorization q₀, hm₀_mul.symm⟩
    exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide : 2 ≠ 0)) _
  have hr_odd : Odd r := odd_of_dvd_odd_lc3 hodd hr_dvd_n
  have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have he_pos : 1 ≤ P.m.factorization r := by
    rw [← hm₀_fact r hr_m₀]
    exact (hr_prime.dvd_iff_one_le_factorization hm₀_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m₀)
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ 2 * P.m.factorization r + 1 := Nat.minFac_dvd _
  have hℓ_odd : Odd ℓ := odd_of_dvd_odd_lc3 ⟨P.m.factorization r, rfl⟩ hℓ_dvd
  have hℓ_ge3 : 3 ≤ ℓ := by have := hℓ_prime.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
  have hσ_dvd_er : σ 1 (r ^ (ℓ - 1)) ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
    apply Int.natCast_dvd_natCast.mp
    rw [cyclotomic_sigma_factorization r (ℓ - 1) hr_prime,
      cyclotomic_sigma_factorization r (2 * P.m.factorization r) hr_prime]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    have hsucc : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (by omega)
    rw [hsucc]
    exact Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (by omega) hℓ_dvd)
  have hσ_dvd_d : σ 1 (r ^ (ℓ - 1)) ∣ P.index := by
    have hdvd_m₀ : σ 1 (r ^ (2 * m₀.factorization r)) ∣ σ 1 (m₀ ^ 2) :=
      sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos hr_m₀
    rw [hm₀_fact r hr_m₀] at hdvd_m₀
    exact dvd_trans hσ_dvd_er (dvd_trans hdvd_m₀ hσm₀_dvd_d)
  have hσ_pos : 0 < σ 1 (r ^ (ℓ - 1)) := sigma_prime_pow_pos_lc3 hr_prime (ℓ - 1)
  have hfact_le1 : (σ 1 (r ^ (ℓ - 1))).factorization ℓ ≤ 1 := by
    by_cases hmod : ℓ ∣ r - 1
    · have hfl := factorization_sigma_prime_pow_eq_of_mod_one (m := ℓ) hℓ_prime hℓ_odd hr_prime hmod
        (by omega)
      rw [hfl, hℓ_prime.factorization_self]
    · have hℓ_ndvd : ¬ (ℓ ∣ σ 1 (r ^ (ℓ - 1))) := by
        intro hℓ_dvd_σ
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_prime (ℓ - 1)
        have hℓ_sub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (by omega)
        rw [hℓ_sub] at hgeom
        have hcop_r : Nat.Coprime r (σ 1 (r ^ (ℓ - 1))) :=
          coprime_prime_sigma_one_prime_pow hr_prime (ℓ - 1)
        have hℓ_ndvd_r : ¬ (ℓ ∣ r) := fun hℓr ↦ hℓ_prime.not_dvd_one
          (by rw [← hcop_r.gcd_eq_one]; exact Nat.dvd_gcd hℓr hℓ_dvd_σ)
        have : Fact ℓ.Prime := ⟨hℓ_prime⟩
        have hr_ne0 : (r : ZMod ℓ) ≠ 0 := fun h0 ↦ hℓ_ndvd_r ((ZMod.natCast_eq_zero_iff r ℓ).mp h0)
        have hpow_ℓ : (r : ZMod ℓ) ^ ℓ = 1 := by
          have h1 : 1 ≤ r ^ ℓ := Nat.one_le_pow ℓ r hr_prime.pos
          have hdvd_sub : ℓ ∣ r ^ ℓ - 1 := by
            have hsub : r ^ ℓ - 1 = (r - 1) * σ 1 (r ^ (ℓ - 1)) := by omega
            rw [hsub]
            exact dvd_mul_of_dvd_right hℓ_dvd_σ _
          have h0 : ((r ^ ℓ - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd_sub
          rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
          exact h0
        have hfermat : (r : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
        have hr_eq1 : (r : ZMod ℓ) = 1 := by
          have hmul : (r : ZMod ℓ) ^ ℓ = (r : ZMod ℓ) ^ (ℓ - 1) * (r : ZMod ℓ) := by
            conv_lhs => arg 2; rw [← hℓ_sub]
            rw [pow_succ]
          rw [hpow_ℓ, hfermat, one_mul] at hmul
          exact hmul.symm
        apply hmod
        have h0 : ((r - 1 : ℕ) : ZMod ℓ) = 0 := by
          rw [Nat.cast_sub hr_prime.one_le, Nat.cast_one, hr_eq1, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
      rw [Nat.factorization_eq_zero_of_not_dvd hℓ_ndvd]
      omega
  have hℓ_lt_σ : ℓ < σ 1 (r ^ (ℓ - 1)) := by
    have h1 := lt_three_pow_pred_lc3 hℓ_ge3
    have h2 : 3 ^ (ℓ - 1) ≤ r ^ (ℓ - 1) := Nat.pow_le_pow_left hr_ge3 (ℓ - 1)
    have h3 := prime_pow_lt_sigma_lc3 hr_prime (by omega : 1 ≤ ℓ - 1)
    omega
  have hex_t : ∃ t ∈ (σ 1 (r ^ (ℓ - 1))).primeFactors, t ≠ ℓ := by
    by_contra hnone
    have hsub : (σ 1 (r ^ (ℓ - 1))).primeFactors ⊆ {ℓ} := by
      intro t ht
      rw [Finset.mem_singleton]
      by_contra hne
      exact hnone ⟨t, ht, hne⟩
    by_cases hmem : ℓ ∈ (σ 1 (r ^ (ℓ - 1))).primeFactors
    · have hpf_eq : (σ 1 (r ^ (ℓ - 1))).primeFactors = {ℓ} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      have hprod := Nat.prod_factorization_pow_eq_self hσ_pos.ne'
      change (∏ x ∈ (σ 1 (r ^ (ℓ - 1))).factorization.support,
        x ^ (σ 1 (r ^ (ℓ - 1))).factorization x) = _ at hprod
      rw [Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod
      have hpow_le : ℓ ^ (σ 1 (r ^ (ℓ - 1))).factorization ℓ ≤ ℓ := by
        calc
          ℓ ^ (σ 1 (r ^ (ℓ - 1))).factorization ℓ ≤ ℓ ^ 1 :=
            Nat.pow_le_pow_right hℓ_prime.pos hfact_le1
          _ = ℓ := pow_one ℓ
      rw [hprod] at hpow_le
      omega
    · have hpf_eq : (σ 1 (r ^ (ℓ - 1))).primeFactors = ∅ := by
        ext t
        simp only [Finset.notMem_empty, iff_false]
        intro ht
        exact hmem (Finset.mem_singleton.mp (hsub ht) ▸ ht)
      have hprod := Nat.prod_factorization_pow_eq_self hσ_pos.ne'
      change (∏ x ∈ (σ 1 (r ^ (ℓ - 1))).factorization.support,
        x ^ (σ 1 (r ^ (ℓ - 1))).factorization x) = _ at hprod
      rw [Nat.support_factorization, hpf_eq, Finset.prod_empty] at hprod
      omega
  obtain ⟨t, ht_pf, ht_ne⟩ := hex_t
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_pf
  have ht_dvd_σ : t ∣ σ 1 (r ^ (ℓ - 1)) := Nat.dvd_of_mem_primeFactors ht_pf
  have ht_dvd_d : t ∣ P.index := dvd_trans ht_dvd_σ hσ_dvd_d
  have ht_mem_d : t ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨ht_prime, ht_dvd_d, hd_pos.ne'⟩
  have ht_odd : Odd t := odd_of_dvd_odd_lc3 hd_odd ht_dvd_d
  have hℓ_dvd_t1 : ℓ ∣ t - 1 := by
    have hcop_rt : ¬ (t ∣ r) := by
      intro htr
      have hcop_r : Nat.Coprime r (σ 1 (r ^ (ℓ - 1))) :=
        coprime_prime_sigma_one_prime_pow hr_prime (ℓ - 1)
      exact ht_prime.not_dvd_one (by rw [← hcop_r.gcd_eq_one]; exact Nat.dvd_gcd htr ht_dvd_σ)
    have : Fact t.Prime := ⟨ht_prime⟩
    have hr_ne0 : (r : ZMod t) ≠ 0 := fun h0 ↦ hcop_rt ((ZMod.natCast_eq_zero_iff r t).mp h0)
    have hpow_t : (r : ZMod t) ^ ℓ = 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_prime (ℓ - 1)
      have hℓ_sub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (by omega)
      rw [hℓ_sub] at hgeom
      have h1 : 1 ≤ r ^ ℓ := Nat.one_le_pow ℓ r hr_prime.pos
      have hdvd_sub : t ∣ r ^ ℓ - 1 := by
        have hsub : r ^ ℓ - 1 = (r - 1) * σ 1 (r ^ (ℓ - 1)) := by omega
        rw [hsub]
        exact dvd_mul_of_dvd_right ht_dvd_σ _
      have h0 : ((r ^ ℓ - 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ t).mpr hdvd_sub
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hord_dvd : orderOf (r : ZMod t) ∣ ℓ := orderOf_dvd_of_pow_eq_one hpow_t
    have hord_eq : orderOf (r : ZMod t) = ℓ := by
      rcases hℓ_prime.eq_one_or_self_of_dvd _ hord_dvd with h1 | hℓ_eq
      · exfalso
        have hr_z1 : (r : ZMod t) = 1 := orderOf_eq_one_iff.mp h1
        have hσ_z : ((σ 1 (r ^ (ℓ - 1)) : ℕ) : ZMod t) = (ℓ : ZMod t) := by
          rw [sigma_one_prime_pow hr_prime]
          simp only [Nat.cast_sum, Nat.cast_pow, hr_z1, one_pow, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, mul_one]
          rw [Nat.sub_add_cancel (by omega)]
        have h0 : ((σ 1 (r ^ (ℓ - 1)) : ℕ) : ZMod t) = 0 :=
          (ZMod.natCast_eq_zero_iff _ t).mpr ht_dvd_σ
        rw [hσ_z] at h0
        have ht_dvd_ℓ : t ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ t).mp h0
        exact ht_ne ((Nat.prime_dvd_prime_iff_eq ht_prime hℓ_prime).mp ht_dvd_ℓ)
      · exact hℓ_eq
    have hfermat : (r : ZMod t) ^ (t - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hfermat
  have h2ℓ_dvd_t1 : (2 * ℓ) ∣ (t - 1) := by
    have h2_dvd : 2 ∣ t - 1 := by
      have ht_mod := Nat.odd_iff.mp ht_odd
      omega
    exact (Nat.coprime_two_left.mpr hℓ_odd).mul_dvd_of_dvd_of_dvd h2_dvd hℓ_dvd_t1
  exact ⟨hℓ_prime, hℓ_odd, hℓ_ge3, hℓ_dvd, hσ_dvd_d, t, ht_mem_d, ht_ne, h2ℓ_dvd_t1⟩

private theorem omega_index_three_rad_ge_345_lc3
    {n q₀ q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₁_prime : q₁.Prime) (hq₂_prime : q₂.Prime) (hq₃_prime : q₃.Prime)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₃_odd : Odd q₃)
    (hq₁₂ : q₁ < q₂) (hq₂₃ : q₂ < q₃)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₃}) :
    345 ≤ q₁ * q₂ * q₃ ∧ 11 ≤ q₃ := by
  have hd_pos := index_pos_lc3 P
  have h105_n : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  have h105_d : ¬ (105 ∣ P.index) := fun h ↦ h105_n (by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right (dvd_trans h hd_dvd_m2) _)
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_prime.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have hq₂_ge5 : 5 ≤ q₂ := by have := Nat.odd_iff.mp hq₂_odd; omega
  have hq₃_ge11 : 11 ≤ q₃ := by
    by_contra hlt
    have hq₃_mod := Nat.odd_iff.mp hq₃_odd
    have hq₃_le9 : q₃ ≤ 9 := by omega
    have hq₃_eq7 : q₃ = 7 := by
      rcases (by omega : q₃ = 7 ∨ q₃ = 9) with h7 | h9
      · exact h7
      · exact absurd (h9 ▸ hq₃_prime) (by decide)
    have hq₂_mod := Nat.odd_iff.mp hq₂_odd
    have hq₁_mod := Nat.odd_iff.mp hq₁_odd
    have hq₂_eq5 : q₂ = 5 := by omega
    have hq₁_eq3 : q₁ = 3 := by omega
    apply h105_d
    have h3 : 3 ∣ P.index := Nat.dvd_of_mem_primeFactors (by rw [hpf_d, hq₁_eq3]; simp)
    have h5 : 5 ∣ P.index := Nat.dvd_of_mem_primeFactors (by rw [hpf_d, hq₂_eq5]; simp)
    have h7 : 7 ∣ P.index := Nat.dvd_of_mem_primeFactors (by rw [hpf_d, hq₃_eq7]; simp)
    have h15 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
    exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7
  refine ⟨?_, hq₃_ge11⟩
  by_contra hlt
  have hlt345 : q₁ * q₂ * q₃ < 345 := by omega
  have hq₁_lt7 : q₁ < 7 := by
    by_contra h7
    have hq₂_mod := Nat.odd_iff.mp hq₂_odd
    have hq₂_ge11 : 11 ≤ q₂ := by
      rcases (by omega : q₂ = 9 ∨ 11 ≤ q₂) with h9 | h11
      · exact absurd (h9 ▸ hq₂_prime) (by decide)
      · exact h11
    have hq₃_ge13 : 13 ≤ q₃ := by have := Nat.odd_iff.mp hq₃_odd; omega
    have hmul : 7 * 11 * 13 ≤ q₁ * q₂ * q₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq₂_ge11) hq₃_ge13
    omega
  have hq₁_eq3 : q₁ = 3 := by
    have hq₁_mod := Nat.odd_iff.mp hq₁_odd
    rcases (by omega : q₁ = 3 ∨ q₁ = 5) with h3 | h5
    · exact h3
    · have hq₂_ge7 : 7 ≤ q₂ := by have := Nat.odd_iff.mp hq₂_odd; omega
      have hmul : 5 * 7 * 11 ≤ q₁ * q₂ * q₃ :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq₂_ge7) hq₃_ge11
      omega
  have hq₂_lt11 : q₂ < 11 := by
    by_contra h11
    have hq₃_ge13 : 13 ≤ q₃ := by have := Nat.odd_iff.mp hq₃_odd; omega
    have hmul : 3 * 11 * 13 ≤ q₁ * q₂ * q₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hq₃_ge13
    omega
  have hq₂_cases : q₂ = 5 ∨ q₂ = 7 := by
    have hq₂_mod := Nat.odd_iff.mp hq₂_odd
    rcases (by omega : q₂ = 5 ∨ q₂ = 7 ∨ q₂ = 9) with h5 | h7 | h9
    · exact Or.inl h5
    · exact Or.inr h7
    · exact absurd (h9 ▸ hq₂_prime) (by decide)
  have hm₀_pf : (nonGeneratorPart P q₀).primeFactors = P.m.primeFactors.erase q₀ :=
    (alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.2.1
  have hmem_m_of_d : ∀ q ∈ P.index.primeFactors, q ∈ P.m.primeFactors := by
    intro q hq
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact Nat.mem_primeFactors.mpr
      ⟨hq_p, hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2), (m_pos_lc3 P).ne'⟩
  have htwo_of_three : ∀ {a b : ℕ}, a ≠ b → a ∈ P.index.primeFactors → b ∈ P.index.primeFactors →
      a ∈ (nonGeneratorPart P q₀).primeFactors ∨ b ∈ (nonGeneratorPart P q₀).primeFactors := by
    intro a b hab ha hb
    rw [hm₀_pf, Finset.mem_erase, Finset.mem_erase]
    by_cases haq : a = q₀
    · exact Or.inr ⟨fun h ↦ hab (haq.trans h.symm), hmem_m_of_d b hb⟩
    · exact Or.inl ⟨haq, hmem_m_of_d a ha⟩
  have hbad_prime_factor : ∀ {r p_bad : ℕ}, p_bad.Prime → p_bad ∣ P.index →
      p_bad ∉ ({q₁, q₂, q₃} : Finset ℕ) → False := by
    intro r p_bad hp_bad hdvd_d hnot_in
    have hmem : p_bad ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_bad, hdvd_d, hd_pos.ne'⟩
    rw [hpf_d] at hmem
    exact hnot_in hmem
  rcases hq₂_cases with hq₂_eq5 | hq₂_eq7
  · have hq₃_lt23 : q₃ < 23 := by
      have hmul : 3 * 5 * 23 = 345 := by decide
      rw [hq₁_eq3, hq₂_eq5] at hlt345
      omega
    have hq₃_mod := Nat.odd_iff.mp hq₃_odd
    have hq₃_cases : q₃ = 11 ∨ q₃ = 13 ∨ q₃ = 17 ∨ q₃ = 19 := by
      rcases (by omega : q₃ = 11 ∨ q₃ = 13 ∨ q₃ = 15 ∨ q₃ = 17 ∨ q₃ = 19 ∨ q₃ = 21) with
        h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd (h ▸ hq₃_prime) (by decide)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (h ▸ hq₃_prime) (by decide)
    rcases hq₃_cases with hq₃_eq11 | hq₃_eq13 | hq₃_eq17 | hq₃_eq19
    · have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      have h11_mem : 11 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq11]; simp
      rcases htwo_of_three (by decide : 5 ≠ 11) h5_mem h11_mem with hr5 | hr11
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ5 : (2 * P.m.factorization 5 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 5 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 5 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
        rw [hℓ5] at hσ_dvd
        have h71_σ : 71 ∣ σ 1 (5 ^ (5 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]; norm_num
        exact hbad_prime_factor (r := 5) (by norm_num) (dvd_trans h71_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq11]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr11
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ5 : (2 * P.m.factorization 11 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 11 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 11 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
        rw [hℓ5] at hσ_dvd
        have h3221_σ : 3221 ∣ σ 1 (11 ^ (5 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; norm_num
        exact hbad_prime_factor (r := 11) (by norm_num) (dvd_trans h3221_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq11]; decide)
    · have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      have h13_mem : 13 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq13]; simp
      rcases htwo_of_three (by decide : 5 ≠ 13) h5_mem h13_mem with hr5 | hr13
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 5 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 5 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 5 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 5 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 5 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 5 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 5 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h31_σ : 31 ∣ σ 1 (5 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]; norm_num
        exact hbad_prime_factor (r := 5) (by norm_num) (dvd_trans h31_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq13]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 13 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 13 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 13 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 13 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 13 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 13 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 13 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h61_σ : 61 ∣ σ 1 (13 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; norm_num
        exact hbad_prime_factor (r := 13) (by norm_num) (dvd_trans h61_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq13]; decide)
    · have h3_mem : 3 ∈ P.index.primeFactors := by rw [hpf_d, hq₁_eq3]; simp
      have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      have hno17 : ∀ r ∈ (nonGeneratorPart P q₀).primeFactors, False := by
        intro r hr
        obtain ⟨_, hodd_ℓ, hℓ3, _, _, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr
        set ℓ := (2 * P.m.factorization r + 1).minFac
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq17] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        rcases ht_d with rfl | rfl | rfl
        · have : 2 * ℓ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
        · have : 2 * ℓ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
        · have hdvd8 : ℓ ∣ 8 := by
            have hmul : 2 * ℓ ∣ 2 * 8 := h2ℓ
            exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
          have h1 : ℓ = 1 := by
            have h2 := Nat.dvd_prime_pow Nat.prime_two |>.mp
              (by simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using hdvd8)
            rcases h2 with ⟨j, _, hj⟩
            have hj0 : j = 0 := by
              by_contra hne
              have : 2 ∣ ℓ := by rw [hj]; exact dvd_pow_self 2 hne
              obtain ⟨u, hu⟩ := this
              have := Nat.odd_iff.mp hodd_ℓ
              omega
            rw [hj, hj0, pow_zero]
          omega
      rcases htwo_of_three (by decide : 3 ≠ 5) h3_mem h5_mem with hr3 | hr5
      · exact hno17 3 hr3
      · exact hno17 5 hr5
    · have h3_mem : 3 ∈ P.index.primeFactors := by rw [hpf_d, hq₁_eq3]; simp
      have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      rcases htwo_of_three (by decide : 3 ≠ 5) h3_mem h5_mem with hr3 | hr5
      · obtain ⟨hprime, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr3
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq19] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 3 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have hdvd9 : (2 * P.m.factorization 3 + 1).minFac ∣ 9 := by
              have hmul : 2 * (2 * P.m.factorization 3 + 1).minFac ∣ 2 * 9 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hdvd3 := hprime.dvd_of_dvd_pow
              (by simpa only [show (9 : ℕ) = 3 ^ 2 by decide] using hdvd9)
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd3).resolve_left (by omega)
        rw [hℓ3_eq] at hσ_dvd
        have h13_σ : 13 ∣ σ 1 (3 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]; norm_num
        exact hbad_prime_factor (r := 3) (by norm_num) (dvd_trans h13_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq19]; decide)
      · obtain ⟨hprime, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq19] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 5 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have hdvd9 : (2 * P.m.factorization 5 + 1).minFac ∣ 9 := by
              have hmul : 2 * (2 * P.m.factorization 5 + 1).minFac ∣ 2 * 9 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hdvd3 := hprime.dvd_of_dvd_pow
              (by simpa only [show (9 : ℕ) = 3 ^ 2 by decide] using hdvd9)
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd3).resolve_left (by omega)
        rw [hℓ3_eq] at hσ_dvd
        have h31_σ : 31 ∣ σ 1 (5 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]; norm_num
        exact hbad_prime_factor (r := 5) (by norm_num) (dvd_trans h31_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq19]; decide)
  · have hq₃_lt17 : q₃ < 17 := by
      rw [hq₁_eq3, hq₂_eq7] at hlt345
      omega
    have hq₃_mod := Nat.odd_iff.mp hq₃_odd
    have hq₃_cases : q₃ = 11 ∨ q₃ = 13 := by
      rcases (by omega : q₃ = 11 ∨ q₃ = 13 ∨ q₃ = 15) with h11 | h13 | h15
      · exact Or.inl h11
      · exact Or.inr h13
      · exact absurd (h15 ▸ hq₃_prime) (by decide)
    rcases hq₃_cases with hq₃_eq11 | hq₃_eq13
    · have h7_mem : 7 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq7]; simp
      have h11_mem : 11 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq11]; simp
      rcases htwo_of_three (by decide : 7 ≠ 11) h7_mem h11_mem with hr7 | hr11
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr7
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ_cases : (2 * P.m.factorization 7 + 1).minFac = 3 ∨
            (2 * P.m.factorization 7 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inl (((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inr (((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
        rcases hℓ_cases with hℓ3_eq | hℓ5_eq
        · rw [hℓ3_eq] at hσ_dvd
          have h19_σ : 19 ∣ σ 1 (7 ^ (3 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; norm_num
          exact hbad_prime_factor (r := 7) (by norm_num) (dvd_trans h19_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
        · rw [hℓ5_eq] at hσ_dvd
          have h2801_σ : 2801 ∣ σ 1 (7 ^ (5 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; norm_num
          exact hbad_prime_factor (r := 7) (by norm_num) (dvd_trans h2801_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr11
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ_cases : (2 * P.m.factorization 11 + 1).minFac = 3 ∨
            (2 * P.m.factorization 11 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 11 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 11 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inl (((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
          · have h2_dvd : (2 * P.m.factorization 11 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 11 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inr (((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
        rcases hℓ_cases with hℓ3_eq | hℓ5_eq
        · rw [hℓ3_eq] at hσ_dvd
          have h19_σ : 19 ∣ σ 1 (11 ^ (3 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; norm_num
          exact hbad_prime_factor (r := 11) (by norm_num) (dvd_trans h19_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
        · rw [hℓ5_eq] at hσ_dvd
          have h5_σ : 5 ∣ σ 1 (11 ^ (5 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; norm_num
          exact hbad_prime_factor (r := 11) (by norm_num) (dvd_trans h5_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
    · have h7_mem : 7 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq7]; simp
      have h13_mem : 13 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq13]; simp
      rcases htwo_of_three (by decide : 7 ≠ 13) h7_mem h13_mem with hr7 | hr13
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr7
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 7 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 7 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 7 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 7 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 7 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr7).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h19_σ : 19 ∣ σ 1 (7 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; norm_num
        exact hbad_prime_factor (r := 7) (by norm_num) (dvd_trans h19_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq13]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 13 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 13 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 13 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
          · have h2_dvd : (2 * P.m.factorization 13 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 13 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 13 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 13 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 13 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 13 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h61_σ : 61 ∣ σ 1 (13 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; norm_num
        exact hbad_prime_factor (r := 13) (by norm_num) (dvd_trans h61_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq13]; decide)

/-- **[Bloc 1 — Thm 2 (`100 % ℕ`)]** Relèvements inconditionnels universels sur `α = 1` pour
tout `g ≥ 1` : `3315 ≤ m₀`, `10989227 ≤ P.index`, spécialisations `e₀ = 1` (`49725 ≤ m₀`) et
`e₀ = 2` (`9945 ≤ m₀`), et minoration `3 ≤ ω(P.index) → 345 ≤ radical P.index`. -/
theorem alpha_one_universal_m0_and_omega_ge_three_radical_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let m₀ := nonGeneratorPart P q₀
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (4 ≤ omega m₀ ∧ 2145 ≤ radical m₀ ∧ 3315 ≤ m₀ ∧
      10989227 ≤ σ 1 (m₀ ^ 2) ∧ 10989227 ≤ P.index ∧ 10989227 * P.p < 2 * P.m ^ 2) ∧
    (P.s = 1 → 3317 ≤ P.u ∧ 11002489 ≤ P.index ∧ 11002489 * P.p < 2 * P.m ^ 2) ∧
    (1 < g → 32967681 ≤ P.index ∧ 32967681 * P.p < 2 * P.m ^ 2) ∧
    (e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ σ 1 (m₀ ^ 2) ∧ 2472575627 ≤ P.index ∧
      (1 < g → 7417726881 ≤ P.index)) ∧
    (e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ σ 1 (m₀ ^ 2) ∧ 98903027 ≤ P.index ∧
      (1 < g → 296709081 ≤ P.index)) ∧
    (3 ≤ omega P.index → 345 ≤ radical P.index ∧ ∃ q ∈ P.index.primeFactors, 11 ≤ q) ∧
    (omega P.index = 3 →
      ∃ q₁ q₂ q₃ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ Odd q₃ ∧
        q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} ∧
        radical P.index = q₁ * q₂ * q₃ ∧ 345 ≤ q₁ * q₂ * q₃ ∧ 11 ≤ q₃ ∧
        (q₀ = q₁ ∨ q₀ = q₂ ∨ q₀ = q₃)) := by
  intro m₀ e₀ g
  have hd_pos := index_pos_lc3 P
  have hd_odd := index_odd_lc3 hodd P
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hm₀_pos, hm₀_mul, _, _, _, _, _, hσm₀_dvd_d, hm₀_sq_lt_σm₀, _, _⟩ := hm₀_spec
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hg_pos, _, hg_odd, _, hd_eq_gσ, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hstruct
  have hm₀_dvd_n : m₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨q₀ ^ e₀, hm₀_mul.symm⟩ (by decide : 2 ≠ 0)) _
  have hm₀_odd : Odd m₀ := odd_of_dvd_odd_lc3 hodd hm₀_dvd_n
  have hσm₀_odd : Odd (σ 1 (m₀ ^ 2)) := odd_of_dvd_odd_lc3 hd_odd hσm₀_dvd_d
  have hσm₀_ge : m₀ ^ 2 + 2 ≤ σ 1 (m₀ ^ 2) :=
    sigma_one_sq_ge_add_two_lc3 hm₀_odd hm₀_sq_lt_σm₀ hσm₀_odd
  have hprod_lt_of : ∀ K : ℕ, K ≤ P.index → K * P.p < 2 * P.m ^ 2 := by
    intro K hK
    have hσlt := (sigma_m_sq_lt_two_mul_m_sq n P).2
    rw [hα1, pow_one, mul_comm P.p P.index] at hσlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P.p hK) hσlt
  obtain ⟨hω4, hrad2145, hm₀_3315, hm₀_e1, hm₀_e2⟩ :=
    m0_ge_3315_and_e0_spec_lc3 hodd hperf P hα1 hq₀ hp_dvd
  have hσm₀_univ : 10989227 ≤ σ 1 (m₀ ^ 2) := by
    have hsq : 3315 ^ 2 ≤ m₀ ^ 2 := Nat.pow_le_pow_left hm₀_3315 2
    have h1 : 10989225 ≤ m₀ ^ 2 := by norm_num at hsq; exact hsq
    omega
  have hd_univ : 10989227 ≤ P.index := le_trans hσm₀_univ (Nat.le_of_dvd hd_pos hσm₀_dvd_d)
  have hs1_part : P.s = 1 → 3317 ≤ P.u ∧ 11002489 ≤ P.index ∧ 11002489 * P.p < 2 * P.m ^ 2 := by
    intro hs1
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    have hu_odd : Odd P.u := u_odd_lc3 hodd P
    have hu_gt : 3315 < P.u := by
      by_contra hle
      have hu2_le : P.u ^ 2 ≤ 3315 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hsq : 3315 ^ 2 = 10989225 := by norm_num
      rw [← hd_u2, hsq] at hu2_le
      omega
    have hu_mod := Nat.odd_iff.mp hu_odd
    have hu_ge : 3317 ≤ P.u := by omega
    have hd_ge : 11002489 ≤ P.index := by
      rw [hd_u2]
      have hsq : 3317 ^ 2 ≤ P.u ^ 2 := Nat.pow_le_pow_left hu_ge 2
      norm_num at hsq
      exact hsq
    exact ⟨hu_ge, hd_ge, hprod_lt_of 11002489 hd_ge⟩
  have hg_gt1_part : 1 < g → 32967681 ≤ P.index ∧ 32967681 * P.p < 2 * P.m ^ 2 := by
    intro hg1
    have hg_mod := Nat.odd_iff.mp hg_odd
    have hg3 : 3 ≤ g := by omega
    have hd_ge : 32967681 ≤ P.index := by
      calc
        32967681 = 3 * 10989227 := by norm_num
        _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul hg3 hσm₀_univ
        _ = P.index := hd_eq_gσ.symm
    exact ⟨hd_ge, hprod_lt_of 32967681 hd_ge⟩
  have he1_part : e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ σ 1 (m₀ ^ 2) ∧ 2472575627 ≤ P.index ∧
      (1 < g → 7417726881 ≤ P.index) := by
    intro he1
    have hm₀_ge := hm₀_e1 he1
    have hσ_ge : 2472575627 ≤ σ 1 (m₀ ^ 2) := by
      have hsq : 49725 ^ 2 ≤ m₀ ^ 2 := Nat.pow_le_pow_left hm₀_ge 2
      have h1 : 2472575625 ≤ m₀ ^ 2 := by norm_num at hsq; exact hsq
      omega
    have hd_ge : 2472575627 ≤ P.index := le_trans hσ_ge (Nat.le_of_dvd hd_pos hσm₀_dvd_d)
    refine ⟨hm₀_ge, hσ_ge, hd_ge, fun hg1 ↦ ?_⟩
    have hg_mod := Nat.odd_iff.mp hg_odd
    have hg3 : 3 ≤ g := by omega
    calc
      7417726881 = 3 * 2472575627 := by norm_num
      _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul hg3 hσ_ge
      _ = P.index := hd_eq_gσ.symm
  have he2_part : e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ σ 1 (m₀ ^ 2) ∧ 98903027 ≤ P.index ∧
      (1 < g → 296709081 ≤ P.index) := by
    intro he2
    have hm₀_ge := hm₀_e2 he2
    have hσ_ge : 98903027 ≤ σ 1 (m₀ ^ 2) := by
      have hsq : 9945 ^ 2 ≤ m₀ ^ 2 := Nat.pow_le_pow_left hm₀_ge 2
      have h1 : 98903025 ≤ m₀ ^ 2 := by norm_num at hsq; exact hsq
      omega
    have hd_ge : 98903027 ≤ P.index := le_trans hσ_ge (Nat.le_of_dvd hd_pos hσm₀_dvd_d)
    refine ⟨hm₀_ge, hσ_ge, hd_ge, fun hg1 ↦ ?_⟩
    have hg_mod := Nat.odd_iff.mp hg_odd
    have hg3 : 3 ≤ g := by omega
    calc
      296709081 = 3 * 98903027 := by norm_num
      _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul hg3 hσ_ge
      _ = P.index := hd_eq_gσ.symm
  have hω3_exact : omega P.index = 3 →
      ∃ q₁ q₂ q₃ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ Odd q₃ ∧
        q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} ∧
        radical P.index = q₁ * q₂ * q₃ ∧ 345 ≤ q₁ * q₂ * q₃ ∧ 11 ≤ q₃ ∧
        (q₀ = q₁ ∨ q₀ = q₂ ∨ q₀ = q₃) := by
    intro hω3
    obtain ⟨q₁, q₂, q₃, hq₁₂, hq₂₃, hpf_d⟩ := finset_card_three_sorted_lc3 hω3
    have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
    have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
    have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
    have hq₁_o : Odd q₁ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp))
    have hq₂_o : Odd q₂ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp))
    have hq₃_o : Odd q₃ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp))
    have hrad_eq : radical P.index = q₁ * q₂ * q₃ := by
      unfold radical
      rw [hpf_d,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton, mul_assoc]
    obtain ⟨h345, h11⟩ := omega_index_three_rad_ge_345_lc3 hodd hperf P hα1 hq₀ hp_dvd
      hq₁_p hq₂_p hq₃_p hq₁_o hq₂_o hq₃_o hq₁₂ hq₂₃ hpf_d
    have hq₀_dvd_d : q₀ ∣ P.index :=
      (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1
    have hq₀_mem_d : q₀ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀, hq₀_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq₀_mem_d
    exact ⟨q₁, q₂, q₃, hq₁_p, hq₂_p, hq₃_p, hq₁_o, hq₂_o, hq₃_o, hq₁₂, hq₂₃, hpf_d, hrad_eq,
      h345, h11, hq₀_mem_d⟩
  have hω3_ge : 3 ≤ omega P.index → 345 ≤ radical P.index ∧ ∃ q ∈ P.index.primeFactors, 11 ≤ q := by
    intro hω3
    by_cases heq3 : omega P.index = 3
    · obtain ⟨q₁, q₂, q₃, _, _, _, _, _, _, _, _, hpf_d, hrad_eq, h345, h11, _⟩ := hω3_exact heq3
      exact ⟨hrad_eq ▸ h345, q₃, by rw [hpf_d]; simp, h11⟩
    · have hω4_d : 4 ≤ omega P.index := by omega
      have h105_d : ¬ (105 ∣ P.index) := fun h ↦ sylvester_not_dvd_105 n hodd hperf (by
        conv_rhs => rw [P.hn_eq]
        have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]
          exact ⟨P.s * P.v ^ 2, by ring⟩
        exact dvd_mul_of_dvd_right (dvd_trans h hd_dvd_m2) _)
      have hrad := radical_ge_2145_of_four_omega_lc3 hd_pos hd_odd h105_d hω4_d
      have hex11 : ∃ q ∈ P.index.primeFactors, 11 ≤ q := by
        by_contra hnone
        have hsub : P.index.primeFactors ⊆ {3, 5, 7} := by
          intro q hq
          have hq_p := Nat.prime_of_mem_primeFactors hq
          have hq_o := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors hq)
          have hq_lt11 : q < 11 := by
            by_contra h11
            exact hnone ⟨q, hq, by omega⟩
          have hq_mod := Nat.odd_iff.mp hq_o
          have hq2 := hq_p.two_le
          rcases (by omega : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9) with rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · exact absurd hq_p (by decide)
        have hcard : omega P.index ≤ ({3, 5, 7} : Finset ℕ).card := Finset.card_le_card hsub
        rw [show ({3, 5, 7} : Finset ℕ).card = 3 by decide] at hcard
        omega
      exact ⟨by omega, hex11⟩
  exact ⟨⟨hω4, hrad2145, hm₀_3315, hσm₀_univ, hd_univ, hprod_lt_of 10989227 hd_univ⟩,
    hs1_part, hg_gt1_part, he1_part, he2_part, hω3_ge, hω3_exact⟩

/-! ### Bloc 2 — Décomposition LTE exacte de `g` & rigidité `g ∈ {3, 5}` (`T3`) -/

private theorem sigma_prime_pow_mul_split_lc3 {q : ℕ} (hq : q.Prime) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    σ 1 (q ^ (a * b - 1)) =
      (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range b, (q ^ a) ^ j) := by
  have hsum : ∀ k : ℕ,
      ∑ i ∈ Finset.range (a * k), q ^ i =
        (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range k, (q ^ a) ^ j) := by
    intro k
    induction k with
    | zero =>
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add, ← pow_mul, mul_comm]
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hsub : a * b - 1 + 1 = a * b := Nat.sub_add_cancel hab
  rw [sigma_one_prime_pow hq, hsub]
  exact hsum b

private theorem cofactor_lte_ram_unram_split_lc3
    {g q₀ e₀ : ℕ} (hq₀_prime : q₀.Prime) (hg_pos : 0 < g) (hg_odd : Odd g)
    (hg_cop_q₀ : Nat.Coprime g q₀) (hg_dvd_σ : g ∣ σ 1 (q₀ ^ (2 * e₀))) :
    ∃ g_ram g_unram : ℕ,
      0 < g_ram ∧ 0 < g_unram ∧ Odd g_ram ∧ Odd g_unram ∧ Nat.Coprime g_ram g_unram ∧
      g = g_ram * g_unram ∧ g_ram ∣ 2 * e₀ + 1 ∧
      (∀ r ∈ g_ram.primeFactors,
        q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r) ∧
      (∀ r ∈ g_unram.primeFactors,
        q₀ % r ≠ 1 ∧ 7 ≤ r ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1)) ∧
      (g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1) := by
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := sigma_prime_pow_pos_lc3 hq₀_prime (2 * e₀)
  set S_ram : Finset ℕ := g.primeFactors.filter (fun r ↦ q₀ % r = 1)
  set S_unram : Finset ℕ := g.primeFactors.filter (fun r ↦ q₀ % r ≠ 1)
  set g_ram : ℕ := ∏ r ∈ S_ram, r ^ g.factorization r
  set g_unram : ℕ := ∏ r ∈ S_unram, r ^ g.factorization r
  have hg_ram_pos : 0 < g_ram := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hg_unram_pos : 0 < g_unram := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hg_split : g = g_ram * g_unram := by
    have hprod := (Nat.prod_factorization_pow_eq_self hg_pos.ne').symm
    change g = ∏ r ∈ g.factorization.support, r ^ g.factorization r at hprod
    rw [Nat.support_factorization] at hprod
    have hdisj : Disjoint S_ram S_unram := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      exact (Finset.mem_filter.mp hr2).2 (Finset.mem_filter.mp hr1).2
    have hunion : S_ram ∪ S_unram = g.primeFactors := by
      ext r
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hmod : q₀ % r = 1
      · simp only [hmod, and_true, ne_eq, not_true_eq_false, and_false, or_false]
      · simp only [hmod, and_false, ne_eq, not_false_eq_true, and_true, false_or]
    rw [hprod, ← hunion, Finset.prod_union hdisj]
  have hg_ram_odd : Odd g_ram := odd_of_dvd_odd_lc3 hg_odd ⟨g_unram, hg_split⟩
  have hg_unram_odd : Odd g_unram :=
    odd_of_dvd_odd_lc3 hg_odd ⟨g_ram, by rw [hg_split, mul_comm]⟩
  have hg_ram_pf : g_ram.primeFactors = S_ram := by
    ext r
    constructor
    · intro hr
      have hr_prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ ∏ x ∈ S_ram, x ^ g.factorization x := Nat.dvd_of_mem_primeFactors hr
      by_contra hnot
      have hcop : Nat.Coprime r (∏ x ∈ S_ram, x ^ g.factorization x) :=
        Nat.Coprime.prod_right fun x hx ↦
          ((Nat.coprime_primes hr_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1)).mpr
            fun heq ↦ hnot (heq ▸ hx)).pow_right _
      exact hr_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd)
    · intro hr
      have hr_g := (Finset.mem_filter.mp hr).1
      have hr_prime := Nat.prime_of_mem_primeFactors hr_g
      have hpow_dvd : r ^ g.factorization r ∣ g_ram :=
        Finset.dvd_prod_of_mem (fun x ↦ x ^ g.factorization x) hr
      have hr_e1 : 1 ≤ g.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hg_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_g)
      exact Nat.mem_primeFactors.mpr
        ⟨hr_prime, dvd_trans (by simpa only [pow_one] using pow_dvd_pow r hr_e1) hpow_dvd,
          hg_ram_pos.ne'⟩
  have hg_unram_pf : g_unram.primeFactors = S_unram := by
    ext r
    constructor
    · intro hr
      have hr_prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ ∏ x ∈ S_unram, x ^ g.factorization x := Nat.dvd_of_mem_primeFactors hr
      by_contra hnot
      have hcop : Nat.Coprime r (∏ x ∈ S_unram, x ^ g.factorization x) :=
        Nat.Coprime.prod_right fun x hx ↦
          ((Nat.coprime_primes hr_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1)).mpr
            fun heq ↦ hnot (heq ▸ hx)).pow_right _
      exact hr_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd)
    · intro hr
      have hr_g := (Finset.mem_filter.mp hr).1
      have hr_prime := Nat.prime_of_mem_primeFactors hr_g
      have hpow_dvd : r ^ g.factorization r ∣ g_unram :=
        Finset.dvd_prod_of_mem (fun x ↦ x ^ g.factorization x) hr
      have hr_e1 : 1 ≤ g.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hg_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_g)
      exact Nat.mem_primeFactors.mpr
        ⟨hr_prime, dvd_trans (by simpa only [pow_one] using pow_dvd_pow r hr_e1) hpow_dvd,
          hg_unram_pos.ne'⟩
  have hcop_ram_unram : Nat.Coprime g_ram g_unram := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set p := (g_ram.gcd g_unram).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne1
    have hp_dvd : p ∣ g_ram.gcd g_unram := Nat.minFac_dvd _
    have hp_ram : p ∈ g_ram.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd (Nat.gcd_dvd_left _ _), hg_ram_pos.ne'⟩
    have hp_unram : p ∈ g_unram.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd (Nat.gcd_dvd_right _ _), hg_unram_pos.ne'⟩
    rw [hg_ram_pf, Finset.mem_filter] at hp_ram
    rw [hg_unram_pf, Finset.mem_filter] at hp_unram
    exact hp_unram.2 hp_ram.2
  have hram_mem_spec : ∀ r ∈ g_ram.primeFactors,
      q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r := by
    intro r hr
    rw [hg_ram_pf, Finset.mem_filter] at hr
    obtain ⟨hr_g, hmod1⟩ := hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_g
    have hr_dvd_g : r ∣ g := Nat.dvd_of_mem_primeFactors hr_g
    have hr_odd : Odd r := odd_of_dvd_odd_lc3 hg_odd hr_dvd_g
    have hr_dvd_q1 : r ∣ q₀ - 1 := by
      have hq1 := hq₀_prime.one_le
      have hdiv := Nat.div_add_mod q₀ r
      rw [hmod1] at hdiv
      exact ⟨q₀ / r, by omega⟩
    have hfl := factorization_sigma_prime_pow_eq_of_mod_one (m := 2 * e₀ + 1)
      hr_prime hr_odd hq₀_prime hr_dvd_q1 (by omega)
    have hadd1 : 2 * e₀ + 1 - 1 = 2 * e₀ := by omega
    rw [hadd1] at hfl
    have hg_le_σ : g.factorization r ≤ (σ 1 (q₀ ^ (2 * e₀))).factorization r :=
      Nat.factorization_le_iff_dvd hg_pos.ne' hσ_pos.ne' |>.mpr hg_dvd_σ r
    rw [hfl] at hg_le_σ
    have hr_ge1_g : 1 ≤ g.factorization r :=
      (hr_prime.dvd_iff_one_le_factorization hg_pos.ne').mp hr_dvd_g
    have hr_ge1_2e1 : 1 ≤ (2 * e₀ + 1).factorization r := le_trans hr_ge1_g hg_le_σ
    have hr_dvd_2e1 : r ∣ 2 * e₀ + 1 :=
      (hr_prime.dvd_iff_one_le_factorization (by omega)).mpr hr_ge1_2e1
    exact ⟨hmod1, hr_dvd_2e1, hg_le_σ⟩
  have hg_ram_dvd : g_ram ∣ 2 * e₀ + 1 := by
    refine (Nat.factorization_le_iff_dvd hg_ram_pos.ne' (by omega)).mp fun r ↦ ?_
    by_cases hr : r ∈ g_ram.primeFactors
    · have hspec := hram_mem_spec r hr
      have hg_eq : g.factorization r = g_ram.factorization r := by
        have hr_not_unram : ¬ (r ∣ g_unram) := fun hd ↦ by
          have hr_p := Nat.prime_of_mem_primeFactors hr
          exact hr_p.not_dvd_one
            (by rw [← hcop_ram_unram.gcd_eq_one]; exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
        rw [hg_split, Nat.factorization_mul hg_ram_pos.ne' hg_unram_pos.ne', add_apply,
          Nat.factorization_eq_zero_of_not_dvd hr_not_unram, add_zero]
      rw [← hg_eq]
      exact hspec.2.2
    · have h0 : g_ram.factorization r = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hr
      rw [h0]
      exact Nat.zero_le _
  have hunram_mem_spec : ∀ r ∈ g_unram.primeFactors,
      q₀ % r ≠ 1 ∧ 7 ≤ r ∧
      ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1) := by
    intro r hr
    rw [hg_unram_pf, Finset.mem_filter] at hr
    obtain ⟨hr_g, hmod_ne1⟩ := hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_g
    have hr_dvd_g : r ∣ g := Nat.dvd_of_mem_primeFactors hr_g
    have hr_odd : Odd r := odd_of_dvd_odd_lc3 hg_odd hr_dvd_g
    have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hr_ndvd_q₀ : ¬ (r ∣ q₀) := fun hrq ↦ hr_prime.not_dvd_one
      (by rw [← hg_cop_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_dvd_g hrq)
    have hr_dvd_σ : r ∣ σ 1 (q₀ ^ (2 * e₀)) := dvd_trans hr_dvd_g hg_dvd_σ
    have : Fact r.Prime := ⟨hr_prime⟩
    have hq₀_ne0 : (q₀ : ZMod r) ≠ 0 := fun h0 ↦ hr_ndvd_q₀ ((ZMod.natCast_eq_zero_iff q₀ r).mp h0)
    have hpow_r : (q₀ : ZMod r) ^ (2 * e₀ + 1) = 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_prime (2 * e₀)
      have h1 : 1 ≤ q₀ ^ (2 * e₀ + 1) := Nat.one_le_pow _ q₀ hq₀_prime.pos
      have hdvd_sub : r ∣ q₀ ^ (2 * e₀ + 1) - 1 := by
        have hsub : q₀ ^ (2 * e₀ + 1) - 1 = (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) := by omega
        rw [hsub]
        exact dvd_mul_of_dvd_right hr_dvd_σ _
      have h0 : ((q₀ ^ (2 * e₀ + 1) - 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ r).mpr hdvd_sub
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hq₀_ne1 : (q₀ : ZMod r) ≠ 1 := by
      intro h1
      have hdvd_sub : r ∣ q₀ - 1 := by
        have h0 : ((q₀ - 1 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_sub hq₀_prime.one_le, Nat.cast_one, h1, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ r).mp h0
      have hmod0 : (q₀ - 1) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd_sub
      have hq₀_eq : q₀ = (q₀ - 1) + 1 := (Nat.sub_add_cancel hq₀_prime.one_le).symm
      apply hmod_ne1
      rw [hq₀_eq, Nat.add_mod, hmod0, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hr_prime.one_lt
    set k : ℕ := orderOf (q₀ : ZMod r)
    have hk_ne1 : k ≠ 1 := fun hk1 ↦ hq₀_ne1 (orderOf_eq_one_iff.mp hk1)
    have hk_dvd_2e1 : k ∣ 2 * e₀ + 1 := orderOf_dvd_of_pow_eq_one hpow_r
    have hk_dvd_r1 : k ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq₀_ne0)
    set ℓ : ℕ := k.minFac
    have hℓ_prime : ℓ.Prime := Nat.minFac_prime hk_ne1
    have hℓ_dvd_k : ℓ ∣ k := Nat.minFac_dvd k
    have hℓ_dvd_2e1 : ℓ ∣ 2 * e₀ + 1 := dvd_trans hℓ_dvd_k hk_dvd_2e1
    have hℓ_odd : Odd ℓ := odd_of_dvd_odd_lc3 ⟨e₀, rfl⟩ hℓ_dvd_2e1
    have hℓ_ge3 : 3 ≤ ℓ := by have := hℓ_prime.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
    have hℓ_dvd_r1 : ℓ ∣ r - 1 := dvd_trans hℓ_dvd_k hk_dvd_r1
    have h2ℓ_dvd_r1 : (2 * ℓ) ∣ (r - 1) := by
      have h2_dvd : 2 ∣ r - 1 := by have := Nat.odd_iff.mp hr_odd; omega
      exact (Nat.coprime_two_left.mpr hℓ_odd).mul_dvd_of_dvd_of_dvd h2_dvd hℓ_dvd_r1
    have hr_ge7 : 7 ≤ r := by
      have hle : 2 * ℓ ≤ r - 1 := Nat.le_of_dvd (by omega) h2ℓ_dvd_r1
      omega
    exact ⟨hmod_ne1, hr_ge7, ℓ, hℓ_prime, hℓ_odd, hℓ_dvd_2e1, h2ℓ_dvd_r1⟩
  have hg_unram_one : g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1 := by
    intro h1
    have hg_eq : g = g_ram := by rw [hg_split, h1, mul_one]
    rw [hg_eq]
    exact ⟨hg_ram_dvd, Nat.le_of_dvd (by omega) hg_ram_dvd⟩
  exact ⟨g_ram, g_unram, hg_ram_pos, hg_unram_pos, hg_ram_odd, hg_unram_odd, hcop_ram_unram,
    hg_split, hg_ram_dvd, hram_mem_spec, hunram_mem_spec, hg_unram_one⟩

private theorem cofactor_prime_rigidity_lc3
    {p g q₀ e₀ : ℕ} (hp_prime : p.Prime) (hq₀_prime : q₀.Prime) (hq₀_ge3 : 3 ≤ q₀)
    (hg_pos : 0 < g) (hg_odd : Odd g) (hg_prime : g.Prime)
    (hpg : p * g = σ 1 (q₀ ^ (2 * e₀))) (hg_dvd_2e1 : g ∣ 2 * e₀ + 1)
    (hmod1 : q₀ % g = 1) :
    2 * e₀ + 1 = g := by
  by_contra hne
  obtain ⟨b, hb_eq⟩ := hg_dvd_2e1
  have hb_odd : Odd b := by
    have hm1 := Nat.odd_iff.mp (⟨e₀, rfl⟩ : Odd (2 * e₀ + 1))
    rw [hb_eq] at hm1
    have hbm : b % 2 = 1 := by
      by_contra h0
      have hb2 : b % 2 = 0 := by omega
      rw [Nat.mul_mod, hb2, mul_zero] at hm1
      omega
    exact Nat.odd_iff.mpr hbm
  have hb_ne1 : b ≠ 1 := fun hb1 ↦ hne (by rw [hb_eq, hb1, mul_one])
  have hb_ge3 : 3 ≤ b := by have := Nat.odd_iff.mp hb_odd; omega
  have hsplit_σ := sigma_prime_pow_mul_split_lc3 hq₀_prime hg_prime.pos (by omega : 1 ≤ b)
  have hsub : g * b - 1 = 2 * e₀ := by omega
  rw [hsub, ← hpg] at hsplit_σ
  set A : ℕ := ∑ i ∈ Finset.range g, q₀ ^ i
  set B : ℕ := ∑ j ∈ Finset.range b, (q₀ ^ g) ^ j
  have hg_ge3 : 3 ≤ g := by have := hg_prime.two_le; have := Nat.odd_iff.mp hg_odd; omega
  have hA_gt_g : g < A := by
    have h3 : ∑ i ∈ Finset.range 3, q₀ ^ i ≤ A := Finset.sum_le_sum_of_subset (Finset.range_mono hg_ge3)
    have hval : ∑ i ∈ Finset.range 3, q₀ ^ i = 1 + q₀ + q₀ ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    have hq₀_gt_g : g < q₀ := by
      have hle : g ≤ q₀ := by
        by_contra hlt
        have hmod_lt : q₀ % g = q₀ := Nat.mod_eq_of_lt (by omega)
        omega
      have hne_qg : q₀ ≠ g := fun heq ↦ by rw [heq, Nat.mod_self] at hmod1; omega
      omega
    have hq₀2 : g < q₀ ^ 2 := lt_of_lt_of_le hq₀_gt_g (Nat.le_self_pow (by decide : 2 ≠ 0) q₀)
    omega
  have hB_gt_g : g < B := by
    have h1 : 1 + q₀ ^ g ≤ B := by
      have h2 : ∑ j ∈ Finset.range 2, (q₀ ^ g) ^ j ≤ B :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : 2 ≤ b))
      have hval2 : ∑ j ∈ Finset.range 2, (q₀ ^ g) ^ j = 1 + q₀ ^ g := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      omega
    have hg_lt_pow : g < q₀ ^ g := lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 3))
      (Nat.pow_le_pow_left hq₀_ge3 g)
    omega
  have hg_dvd_AB : g ∣ A * B := ⟨p, by rw [← hsplit_σ, mul_comm]⟩
  rcases hg_prime.dvd_mul.mp hg_dvd_AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
  · have hA'_ge2 : 2 ≤ A' := by
      by_contra hlt2
      have hle : A' ≤ 1 := by omega
      have hmul : g * A' ≤ g * 1 := Nat.mul_le_mul_left g hle
      omega
    have hp_fac : p = A' * B := by
      have hmul : p * g = (A' * B) * g := by
        rw [hsplit_σ, hA']
        ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
    rcases hp_prime.eq_one_or_self_of_dvd A' ⟨B, hp_fac⟩ with h1 | heq
    · omega
    · have hB_eq1 : B = 1 := by
        have : p * 1 = p * B := by rw [mul_one]; conv_lhs => rw [hp_fac, heq]
        exact (Nat.mul_left_cancel hp_prime.pos this).symm
      omega
  · have hB'_ge2 : 2 ≤ B' := by
      by_contra hlt2
      have hle : B' ≤ 1 := by omega
      have hmul : g * B' ≤ g * 1 := Nat.mul_le_mul_left g hle
      omega
    have hp_fac : p = A * B' := by
      have hmul : p * g = (A * B') * g := by
        rw [hsplit_σ, hB']
        ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
    rcases hp_prime.eq_one_or_self_of_dvd B' ⟨A, by rw [hp_fac, mul_comm]⟩ with h1 | heq
    · omega
    · have hA_eq1 : A = 1 := by
        have : p * 1 = A * p := by rw [mul_one]; conv_lhs => rw [hp_fac, heq]
        rw [mul_comm A p] at this
        exact (Nat.mul_left_cancel hp_prime.pos this).symm
      omega

/-- **[Bloc 2 — Thm 3 (`100 % ℕ / ZMod`)]** Décomposition LTE exacte `g = g_ram * g_unram` par la
coupe `q₀ % r = 1`, obstruction universelle `e₀ = 1 → ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)`,
critère `g.Prime → q₀ % g = 1 → 2 * e₀ + 1 = g`, et rigidité complète des premiers de Fermat
`g = 3` et `g = 5`. -/
theorem alpha_one_cofactor_lte_decomposition_and_small_rigidity
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let m₀ := nonGeneratorPart P q₀
    (∃ g_ram g_unram : ℕ,
      0 < g_ram ∧ 0 < g_unram ∧ Odd g_ram ∧ Odd g_unram ∧ Nat.Coprime g_ram g_unram ∧
      g = g_ram * g_unram ∧ g_ram ∣ 2 * e₀ + 1 ∧
      (∀ r ∈ g_ram.primeFactors,
        q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r) ∧
      (∀ r ∈ g_unram.primeFactors,
        q₀ % r ≠ 1 ∧ 7 ≤ r ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1)) ∧
      (g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1)) ∧
    (e₀ = 1 → ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) ∧
    (g.Prime → q₀ % g = 1 → 2 * e₀ + 1 = g) ∧
    (g = 3 →
      e₀ = 1 ∧ q₀ % 12 = 1 ∧ 13 ≤ q₀ ∧ P.p % 12 = 1 ∧ 3 * P.p = q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 49725 ≤ m₀ ∧ 7417726881 ≤ P.index) ∧
    (g = 5 →
      e₀ = 2 ∧ q₀ % 5 = 1 ∧ 11 ≤ q₀ ∧ P.p % 20 = 1 ∧
      5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 9945 ≤ m₀ ∧ 494515135 ≤ P.index) := by
  intro e₀ g m₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide : 2 ≠ 0)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lc3 hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hg_pos, hpg, hg_odd, hg_cop_q₀, hd_eq_gσ, _, hg_dvd_σ, _, _, _, _, hq₀4_3,
    hq₀_iff_p1, hq₀_ndvd_sv, _, _, _, _⟩ := hstruct
  have hlte := cofactor_lte_ram_unram_split_lc3 hq₀_prime hg_pos hg_odd hg_cop_q₀ hg_dvd_σ
  obtain ⟨g_ram, g_unram, hg_ram_pos, hg_unram_pos, hg_ram_odd, hg_unram_odd, hcop_ram_unram,
    hg_split, hg_ram_dvd, hram_mem_spec, hunram_mem_spec, hg_unram_one⟩ := hlte
  change g = g_ram * g_unram at hg_split
  change ∀ r ∈ g_ram.primeFactors,
    q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r at hram_mem_spec
  change ∀ r ∈ g_unram.primeFactors,
    q₀ % r ≠ 1 ∧ 7 ≤ r ∧
    ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1) at hunram_mem_spec
  change g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1 at hg_unram_one
  have he1_obs : e₀ = 1 → ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) := by
    intro he1
    have hndvd_g1 : ¬ (q₀ ∣ g + 1) := by
      intro hqg1
      have hqp1 : q₀ ∣ P.p + 1 := hq₀_iff_p1.mpr hqg1
      have h2g1 : 2 ∣ g + 1 := by have := Nat.odd_iff.mp hg_odd; omega
      have h2p1 : 2 ∣ P.p + 1 := by have := P.hp4; omega
      have h2qg1 : 2 * q₀ ∣ g + 1 := (Nat.coprime_two_left.mpr hq₀_odd).mul_dvd_of_dvd_of_dvd h2g1 hqg1
      have h2qp1 : 2 * q₀ ∣ P.p + 1 := (Nat.coprime_two_left.mpr hq₀_odd).mul_dvd_of_dvd_of_dvd h2p1 hqp1
      have hle_g : 2 * q₀ - 1 ≤ g := by
        have hle := Nat.le_of_dvd (by omega : 0 < g + 1) h2qg1
        omega
      have hle_p : 2 * q₀ - 1 ≤ P.p := by
        have hle := Nat.le_of_dvd (by omega : 0 < P.p + 1) h2qp1
        omega
      have hmul_le : (2 * q₀ - 1) ^ 2 ≤ P.p * g := by
        rw [sq]
        exact Nat.mul_le_mul hle_p hle_g
      have hpg_eq : P.p * g = q₀ ^ 2 + q₀ + 1 := by
        change P.m.factorization q₀ = 1 at he1
        rw [hpg, he1, mul_one, sigma_one_prime_pow hq₀_prime, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
        ring
      rw [hpg_eq] at hmul_le
      have h2q₀_ge1 : 1 ≤ 2 * q₀ := by omega
      zify [h2q₀_ge1] at hmul_le
      nlinarith
    exact ⟨hndvd_g1, hq₀_ndvd_sv hndvd_g1⟩
  have hprime_rig : g.Prime → q₀ % g = 1 → 2 * e₀ + 1 = g := by
    intro hg_prime hmod1
    have hg_unram1 : g_unram = 1 := by
      have hg_u_dvd : g_unram ∣ g := ⟨g_ram, by rw [hg_split, mul_comm]⟩
      rcases hg_prime.eq_one_or_self_of_dvd g_unram hg_u_dvd with h1 | hg_eq
      · exact h1
      · exfalso
        have hg_mem : g ∈ g_unram.primeFactors := by
          rw [hg_eq]
          exact Nat.mem_primeFactors.mpr ⟨hg_prime, dvd_refl g, hg_pos.ne'⟩
        exact (hunram_mem_spec g hg_mem).1 hmod1
    exact cofactor_prime_rigidity_lc3 P.hp_prime hq₀_prime hq₀_ge3 hg_pos hg_odd hg_prime
      hpg (hg_unram_one hg_unram1).1 hmod1
  have huniv := alpha_one_universal_m0_and_omega_ge_three_radical_bounds
    n hodd hperf P hα1 q₀ hq₀ hp_dvd
  dsimp only at huniv
  have hg3_rig : g = 3 →
      e₀ = 1 ∧ q₀ % 12 = 1 ∧ 13 ≤ q₀ ∧ P.p % 12 = 1 ∧ 3 * P.p = q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 49725 ≤ m₀ ∧ 7417726881 ≤ P.index := by
    intro hg3
    have hg_unram1 : g_unram = 1 := by
      have hg_u_dvd : g_unram ∣ 3 := ⟨g_ram, by rw [← hg3, hg_split, mul_comm]⟩
      rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd g_unram hg_u_dvd with h1 | h3
      · exact h1
      · exfalso
        have h3_mem : 3 ∈ g_unram.primeFactors := by
          rw [h3]
          exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 3, by decide⟩
        have hge7 := (hunram_mem_spec 3 h3_mem).2.1
        omega
    have hg_ram3 : g_ram = 3 := by rw [hg_unram1, mul_one] at hg_split; omega
    have hmod3 : q₀ % 3 = 1 := by
      have h3_mem : 3 ∈ g_ram.primeFactors := by
        rw [hg_ram3]
        exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 3, by decide⟩
      exact (hram_mem_spec 3 h3_mem).1
    have he1 : e₀ = 1 := by
      have h2e1 := hprime_rig (hg3.symm ▸ by norm_num) (hg3.symm ▸ hmod3)
      omega
    have hq₀4 : q₀ % 4 = 1 := by
      have hne3 : q₀ % 4 ≠ 3 := fun h3 ↦ by
        have hg1 := hq₀4_3 h3
        omega
      have hmod2 := Nat.odd_iff.mp hq₀_odd
      omega
    have hq₀12 : q₀ % 12 = 1 := by omega
    have hq₀13 : 13 ≤ q₀ := by omega
    have h3p : 3 * P.p = q₀ ^ 2 + q₀ + 1 := by
      change P.m.factorization q₀ = 1 at he1
      change P.p * g = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) at hpg
      rw [← hg3, mul_comm g P.p, hpg, he1, mul_one, sigma_one_prime_pow hq₀_prime,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      ring
    have hp12 : P.p % 12 = 1 := by
      set t : ℕ := q₀ / 12
      have hq₀_eq : q₀ = 12 * t + 1 := by omega
      have h3p' : 3 * P.p = 3 * (48 * t ^ 2 + 12 * t + 1) := by
        rw [h3p, hq₀_eq]
        ring
      have hp_eq : P.p = 12 * (4 * t ^ 2 + t) + 1 := by omega
      have hp3 : P.p % 3 = 1 := by omega
      have hp4 := P.hp4
      omega
    obtain ⟨hnd1, hnds, hndv⟩ := he1_obs he1
    obtain ⟨hm₀_ge, _, _, hd_ge⟩ := huniv.2.2.2.1 he1
    exact ⟨he1, hq₀12, hq₀13, hp12, h3p, hnd1, hnds, hndv, hm₀_ge, hd_ge (by omega)⟩
  have hg5_rig : g = 5 →
      e₀ = 2 ∧ q₀ % 5 = 1 ∧ 11 ≤ q₀ ∧ P.p % 20 = 1 ∧
      5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 9945 ≤ m₀ ∧ 494515135 ≤ P.index := by
    intro hg5
    have hg_unram1 : g_unram = 1 := by
      have hg_u_dvd : g_unram ∣ 5 := ⟨g_ram, by rw [← hg5, hg_split, mul_comm]⟩
      rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd g_unram hg_u_dvd with h1 | h5
      · exact h1
      · exfalso
        have h5_mem : 5 ∈ g_unram.primeFactors := by
          rw [h5]
          exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 5, by decide⟩
        have hge7 := (hunram_mem_spec 5 h5_mem).2.1
        omega
    have hg_ram5 : g_ram = 5 := by rw [hg_unram1, mul_one] at hg_split; omega
    have hmod5 : q₀ % 5 = 1 := by
      have h5_mem : 5 ∈ g_ram.primeFactors := by
        rw [hg_ram5]
        exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 5, by decide⟩
      exact (hram_mem_spec 5 h5_mem).1
    have he2 : e₀ = 2 := by
      have h2e1 := hprime_rig (hg5.symm ▸ by norm_num) (hg5.symm ▸ hmod5)
      omega
    have hq₀11 : 11 ≤ q₀ := by
      have hmod2 := Nat.odd_iff.mp hq₀_odd
      omega
    have h5p : 5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
      change P.m.factorization q₀ = 2 at he2
      change P.p * g = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) at hpg
      rw [← hg5, mul_comm g P.p, hpg, he2, show 2 * 2 = 4 by decide,
        sigma_one_prime_pow hq₀_prime, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      ring
    have hp20 : P.p % 20 = 1 := by
      set t : ℕ := q₀ / 5
      have hq₀_eq : q₀ = 5 * t + 1 := by omega
      have h5p' : 5 * P.p = 5 * (125 * t ^ 4 + 125 * t ^ 3 + 50 * t ^ 2 + 10 * t + 1) := by
        rw [h5p, hq₀_eq]
        ring
      have hp_eq : P.p = 5 * (25 * t ^ 4 + 25 * t ^ 3 + 10 * t ^ 2 + 2 * t) + 1 := by omega
      have hp5 : P.p % 5 = 1 := by omega
      have hp4 := P.hp4
      omega
    have hndvd_g1 : ¬ (q₀ ∣ g + 1) := by
      intro hd
      have hle : q₀ ≤ g + 1 := Nat.le_of_dvd (by omega) hd
      omega
    obtain ⟨hnds, hndv⟩ := hq₀_ndvd_sv hndvd_g1
    obtain ⟨hm₀_ge, hσ_ge, _, _⟩ := huniv.2.2.2.2.1 he2
    have hd_ge : 494515135 ≤ P.index := by
      calc
        494515135 = 5 * 98903027 := by norm_num
        _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul (by omega) hσ_ge
        _ = P.index := hd_eq_gσ.symm
    exact ⟨he2, hmod5, hq₀11, hp20, h5p, hndvd_g1, hnds, hndv, hm₀_ge, hd_ge⟩
  exact ⟨⟨g_ram, g_unram, hg_ram_pos, hg_unram_pos, hg_ram_odd, hg_unram_odd, hcop_ram_unram,
    hg_split, hg_ram_dvd, hram_mem_spec, hunram_mem_spec, hg_unram_one⟩,
    he1_obs, hprime_rig, hg3_rig, hg5_rig⟩

end Strategy.Proofs
