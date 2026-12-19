module

public import Assumptions.Proofs.SylvesterOmega
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Proofs.EvenExponentsObstructions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Borne `ω(n) ≥ 6` sous `5 ∤ n` (Kühnel 1949) et relèvement de la borne inférieure

Démontre intégralement en Lean 4 (**100 % sur `ℕ`**, zéro `ℝ`, zéro `sorry`, zéro `axiom`) :

## Bloc 1 — Kühnel (1949), volet `5 ∤ n`
- `six_le_omega_of_not_five_dvd` : `¬ (5 ∣ n) → 6 ≤ omega n`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Bloc 0 — Socle privé (`_os`) -/

private theorem odd_of_dvd_odd_os {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem m_pos_os {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_one_eq_two_mul_os {n : ℕ} (hperf : Nat.Perfect n) :
    σ 1 n = 2 * n := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf

private theorem self_le_sigma_one_os {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

private theorem pred_mul_sigma_lt_mul_pow_os {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q - 1) * σ 1 (q ^ e) < q * q ^ e := by
  have hgeom := sigma_one_prime_pow_geom_eq hq e
  rw [pow_succ'] at hgeom
  omega

private theorem abundancy_upper_bound_os {n : ℕ} (hperf : Nat.Perfect n) :
    2 * (∏ q ∈ n.primeFactors, (q - 1)) < ∏ q ∈ n.primeFactors, q :=
  (abundancy_radical_totient_bound n hperf).2

private theorem abundancy_upper_bound_exact_one_os {n q₀ : ℕ} (hperf : Nat.Perfect n)
    (hq₀ : q₀ ∈ n.primeFactors) (hne : (n.primeFactors.erase q₀).Nonempty) :
    2 * q₀ ^ n.factorization q₀ * (∏ q ∈ n.primeFactors.erase q₀, (q - 1)) <
      σ 1 (q₀ ^ n.factorization q₀) * (∏ q ∈ n.primeFactors.erase q₀, q) := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  set S : Finset ℕ := n.primeFactors.erase q₀
  have hprod_lt :
      ∏ q ∈ S, ((q - 1) * σ 1 (q ^ n.factorization q)) <
        ∏ q ∈ S, (q * q ^ n.factorization q) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_) hne
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
      have hσ_pos : 0 < σ 1 (q ^ n.factorization q) :=
        lt_of_lt_of_le (pow_pos hq_prime.pos _) (self_le_sigma_one_os (pow_pos hq_prime.pos _))
      exact Nat.mul_pos (by have := hq_prime.two_le; omega) hσ_pos
    · exact pred_mul_sigma_lt_mul_pow_os (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2) _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  set A : ℕ := q₀ ^ n.factorization q₀
  set B : ℕ := σ 1 (q₀ ^ n.factorization q₀)
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hA_pos : 0 < A := pow_pos hq₀_prime.pos _
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos (self_le_sigma_one_os hA_pos)
  have hAB_pos : 0 < A * B := Nat.mul_pos hA_pos hB_pos
  have hAn : A * (∏ q ∈ S, q ^ n.factorization q) = n := by
    have h := Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ n.factorization q) hq₀
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    rw [hself] at h
    exact h
  have hBσ : B * (∏ q ∈ S, σ 1 (q ^ n.factorization q)) = 2 * n := by
    have h := Finset.mul_prod_erase n.primeFactors (fun q ↦ σ 1 (q ^ n.factorization q)) hq₀
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_eq_two_mul_os hperf] at h
    exact h
  have hscaled := Nat.mul_lt_mul_of_pos_left hprod_lt hAB_pos
  have hmul :
      (2 * A * ∏ q ∈ S, (q - 1)) * n < (B * ∏ q ∈ S, q) * n := by
    calc
      (2 * A * ∏ q ∈ S, (q - 1)) * n
        = A * (∏ q ∈ S, (q - 1)) * (2 * n) := by ring
      _ = A * (∏ q ∈ S, (q - 1)) * (B * ∏ q ∈ S, σ 1 (q ^ n.factorization q)) := by rw [← hBσ]
      _ = A * B * ((∏ q ∈ S, (q - 1)) * (∏ q ∈ S, σ 1 (q ^ n.factorization q))) := by ring
      _ < A * B * ((∏ q ∈ S, q) * (∏ q ∈ S, q ^ n.factorization q)) := hscaled
      _ = B * (∏ q ∈ S, q) * (A * ∏ q ∈ S, q ^ n.factorization q) := by ring
      _ = (B * ∏ q ∈ S, q) * n := by rw [hAn]
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem abundancy_upper_bound_exact_two_os {n q₀ q₁ : ℕ} (hperf : Nat.Perfect n)
    (hq₀ : q₀ ∈ n.primeFactors) (hq₁ : q₁ ∈ n.primeFactors) (hne_q : q₀ ≠ q₁)
    (hne : ((n.primeFactors.erase q₀).erase q₁).Nonempty) :
    2 * q₀ ^ n.factorization q₀ * q₁ ^ n.factorization q₁ *
        (∏ q ∈ (n.primeFactors.erase q₀).erase q₁, (q - 1)) <
      σ 1 (q₀ ^ n.factorization q₀) * σ 1 (q₁ ^ n.factorization q₁) *
        (∏ q ∈ (n.primeFactors.erase q₀).erase q₁, q) := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  set S₀ : Finset ℕ := n.primeFactors.erase q₀
  set S : Finset ℕ := S₀.erase q₁
  have hq₁_S₀ : q₁ ∈ S₀ := Finset.mem_erase.mpr ⟨hne_q.symm, hq₁⟩
  have hprod_lt :
      ∏ q ∈ S, ((q - 1) * σ 1 (q ^ n.factorization q)) <
        ∏ q ∈ S, (q * q ^ n.factorization q) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_) hne
    · have hq_mem : q ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp hq).2).2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hσ_pos : 0 < σ 1 (q ^ n.factorization q) :=
        lt_of_lt_of_le (pow_pos hq_prime.pos _) (self_le_sigma_one_os (pow_pos hq_prime.pos _))
      exact Nat.mul_pos (by have := hq_prime.two_le; omega) hσ_pos
    · have hq_mem : q ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp hq).2).2
      exact pred_mul_sigma_lt_mul_pow_os (Nat.prime_of_mem_primeFactors hq_mem) _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  set A : ℕ := q₀ ^ n.factorization q₀ * q₁ ^ n.factorization q₁
  set B : ℕ := σ 1 (q₀ ^ n.factorization q₀) * σ 1 (q₁ ^ n.factorization q₁)
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
  have hA_pos : 0 < A := Nat.mul_pos (pow_pos hq₀_prime.pos _) (pow_pos hq₁_prime.pos _)
  have hB_pos : 0 < B := Nat.mul_pos
    (lt_of_lt_of_le (pow_pos hq₀_prime.pos _) (self_le_sigma_one_os (pow_pos hq₀_prime.pos _)))
    (lt_of_lt_of_le (pow_pos hq₁_prime.pos _) (self_le_sigma_one_os (pow_pos hq₁_prime.pos _)))
  have hAB_pos : 0 < A * B := Nat.mul_pos hA_pos hB_pos
  have hAn : A * (∏ q ∈ S, q ^ n.factorization q) = n := by
    have h1 := Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ n.factorization q) hq₀
    have h2 := Finset.mul_prod_erase S₀ (fun q ↦ q ^ n.factorization q) hq₁_S₀
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    rw [hself] at h1
    calc
      A * (∏ q ∈ S, q ^ n.factorization q)
        = q₀ ^ n.factorization q₀ * (q₁ ^ n.factorization q₁ * (∏ q ∈ S, q ^ n.factorization q)) := by ring
      _ = q₀ ^ n.factorization q₀ * (∏ q ∈ S₀, q ^ n.factorization q) := by rw [h2]
      _ = n := h1
  have hBσ : B * (∏ q ∈ S, σ 1 (q ^ n.factorization q)) = 2 * n := by
    have h1 := Finset.mul_prod_erase n.primeFactors (fun q ↦ σ 1 (q ^ n.factorization q)) hq₀
    have h2 := Finset.mul_prod_erase S₀ (fun q ↦ σ 1 (q ^ n.factorization q)) hq₁_S₀
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_eq_two_mul_os hperf] at h1
    calc
      B * (∏ q ∈ S, σ 1 (q ^ n.factorization q))
        = σ 1 (q₀ ^ n.factorization q₀) *
            (σ 1 (q₁ ^ n.factorization q₁) * (∏ q ∈ S, σ 1 (q ^ n.factorization q))) := by ring
      _ = σ 1 (q₀ ^ n.factorization q₀) * (∏ q ∈ S₀, σ 1 (q ^ n.factorization q)) := by rw [h2]
      _ = 2 * n := h1
  have hscaled := Nat.mul_lt_mul_of_pos_left hprod_lt hAB_pos
  have hmul : (2 * A * ∏ q ∈ S, (q - 1)) * n < (B * ∏ q ∈ S, q) * n := by
    calc
      (2 * A * ∏ q ∈ S, (q - 1)) * n
        = A * (∏ q ∈ S, (q - 1)) * (2 * n) := by ring
      _ = A * (∏ q ∈ S, (q - 1)) * (B * ∏ q ∈ S, σ 1 (q ^ n.factorization q)) := by rw [← hBσ]
      _ = A * B * ((∏ q ∈ S, (q - 1)) * (∏ q ∈ S, σ 1 (q ^ n.factorization q))) := by ring
      _ < A * B * ((∏ q ∈ S, q) * (∏ q ∈ S, q ^ n.factorization q)) := hscaled
      _ = B * (∏ q ∈ S, q) * (A * ∏ q ∈ S, q ^ n.factorization q) := by ring
      _ = (B * ∏ q ∈ S, q) * n := by rw [hAn]
  have hres : 2 * A * ∏ q ∈ S, (q - 1) < B * ∏ q ∈ S, q := Nat.lt_of_mul_lt_mul_right hmul
  simpa only [A, B, mul_assoc] using hres

private theorem abundancy_lower_bound_subset_os {n : ℕ} (hperf : Nat.Perfect n)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (L : ℕ → ℕ)
    (hL : ∀ q ∈ T, L q ≤ n.factorization q) :
    ∏ q ∈ T, σ 1 (q ^ L q) ≤ 2 * ∏ q ∈ T, q ^ L q := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hT_le :
      ∏ q ∈ T, (σ 1 (q ^ L q) * q ^ n.factorization q) ≤
        ∏ q ∈ T, (σ 1 (q ^ n.factorization q) * q ^ L q) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun q hq ↦ ?_
    exact abundancy_mono_prime_pow (Nat.prime_of_mem_primeFactors (hT hq)) (hL q hq)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hT_le
  have hsdiff_le :
      ∏ q ∈ n.primeFactors \ T, q ^ n.factorization q ≤
        ∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun q hq ↦ ?_
    exact self_le_sigma_one_os
      (pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos _)
  have hprod_mul := Nat.mul_le_mul hT_le hsdiff_le
  have hn_split :
      (∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) * (∏ q ∈ T, q ^ n.factorization q) = n := by
    rw [Finset.prod_sdiff hT]
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    exact hself
  have hσ_split :
      (∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q)) *
          (∏ q ∈ T, σ 1 (q ^ n.factorization q)) = 2 * n := by
    rw [Finset.prod_sdiff hT, ← sigma_one_eq_prod_primeFactors hn0,
      sigma_one_eq_two_mul_os hperf]
  have hfinal : (∏ q ∈ T, σ 1 (q ^ L q)) * n ≤ (2 * ∏ q ∈ T, q ^ L q) * n := by
    calc
      (∏ q ∈ T, σ 1 (q ^ L q)) * n
        = (∏ q ∈ T, σ 1 (q ^ L q)) *
            ((∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) *
              (∏ q ∈ T, q ^ n.factorization q)) := by
            congr 1
            exact hn_split.symm
      _ = ((∏ q ∈ T, σ 1 (q ^ L q)) * (∏ q ∈ T, q ^ n.factorization q)) *
            (∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) := by ring
      _ ≤ ((∏ q ∈ T, σ 1 (q ^ n.factorization q)) * (∏ q ∈ T, q ^ L q)) *
            (∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q)) := hprod_mul
      _ = ((∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q)) *
            (∏ q ∈ T, σ 1 (q ^ n.factorization q))) * (∏ q ∈ T, q ^ L q) := by ring
      _ = (2 * n) * (∏ q ∈ T, q ^ L q) := by rw [hσ_split]
      _ = (2 * ∏ q ∈ T, q ^ L q) * n := by ring
  exact Nat.le_of_mul_le_mul_right hfinal hpos

private theorem pairwise_lt_sort_os (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem eq_quintuple_lt_of_card_five_os {s : Finset ℕ} (hs : s.card = 5) :
    ∃ q₁ q₂ q₃ q₄ q₅, q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧ q₄ < q₅ ∧ s = {q₁, q₂, q₃, q₄, q₅} := by
  have hlen : (s.sort (· ≤ ·)).length = 5 := by rw [Finset.length_sort, hs]
  have hpw : (s.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort_os s
  match hL : s.sort (· ≤ ·) with
  | [q₁, q₂, q₃, q₄, q₅] =>
    have hpw' : ([q₁, q₂, q₃, q₄, q₅] : List ℕ).Pairwise (· < ·) := hL ▸ hpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw'
    have hs_eq : s = {q₁, q₂, q₃, q₄, q₅} := by
      ext x
      rw [← Finset.mem_sort (· ≤ ·), hL]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
    exact ⟨q₁, q₂, q₃, q₄, q₅, hpw'.1.1, hpw'.2.1.1, hpw'.2.2.1.1, hpw'.2.2.2.1, hs_eq⟩
  | [] =>
    have h0 : ([] : List ℕ).length = 5 := hL ▸ hlen
    simp only [List.length_nil] at h0; omega
  | [_] =>
    have h1 : ([_] : List ℕ).length = 5 := hL ▸ hlen
    simp only [List.length_singleton] at h1; omega
  | [_, _] =>
    have h2 : ([_, _] : List ℕ).length = 5 := hL ▸ hlen
    simp only [List.length_cons, List.length_nil] at h2; omega
  | [_, _, _] =>
    have h3 : ([_, _, _] : List ℕ).length = 5 := hL ▸ hlen
    simp only [List.length_cons, List.length_nil] at h3; omega
  | [_, _, _, _] =>
    have h4 : ([_, _, _, _] : List ℕ).length = 5 := hL ▸ hlen
    simp only [List.length_cons, List.length_nil] at h4; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    have h6 : (_ :: _ :: _ :: _ :: _ :: _ :: _ : List ℕ).length = 5 := hL ▸ hlen
    simp only [List.length_cons] at h6; omega

private theorem prod_five_of_lt_os {q₁ q₂ q₃ q₄ q₅ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃, q₄, q₅} : Finset ℕ), f q =
      f q₁ * f q₂ * f q₃ * f q₄ * f q₅ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

private theorem mul_pred_le_of_le_os {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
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

private theorem prod_abundancy_mono_list_os : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length = l₂.length),
    (∀ i (h : i < l₁.length), l₂[i]'(hlen ▸ h) ≤ l₁[i]) →
    (∀ x ∈ l₂, 2 ≤ x) →
    l₁.prod * (l₂.map (· - 1)).prod ≤ (l₁.map (· - 1)).prod * l₂.prod
  | [], [], _, _, _ => by simp only [List.prod_nil, List.map_nil, mul_one, le_refl]
  | _ :: _, [], hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | [], _ :: _, hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | a :: t₁, b :: t₂, hlen, hle, hb2 => by
    have hlen' : t₁.length = t₂.length := by
      simp only [List.length_cons] at hlen; omega
    have hb_ge2 : 2 ≤ b := hb2 b List.mem_cons_self
    have hba : b ≤ a := hle 0 (by simp only [List.length_cons]; omega)
    have hstep : a * (b - 1) ≤ (a - 1) * b := mul_pred_le_of_le_os hb_ge2 hba
    have hih := prod_abundancy_mono_list_os t₁ t₂ hlen'
      (fun i hi ↦ hle (i + 1) (by simp only [List.length_cons]; omega))
      (fun x hx ↦ hb2 x (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, List.prod_cons]
    calc
      a * t₁.prod * ((b - 1) * (t₂.map (· - 1)).prod)
        = (a * (b - 1)) * (t₁.prod * (t₂.map (· - 1)).prod) := by ring
      _ ≤ ((a - 1) * b) * ((t₁.map (· - 1)).prod * t₂.prod) := Nat.mul_le_mul hstep hih
      _ = (a - 1) * (t₁.map (· - 1)).prod * (b * t₂.prod) := by ring

private theorem list_prod_pos_os : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp only [List.prod_nil]; decide
  | a :: t, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h a List.mem_cons_self)
      (list_prod_pos_os t fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem abundancy_exact_mono_contra_os {A B : ℕ} {L G : List ℕ}
    (hab : 2 * A * (L.map (· - 1)).prod < B * L.prod)
    (hlen : L.length = G.length)
    (hdom : ∀ i (hi : i < L.length), G[i] ≤ L[i])
    (hG2 : ∀ x ∈ G, 2 ≤ x)
    (hG_rat : B * G.prod ≤ 2 * A * (G.map (· - 1)).prod) : False := by
  have hmono : L.prod * (G.map (· - 1)).prod ≤ (L.map (· - 1)).prod * G.prod :=
    prod_abundancy_mono_list_os L G hlen hdom hG2
  have hG_pred_pos : 0 < (G.map (· - 1)).prod := by
    refine list_prod_pos_os _ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hG2 x hx
    omega
  have hB_pos_or : 0 < B * L.prod := Nat.zero_lt_of_lt hab
  have hB_pos : 0 < B := Nat.pos_of_mul_pos_right hB_pos_or
  have hcontra :
      (B * L.prod) * (G.map (· - 1)).prod < (B * L.prod) * (G.map (· - 1)).prod := by
    calc
      (B * L.prod) * (G.map (· - 1)).prod
        = B * (L.prod * (G.map (· - 1)).prod) := by ring
      _ ≤ B * ((L.map (· - 1)).prod * G.prod) := Nat.mul_le_mul_left B hmono
      _ = (B * G.prod) * (L.map (· - 1)).prod := by ring
      _ ≤ (2 * A * (G.map (· - 1)).prod) * (L.map (· - 1)).prod :=
          Nat.mul_le_mul_right _ hG_rat
      _ = (2 * A * (L.map (· - 1)).prod) * (G.map (· - 1)).prod := by ring
      _ < (B * L.prod) * (G.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hG_pred_pos
  exact lt_irrefl _ hcontra

private theorem abundancy_bound_five_os {n q₁ q₂ q₃ q₄ q₅ b₁ b₂ b₃ b₄ b₅ : ℕ}
    (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {q₁, q₂, q₃, q₄, q₅})
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hb₁ : 2 ≤ b₁ ∧ b₁ ≤ q₁) (hb₂ : 2 ≤ b₂ ∧ b₂ ≤ q₂) (hb₃ : 2 ≤ b₃ ∧ b₃ ≤ q₃)
    (hb₄ : 2 ≤ b₄ ∧ b₄ ≤ q₄) (hb₅ : 2 ≤ b₅ ∧ b₅ ≤ q₅)
    (hrat : b₁ * b₂ * b₃ * b₄ * b₅ ≤ 2 * ((b₁ - 1) * (b₂ - 1) * (b₃ - 1) * (b₄ - 1) * (b₅ - 1))) :
    False := by
  have hab := abundancy_upper_bound_os hperf
  rw [hpf, prod_five_of_lt_os h12 h23 h34 h45, prod_five_of_lt_os h12 h23 h34 h45] at hab
  refine abundancy_exact_mono_contra_os (A := 1) (B := 1)
    (L := [q₁, q₂, q₃, q₄, q₅]) (G := [b₁, b₂, b₃, b₄, b₅]) ?_
    (by simp only [List.length_cons, List.length_nil]) ?_ ?_ ?_
  · simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_assoc] using hab
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | i
    · exact hb₁.2
    · exact hb₂.2
    · exact hb₃.2
    · exact hb₄.2
    · exact hb₅.2
    · simp only [List.length_cons, List.length_nil] at hi; omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hb₁.1
    · exact hb₂.1
    · exact hb₃.1
    · exact hb₄.1
    · exact hb₅.1
  · simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_assoc] using hrat

private theorem odd_prime_mem_primeFactors_os {n q : ℕ} (hodd : Odd n) (hq : q ∈ n.primeFactors) :
    q.Prime ∧ Odd q ∧ 3 ≤ q := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_dvd_odd_os hodd (Nat.dvd_of_mem_primeFactors hq)
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  exact ⟨hq_prime, hq_odd, by omega⟩

private theorem odd_perfect_factorization_spec_os {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    (P.p ∈ n.primeFactors ∧ n.factorization P.p = P.α ∧ 1 ≤ P.α) ∧
    (∀ q ∈ n.primeFactors, q ≠ P.p → Even (n.factorization q) ∧ 2 ≤ n.factorization q) ∧
    (∀ q ∈ n.primeFactors, q % 4 = 3 → q ≠ P.p ∧ Even (n.factorization q) ∧ 2 ≤ n.factorization q) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hm0 : P.m ≠ 0 := (m_pos_os P).ne'
  have hp_mem : P.p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hn0⟩
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
  have hn_fact_eq : ∀ q : ℕ, n.factorization q = P.α * P.p.factorization q + 2 * P.m.factorization q := by
    intro q
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm0)]
    simp only [FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hnp : n.factorization P.p = P.α := by
    rw [hn_fact_eq P.p, P.hp_prime.factorization_self, mul_one]
    have hmp : P.m.factorization P.p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop)
    rw [hmp, mul_zero, add_zero]
  have hnon_euler : ∀ q ∈ n.primeFactors, q ≠ P.p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q := by
    intro q hq hqp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpq : P.p.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp h)
    have hnq : n.factorization q = 2 * P.m.factorization q := by
      rw [hn_fact_eq q, hpq, mul_zero, zero_add]
    have hnq1 : 1 ≤ n.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
    exact ⟨⟨P.m.factorization q, by omega⟩, by omega⟩
  refine ⟨⟨hp_mem, hnp, hα1⟩, hnon_euler, fun q hq hq4 ↦ ?_⟩
  have hqp : q ≠ P.p := by have := P.hp4; omega
  exact ⟨hqp, hnon_euler q hq hqp⟩

private theorem sigma_even_exp_factors_in_n_os {n q e r : ℕ} (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) (hdvd_sigma : σ 1 (q ^ e) ∣ σ 1 (q ^ n.factorization q))
    (hr : r.Prime) (hr_odd : Odd r) (hr_dvd : r ∣ σ 1 (q ^ e)) :
    r ∈ n.primeFactors ∧ r ≠ q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← sigma_one_eq_two_mul_os hperf, sigma_one_eq_prod_primeFactors hn0]
    exact Finset.dvd_prod_of_mem _ hq
  have hr_2n : r ∣ 2 * n := dvd_trans hr_dvd (dvd_trans hdvd_sigma hσ_dvd)
  have hr_n : r ∣ n := hr_odd.coprime_two_right.dvd_of_dvd_mul_left hr_2n
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_n, hn0⟩
  have hrq : r ≠ q := by
    intro h
    subst h
    have hcop := coprime_prime_sigma_one_prime_pow hq_prime e
    exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd)
  exact ⟨hr_mem, hrq⟩

private theorem sigma_pow_sub_one_dvd_sigma_pow_os {q d e : ℕ} (hq : q.Prime) (hd : 3 ≤ d)
    (hdvd : d ∣ e + 1) : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ e) := by
  have hd_sub : d - 1 + 1 = d := by omega
  rcases hdvd with ⟨k, hk⟩
  refine ⟨∑ j ∈ Finset.range k, (q ^ d) ^ j, ?_⟩
  have h1 : 1 + (q - 1) * σ 1 (q ^ (d - 1)) = q ^ d := by
    have h := sigma_one_prime_pow_geom_eq hq (d - 1)
    rwa [hd_sub] at h
  have hqd_sub : q ^ d - 1 = (q - 1) * σ 1 (q ^ (d - 1)) := by omega
  have h2 : 1 + (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) := sigma_one_prime_pow_geom_eq hq e
  have hgeom : ∀ A m : ℕ, 1 ≤ A → 1 + (A - 1) * ∑ j ∈ Finset.range m, A ^ j = A ^ m := by
    intro A m hA
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
      have hA1 : 1 + (A - 1) = A := by omega
      calc
        A ^ m + (A - 1) * A ^ m = (1 + (A - 1)) * A ^ m := by ring
        _ = A * A ^ m := by rw [hA1]
        _ = A ^ m * A := mul_comm _ _
  have h3 := hgeom (q ^ d) k (Nat.one_le_pow d q hq.pos)
  rw [hqd_sub, ← pow_mul, ← hk] at h3
  have h4 : (q - 1) * σ 1 (q ^ e) =
      (q - 1) * (σ 1 (q ^ (d - 1)) * ∑ j ∈ Finset.range k, (q ^ d) ^ j) := by
    have heq : 1 + (q - 1) * σ 1 (q ^ e) =
        1 + (q - 1) * (σ 1 (q ^ (d - 1)) * ∑ j ∈ Finset.range k, (q ^ d) ^ j) := by
      rw [h2, ← h3]
      ring
    omega
  exact Nat.eq_of_mul_eq_mul_left (by have := hq.two_le; omega) h4

private theorem non_euler_has_killer_successor_os {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {q : ℕ} (hq : q ∈ n.primeFactors) (hqp : q ≠ P.p) :
    ∃ d r : ℕ, d.Prime ∧ Odd d ∧ d ∣ n.factorization q + 1 ∧
      r ∈ n.primeFactors ∧ r ≠ q ∧ (2 * d) ∣ (r - 1) ∧ q ^ d % r = 1 ∧
      σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ n.factorization q) := by
  obtain ⟨_, hnon_euler, _⟩ := odd_perfect_factorization_spec_os hperf P
  obtain ⟨hq_ev, hq_ge2⟩ := hnon_euler q hq hqp
  obtain ⟨hq_prime, hq_odd, _⟩ := odd_prime_mem_primeFactors_os hodd hq
  have hsucc_odd : Odd (n.factorization q + 1) := by
    rcases hq_ev with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  set d : ℕ := (n.factorization q + 1).minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ n.factorization q + 1 := Nat.minFac_dvd _
  have hd_odd : Odd d := odd_of_dvd_odd_os hsucc_odd hd_dvd
  have hd3 : 3 ≤ d := by
    have := hd_prime.two_le
    have := Nat.odd_iff.mp hd_odd
    omega
  obtain ⟨r, hr_prime, hr_dvd_phi, hr_mod⟩ :=
    zsigmondy_primitive_divisor q d hq_prime hq_odd hd3
  have hr_ne2 : r ≠ 2 := by
    intro h2
    rw [h2, Nat.mod_eq_of_lt (by omega : 2 < d)] at hr_mod
    omega
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have hσ_sub_dvd : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ n.factorization q) :=
    sigma_pow_sub_one_dvd_sigma_pow_os hq_prime hd3 hd_dvd
  have hr_dvd_σd : r ∣ σ 1 (q ^ (d - 1)) := by
    have hphi_dvd : (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (d - 1)) : ℤ) := by
      rw [cyclotomic_sigma_factorization q (d - 1) hq_prime]
      refine Finset.dvd_prod_of_mem _ ?_
      rw [Finset.mem_erase, Nat.mem_divisors]
      have hd_sub : d - 1 + 1 = d := by omega
      rw [hd_sub]
      exact ⟨by omega, dvd_rfl, by omega⟩
    exact Int.natCast_dvd_natCast.mp (dvd_trans hr_dvd_phi hphi_dvd)
  obtain ⟨hr_mem, hr_ne_q⟩ :=
    sigma_even_exp_factors_in_n_os hperf hq hσ_sub_dvd hr_prime hr_odd hr_dvd_σd
  have hd_dvd_r1 : d ∣ r - 1 := by
    refine ⟨r / d, ?_⟩
    have hdiv := Nat.div_add_mod r d
    have := hr_prime.two_le
    omega
  have h2_dvd_r1 : 2 ∣ r - 1 := by
    have := Nat.odd_iff.mp hr_odd
    omega
  have h2d_dvd_r1 : (2 * d) ∣ (r - 1) :=
    hd_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_r1 hd_dvd_r1
  have hpow_mod : q ^ d % r = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq_prime (d - 1)
    have hd_sub : d - 1 + 1 = d := by omega
    rw [hd_sub] at hgeom
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right hr_dvd_σd (q - 1)
    rw [← hgeom, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_prime.one_lt]
  exact ⟨d, r, hd_prime, hd_odd, hd_dvd, hr_mem, hr_ne_q, h2d_dvd_r1, hpow_mod, hσ_sub_dvd⟩

private def stripPowOS (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % p = 0 then stripPowOS p f (x / p) else x

private def smoothListOS (ps : List ℕ) (x : ℕ) : Bool :=
  (ps.foldl (fun acc p ↦ if 1 < p then stripPowOS p 45 acc else acc) x) == 1

private theorem stripPowOS_spec {p : ℕ} (hp : 2 ≤ p) :
    ∀ f y : ℕ, 0 < y →
      0 < stripPowOS p f y ∧ stripPowOS p f y ≤ y ∧ stripPowOS p f y ∣ y ∧
      (y < 2 ^ f → ¬ (p ∣ stripPowOS p f y))
  | 0, y, hy => by
    simp only [stripPowOS, pow_zero]
    exact ⟨hy, le_rfl, dvd_rfl, fun hlt ↦ by omega⟩
  | f + 1, y, hy => by
    simp only [stripPowOS]
    split_ifs with hmod
    · have hdvd_p : p ∣ y := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < y / p := Nat.div_pos (Nat.le_of_dvd hy hdvd_p) (by omega)
      have hdiv_le : y / p ≤ y := Nat.div_le_self y p
      have hih := stripPowOS_spec hp f (y / p) hdiv_pos
      refine ⟨hih.1, le_trans hih.2.1 hdiv_le, dvd_trans hih.2.2.1 (Nat.div_dvd_of_dvd hdvd_p), ?_⟩
      intro hlt
      have hdiv_lt : y / p < 2 ^ f := by
        have h2 : 2 * (y / p) ≤ p * (y / p) := Nat.mul_le_mul_right _ hp
        have hmul : p * (y / p) = y := Nat.mul_div_cancel' hdvd_p
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      exact hih.2.2.2 hdiv_lt
    · refine ⟨hy, le_rfl, dvd_rfl, fun _ hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩

private theorem smoothListOS_eq_true_of_primes_mem {ps : List ℕ}
    (hps : ∀ p ∈ ps, 2 ≤ p) :
    ∀ acc : ℕ, 0 < acc → acc < 2 ^ 45 →
      (∀ r : ℕ, r.Prime → r ∣ acc → r ∈ ps) →
      smoothListOS ps acc = true := by
  induction ps with
  | nil =>
    intro acc hpos _ hr_mem
    simp only [smoothListOS, List.foldl_nil, beq_iff_eq]
    by_contra hne1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
    exact List.not_mem_nil (hr_mem r hr_prime hr_dvd)
  | cons p t ih =>
    intro acc hpos hlt hr_mem
    have hp2 : 2 ≤ p := hps p List.mem_cons_self
    have hstep := stripPowOS_spec hp2 45 acc hpos
    have ht2 : ∀ q ∈ t, 2 ≤ q := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    have hih := ih ht2 (stripPowOS p 45 acc) hstep.1 (lt_of_le_of_lt hstep.2.1 hlt) (by
      intro r hr_prime hr_dvd
      have hr_acc : r ∣ acc := dvd_trans hr_dvd hstep.2.2.1
      rcases List.mem_cons.mp (hr_mem r hr_prime hr_acc) with rfl | hmem_t
      · exact absurd hr_dvd (hstep.2.2.2 hlt)
      · exact hmem_t)
    simpa only [smoothListOS, List.foldl_cons, show 1 < p by omega, ↓reduceIte] using hih

private theorem euler_succ_mem_os {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    {r : ℕ} (hr : r.Prime) (hr_odd : Odd r) (hr_dvd : r ∣ P.p + 1) :
    r ∈ n.primeFactors ∧ r ≠ P.p := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
    one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
  have hσp_dvd : σ 1 (P.p ^ P.α) ∣ 2 * n := by
    refine ⟨σ 1 (P.m ^ 2), ?_⟩
    have hn_eq : 2 * n = 2 * (P.p ^ P.α * (P.s * P.u * P.v) ^ 2) := congrArg (2 * ·) P.hn_eq
    rw [P.hsigma_p, P.hsigma_m, hn_eq]
    ring
  have hr_2n : r ∣ 2 * n := dvd_trans hr_dvd (dvd_trans hp1_dvd hσp_dvd)
  have hr_n : r ∣ n := hr_odd.coprime_two_right.dvd_of_dvd_mul_left hr_2n
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_n, hn0⟩
  have hr_ne_p : r ≠ P.p := by
    intro heq
    rw [heq] at hr_dvd
    have h1 : P.p ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hr_dvd
    exact P.hp_prime.not_dvd_one h1
  exact ⟨hr_mem, hr_ne_p⟩

/-! ### Bloc 1 — Kühnel (1949), volet `5 ∤ n` (`six_le_omega_of_not_five_dvd`) -/

private theorem not_five_primes_three_ge_eleven_os {n q₂ q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, q₂, q₃, q₄, q₅})
    (h2_ge11 : 11 ≤ q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) : False := by
  have hq_info : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ∣ n := by
    intro q hq
    obtain ⟨hp, hod, h3⟩ := odd_prime_mem_primeFactors_os hodd hq
    exact ⟨hp, hod, h3, Nat.dvd_of_mem_primeFactors hq⟩
  have hmem₂ : q₂ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₃ : q₃ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₄ : q₄ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₅ : q₅ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have hp2 : q₂.Prime := (hq_info q₂ hmem₂).1
  have hp3 : q₃.Prime := (hq_info q₃ hmem₃).1
  have hp4 : q₄.Prime := (hq_info q₄ hmem₄).1
  have hp5 : q₅.Prime := (hq_info q₅ hmem₅).1
  have h12 : 3 < q₂ := by omega
  have hq₂_eq : q₂ = 11 := by
    by_contra hne
    have hq2_ge13 : 13 ≤ q₂ := by
      have := hp2.eq_one_or_self_of_dvd 2
      have hod := Nat.odd_iff.mp (hq_info q₂ hmem₂).2.1
      omega
    have hq3_ge17 : 17 ≤ q₃ := by
      have hod := Nat.odd_iff.mp (hq_info q₃ hmem₃).2.1
      have hne15 : q₃ ≠ 15 := fun h ↦ by rw [h] at hp3; exact absurd hp3 (by decide)
      omega
    have hq4_ge19 : 19 ≤ q₄ := by
      have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2.1
      omega
    have hq5_ge23 : 23 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2.1
      have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    exact abundancy_bound_five_os hperf hpf h12 h23 h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, hq2_ge13⟩ ⟨by decide, hq3_ge17⟩
      ⟨by decide, hq4_ge19⟩ ⟨by decide, hq5_ge23⟩ (by decide)
  subst hq₂_eq
  have hq₃_eq : q₃ = 13 := by
    by_contra hne
    have hq3_ge17 : 17 ≤ q₃ := by
      have hod := Nat.odd_iff.mp (hq_info q₃ hmem₃).2.1
      have hne15 : q₃ ≠ 15 := fun h ↦ by rw [h] at hp3; exact absurd hp3 (by decide)
      omega
    have hq4_ge19 : 19 ≤ q₄ := by
      have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2.1
      omega
    have hq5_ge23 : 23 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2.1
      have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    exact abundancy_bound_five_os hperf hpf h12 h23 h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, hq3_ge17⟩
      ⟨by decide, hq4_ge19⟩ ⟨by decide, hq5_ge23⟩ (by decide)
  subst hq₃_eq
  have hq₄_eq : q₄ = 17 := by
    by_contra hne
    have hq4_ge19 : 19 ≤ q₄ := by
      have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2.1
      have hne15 : q₄ ≠ 15 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      omega
    have hq5_ge23 : 23 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2.1
      have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    exact abundancy_bound_five_os hperf hpf h12 h23 h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, hq4_ge19⟩ ⟨by decide, hq5_ge23⟩ (by decide)
  subst hq₄_eq
  have hq₅_eq : q₅ = 19 := by
    by_contra hne
    have hq5_ge23 : 23 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2.1
      have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    exact abundancy_bound_five_os hperf hpf h12 h23 h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, le_rfl⟩ ⟨by decide, hq5_ge23⟩ (by decide)
  subst hq₅_eq
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have h19_ne_p : (19 : ℕ) ≠ P.p := by have := P.hp4; omega
  obtain ⟨d, r, hd_prime, hd_odd, _, hr_mem, hr_ne19, h2d_dvd, hpow_mod, _⟩ :=
    non_euler_has_killer_successor_os hodd hperf P hmem₅ h19_ne_p
  rw [hpf] at hr_mem
  simp only [mem_insert, mem_singleton] at hr_mem
  have hd_ge3 : 3 ≤ d := by
    have := hd_prime.two_le
    have := Nat.odd_iff.mp hd_odd
    omega
  rcases hr_mem with rfl | rfl | rfl | rfl | rfl
  · have hle := Nat.le_of_dvd (by decide) h2d_dvd; omega
  · have hd5 : d = 5 := by
      have hdvd5 : d ∣ 5 := by
        have h1 : 2 * d ∣ 2 * 5 := h2d_dvd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h1
      exact (Nat.prime_dvd_prime_iff_eq hd_prime (by decide)).mp hdvd5
    rw [hd5] at hpow_mod
    norm_num at hpow_mod
  · have hd3 : d = 3 := by
      have hdvd6 : d ∣ 2 * 3 := by
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2d_dvd
      rcases hd_prime.dvd_mul.mp hdvd6 with h2 | h3
      · have : d = 2 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_two).mp h2
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_three).mp h3
    rw [hd3] at hpow_mod
    norm_num at hpow_mod
  · have h2d_16 : 2 * d ∣ 16 := h2d_dvd
    have hd_8 : d ∣ 8 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2d_16
    have hd2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_two).mp
      (hd_prime.dvd_of_dvd_pow (by simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using hd_8))
    omega
  · exact hr_ne19 rfl

private def powModFuelOS : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuelOS f ((a * a) % m) (e / 2) m
      if e % 2 = 0 then half else (a * half) % m

private def powModOS (a e m : ℕ) : ℕ := powModFuelOS 32 a e m

private theorem powModFuelOS_eq :
    ∀ f a e m : ℕ, e < 2 ^ f → powModFuelOS f a e m = a ^ e % m
  | 0, a, e, m, hlt => by
    have he0 : e = 0 := by simp only [pow_zero] at hlt; omega
    subst he0
    simp only [powModFuelOS, pow_zero]
  | f + 1, a, e, m, hlt => by
    simp only [powModFuelOS]
    split_ifs with he0 he2
    · rw [he0, pow_zero]
    · have hdiv_lt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powModFuelOS_eq f ((a * a) % m) (e / 2) m hdiv_lt, ← Nat.pow_mod, ← sq, ← pow_mul]
      congr 2
      omega
    · have hdiv_lt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powModFuelOS_eq f ((a * a) % m) (e / 2) m hdiv_lt, ← Nat.pow_mod, Nat.mul_mod_mod, ← sq,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

private theorem powModOS_eq {a e m : ℕ} (he : e < 2 ^ 32) : powModOS a e m = a ^ e % m :=
  powModFuelOS_eq 32 a e m he

private def branchBFiniteCheckOS (q₃ q₄ q₅ : ℕ) : Bool :=
  (2 * (2 * 6 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) < 3 * 7 * q₃ * q₄ * q₅) &&
  ([q₃, q₄, q₅].any fun p ↦
    p % 4 == 1 &&
    smoothListOS [2, 3, 7, q₃, q₄, q₅] (p + 1) &&
    ([3, 7, q₃, q₄, q₅].all fun x ↦
      (x == p) ||
      ([3, 7, q₃, q₄, q₅].any fun r ↦
        (r != x) &&
        ((List.range ((r - 1) / 2 + 1)).any fun d ↦
          (3 ≤ d) &&
          ((r - 1) / 2 % d == 0) &&
          decide d.Prime &&
          (powModOS x d r == 1) &&
          (if d == 3 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2)
           else if d == 5 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
           else if x == 7 && d == 7 then decide (4733 ∈ [3, 7, q₃, q₄, q₅])
           else true)))))

private theorem prime_4733_os : Nat.Prime 4733 := by norm_num

private theorem contradiction_of_branchBFiniteCheckOS_false {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 7, q₃, q₄, q₅})
    (h11 : 11 ≤ q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hq5_le : q₅ ≤ 2000)
    (hfalse : branchBFiniteCheckOS q₃ q₄ q₅ = false) : False := by
  have hab : 2 * (2 * 6 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) < 3 * 7 * q₃ * q₄ * q₅ := by
    have h := abundancy_upper_bound_os hperf
    rw [hpf, prod_five_of_lt_os (by decide) (by omega) h34 h45,
      prod_five_of_lt_os (by decide) (by omega) h34 h45] at h
    simpa only [show (3 : ℕ) - 1 = 2 by decide, show (7 : ℕ) - 1 = 6 by decide, mul_assoc] using h
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨⟨hp_mem, _, _⟩, _, _⟩ := odd_perfect_factorization_spec_os hperf P
  have hp_in_list : P.p ∈ [q₃, q₄, q₅] := by
    rw [hpf] at hp_mem
    simp only [mem_insert, mem_singleton] at hp_mem
    have hp4 := P.hp4
    rcases hp_mem with h | h | h | h | h
    · omega
    · omega
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp_le_q5 : P.p ≤ q₅ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_in_list
    rcases hp_in_list with h | h | h <;> omega
  have hp1_smooth : smoothListOS [2, 3, 7, q₃, q₄, q₅] (P.p + 1) = true := by
    refine smoothListOS_eq_true_of_primes_mem ?_ (P.p + 1) (Nat.succ_pos P.p) ?_ ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · calc
        P.p + 1 ≤ q₅ + 1 := Nat.add_le_add_right hp_le_q5 1
        _ ≤ 2001 := by omega
        _ < 2 ^ 45 := by norm_num
    · intro r hr_prime hr_dvd
      rcases eq_or_ne r 2 with rfl | hr_ne2
      · exact List.mem_cons_self
      · have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
        obtain ⟨hr_mem, _⟩ := euler_succ_mem_os hperf P hr_prime hr_odd hr_dvd
        rw [hpf] at hr_mem
        simp only [mem_insert, mem_singleton] at hr_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hr_mem with rfl | rfl | rfl | rfl | rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; right; right; left; rfl
        · right; right; right; right; right; rfl
  have hx_all : ([3, 7, q₃, q₄, q₅].all fun x ↦
      (x == P.p) ||
      ([3, 7, q₃, q₄, q₅].any fun r ↦
        (r != x) &&
        ((List.range ((r - 1) / 2 + 1)).any fun d ↦
          (3 ≤ d) &&
          ((r - 1) / 2 % d == 0) &&
          decide d.Prime &&
          (powModOS x d r == 1) &&
          (if d == 3 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2)
           else if d == 5 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
           else if x == 7 && d == 7 then decide (4733 ∈ [3, 7, q₃, q₄, q₅])
           else true)))) = true := by
    rw [List.all_eq_true]
    intro x hx_in
    by_cases hxp : x = P.p
    · simp only [Bool.or_eq_true, beq_iff_eq, hxp, true_or]
    · simp only [Bool.or_eq_true, beq_iff_eq]
      right
      have hx_mem : x ∈ n.primeFactors := by
        rw [hpf]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in
        simp only [mem_insert, mem_singleton]
        exact hx_in
      have hx_le_q5 : x ≤ q₅ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in
        rcases hx_in with rfl | rfl | rfl | rfl | rfl <;> omega
      have hx_le_2000 : x ≤ 2000 := le_trans hx_le_q5 hq5_le
      obtain ⟨hx_prime, hx_odd, _⟩ := odd_prime_mem_primeFactors_os hodd hx_mem
      obtain ⟨d, r, hd_prime, hd_odd, _, hr_mem, hr_ne_x, h2d_dvd, hpow_mod, hσ_dvd⟩ :=
        non_euler_has_killer_successor_os hodd hperf P hx_mem hxp
      have hr_in : r ∈ [3, 7, q₃, q₄, q₅] := by
        rw [hpf] at hr_mem
        simp only [mem_insert, mem_singleton] at hr_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hr_mem
      have hr3 : 3 ≤ r := (odd_prime_mem_primeFactors_os hodd hr_mem).2.2
      have h2d_le : 2 * d ≤ r - 1 := Nat.le_of_dvd (by omega) h2d_dvd
      have hr_le_2000 : r ≤ 2000 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_in
        rcases hr_in with rfl | rfl | rfl | rfl | rfl <;> omega
      rw [List.any_eq_true]
      refine ⟨r, hr_in, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range,
        decide_eq_true_eq, beq_iff_eq]
      refine ⟨hr_ne_x, d, ?_, ?_⟩
      · omega
      · have hd3 : 3 ≤ d := by
          have := hd_prime.two_le; have := Nat.odd_iff.mp hd_odd; omega
        have hd_lt : d < 2 ^ 32 := by
          have hpow32 : 2000 < 2 ^ 32 := by norm_num
          omega
        have hdiv2 : (r - 1) / 2 % d = 0 := by
          rcases h2d_dvd with ⟨k, hk⟩
          have h1 : (r - 1) / 2 = d * k := by
            rw [hk, mul_assoc, Nat.mul_div_right _ (by decide)]
          rw [h1, Nat.mul_mod_right]
        have hpow_os : powModOS x d r = 1 := by rw [powModOS_eq hd_lt]; exact hpow_mod
        refine ⟨⟨⟨⟨hd3, hdiv2⟩, hd_prime⟩, hpow_os⟩, ?_⟩
        split_ifs with hd3_eq hd5_eq hx7d7
        · have hd_eq : d = 3 := by simpa only [beq_iff_eq] using hd3_eq
          subst hd_eq
          have hσ2 : σ 1 (x ^ 2) = 1 + x + x ^ 2 := by
            rw [sigma_one_prime_pow hx_prime, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_one, pow_zero, pow_one]
          refine smoothListOS_eq_true_of_primes_mem ?_ (1 + x + x ^ 2) (by omega) ?_ ?_
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
          · have h2 : x ^ 2 ≤ 2000 ^ 2 := Nat.pow_le_pow_left hx_le_2000 2
            calc
              1 + x + x ^ 2 ≤ 1 + 2000 + 2000 ^ 2 := by omega
              _ < 2 ^ 45 := by norm_num
          · intro t ht_prime ht_dvd
            have ht_ne2 : t ≠ 2 := by
              intro h2
              rw [h2] at ht_dvd
              have hx_m2 : x % 2 = 1 := Nat.odd_iff.mp hx_odd
              have hmod2 : (1 + x + x ^ 2) % 2 = 1 := by
                rw [Nat.add_mod, Nat.add_mod 1 x, hx_m2, sq, Nat.mul_mod, hx_m2]
              omega
            have ht_odd : Odd t := ht_prime.odd_of_ne_two ht_ne2
            have ht_σ : t ∣ σ 1 (x ^ (3 - 1)) := by
              simpa only [show (3 : ℕ) - 1 = 2 by decide, hσ2] using ht_dvd
            obtain ⟨ht_mem, _⟩ :=
              sigma_even_exp_factors_in_n_os hperf hx_mem hσ_dvd ht_prime ht_odd ht_σ
            rw [hpf] at ht_mem
            simp only [mem_insert, mem_singleton] at ht_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact ht_mem
        · have hd_eq : d = 5 := by simpa only [beq_iff_eq] using hd5_eq
          subst hd_eq
          have hσ4 : σ 1 (x ^ 4) = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
            rw [sigma_one_prime_pow hx_prime, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
              pow_one]
          refine smoothListOS_eq_true_of_primes_mem ?_ (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
            (by omega) ?_ ?_
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
          · have h2 : x ^ 2 ≤ 2000 ^ 2 := Nat.pow_le_pow_left hx_le_2000 2
            have h3 : x ^ 3 ≤ 2000 ^ 3 := Nat.pow_le_pow_left hx_le_2000 3
            have h4 : x ^ 4 ≤ 2000 ^ 4 := Nat.pow_le_pow_left hx_le_2000 4
            calc
              1 + x + x ^ 2 + x ^ 3 + x ^ 4
                ≤ 1 + 2000 + 2000 ^ 2 + 2000 ^ 3 + 2000 ^ 4 := by omega
              _ < 2 ^ 45 := by norm_num
          · intro t ht_prime ht_dvd
            have ht_ne2 : t ≠ 2 := by
              intro h2
              rw [h2] at ht_dvd
              have hx_m2 : x % 2 = 1 := Nat.odd_iff.mp hx_odd
              have h2p : x ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hx_m2]
              have h3p : x ^ 3 % 2 = 1 := by rw [pow_succ, Nat.mul_mod, h2p, hx_m2]
              have h4p : x ^ 4 % 2 = 1 := by rw [pow_succ, Nat.mul_mod, h3p, hx_m2]
              have hmod2 : (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 2 = 1 := by
                rw [Nat.add_mod (1 + x + x ^ 2 + x ^ 3), h4p, Nat.add_mod (1 + x + x ^ 2), h3p,
                  Nat.add_mod (1 + x), h2p, Nat.add_mod 1 x, hx_m2]
              omega
            have ht_odd : Odd t := ht_prime.odd_of_ne_two ht_ne2
            have ht_σ : t ∣ σ 1 (x ^ (5 - 1)) := by
              simpa only [show (5 : ℕ) - 1 = 4 by decide, hσ4] using ht_dvd
            obtain ⟨ht_mem, _⟩ :=
              sigma_even_exp_factors_in_n_os hperf hx_mem hσ_dvd ht_prime ht_odd ht_σ
            rw [hpf] at ht_mem
            simp only [mem_insert, mem_singleton] at ht_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact ht_mem
        · obtain ⟨rfl, rfl⟩ := hx7d7
          have hσ6 : σ 1 (7 ^ 6) = 29 * 4733 := by
            rw [sigma_one_prime_pow (by decide : Nat.Prime 7), Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
            norm_num
          have h4733_dvd : 4733 ∣ σ 1 (7 ^ (7 - 1)) := by
            rw [show (7 : ℕ) - 1 = 6 by decide, hσ6]
            exact ⟨29, by ring⟩
          obtain ⟨h4733_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hx_mem hσ_dvd
            prime_4733_os (by decide) h4733_dvd
          rw [hpf] at h4733_mem
          simp only [mem_insert, mem_singleton] at h4733_mem
          refine decide_eq_true ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact h4733_mem
        · rfl
  have htrue : branchBFiniteCheckOS q₃ q₄ q₅ = true := by
    unfold branchBFiniteCheckOS
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    refine ⟨hab, P.p, hp_in_list, ⟨⟨by simpa only [beq_iff_eq] using P.hp4, hp1_smooth⟩, ?_⟩⟩
    simpa only [Bool.and_eq_true, beq_iff_eq] using hx_all
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

private theorem not_five_primes_three_seven_nineteen_os {n q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h5 : ¬ (5 ∣ n))
    (hpf : n.primeFactors = {3, 7, 19, q₄, q₅})
    (h34 : 19 < q₄) (h45 : q₄ < q₅) : False := by
  have hq_info : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    obtain ⟨hp, hod, _⟩ := odd_prime_mem_primeFactors_os hodd hq
    exact ⟨hp, hod⟩
  have hmem₄ : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₅ : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have hp4 : q₄.Prime := (hq_info q₄ hmem₄).1
  have hp5 : q₅.Prime := (hq_info q₅ hmem₅).1
  have hq4_eq : q₄ = 23 := by
    by_contra hne
    have hq4_ge29 : 29 ≤ q₄ := by
      have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2
      have hne21 : q₄ ≠ 21 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      have hne25 : q₄ ≠ 25 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      have hne27 : q₄ ≠ 27 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      omega
    have hq5_ge31 : 31 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
      omega
    exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, hq4_ge29⟩ ⟨by decide, hq5_ge31⟩ (by decide)
  subst hq4_eq
  have hq5_eq : q₅ = 29 := by
    by_contra hne
    have hq5_ge31 : 31 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
      have hne25 : q₅ ≠ 25 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      have hne27 : q₅ ≠ 27 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, le_rfl⟩ ⟨by decide, hq5_ge31⟩ (by decide)
  subst hq5_eq
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨⟨hp_mem, _, _⟩, _, _⟩ := odd_perfect_factorization_spec_os hperf P
  rw [hpf] at hp_mem
  simp only [mem_insert, mem_singleton] at hp_mem
  have hp_eq29 : P.p = 29 := by
    have := P.hp4
    rcases hp_mem with h | h | h | h | h <;> omega
  obtain ⟨h5_mem, _⟩ := euler_succ_mem_os hperf P (by decide : Nat.Prime 5) (by decide)
    (by rw [hp_eq29]; decide)
  exact h5 (Nat.dvd_of_mem_primeFactors h5_mem)

private theorem not_five_primes_three_seven_seventeen_os {n q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 7, 17, q₄, q₅})
    (h34 : 17 < q₄) (h45 : q₄ < q₅) : False := by
  have hq_info : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    obtain ⟨hp, hod, _⟩ := odd_prime_mem_primeFactors_os hodd hq
    exact ⟨hp, hod⟩
  have hmem₄ : q₄ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₅ : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have hp4 : q₄.Prime := (hq_info q₄ hmem₄).1
  have hp5 : q₅.Prime := (hq_info q₅ hmem₅).1
  have hq4_le23 : q₄ ≤ 23 := by
    by_contra hgt
    have hq4_ge29 : 29 ≤ q₄ := by
      have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2
      have hne25 : q₄ ≠ 25 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      have hne27 : q₄ ≠ 27 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      omega
    have hq5_ge31 : 31 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
      omega
    exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, hq4_ge29⟩ ⟨by decide, hq5_ge31⟩ (by decide)
  have hq4_cases : q₄ = 19 ∨ q₄ = 23 := by
    have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2
    have hne21 : q₄ ≠ 21 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    omega
  rcases hq4_cases with rfl | rfl
  · have hq5_le58 : q₅ ≤ 58 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 59 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 23 58).filter Nat.Prime,
        branchBFiniteCheckOS 17 19 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega, hq5_le58⟩, hp5⟩))
  · have hq5_le36 : q₅ ≤ 36 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 37 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 29 36).filter Nat.Prime,
        branchBFiniteCheckOS 17 23 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        have hne25 : q₅ ≠ 25 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        have hne27 : q₅ ≠ 27 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega, hq5_le36⟩, hp5⟩))

private theorem prod_three_of_lt_os {q₁ q₂ q₃ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃} : Finset ℕ), f q = f q₁ * f q₂ * f q₃ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

private theorem prod_four_of_lt_os {q₁ q₂ q₃ q₄ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ), f q = f q₁ * f q₂ * f q₃ * f q₄ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

private theorem sigma_one_pow_one_os {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 1) = 1 + q := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

private theorem sigma_one_pow_two_os {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

private theorem sigma_one_pow_four_os {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

private theorem sigma_one_pow_six_os {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 6) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

private theorem abundancy_lower_bound_four_os {n a b c d la lb lc ld : ℕ}
    (hperf : Nat.Perfect n)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
    (hc : c ∈ n.primeFactors) (hd : d ∈ n.primeFactors)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hla : la ≤ n.factorization a) (hlb : lb ≤ n.factorization b)
    (hlc : lc ≤ n.factorization c) (hld : ld ≤ n.factorization d)
    (hgt : 2 * (a ^ la * b ^ lb * c ^ lc * d ^ ld) <
      σ 1 (a ^ la) * σ 1 (b ^ lb) * σ 1 (c ^ lc) * σ 1 (d ^ ld)) : False := by
  let L : ℕ → ℕ := fun q ↦ if q = a then la else if q = b then lb else if q = c then lc else ld
  have hLa : L a = la := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLb : L b = lb := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLc : L c = lc := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLd : L d = ld := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hT : ({a, b, c, d} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hL : ∀ q ∈ ({a, b, c, d} : Finset ℕ), L q ≤ n.factorization q := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rwa [hLa]
    · rwa [hLb]
    · rwa [hLc]
    · rwa [hLd]
  have hle := abundancy_lower_bound_subset_os hperf hT L hL
  rw [prod_four_of_lt_os hab hbc hcd, prod_four_of_lt_os hab hbc hcd, hLa, hLb, hLc, hLd] at hle
  omega

private def isPrime23OS (d : ℕ) : Bool :=
  1 < d && ([2, 3, 5, 7, 11, 13, 17, 19, 23].all fun t ↦ d == t || d % t != 0)

private theorem isPrime23OS_of_prime {d : ℕ} (hd : d.Prime) : isPrime23OS d = true := by
  unfold isPrime23OS
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨hd.one_lt, fun t ht ↦ ?_⟩
  by_cases hdt : d = t
  · left; exact hdt
  · right
    intro hmod
    have ht_prime : t.Prime := by
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hdt ((Nat.prime_dvd_prime_iff_eq ht_prime hd).mp (Nat.dvd_of_mod_eq_zero hmod)).symm

private def candidateDivsOS (m : ℕ) : List ℕ :=
  m :: (m / 2) :: (List.range 44).map (fun k ↦ 2 * k + 3)

private theorem mem_candidateDivsOS {d m : ℕ} (hd3 : 3 ≤ d) (hd_odd : Odd d) (hd_dvd : d ∣ m)
    (hm_pos : 0 < m) (hm_le : m ≤ 269) : d ∈ candidateDivsOS m := by
  rcases hd_dvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [mul_zero] at hk
    omega
  rcases eq_or_ne k 1 with rfl | hk1
  · simp only [mul_one] at hk
    subst hk
    exact List.mem_cons_self
  · rcases eq_or_ne k 2 with rfl | hk2
    · have hdiv : m / 2 = d := by
        rw [hk, mul_comm, Nat.mul_div_right _ (by decide)]
      rw [← hdiv]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have hk3 : 3 ≤ k := by omega
      have hmul : 3 * d ≤ d * k := by
        calc
          3 * d ≤ k * d := Nat.mul_le_mul_right d hk3
          _ = d * k := mul_comm k d
      have hd_le89 : d ≤ 89 := by omega
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      rw [List.mem_map]
      refine ⟨(d - 3) / 2, List.mem_range.mpr (by omega), ?_⟩
      have := Nat.odd_iff.mp hd_odd
      omega

private def branchBFastCheckOS (q₃ q₄ q₅ : ℕ) : Bool :=
  (2 * (2 * 6 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) < 3 * 7 * q₃ * q₄ * q₅) &&
  ([q₃, q₄, q₅].any fun p ↦
    p % 4 == 1 &&
    smoothListOS [2, 3, 7, q₃, q₄, q₅] (p + 1) &&
    ([3, 7, q₃, q₄, q₅].all fun x ↦
      (x == p) ||
      ([3, 7, q₃, q₄, q₅].any fun r ↦
        (r != x) &&
        ((candidateDivsOS ((r - 1) / 2)).any fun d ↦
          (3 ≤ d) &&
          ((r - 1) / 2 % d == 0) &&
          isPrime23OS d &&
          (powModFuelOS 12 x d r == 1) &&
          (if d == 3 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2)
           else if d == 5 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
           else if x == 7 && d == 7 then decide (4733 ∈ [3, 7, q₃, q₄, q₅])
           else true)))))

private def checkRangeFastOS (q₃ q₄ lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (!isPrime23OS lo || !branchBFastCheckOS q₃ q₄ lo) &&
      checkRangeFastOS q₃ q₄ (lo + 1) k

private theorem branchBFastCheckOS_false_of_checkRangeFastOS {q₃ q₄ lo : ℕ} :
    ∀ k q : ℕ, checkRangeFastOS q₃ q₄ lo k = true → lo ≤ q → q < lo + k → q.Prime →
      branchBFastCheckOS q₃ q₄ q = false
  | 0, _, _, hlo, hlt, _ => by omega
  | k + 1, q, hchk, hlo, hlt, hqp => by
    simp only [checkRangeFastOS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · have hp23 := isPrime23OS_of_prime hqp
      rcases hchk.1 with hnotp | hbf
      · rw [hp23] at hnotp
        contradiction
      · exact hbf
    · exact branchBFastCheckOS_false_of_checkRangeFastOS k q hchk.2 (by omega) (by omega) hqp

private theorem contradiction_of_branchBFastCheckOS_false {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 7, q₃, q₄, q₅})
    (h11 : 11 ≤ q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hq5_le : q₅ ≤ 539)
    (hfalse : branchBFastCheckOS q₃ q₄ q₅ = false) : False := by
  have hab : 2 * (2 * 6 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) < 3 * 7 * q₃ * q₄ * q₅ := by
    have h := abundancy_upper_bound_os hperf
    rw [hpf, prod_five_of_lt_os (by decide) (by omega) h34 h45,
      prod_five_of_lt_os (by decide) (by omega) h34 h45] at h
    simpa only [show (3 : ℕ) - 1 = 2 by decide, show (7 : ℕ) - 1 = 6 by decide, mul_assoc] using h
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨⟨hp_mem, _, _⟩, _, _⟩ := odd_perfect_factorization_spec_os hperf P
  have hp_in_list : P.p ∈ [q₃, q₄, q₅] := by
    rw [hpf] at hp_mem
    simp only [mem_insert, mem_singleton] at hp_mem
    have hp4 := P.hp4
    rcases hp_mem with h | h | h | h | h
    · omega
    · omega
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp_le_q5 : P.p ≤ q₅ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_in_list
    rcases hp_in_list with h | h | h <;> omega
  have hp1_smooth : smoothListOS [2, 3, 7, q₃, q₄, q₅] (P.p + 1) = true := by
    refine smoothListOS_eq_true_of_primes_mem ?_ (P.p + 1) (Nat.succ_pos P.p) ?_ ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · calc
        P.p + 1 ≤ q₅ + 1 := Nat.add_le_add_right hp_le_q5 1
        _ ≤ 540 := by omega
        _ < 2 ^ 45 := by norm_num
    · intro r hr_prime hr_dvd
      rcases eq_or_ne r 2 with rfl | hr_ne2
      · exact List.mem_cons_self
      · have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
        obtain ⟨hr_mem, _⟩ := euler_succ_mem_os hperf P hr_prime hr_odd hr_dvd
        rw [hpf] at hr_mem
        simp only [mem_insert, mem_singleton] at hr_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hr_mem with rfl | rfl | rfl | rfl | rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; right; right; left; rfl
        · right; right; right; right; right; rfl
  have hx_all : ([3, 7, q₃, q₄, q₅].all fun x ↦
      (x == P.p) ||
      ([3, 7, q₃, q₄, q₅].any fun r ↦
        (r != x) &&
        ((candidateDivsOS ((r - 1) / 2)).any fun d ↦
          (3 ≤ d) &&
          ((r - 1) / 2 % d == 0) &&
          isPrime23OS d &&
          (powModFuelOS 12 x d r == 1) &&
          (if d == 3 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2)
           else if d == 5 then smoothListOS [3, 7, q₃, q₄, q₅] (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
           else if x == 7 && d == 7 then decide (4733 ∈ [3, 7, q₃, q₄, q₅])
           else true)))) = true := by
    rw [List.all_eq_true]
    intro x hx_in
    by_cases hxp : x = P.p
    · simp only [Bool.or_eq_true, beq_iff_eq, hxp, true_or]
    · simp only [Bool.or_eq_true, beq_iff_eq]
      right
      have hx_mem : x ∈ n.primeFactors := by
        rw [hpf]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in
        simp only [mem_insert, mem_singleton]
        exact hx_in
      have hx_le_q5 : x ≤ q₅ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in
        rcases hx_in with rfl | rfl | rfl | rfl | rfl <;> omega
      have hx_le_539 : x ≤ 539 := le_trans hx_le_q5 hq5_le
      obtain ⟨hx_prime, hx_odd, _⟩ := odd_prime_mem_primeFactors_os hodd hx_mem
      obtain ⟨d, r, hd_prime, hd_odd, _, hr_mem, hr_ne_x, h2d_dvd, hpow_mod, hσ_dvd⟩ :=
        non_euler_has_killer_successor_os hodd hperf P hx_mem hxp
      have hr_in : r ∈ [3, 7, q₃, q₄, q₅] := by
        rw [hpf] at hr_mem
        simp only [mem_insert, mem_singleton] at hr_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hr_mem
      have hr3 : 3 ≤ r := (odd_prime_mem_primeFactors_os hodd hr_mem).2.2
      have hr_le_539 : r ≤ 539 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_in
        rcases hr_in with rfl | rfl | rfl | rfl | rfl <;> omega
      have hd3 : 3 ≤ d := by
        have := hd_prime.two_le; have := Nat.odd_iff.mp hd_odd; omega
      have hd_dvd_half : d ∣ (r - 1) / 2 := by
        rcases h2d_dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hk, mul_assoc, Nat.mul_div_right _ (by decide)]
      have h2d_le : 2 * d ≤ r - 1 := Nat.le_of_dvd (by omega) h2d_dvd
      have hhalf_pos : 0 < (r - 1) / 2 := by omega
      have hhalf_le : (r - 1) / 2 ≤ 269 := by omega
      have hd_in_cand : d ∈ candidateDivsOS ((r - 1) / 2) :=
        mem_candidateDivsOS hd3 hd_odd hd_dvd_half hhalf_pos hhalf_le
      have hd_le_269 : d ≤ 269 := le_trans (Nat.le_of_dvd hhalf_pos hd_dvd_half) hhalf_le
      have hd_lt_12 : d < 2 ^ 12 := by
        have : 269 < 2 ^ 12 := by norm_num
        omega
      have hdiv2 : (r - 1) / 2 % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd_half
      have hpow_os : powModFuelOS 12 x d r = 1 := by
        rw [powModFuelOS_eq 12 x d r hd_lt_12]; exact hpow_mod
      rw [List.any_eq_true]
      refine ⟨r, hr_in, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      refine ⟨hr_ne_x, d, hd_in_cand, ?_⟩
      refine ⟨⟨⟨⟨hd3, hdiv2⟩, isPrime23OS_of_prime hd_prime⟩, hpow_os⟩, ?_⟩
      split_ifs with hd3_eq hd5_eq hx7d7
      · have hd_eq : d = 3 := by simpa only [beq_iff_eq] using hd3_eq
        subst hd_eq
        have hσ2 : σ 1 (x ^ 2) = 1 + x + x ^ 2 := by
          rw [sigma_one_prime_pow hx_prime, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one, pow_zero, pow_one]
        refine smoothListOS_eq_true_of_primes_mem ?_ (1 + x + x ^ 2) (by omega) ?_ ?_
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
        · have h2 : x ^ 2 ≤ 539 ^ 2 := Nat.pow_le_pow_left hx_le_539 2
          calc
            1 + x + x ^ 2 ≤ 1 + 539 + 539 ^ 2 := by omega
            _ < 2 ^ 45 := by norm_num
        · intro t ht_prime ht_dvd
          have ht_ne2 : t ≠ 2 := by
            intro h2
            rw [h2] at ht_dvd
            have hx_m2 : x % 2 = 1 := Nat.odd_iff.mp hx_odd
            have hmod2 : (1 + x + x ^ 2) % 2 = 1 := by
              rw [Nat.add_mod, Nat.add_mod 1 x, hx_m2, sq, Nat.mul_mod, hx_m2]
            omega
          have ht_odd : Odd t := ht_prime.odd_of_ne_two ht_ne2
          have ht_σ : t ∣ σ 1 (x ^ (3 - 1)) := by
            simpa only [show (3 : ℕ) - 1 = 2 by decide, hσ2] using ht_dvd
          obtain ⟨ht_mem, _⟩ :=
            sigma_even_exp_factors_in_n_os hperf hx_mem hσ_dvd ht_prime ht_odd ht_σ
          rw [hpf] at ht_mem
          simp only [mem_insert, mem_singleton] at ht_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact ht_mem
      · have hd_eq : d = 5 := by simpa only [beq_iff_eq] using hd5_eq
        subst hd_eq
        have hσ4 : σ 1 (x ^ 4) = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
          rw [sigma_one_prime_pow hx_prime, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
        refine smoothListOS_eq_true_of_primes_mem ?_ (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
          (by omega) ?_ ?_
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
        · have h2 : x ^ 2 ≤ 539 ^ 2 := Nat.pow_le_pow_left hx_le_539 2
          have h3 : x ^ 3 ≤ 539 ^ 3 := Nat.pow_le_pow_left hx_le_539 3
          have h4 : x ^ 4 ≤ 539 ^ 4 := Nat.pow_le_pow_left hx_le_539 4
          calc
            1 + x + x ^ 2 + x ^ 3 + x ^ 4
              ≤ 1 + 539 + 539 ^ 2 + 539 ^ 3 + 539 ^ 4 := by omega
            _ < 2 ^ 45 := by norm_num
        · intro t ht_prime ht_dvd
          have ht_ne2 : t ≠ 2 := by
            intro h2
            rw [h2] at ht_dvd
            have hx_m2 : x % 2 = 1 := Nat.odd_iff.mp hx_odd
            have h2p : x ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hx_m2]
            have h3p : x ^ 3 % 2 = 1 := by rw [pow_succ, Nat.mul_mod, h2p, hx_m2]
            have h4p : x ^ 4 % 2 = 1 := by rw [pow_succ, Nat.mul_mod, h3p, hx_m2]
            have hmod2 : (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 2 = 1 := by
              rw [Nat.add_mod (1 + x + x ^ 2 + x ^ 3), h4p, Nat.add_mod (1 + x + x ^ 2), h3p,
                Nat.add_mod (1 + x), h2p, Nat.add_mod 1 x, hx_m2]
            omega
          have ht_odd : Odd t := ht_prime.odd_of_ne_two ht_ne2
          have ht_σ : t ∣ σ 1 (x ^ (5 - 1)) := by
            simpa only [show (5 : ℕ) - 1 = 4 by decide, hσ4] using ht_dvd
          obtain ⟨ht_mem, _⟩ :=
            sigma_even_exp_factors_in_n_os hperf hx_mem hσ_dvd ht_prime ht_odd ht_σ
          rw [hpf] at ht_mem
          simp only [mem_insert, mem_singleton] at ht_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact ht_mem
      · obtain ⟨rfl, rfl⟩ := hx7d7
        have hσ6 : σ 1 (7 ^ 6) = 29 * 4733 := by
          rw [sigma_one_prime_pow (by decide : Nat.Prime 7), Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          norm_num
        have h4733_dvd : 4733 ∣ σ 1 (7 ^ (7 - 1)) := by
          rw [show (7 : ℕ) - 1 = 6 by decide, hσ6]
          exact ⟨29, by ring⟩
        obtain ⟨h4733_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hx_mem hσ_dvd
          prime_4733_os (by decide) h4733_dvd
        rw [hpf] at h4733_mem
        simp only [mem_insert, mem_singleton] at h4733_mem
        refine decide_eq_true ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact h4733_mem
      · rfl
  have htrue : branchBFastCheckOS q₃ q₄ q₅ = true := by
    unfold branchBFastCheckOS
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    refine ⟨hab, P.p, hp_in_list, ⟨⟨by simpa only [beq_iff_eq] using P.hp4, hp1_smooth⟩, ?_⟩⟩
    simpa only [Bool.and_eq_true, beq_iff_eq] using hx_all
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

private theorem checkRange_13_19_a_os : checkRangeFastOS 13 19 23 158 = true := by decide
private theorem checkRange_13_19_b_os : checkRangeFastOS 13 19 181 180 = true := by decide
private theorem checkRange_13_19_c_os : checkRangeFastOS 13 19 361 67 = true := by decide
private theorem checkRange_11_13_a1_os : checkRangeFastOS 11 13 17 82 = true := by decide
private theorem checkRange_11_13_a2_os : checkRangeFastOS 11 13 99 82 = true := by decide
private theorem checkRange_11_13_b_os : checkRangeFastOS 11 13 181 180 = true := by decide
private theorem checkRange_11_13_c_os : checkRangeFastOS 11 13 361 179 = true := by decide
private theorem checkRange_11_29_a_os : checkRangeFastOS 11 29 31 150 = true := by decide
private theorem checkRange_11_29_b_os : checkRangeFastOS 11 29 181 150 = true := by decide
private theorem checkRange_11_31_a_os : checkRangeFastOS 11 31 37 77 = true := by decide
private theorem checkRange_11_31_b_os : checkRangeFastOS 11 31 114 77 = true := by decide

private theorem not_five_primes_three_seven_thirteen_os {n q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 7, 13, q₄, q₅})
    (h34 : 13 < q₄) (h45 : q₄ < q₅) : False := by
  have hq_info : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    obtain ⟨hp, hod, _⟩ := odd_prime_mem_primeFactors_os hodd hq
    exact ⟨hp, hod⟩
  have hmem₃ : (3 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have hmem₇ : (7 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₁₃ : (13 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₄ : q₄ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₅ : q₅ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have hp4 : q₄.Prime := (hq_info q₄ hmem₄).1
  have hp5 : q₅.Prime := (hq_info q₅ hmem₅).1
  have hq4_le31 : q₄ ≤ 31 := by
    by_contra hgt
    have hq4_ge37 : 37 ≤ q₄ := by
      have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2
      have hne33 : q₄ ≠ 33 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      have hne35 : q₄ ≠ 35 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      omega
    have hq5_ge41 : 41 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
      have hne39 : q₅ ≠ 39 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, hq4_ge37⟩ ⟨by decide, hq5_ge41⟩ (by decide)
  have hq4_cases : q₄ = 17 ∨ q₄ = 19 ∨ q₄ = 23 ∨ q₄ = 29 ∨ q₄ = 31 := by
    have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2
    have hne15 : q₄ ≠ 15 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne21 : q₄ ≠ 21 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne25 : q₄ ≠ 25 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne27 : q₄ ≠ 27 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    omega
  rcases hq4_cases with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨⟨_, hnp, _⟩, hnon_euler, hmod3⟩ := odd_perfect_factorization_spec_os hperf P
    obtain ⟨h3_nep, _, h3_ge2⟩ := hmod3 3 hmem₃ (by decide)
    obtain ⟨h7_nep, h7_ev, h7_ge2⟩ := hmod3 7 hmem₇ (by decide)
    have hn0 : n ≠ 0 := hperf.2.ne'
    have h3_ne4 : n.factorization 3 ≠ 4 := by
      intro he4
      have h11_dvd : 11 ∣ σ 1 (3 ^ 4) := by
        rw [sigma_one_pow_four_os (by decide : Nat.Prime 3)]
        norm_num
      have hσ_dvd : σ 1 (3 ^ 4) ∣ σ 1 (3 ^ n.factorization 3) := by rw [he4]
      obtain ⟨h11_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₃ hσ_dvd
        (by decide : Nat.Prime 11) (by decide : Odd 11) h11_dvd
      rw [hpf] at h11_mem
      simp only [mem_insert, mem_singleton] at h11_mem
      omega
    have h3_eq2_or_ge6 : n.factorization 3 = 2 ∨ 6 ≤ n.factorization 3 := by
      obtain ⟨k, hk⟩ := (hnon_euler 3 hmem₃ h3_nep).1
      omega
    rcases h3_eq2_or_ge6 with he3 | he3
    · have hne_er : (n.primeFactors.erase 3).Nonempty := ⟨7, Finset.mem_erase.mpr ⟨by decide, hmem₇⟩⟩
      have hab := abundancy_upper_bound_exact_one_os hperf hmem₃ hne_er
      have her : n.primeFactors.erase 3 = {7, 13, 17, q₅} := by
        rw [hpf, Finset.erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
      rw [her, prod_four_of_lt_os (by decide) (by decide) h45,
        prod_four_of_lt_os (by decide) (by decide) h45, he3,
        sigma_one_pow_two_os (by decide : Nat.Prime 3)] at hab
      have hq5_le33 : q₅ ≤ 33 := by
        norm_num at hab
        omega
      have hcheck : ∀ q ∈ (Finset.Icc 19 33).filter Nat.Prime,
          branchBFiniteCheckOS 13 17 q = false := by decide
      exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
          omega, hq5_le33⟩, hp5⟩))
    · have h7_eq2_or_ge4 : n.factorization 7 = 2 ∨ 4 ≤ n.factorization 7 := by
        obtain ⟨k, hk⟩ := h7_ev
        omega
      rcases h7_eq2_or_ge4 with he7 | he7
      · have h19_dvd : 19 ∣ σ 1 (7 ^ 2) := by
          rw [sigma_one_pow_two_os (by decide : Nat.Prime 7)]
          norm_num
        have hσ_dvd : σ 1 (7 ^ 2) ∣ σ 1 (7 ^ n.factorization 7) := by rw [he7]
        obtain ⟨h19_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₇ hσ_dvd
          (by decide : Nat.Prime 19) (by decide : Odd 19) h19_dvd
        rw [hpf] at h19_mem
        simp only [mem_insert, mem_singleton] at h19_mem
        have hq5_19 : q₅ = 19 := by omega
        subst hq5_19
        exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
          (by decide) (by decide : branchBFiniteCheckOS 13 17 19 = false)
      · by_cases h13p : (13 : ℕ) = P.p
        · have he13 : 1 ≤ n.factorization 13 :=
            ((Nat.prime_of_mem_primeFactors hmem₁₃).dvd_iff_one_le_factorization hn0).mp
              (Nat.dvd_of_mem_primeFactors hmem₁₃)
          have he17 : 2 ≤ n.factorization 17 := (hnon_euler 17 hmem₄ (by omega)).2
          have hgt : 2 * (3 ^ 6 * 7 ^ 4 * 13 ^ 1 * 17 ^ 2) <
              σ 1 (3 ^ 6) * σ 1 (7 ^ 4) * σ 1 (13 ^ 1) * σ 1 (17 ^ 2) := by
            rw [sigma_one_pow_six_os (by decide), sigma_one_pow_four_os (by decide),
              sigma_one_pow_one_os (by decide), sigma_one_pow_two_os (by decide)]
            norm_num
          exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₃ hmem₄
            (by decide) (by decide) h34 he3 he7 he13 he17 hgt
        · have he13 : 2 ≤ n.factorization 13 := (hnon_euler 13 hmem₁₃ h13p).2
          have he17 : 1 ≤ n.factorization 17 :=
            ((Nat.prime_of_mem_primeFactors hmem₄).dvd_iff_one_le_factorization hn0).mp
              (Nat.dvd_of_mem_primeFactors hmem₄)
          have hgt : 2 * (3 ^ 6 * 7 ^ 4 * 13 ^ 2 * 17 ^ 1) <
              σ 1 (3 ^ 6) * σ 1 (7 ^ 4) * σ 1 (13 ^ 2) * σ 1 (17 ^ 1) := by
            rw [sigma_one_pow_six_os (by decide), sigma_one_pow_four_os (by decide),
              sigma_one_pow_two_os (by decide), sigma_one_pow_one_os (by decide)]
            norm_num
          exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₃ hmem₄
            (by decide) (by decide) h34 he3 he7 he13 he17 hgt
  · obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨⟨_, hnp, _⟩, hnon_euler, hmod3⟩ := odd_perfect_factorization_spec_os hperf P
    obtain ⟨h3_nep, _, _⟩ := hmod3 3 hmem₃ (by decide)
    obtain ⟨h7_nep, h7_ev, h7_ge2⟩ := hmod3 7 hmem₇ (by decide)
    obtain ⟨_, h19_ev, h19_ge2⟩ := hmod3 19 hmem₄ (by decide)
    have hn0 : n ≠ 0 := hperf.2.ne'
    have h3_ne4 : n.factorization 3 ≠ 4 := by
      intro he4
      have h11_dvd : 11 ∣ σ 1 (3 ^ 4) := by
        rw [sigma_one_pow_four_os (by decide : Nat.Prime 3)]
        norm_num
      have hσ_dvd : σ 1 (3 ^ 4) ∣ σ 1 (3 ^ n.factorization 3) := by rw [he4]
      obtain ⟨h11_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₃ hσ_dvd
        (by decide : Nat.Prime 11) (by decide : Odd 11) h11_dvd
      rw [hpf] at h11_mem
      simp only [mem_insert, mem_singleton] at h11_mem
      omega
    have h3_eq2_or_ge6 : n.factorization 3 = 2 ∨ 6 ≤ n.factorization 3 := by
      obtain ⟨k, hk⟩ := (hnon_euler 3 hmem₃ h3_nep).1
      omega
    rcases h3_eq2_or_ge6 with he3 | he3
    · have hne_er : (n.primeFactors.erase 3).Nonempty := ⟨7, Finset.mem_erase.mpr ⟨by decide, hmem₇⟩⟩
      have hab := abundancy_upper_bound_exact_one_os hperf hmem₃ hne_er
      have her : n.primeFactors.erase 3 = {7, 13, 19, q₅} := by
        rw [hpf, Finset.erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
      rw [her, prod_four_of_lt_os (by decide) (by decide) h45,
        prod_four_of_lt_os (by decide) (by decide) h45, he3,
        sigma_one_pow_two_os (by decide : Nat.Prime 3)] at hab
      have hq5_le27 : q₅ ≤ 27 := by
        norm_num at hab
        omega
      have hcheck : ∀ q ∈ (Finset.Icc 23 27).filter Nat.Prime,
          branchBFiniteCheckOS 13 19 q = false := by decide
      exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
          have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
          omega, hq5_le27⟩, hp5⟩))
    · have h7_eq2_or_ge4 : n.factorization 7 = 2 ∨ 4 ≤ n.factorization 7 := by
        obtain ⟨k, hk⟩ := h7_ev
        omega
      rcases h7_eq2_or_ge4 with he7 | he7
      · have hne_er : (n.primeFactors.erase 7).Nonempty :=
          ⟨3, Finset.mem_erase.mpr ⟨by decide, hmem₃⟩⟩
        have hab := abundancy_upper_bound_exact_one_os hperf hmem₇ hne_er
        have her : n.primeFactors.erase 7 = {3, 13, 19, q₅} := by
          rw [hpf]
          ext x
          simp only [mem_erase, mem_insert, mem_singleton]
          omega
        rw [her, prod_four_of_lt_os (by decide) (by decide) h45,
          prod_four_of_lt_os (by decide) (by decide) h45, he7,
          sigma_one_pow_two_os (by decide : Nat.Prime 7)] at hab
        have hq5_le427 : q₅ ≤ 427 := by
          norm_num at hab
          omega
        have hq5_ge23 : 23 ≤ q₅ := by
          have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
          have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
          omega
        have hsplit : q₅ ≤ 180 ∨ (181 ≤ q₅ ∧ q₅ ≤ 360) ∨ (361 ≤ q₅ ∧ q₅ ≤ 427) := by omega
        rcases hsplit with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
        · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
            (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 158 q₅
              checkRange_13_19_a_os hq5_ge23 (by omega) hp5)
        · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
            (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 180 q₅
              checkRange_13_19_b_os h2a (by omega) hp5)
        · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
            (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 67 q₅
              checkRange_13_19_c_os h3a (by omega) hp5)
      · have h13_ge1 : 1 ≤ n.factorization 13 :=
          ((Nat.prime_of_mem_primeFactors hmem₁₃).dvd_iff_one_le_factorization hn0).mp
            (Nat.dvd_of_mem_primeFactors hmem₁₃)
        have h13_ne3 : n.factorization 13 ≠ 3 := by
          intro he3'
          by_cases h13p : (13 : ℕ) = P.p
          · rw [h13p, hnp] at he3'
            have := P.hα4
            omega
          · obtain ⟨k, hk⟩ := (hnon_euler 13 hmem₁₃ h13p).1
            omega
        have h13_cases : n.factorization 13 = 1 ∨ n.factorization 13 = 2 ∨ 4 ≤ n.factorization 13 := by
          omega
        rcases h13_cases with he13 | he13 | he13
        · have hne_er : (n.primeFactors.erase 13).Nonempty :=
            ⟨3, Finset.mem_erase.mpr ⟨by decide, hmem₃⟩⟩
          have hab := abundancy_upper_bound_exact_one_os hperf hmem₁₃ hne_er
          have her : n.primeFactors.erase 13 = {3, 7, 19, q₅} := by
            rw [hpf]
            ext x
            simp only [mem_erase, mem_insert, mem_singleton]
            omega
          rw [her, prod_four_of_lt_os (by decide) (by decide) h45,
            prod_four_of_lt_os (by decide) (by decide) h45, he13,
            sigma_one_pow_one_os (by decide : Nat.Prime 13)] at hab
          have hq5_le187 : q₅ ≤ 187 := by
            norm_num at hab
            omega
          have hq5_ge23 : 23 ≤ q₅ := by
            have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
            have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
            omega
          have hsplit : q₅ ≤ 180 ∨ (181 ≤ q₅ ∧ q₅ ≤ 187) := by omega
          rcases hsplit with h1 | ⟨h2a, h2b⟩
          · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
              (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 158 q₅
                checkRange_13_19_a_os hq5_ge23 (by omega) hp5)
          · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
              (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 180 q₅
                checkRange_13_19_b_os h2a (by omega) hp5)
        · have h61_dvd : 61 ∣ σ 1 (13 ^ 2) := by
            rw [sigma_one_pow_two_os (by decide : Nat.Prime 13)]
            norm_num
          have hσ_dvd : σ 1 (13 ^ 2) ∣ σ 1 (13 ^ n.factorization 13) := by rw [he13]
          obtain ⟨h61_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₁₃ hσ_dvd
            (by decide : Nat.Prime 61) (by decide : Odd 61) h61_dvd
          rw [hpf] at h61_mem
          simp only [mem_insert, mem_singleton] at h61_mem
          have hq5_61 : q₅ = 61 := by omega
          subst hq5_61
          exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
            (by decide) (by decide : branchBFiniteCheckOS 13 19 61 = false)
        · have h19_eq2_or_ge4 : n.factorization 19 = 2 ∨ 4 ≤ n.factorization 19 := by
            obtain ⟨k, hk⟩ := h19_ev
            omega
          rcases h19_eq2_or_ge4 with he19 | he19
          · have h127_dvd : 127 ∣ σ 1 (19 ^ 2) := by
              rw [sigma_one_pow_two_os (by decide : Nat.Prime 19)]
              norm_num
            have hσ_dvd : σ 1 (19 ^ 2) ∣ σ 1 (19 ^ n.factorization 19) := by rw [he19]
            obtain ⟨h127_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₄ hσ_dvd
              (by decide : Nat.Prime 127) (by decide : Odd 127) h127_dvd
            rw [hpf] at h127_mem
            simp only [mem_insert, mem_singleton] at h127_mem
            have hq5_127 : q₅ = 127 := by omega
            subst hq5_127
            exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
              (by decide) (by decide : branchBFiniteCheckOS 13 19 127 = false)
          · have hgt : 2 * (3 ^ 6 * 7 ^ 4 * 13 ^ 4 * 19 ^ 4) <
                σ 1 (3 ^ 6) * σ 1 (7 ^ 4) * σ 1 (13 ^ 4) * σ 1 (19 ^ 4) := by
              rw [sigma_one_pow_six_os (by decide), sigma_one_pow_four_os (by decide),
                sigma_one_pow_four_os (by decide), sigma_one_pow_four_os (by decide)]
              norm_num
            exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₃ hmem₄
              (by decide) (by decide) h34 he3 he7 he13 he19 hgt
  · have hq5_le112 : q₅ ≤ 112 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 113 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 29 112).filter Nat.Prime,
        branchBFiniteCheckOS 13 23 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        have hne25 : q₅ ≠ 25 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        have hne27 : q₅ ≠ 27 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega, hq5_le112⟩, hp5⟩))
  · have hq5_le58 : q₅ ≤ 58 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 59 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 31 58).filter Nat.Prime,
        branchBFiniteCheckOS 13 29 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        omega, hq5_le58⟩, hp5⟩))
  · have hq5_le52 : q₅ ≤ 52 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 53 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 37 52).filter Nat.Prime,
        branchBFiniteCheckOS 13 31 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        have hne33 : q₅ ≠ 33 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        have hne35 : q₅ ≠ 35 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega, hq5_le52⟩, hp5⟩))

private theorem not_five_primes_three_seven_eleven_os {n q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 7, 11, q₄, q₅})
    (h34 : 11 < q₄) (h45 : q₄ < q₅) : False := by
  have hq_info : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    obtain ⟨hp, hod, _⟩ := odd_prime_mem_primeFactors_os hodd hq
    exact ⟨hp, hod⟩
  have hmem₃ : (3 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have hmem₇ : (7 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₁₁ : (11 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₄ : q₄ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₅ : q₅ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have hp4 : q₄.Prime := (hq_info q₄ hmem₄).1
  have hp5 : q₅.Prime := (hq_info q₅ hmem₅).1
  have hq4_le47 : q₄ ≤ 47 := by
    by_contra hgt
    have hq4_ge53 : 53 ≤ q₄ := by
      have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2
      have hne49 : q₄ ≠ 49 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      have hne51 : q₄ ≠ 51 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
      omega
    have hq5_ge59 : 59 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
      have hne55 : q₅ ≠ 55 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      have hne57 : q₅ ≠ 57 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
      ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, hq4_ge53⟩ ⟨by decide, hq5_ge59⟩ (by decide)
  have hq4_cases : q₄ = 13 ∨ q₄ = 17 ∨ q₄ = 19 ∨ q₄ = 23 ∨ q₄ = 29 ∨
      q₄ = 31 ∨ q₄ = 37 ∨ q₄ = 41 ∨ q₄ = 43 ∨ q₄ = 47 := by
    have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2
    have hne15 : q₄ ≠ 15 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne21 : q₄ ≠ 21 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne25 : q₄ ≠ 25 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne27 : q₄ ≠ 27 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne33 : q₄ ≠ 33 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne35 : q₄ ≠ 35 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne39 : q₄ ≠ 39 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hne45 : q₄ ≠ 45 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    omega
  rcases hq4_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨⟨_, hnp, _⟩, hnon_euler, hmod3⟩ := odd_perfect_factorization_spec_os hperf P
    obtain ⟨_, h3_ev, _⟩ := hmod3 3 hmem₃ (by decide)
    obtain ⟨_, h7_ev, h7_ge2⟩ := hmod3 7 hmem₇ (by decide)
    obtain ⟨_, h11_ev, h11_ge2⟩ := hmod3 11 hmem₁₁ (by decide)
    have hn0 : n ≠ 0 := hperf.2.ne'
    have h3_eq2_or_ge4 : n.factorization 3 = 2 ∨ 4 ≤ n.factorization 3 := by
      obtain ⟨k, hk⟩ := h3_ev
      have h3_ge2 := (hmod3 3 hmem₃ (by decide)).2.2
      omega
    rcases h3_eq2_or_ge4 with he3 | he3
    · have h7_eq2_or_ge4 : n.factorization 7 = 2 ∨ 4 ≤ n.factorization 7 := by
        obtain ⟨k, hk⟩ := h7_ev
        omega
      rcases h7_eq2_or_ge4 with he7 | he7
      · have h19_dvd : 19 ∣ σ 1 (7 ^ 2) := by
          rw [sigma_one_pow_two_os (by decide : Nat.Prime 7)]
          norm_num
        have hσ_dvd : σ 1 (7 ^ 2) ∣ σ 1 (7 ^ n.factorization 7) := by rw [he7]
        obtain ⟨h19_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₇ hσ_dvd
          (by decide : Nat.Prime 19) (by decide : Odd 19) h19_dvd
        rw [hpf] at h19_mem
        simp only [mem_insert, mem_singleton] at h19_mem
        have hq5_19 : q₅ = 19 := by omega
        subst hq5_19
        exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
          (by decide) (by decide : branchBFiniteCheckOS 11 13 19 = false)
      · have h11_eq2_or_ge4 : n.factorization 11 = 2 ∨ 4 ≤ n.factorization 11 := by
          obtain ⟨k, hk⟩ := h11_ev
          omega
        rcases h11_eq2_or_ge4 with he11 | he11
        · have h19_dvd : 19 ∣ σ 1 (11 ^ 2) := by
            rw [sigma_one_pow_two_os (by decide : Nat.Prime 11)]
            norm_num
          have hσ_dvd : σ 1 (11 ^ 2) ∣ σ 1 (11 ^ n.factorization 11) := by rw [he11]
          obtain ⟨h19_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₁₁ hσ_dvd
            (by decide : Nat.Prime 19) (by decide : Odd 19) h19_dvd
          rw [hpf] at h19_mem
          simp only [mem_insert, mem_singleton] at h19_mem
          have hq5_19 : q₅ = 19 := by omega
          subst hq5_19
          exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
            (by decide) (by decide : branchBFiniteCheckOS 11 13 19 = false)
        · have h13_ge1 : 1 ≤ n.factorization 13 :=
            ((Nat.prime_of_mem_primeFactors hmem₄).dvd_iff_one_le_factorization hn0).mp
              (Nat.dvd_of_mem_primeFactors hmem₄)
          have h13_ne3 : n.factorization 13 ≠ 3 := by
            intro he3'
            by_cases h13p : (13 : ℕ) = P.p
            · rw [h13p, hnp] at he3'
              have := P.hα4
              omega
            · obtain ⟨k, hk⟩ := (hnon_euler 13 hmem₄ h13p).1
              omega
          have h13_cases : n.factorization 13 = 1 ∨ n.factorization 13 = 2 ∨
              4 ≤ n.factorization 13 := by omega
          rcases h13_cases with he13 | he13 | he13
          · have hne_er : ((n.primeFactors.erase 3).erase 13).Nonempty :=
              ⟨7, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hmem₇⟩⟩⟩
            have hab := abundancy_upper_bound_exact_two_os hperf hmem₃ hmem₄ (by decide) hne_er
            have her : (n.primeFactors.erase 3).erase 13 = {7, 11, q₅} := by
              rw [hpf]
              ext x
              simp only [mem_erase, mem_insert, mem_singleton]
              omega
            rw [her, prod_three_of_lt_os (by decide) (by omega),
              prod_three_of_lt_os (by decide) (by omega), he3, he13,
              sigma_one_pow_two_os (by decide : Nat.Prime 3),
              sigma_one_pow_one_os (by decide : Nat.Prime 13)] at hab
            have hq5_le539 : q₅ ≤ 539 := by
              norm_num at hab
              omega
            have hq5_ge17 : 17 ≤ q₅ := by
              have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
              have hne15 : q₅ ≠ 15 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
              omega
            have hsplit : q₅ ≤ 98 ∨ (99 ≤ q₅ ∧ q₅ ≤ 180) ∨ (181 ≤ q₅ ∧ q₅ ≤ 360) ∨
                (361 ≤ q₅ ∧ q₅ ≤ 539) := by omega
            rcases hsplit with h1 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
            · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
                (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 82 q₅
                  checkRange_11_13_a1_os hq5_ge17 (by omega) hp5)
            · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
                (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 82 q₅
                  checkRange_11_13_a2_os h1a (by omega) hp5)
            · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
                (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 180 q₅
                  checkRange_11_13_b_os h2a (by omega) hp5)
            · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
                (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 179 q₅
                  checkRange_11_13_c_os h3a (by omega) hp5)
          · have h61_dvd : 61 ∣ σ 1 (13 ^ 2) := by
              rw [sigma_one_pow_two_os (by decide : Nat.Prime 13)]
              norm_num
            have hσ_dvd : σ 1 (13 ^ 2) ∣ σ 1 (13 ^ n.factorization 13) := by rw [he13]
            obtain ⟨h61_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₄ hσ_dvd
              (by decide : Nat.Prime 61) (by decide : Odd 61) h61_dvd
            rw [hpf] at h61_mem
            simp only [mem_insert, mem_singleton] at h61_mem
            have hq5_61 : q₅ = 61 := by omega
            subst hq5_61
            exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
              (by decide) (by decide : branchBFiniteCheckOS 11 13 61 = false)
          · have hgt : 2 * (3 ^ 2 * 7 ^ 4 * 11 ^ 4 * 13 ^ 4) <
                σ 1 (3 ^ 2) * σ 1 (7 ^ 4) * σ 1 (11 ^ 4) * σ 1 (13 ^ 4) := by
              rw [sigma_one_pow_two_os (by decide), sigma_one_pow_four_os (by decide),
                sigma_one_pow_four_os (by decide), sigma_one_pow_four_os (by decide)]
              norm_num
            exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₁ hmem₄
              (by decide) (by decide) h34 (by omega) he7 he11 he13 hgt
    · have h13_ge1 : 1 ≤ n.factorization 13 :=
        ((Nat.prime_of_mem_primeFactors hmem₄).dvd_iff_one_le_factorization hn0).mp
          (Nat.dvd_of_mem_primeFactors hmem₄)
      have hgt : 2 * (3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 13 ^ 1) <
          σ 1 (3 ^ 4) * σ 1 (7 ^ 2) * σ 1 (11 ^ 2) * σ 1 (13 ^ 1) := by
        rw [sigma_one_pow_four_os (by decide), sigma_one_pow_two_os (by decide),
          sigma_one_pow_two_os (by decide), sigma_one_pow_one_os (by decide)]
        norm_num
      exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₁ hmem₄
        (by decide) (by decide) h34 he3 h7_ge2 h11_ge2 h13_ge1 hgt
  · obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨_, _, hmod3⟩ := odd_perfect_factorization_spec_os hperf P
    obtain ⟨_, h3_ev, h3_ge2⟩ := hmod3 3 hmem₃ (by decide)
    obtain ⟨_, _, h7_ge2⟩ := hmod3 7 hmem₇ (by decide)
    obtain ⟨_, _, h11_ge2⟩ := hmod3 11 hmem₁₁ (by decide)
    have hn0 : n ≠ 0 := hperf.2.ne'
    have h3_eq2_or_ge4 : n.factorization 3 = 2 ∨ 4 ≤ n.factorization 3 := by
      obtain ⟨k, hk⟩ := h3_ev
      omega
    rcases h3_eq2_or_ge4 with he3 | he3
    · have hne_er : (n.primeFactors.erase 3).Nonempty := ⟨7, Finset.mem_erase.mpr ⟨by decide, hmem₇⟩⟩
      have hab := abundancy_upper_bound_exact_one_os hperf hmem₃ hne_er
      have her : n.primeFactors.erase 3 = {7, 11, 17, q₅} := by
        rw [hpf, Finset.erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
      rw [her, prod_four_of_lt_os (by decide) (by decide) h45,
        prod_four_of_lt_os (by decide) (by decide) h45, he3,
        sigma_one_pow_two_os (by decide : Nat.Prime 3)] at hab
      have hq5_le65 : q₅ ≤ 65 := by
        norm_num at hab
        omega
      have hcheck : ∀ q ∈ (Finset.Icc 19 65).filter Nat.Prime,
          branchBFiniteCheckOS 11 17 q = false := by decide
      exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
          omega, hq5_le65⟩, hp5⟩))
    · have h17_ge1 : 1 ≤ n.factorization 17 :=
        ((Nat.prime_of_mem_primeFactors hmem₄).dvd_iff_one_le_factorization hn0).mp
          (Nat.dvd_of_mem_primeFactors hmem₄)
      have hgt : 2 * (3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 17 ^ 1) <
          σ 1 (3 ^ 4) * σ 1 (7 ^ 2) * σ 1 (11 ^ 2) * σ 1 (17 ^ 1) := by
        rw [sigma_one_pow_four_os (by decide), sigma_one_pow_two_os (by decide),
          sigma_one_pow_two_os (by decide), sigma_one_pow_one_os (by decide)]
        norm_num
      exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₁ hmem₄
        (by decide) (by decide) h34 he3 h7_ge2 h11_ge2 h17_ge1 hgt
  · obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨_, _, hmod3⟩ := odd_perfect_factorization_spec_os hperf P
    obtain ⟨_, h3_ev, h3_ge2⟩ := hmod3 3 hmem₃ (by decide)
    obtain ⟨_, _, h7_ge2⟩ := hmod3 7 hmem₇ (by decide)
    obtain ⟨_, _, h11_ge2⟩ := hmod3 11 hmem₁₁ (by decide)
    obtain ⟨_, _, h19_ge2⟩ := hmod3 19 hmem₄ (by decide)
    have h3_eq2_or_ge4 : n.factorization 3 = 2 ∨ 4 ≤ n.factorization 3 := by
      obtain ⟨k, hk⟩ := h3_ev
      omega
    rcases h3_eq2_or_ge4 with he3 | he3
    · have hne_er : (n.primeFactors.erase 3).Nonempty := ⟨7, Finset.mem_erase.mpr ⟨by decide, hmem₇⟩⟩
      have hab := abundancy_upper_bound_exact_one_os hperf hmem₃ hne_er
      have her : n.primeFactors.erase 3 = {7, 11, 19, q₅} := by
        rw [hpf, Finset.erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
      rw [her, prod_four_of_lt_os (by decide) (by decide) h45,
        prod_four_of_lt_os (by decide) (by decide) h45, he3,
        sigma_one_pow_two_os (by decide : Nat.Prime 3)] at hab
      have hq5_le46 : q₅ ≤ 46 := by
        norm_num at hab
        omega
      have hcheck : ∀ q ∈ (Finset.Icc 23 46).filter Nat.Prime,
          branchBFiniteCheckOS 11 19 q = false := by decide
      exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
          have hne21 : q₅ ≠ 21 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
          omega, hq5_le46⟩, hp5⟩))
    · have hgt : 2 * (3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2) <
          σ 1 (3 ^ 4) * σ 1 (7 ^ 2) * σ 1 (11 ^ 2) * σ 1 (19 ^ 2) := by
        rw [sigma_one_pow_four_os (by decide), sigma_one_pow_two_os (by decide),
          sigma_one_pow_two_os (by decide), sigma_one_pow_two_os (by decide)]
        norm_num
      exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₁ hmem₄
        (by decide) (by decide) h34 he3 h7_ge2 h11_ge2 h19_ge2 hgt
  · obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨_, _, hmod3⟩ := odd_perfect_factorization_spec_os hperf P
    obtain ⟨_, h3_ev, h3_ge2⟩ := hmod3 3 hmem₃ (by decide)
    obtain ⟨_, h7_ev, h7_ge2⟩ := hmod3 7 hmem₇ (by decide)
    obtain ⟨_, _, h11_ge2⟩ := hmod3 11 hmem₁₁ (by decide)
    obtain ⟨_, _, h23_ge2⟩ := hmod3 23 hmem₄ (by decide)
    have h3_eq2_or_ge4 : n.factorization 3 = 2 ∨ 4 ≤ n.factorization 3 := by
      obtain ⟨k, hk⟩ := h3_ev
      omega
    rcases h3_eq2_or_ge4 with he3 | he3
    · have hne_er : (n.primeFactors.erase 3).Nonempty := ⟨7, Finset.mem_erase.mpr ⟨by decide, hmem₇⟩⟩
      have hab := abundancy_upper_bound_exact_one_os hperf hmem₃ hne_er
      have her : n.primeFactors.erase 3 = {7, 11, 23, q₅} := by
        rw [hpf, Finset.erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
      rw [her, prod_four_of_lt_os (by decide) (by decide) h45,
        prod_four_of_lt_os (by decide) (by decide) h45, he3,
        sigma_one_pow_two_os (by decide : Nat.Prime 3)] at hab
      have hq5_le32 : q₅ ≤ 32 := by
        norm_num at hab
        omega
      have hcheck : ∀ q ∈ (Finset.Icc 29 32).filter Nat.Prime,
          branchBFiniteCheckOS 11 23 q = false := by decide
      exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
          have hne25 : q₅ ≠ 25 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
          have hne27 : q₅ ≠ 27 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
          omega, hq5_le32⟩, hp5⟩))
    · have h7_eq2_or_ge4 : n.factorization 7 = 2 ∨ 4 ≤ n.factorization 7 := by
        obtain ⟨k, hk⟩ := h7_ev
        omega
      rcases h7_eq2_or_ge4 with he7 | he7
      · have h19_dvd : 19 ∣ σ 1 (7 ^ 2) := by
          rw [sigma_one_pow_two_os (by decide : Nat.Prime 7)]
          norm_num
        have hσ_dvd : σ 1 (7 ^ 2) ∣ σ 1 (7 ^ n.factorization 7) := by rw [he7]
        obtain ⟨h19_mem, _⟩ := sigma_even_exp_factors_in_n_os hperf hmem₇ hσ_dvd
          (by decide : Nat.Prime 19) (by decide : Odd 19) h19_dvd
        rw [hpf] at h19_mem
        simp only [mem_insert, mem_singleton] at h19_mem
        omega
      · have hgt : 2 * (3 ^ 4 * 7 ^ 4 * 11 ^ 2 * 23 ^ 2) <
            σ 1 (3 ^ 4) * σ 1 (7 ^ 4) * σ 1 (11 ^ 2) * σ 1 (23 ^ 2) := by
          rw [sigma_one_pow_four_os (by decide), sigma_one_pow_four_os (by decide),
            sigma_one_pow_two_os (by decide), sigma_one_pow_two_os (by decide)]
          norm_num
        exact abundancy_lower_bound_four_os hperf hmem₃ hmem₇ hmem₁₁ hmem₄
          (by decide) (by decide) h34 he3 he7 h11_ge2 h23_ge2 hgt
  · have hq5_le330 : q₅ ≤ 330 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 331 ≤ q₅)⟩ (by decide)
    have hq5_ge31 : 31 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
      omega
    have hsplit : q₅ ≤ 180 ∨ (181 ≤ q₅ ∧ q₅ ≤ 330) := by omega
    rcases hsplit with h1 | ⟨h2a, h2b⟩
    · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 150 q₅
          checkRange_11_29_a_os hq5_ge31 (by omega) hp5)
    · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 150 q₅
          checkRange_11_29_b_os h2a (by omega) hp5)
  · have hq5_le190 : q₅ ≤ 190 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 191 ≤ q₅)⟩ (by decide)
    have hq5_ge37 : 37 ≤ q₅ := by
      have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
      have hne33 : q₅ ≠ 33 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      have hne35 : q₅ ≠ 35 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
      omega
    have hsplit : q₅ ≤ 113 ∨ (114 ≤ q₅ ∧ q₅ ≤ 190) := by omega
    rcases hsplit with h1 | ⟨h2a, h2b⟩
    · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 77 q₅
          checkRange_11_31_a_os hq5_ge37 (by omega) hp5)
    · exact contradiction_of_branchBFastCheckOS_false hodd hperf hpf (by decide) h34 h45
        (by omega) (branchBFastCheckOS_false_of_checkRangeFastOS 77 q₅
          checkRange_11_31_b_os h2a (by omega) hp5)
  · have hq5_le96 : q₅ ≤ 96 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 97 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 41 96).filter Nat.Prime,
        branchBFiniteCheckOS 11 37 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        have hne39 : q₅ ≠ 39 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega, hq5_le96⟩, hp5⟩))
  · have hq5_le78 : q₅ ≤ 78 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 79 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 43 78).filter Nat.Prime,
        branchBFiniteCheckOS 11 41 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        omega, hq5_le78⟩, hp5⟩))
  · have hq5_le70 : q₅ ≤ 70 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 71 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 47 70).filter Nat.Prime,
        branchBFiniteCheckOS 11 43 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        have hne45 : q₅ ≠ 45 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega, hq5_le70⟩, hp5⟩))
  · have hq5_le60 : q₅ ≤ 60 := by
      by_contra hgt
      exact abundancy_bound_five_os hperf hpf (by decide) (by decide) h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, (by omega : 61 ≤ q₅)⟩ (by decide)
    have hcheck : ∀ q ∈ (Finset.Icc 53 60).filter Nat.Prime,
        branchBFiniteCheckOS 11 47 q = false := by decide
    exact contradiction_of_branchBFiniteCheckOS_false hodd hperf hpf (by decide) h34 h45
      (by omega) (hcheck q₅ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2
        have hne49 : q₅ ≠ 49 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        have hne51 : q₅ ≠ 51 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega, hq5_le60⟩, hp5⟩))

/-- **Théorème de Kühnel (1949), volet `5 ∤ n`** : tout nombre parfait impair non divisible par `5`
possède au moins `6` facteurs premiers distincts. -/
theorem six_le_omega_of_not_five_dvd (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h5 : ¬ (5 ∣ n)) : 6 ≤ omega n := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  by_contra hlt
  have hω : omega n = 5 := by omega
  have h3 : 3 ∣ n := by
    by_contra hnot3
    have hω8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf hnot3
    omega
  obtain ⟨q₁, q₂, q₃, q₄, q₅, h12, h23, h34, h45, hpf⟩ := eq_quintuple_lt_of_card_five_os hω
  have hq_info : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 3 ≤ q := fun _ hq ↦
    odd_prime_mem_primeFactors_os hodd hq
  have hmem₃ : (3 : ℕ) ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hperf.2.ne'⟩
  have hmem₁ : q₁ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have hmem₂ : q₂ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₃' : q₃ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₄ : q₄ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem₅ : q₅ ∈ n.primeFactors := by rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  have hq1_eq : q₁ = 3 := by
    have h3_ge := (hq_info q₁ hmem₁).2.2
    rw [hpf] at hmem₃
    simp only [mem_insert, mem_singleton] at hmem₃
    omega
  subst hq1_eq
  have hp2 : q₂.Prime := (hq_info q₂ hmem₂).1
  have hp3 : q₃.Prime := (hq_info q₃ hmem₃').1
  have hp4 : q₄.Prime := (hq_info q₄ hmem₄).1
  have hp5 : q₅.Prime := (hq_info q₅ hmem₅).1
  have hq2_ne5 : q₂ ≠ 5 := by
    intro h
    rw [h] at hmem₂
    exact h5 (Nat.dvd_of_mem_primeFactors hmem₂)
  by_cases h11 : 11 ≤ q₂
  · exact not_five_primes_three_ge_eleven_os hodd hperf hpf h11 h23 h34 h45
  · have hq2_eq : q₂ = 7 := by
      have hod := Nat.odd_iff.mp (hq_info q₂ hmem₂).2.1
      have hne9 : q₂ ≠ 9 := fun h ↦ by rw [h] at hp2; exact absurd hp2 (by decide)
      omega
    subst hq2_eq
    have hq3_le19 : q₃ ≤ 19 := by
      by_contra hgt
      have hq3_ge23 : 23 ≤ q₃ := by
        have hod := Nat.odd_iff.mp (hq_info q₃ hmem₃').2.1
        have hne21 : q₃ ≠ 21 := fun h ↦ by rw [h] at hp3; exact absurd hp3 (by decide)
        omega
      have hq4_ge29 : 29 ≤ q₄ := by
        have hod := Nat.odd_iff.mp (hq_info q₄ hmem₄).2.1
        have hne25 : q₄ ≠ 25 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
        have hne27 : q₄ ≠ 27 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
        omega
      have hq5_ge31 : 31 ≤ q₅ := by
        have hod := Nat.odd_iff.mp (hq_info q₅ hmem₅).2.1
        omega
      exact abundancy_bound_five_os hperf hpf (by decide) h23 h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, hq3_ge23⟩
        ⟨by decide, hq4_ge29⟩ ⟨by decide, hq5_ge31⟩ (by decide)
    have hq3_cases : q₃ = 11 ∨ q₃ = 13 ∨ q₃ = 17 ∨ q₃ = 19 := by
      have hod := Nat.odd_iff.mp (hq_info q₃ hmem₃').2.1
      have hne9 : q₃ ≠ 9 := fun h ↦ by rw [h] at hp3; exact absurd hp3 (by decide)
      have hne15 : q₃ ≠ 15 := fun h ↦ by rw [h] at hp3; exact absurd hp3 (by decide)
      omega
    rcases hq3_cases with rfl | rfl | rfl | rfl
    · exact not_five_primes_three_seven_eleven_os hodd hperf hpf h34 h45
    · exact not_five_primes_three_seven_thirteen_os hodd hperf hpf h34 h45
    · exact not_five_primes_three_seven_seventeen_os hodd hperf hpf h34 h45
    · exact not_five_primes_three_seven_nineteen_os hodd hperf h5 hpf h34 h45


/-- **[Bloc 3 — Filtre anti-*spoof* sur `descartesSpoof`]** :
Le *spoof* de Descartes `198585576189 = 3² · 7² · 11² · 13² · 22021¹` vérifie `5 ∤ N`, `ω(N) = 6`,
et l'inégalité d'abondance des 5 facteurs formels, mais est rejeté par la non-primalité de `22021`,
la non-perfection, `3003 < 57915`, `819 < 66875`, et `198585576189 < 19538715893697`. -/
theorem descartesSpoof_kuhnel_and_lower_bound_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
    omega (spoofValue descartesSpoof).natAbs = 6 ∧
    2 * (([3, 7, 11, 13, 22021] : List ℕ).map (· - 1)).prod <
      ([3, 7, 11, 13, 22021] : List ℕ).prod ∧
    3003 < 57915 ∧ 819 < 66875 ∧
    (spoofValue descartesSpoof).natAbs < 19538715893697 := by
  obtain ⟨hval, hnp_perf, hnp22021, hω, _⟩ := descartesSpoof_even_exponents_filter
  rw [hval]
  refine ⟨rfl, hnp22021, ?_, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · simpa only [hval] using hnp_perf
  · simpa only [hval] using hω
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num

end Strategy.Proofs

