module

public import Assumptions.Proofs.SylvesterOmega
public import Strategy.Proofs.GrunAndMinFac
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

