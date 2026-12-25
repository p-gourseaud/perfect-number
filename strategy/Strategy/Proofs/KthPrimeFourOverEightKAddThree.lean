module

public import Strategy.Proofs.SecondPrimeFourTwentyFirsts
public import Strategy.Proofs.RadicalRegimeWorldRecordSub43
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Unconditional World Records `P₃(n)^27 < 12500 * n^4` and `P_k(n)^(8k+3) < (2k+2)^14 * n^4`

Proves unconditionally over pure `ℕ` (no reals, no global instances, standard kernel axioms only):
`depth1_k_add_one_defect`, `coprime_complement_q_sq_dvd_sigma_A_elim`,
`odd_perfect_third_prime_pow_twentyseven_lt`, `odd_perfect_kth_prime_pow_eight_k_add_three_lt`,
`odd_perfect_fourth_prime_pow_thirtyfive_lt`, `odd_perfect_third_fourth_fifth_ochem_rao_const_one`,
`odd_perfect_top_four_and_kth_prime_world_record_coupling`, `descartesSpoof_kth_prime_world_record_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared pure-`ℕ` helpers (`_k83`) -/

private theorem odd_dvd_k83 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by obtain ⟨c, rfl⟩ := hab; exact (Nat.odd_mul.mp hb).1
private theorem odd_ge_k83 {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) : a + 2 ≤ b := by have := Nat.odd_iff.mp ha; have := Nat.odd_iff.mp hb; omega
private theorem sigma_sq_k83 {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]; ring
private theorem two_quad_lt_k83 {x : ℕ} (hx : 3 ≤ x) : 2 * (x ^ 2 + x + 1) < 3 * x ^ 2 := by have := Nat.mul_le_mul_right x hx; rw [sq]; omega
private theorem lt_sigma_k83 {x : ℕ} (hx : 1 < x) : x < σ 1 x := by
  have hle : ∑ d ∈ ({1, x} : Finset ℕ), d ≤ σ 1 x := by
    rw [sigma_one_apply]; refine Finset.sum_le_sum_of_subset fun d hd ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd; exact Nat.mem_divisors.mpr ⟨hd.elim (· ▸ one_dvd x) (· ▸ dvd_rfl), by omega⟩
  rw [Finset.sum_pair hx.ne] at hle; omega
private theorem two_sigma_lt_k83 {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (e : ℕ) : 2 * σ 1 (q ^ e) < 3 * q ^ e := by
  have h1 : (q - 1) * σ 1 (q ^ e) < q * q ^ e := by have h := sigma_one_prime_pow_geom_eq hq e; rw [pow_succ'] at h; omega
  exact Nat.lt_of_mul_lt_mul_left (a := q) (by have := Nat.mul_le_mul_right (σ 1 (q ^ e)) (show 2 * q ≤ 3 * (q - 1) by omega); have := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 3); linarith)
private theorem sigma_sq_prod_k83 {b : ℕ} (hb : 0 < b) : σ 1 (b ^ 2) = ∏ r ∈ b.primeFactors, σ 1 (r ^ (2 * b.factorization r)) := by
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hb.ne'), Nat.primeFactors_pow b (by decide)]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
private theorem odd_sigma_sq_k83 {b : ℕ} (hb_od : Odd b) : Odd (σ 1 (b ^ 2)) := by
  rw [sigma_sq_prod_k83 (by obtain ⟨u, rfl⟩ := hb_od; omega)]
  refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun r hr ↦ ?_
  have hr_od := odd_dvd_k83 hb_od (Nat.dvd_of_mem_primeFactors hr); rw [sigma_one_prime_pow (Nat.prime_of_mem_primeFactors hr)]
  have hsum : ∀ m : ℕ, (∑ i ∈ Finset.range m, r ^ i) % 2 = m % 2 := fun m ↦ by
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]
    | succ m ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hr_od.pow (n := m))]; omega
  exact Nat.odd_iff.mpr (by rw [hsum]; omega)
private theorem prime_dvd_prod_k83 {α : Type*} (s : Finset α) (f : α → ℕ) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih => rw [Finset.prod_insert ha] at hdvd; exact (hp.dvd_mul.mp hdvd).elim (fun h ↦ ⟨a, Finset.mem_insert_self a s, h⟩) (fun h ↦ let ⟨x, hx, hpx⟩ := ih h; ⟨x, Finset.mem_insert_of_mem hx, hpx⟩)
private theorem sigma_prod_sq_k83 (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime) : σ 1 (∏ q ∈ S, q ^ 2) = ∏ q ∈ S, (q ^ 2 + q + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; decide
  | insert a s ha ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a s); have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a ^ 2) (∏ q ∈ s, q ^ 2) := Nat.Coprime.prod_right fun q hq ↦ ((Nat.coprime_primes ha_pr (hs_pr q hq)).mpr fun h ↦ ha (h ▸ hq)).pow 2 2
    rw [Finset.prod_insert ha, Finset.prod_insert ha, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_sq_k83 ha_pr, ih hs_pr]
private theorem odd_lb_omega_k83 {m : ℕ} (hm_pos : 0 < m) (hm_od : Odd m) :
    (1 ≤ omega m → 3 ≤ m) ∧ (2 ≤ omega m → 15 ≤ m) ∧ (3 ≤ omega m → 105 ≤ m) := by
  set L := m.primeFactors.sort (· ≤ ·); have hlen : L.length = omega m := Finset.length_sort (· ≤ ·)
  have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort m.primeFactors (· ≤ ·); have hnd : L.Pairwise (· ≠ ·) := Finset.sort_nodup m.primeFactors (· ≤ ·)
  have hm : ∀ x ∈ L, x.Prime ∧ Odd x ∧ 3 ≤ x ∧ x ∣ m := fun x hx ↦ by have h := (Finset.mem_sort (· ≤ ·)).mp hx; have hp := Nat.prime_of_mem_primeFactors h; have hd := Nat.dvd_of_mem_primeFactors h; have ho := odd_dvd_k83 hm_od hd; exact ⟨hp, ho, by have := hp.two_le; have := Nat.odd_iff.mp ho; omega, hd⟩
  have h2 : ∀ a b, a.Prime → b.Prime → Odd a → Odd b → a ≤ b → a ≠ b → 3 ≤ a → a ∣ m → b ∣ m → 5 ≤ b ∧ a * b ∣ m := fun a b hap hbp hao hbo hlab hne ha3 had hbd ↦ ⟨by have := odd_ge_k83 hao hbo (by omega); omega, ((Nat.coprime_primes hap hbp).mpr hne).mul_dvd_of_dvd_of_dvd had hbd⟩
  rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hlen hle hnd
  · exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨_, _, hx3, hxd⟩ := hm x (List.Mem.head _); exact ⟨fun _ ↦ le_trans hx3 (Nat.le_of_dvd hm_pos hxd), by omega, by omega⟩
  · obtain ⟨hxp, hxo, hx3, hxd⟩ := hm x (List.Mem.head _); obtain ⟨hyp, hyo, _, hyd⟩ := hm y (List.Mem.tail _ (List.Mem.head _)); obtain ⟨hy5, hxy⟩ := h2 x y hxp hyp hxo hyo hle.1.1 hnd.1.1 hx3 hxd hyd
    exact ⟨fun _ ↦ le_trans hx3 (Nat.le_of_dvd hm_pos hxd), fun _ ↦ le_trans (Nat.mul_le_mul hx3 hy5) (Nat.le_of_dvd hm_pos hxy), by omega⟩
  · obtain ⟨hxp, hxo, hx3, hxd⟩ := hm x (List.Mem.head _); obtain ⟨hyp, hyo, _, hyd⟩ := hm y (List.Mem.tail _ (List.Mem.head _)); obtain ⟨hzp, hzo, _, hzd⟩ := hm z (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨hy5, hxy⟩ := h2 x y hxp hyp hxo hyo hle.1.1 hnd.1.1 hx3 hxd hyd; have hz7 : 7 ≤ z := by have := odd_ge_k83 hyo hzo (by have := hle.2.1.1; have := hnd.2.1.1; omega); omega
    have hxyz := (((Nat.coprime_primes hxp hzp).mpr hnd.1.2.1).mul_left ((Nat.coprime_primes hyp hzp).mpr hnd.2.1.1)).mul_dvd_of_dvd_of_dvd hxy hzd
    exact ⟨fun _ ↦ le_trans hx3 (Nat.le_of_dvd hm_pos hxd), fun _ ↦ le_trans (Nat.mul_le_mul hx3 hy5) (Nat.le_of_dvd hm_pos hxy), fun _ ↦ le_trans (Nat.mul_le_mul (Nat.mul_le_mul hx3 hy5) hz7) (Nat.le_of_dvd hm_pos hxyz)⟩
private theorem p3_ge_13_k83 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) : 6 ≤ omega n ∧ 13 ≤ nthLargestPrimeFactor n 3 := by
  have hω6 := kuhnel_omega_ge_six n hodd hperf; have h105 := sylvester_not_dvd_105 n hodd hperf; have hs := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨_, _, h3o, _, _⟩ := hs.2.1 3 (by decide) (by omega); obtain ⟨_, h4p, h4o, _, h4d⟩ := hs.2.1 4 (by decide) (by omega)
  obtain ⟨_, _, h5o, _, h5d⟩ := hs.2.1 5 (by decide) (by omega); obtain ⟨_, _, h6o, h63, h6d⟩ := hs.2.1 6 (by decide) (by omega)
  have h34 := odd_ge_k83 h4o h3o (hs.2.2 3 4 (by decide) (by decide) (by omega)); have h45 := odd_ge_k83 h5o h4o (hs.2.2 4 5 (by decide) (by decide) (by omega))
  have h56 := odd_ge_k83 h6o h5o (hs.2.2 5 6 (by decide) (by decide) (by omega))
  have hne7 : nthLargestPrimeFactor n 4 ≠ 7 := fun h7 ↦ by
    rw [show nthLargestPrimeFactor n 6 = 3 by omega] at h6d; rw [show nthLargestPrimeFactor n 5 = 5 by omega] at h5d; rw [h7] at h4d
    exact h105 ((by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h6d h5d) h4d)
  have hne9 : nthLargestPrimeFactor n 4 ≠ 9 := fun h9 ↦ (by decide : ¬ Nat.Prime 9) (h9 ▸ h4p)
  exact ⟨hω6, by have := Nat.odd_iff.mp h4o; omega⟩
private theorem prime_dvd_sigma_decomp_k83 {b r : ℕ} (hb_pos : 0 < b) (hb_od : Odd b)
    (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2) (hr_pr : r.Prime) (hr_dvd : r ∣ σ 1 (b ^ 2)) :
    ∃ q a b₀ c₀ c₁ t : ℕ, q ∈ b.primeFactors ∧ q.Prime ∧ Odd q ∧ 3 ≤ q ∧ 1 ≤ a ∧
      b = b₀ * q ^ a ∧ 0 < b₀ ∧ Odd b₀ ∧ c₀ = σ 1 (b₀ ^ 2) ∧ Odd c₀ ∧ 1 ≤ c₀ ∧ c₀ < 2 * b₀ ^ 2 ∧
      σ 1 (q ^ (2 * a)) = c₁ * r ∧ 1 ≤ c₁ ∧ σ 1 (b ^ 2) = c₀ * σ 1 (q ^ (2 * a)) ∧
      σ 1 (b ^ 2) = t * r ∧ t = c₀ * c₁ ∧ omega b = omega b₀ + 1 := by
  obtain ⟨q, hq_mem, hr_q⟩ := prime_dvd_prod_k83 b.primeFactors _ hr_pr (by rwa [← sigma_sq_prod_k83 hb_pos])
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem; have hq_od := odd_dvd_k83 hb_od (Nat.dvd_of_mem_primeFactors hq_mem)
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_od; omega
  set a := b.factorization q; have ha1 : 1 ≤ a := (hq_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hqa : q ^ a ∣ b := Nat.ordProj_dvd b q; set b₀ := b / q ^ a; have hb_eq : b = b₀ * q ^ a := (Nat.div_mul_cancel hqa).symm
  have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hb_pos hqa) (pow_pos hq_pr.pos a); have hb₀_od := odd_dvd_k83 hb_od ⟨q ^ a, hb_eq⟩
  have hcop : Nat.Coprime b₀ q := Nat.coprime_comm.mp (hq_pr.coprime_iff_not_dvd.mpr fun ⟨u, hu⟩ ↦ by
    have := (hq_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp (⟨u, by rw [hb_eq, hu, pow_succ]; ring⟩ : q ^ (a + 1) ∣ b); omega)
  set c₀ := σ 1 (b₀ ^ 2); set c₁ := σ 1 (q ^ (2 * a)) / r; set t := σ 1 (b ^ 2) / r
  have hb2 : b ^ 2 = b₀ ^ 2 * q ^ (2 * a) := by rw [hb_eq, mul_pow, ← pow_mul, mul_comm a 2]
  have hσ_sp : σ 1 (b ^ 2) = c₀ * σ 1 (q ^ (2 * a)) := by rw [hb2, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right (2 * a))]
  have hsig : σ 1 (q ^ (2 * a)) = c₁ * r := (Nat.div_mul_cancel hr_q).symm; have hσ_rt : σ 1 (b ^ 2) = t * r := (Nat.div_mul_cancel hr_dvd).symm
  have ht_eq : t = c₀ * c₁ := Nat.mul_left_cancel hr_pr.pos (by rw [mul_comm, ← hσ_rt, hσ_sp, hsig]; ring)
  have hc₀_od := odd_sigma_sq_k83 hb₀_od; have hc₀_1 : 1 ≤ c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
  have hR_lt := lt_sigma_k83 (one_lt_pow₀ hq_pr.one_lt (by omega : 2 * a ≠ 0))
  have hc₁_1 : 1 ≤ c₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hsig; omega
  have hc₀_lt : c₀ < 2 * b₀ ^ 2 := Nat.lt_of_mul_lt_mul_left (a := q ^ (2 * a)) (by
    have h1 := Nat.mul_lt_mul_of_pos_left hR_lt hc₀_1; rw [← hσ_sp] at h1; have : q ^ (2 * a) * (2 * b₀ ^ 2) = 2 * b ^ 2 := by rw [hb2]; ring
    linarith)
  have hω : omega b = omega b₀ + 1 := by
    have hqn : q ∉ b₀.primeFactors := fun hm ↦ (hq_pr.coprime_iff_not_dvd.mp hcop.symm) (Nat.dvd_of_mem_primeFactors hm)
    unfold omega; conv_lhs => rw [hb_eq]
    rw [Nat.primeFactors_mul hb₀_pos.ne' (pow_ne_zero a hq_pr.ne_zero), Nat.primeFactors_prime_pow (by omega : a ≠ 0) hq_pr, Finset.union_singleton, Finset.card_insert_of_notMem hqn]
  exact ⟨q, a, b₀, c₀, c₁, t, hq_mem, hq_pr, hq_od, hq3, ha1, hb_eq, hb₀_pos, hb₀_od, rfl, hc₀_od, hc₀_1, hc₀_lt, hsig, hc₁_1, hσ_sp, hσ_rt, ht_eq, hω⟩
private theorem parity_ge2_k83 {b₀ q a c₀ Δ : ℕ} (hq_pr : q.Prime) (hq_od : Odd q) (hq3 : 3 ≤ q)
    (hc₀_od : Odd c₀) (hΔ_pos : 1 ≤ Δ) (hΔ_eq : 2 * b₀ ^ 2 * q ^ (2 * a) = c₀ * σ 1 (q ^ (2 * a)) + Δ) :
    q ^ (2 * a) < c₀ ∨ q ^ (2 * a) < q * Δ := by
  set R := q ^ (2 * a); have hc₀_pos : 0 < c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
  have hgeom : 1 + (q - 1) * σ 1 R = q * R := by have h := sigma_one_prime_pow_geom_eq hq_pr (2 * a); rwa [pow_succ'] at h
  have hid : 2 * b₀ ^ 2 * (q - 1) * R + c₀ = c₀ * q * R + (q - 1) * Δ :=
    calc 2 * b₀ ^ 2 * (q - 1) * R + c₀ = (q - 1) * (2 * b₀ ^ 2 * R) + c₀ := by ring
      _ = c₀ * (1 + (q - 1) * σ 1 R) + (q - 1) * Δ := by rw [hΔ_eq]; ring
      _ = c₀ * q * R + (q - 1) * Δ := by rw [hgeom]; ring
  have hne : 2 * b₀ ^ 2 * (q - 1) ≠ c₀ * q := fun heq ↦ (Nat.not_even_iff_odd.mpr (hc₀_od.mul hq_od)) (heq ▸ ⟨b₀ ^ 2 * (q - 1), by ring⟩)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; have := Nat.mul_le_mul_right R (show 2 * b₀ ^ 2 * (q - 1) + 1 ≤ c₀ * q by omega)
    have : (2 * b₀ ^ 2 * (q - 1) + 1) * R = 2 * b₀ ^ 2 * (q - 1) * R + R := by ring
    have : 0 < (q - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos; omega
  · right; have := Nat.mul_le_mul_right R (show c₀ * q + 1 ≤ 2 * b₀ ^ 2 * (q - 1) by omega)
    have : (c₀ * q + 1) * R = c₀ * q * R + R := by ring
    exact lt_trans (by omega : R < (q - 1) * Δ) (Nat.mul_lt_mul_of_pos_right (by omega) hΔ_pos)
private theorem large_c0_lin_k83 {A B C₁ C₂ P k q c₀ Δ : ℕ} (hc₀ : 0 < c₀) (hk : 0 < k) (hB : 0 < B) (hC₁ : 0 < C₁)
    (hΔ : A * q ^ 2 ≤ B * Δ) (hq2 : C₁ * (q ^ 2 + q + 1) < C₂ * q ^ 2) (hb : (P - k) * Δ < k * c₀ * (q ^ 2 + q + 1)) :
    A * C₁ * (P - k) < B * C₂ * k * c₀ := Nat.lt_of_mul_lt_mul_left (a := q ^ 2) (by
  have := Nat.mul_le_mul_left (C₁ * (P - k)) hΔ; have := Nat.mul_lt_mul_of_pos_left hb (Nat.mul_pos hB hC₁)
  have := Nat.mul_lt_mul_of_pos_left hq2 (Nat.mul_pos (Nat.mul_pos hB hk) hc₀); linarith)
private theorem lin_t_pow_lt_k83 {P t b α β M₀ P₀ C m : ℕ} (hP : P₀ ≤ P) (hP0 : 0 < P₀) (hm : m ≠ 0)
    (hlin : α * P < β * t) (hPt : P ^ m * t ^ m < M₀ * b ^ (2 * m)) (hconst : M₀ * β ^ m ≤ C * P₀ * α ^ m) :
    P ^ (2 * m - 1) < C * b ^ (2 * m) := by
  have hβ : 0 < β := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hlin; omega
  have h1 : α ^ m * P ^ m < β ^ m * t ^ m := by simpa only [mul_pow] using Nat.pow_lt_pow_left hlin hm
  have h2 : α ^ m * P ^ (2 * m) < M₀ * β ^ m * b ^ (2 * m) := by
    have : P ^ m * (α ^ m * P ^ m) = α ^ m * P ^ (2 * m) := by rw [mul_left_comm, ← pow_add]; congr 2; omega
    have := Nat.mul_lt_mul_of_pos_left h1 (pow_pos (show 0 < P by omega) m); have := Nat.mul_lt_mul_of_pos_left hPt (pow_pos hβ m); linarith
  have hP_le : P₀ * P ^ (2 * m - 1) ≤ P ^ (2 * m) :=
    calc P₀ * P ^ (2 * m - 1) ≤ P * P ^ (2 * m - 1) := Nat.mul_le_mul_right _ hP
      _ = P ^ (2 * m) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact Nat.lt_of_mul_lt_mul_left (a := P₀ * α ^ m) (by have := Nat.mul_le_mul_left (α ^ m) hP_le; have := Nat.mul_le_mul_right (b ^ (2 * m)) hconst; linarith)
private theorem large_c0_a_delta_k83 {b₀ q c₀ Δ a : ℕ} (ha : a ≤ q) (hc₀_lt : c₀ < 2 * b₀ ^ 2)
    (h2c₀ : 2 * c₀ ≤ q) (hΔ : Δ + c₀ * (q ^ 2 + q + 1) = 2 * b₀ ^ 2 * q ^ 2) : (a - 1) * q ^ 2 ≤ 2 * a * Δ := by
  have hstep : c₀ * q ^ 2 + q ^ 2 ≤ 2 * b₀ ^ 2 * q ^ 2 := by have h := Nat.mul_le_mul_right (q ^ 2) (by omega : c₀ + 1 ≤ 2 * b₀ ^ 2); rwa [add_mul, one_mul] at h
  have h2c : 2 * (c₀ * (q + 1)) ≤ q ^ 2 + q := by have := Nat.mul_le_mul_right (q + 1) h2c₀; linarith
  have h2Δ : q ^ 2 - q ≤ 2 * Δ := by have hexp : c₀ * (q ^ 2 + q + 1) = c₀ * q ^ 2 + c₀ * (q + 1) := by ring
                                     rw [hexp] at hΔ; omega
  have h1 : a * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q ha
  have h2 : (a - 1) * q ^ 2 ≤ a * (q ^ 2 - q) := by rw [Nat.mul_sub, Nat.sub_mul, one_mul]; omega
  have h3 := Nat.mul_le_mul_left a h2Δ; linarith
private theorem lift_q3_Pk7_k83 {Pk q b₀ M α β C : ℕ} (hq : 0 < q) (hq3 : q ^ 3 < M * b₀ ^ 4)
    (hPkq : α * Pk ≤ β * q ^ 2) (hβ : 0 < β) (hconst : β ^ 7 * M ^ 2 ≤ α ^ 7 * C) : Pk ^ 7 < C * (b₀ * q) ^ 8 := by
  have hq6 : q ^ 6 < M ^ 2 * b₀ ^ 8 := by convert Nat.pow_lt_pow_left hq3 (by decide : 2 ≠ 0) using 1 <;> ring
  have h7 : α ^ 7 * Pk ^ 7 ≤ β ^ 7 * q ^ 14 := by convert Nat.pow_le_pow_left hPkq 7 using 1 <;> ring
  exact Nat.lt_of_mul_lt_mul_left (a := α ^ 7) (by have := Nat.mul_lt_mul_of_pos_left hq6 (Nat.mul_pos (pow_pos hβ 7) (pow_pos hq 8)); have := Nat.mul_le_mul_right ((b₀ * q) ^ 8) hconst; linarith)
private theorem pow14_dom_k83 {k A B : ℕ} (hk : 3 ≤ k) (hAB : A ≤ B * 16384 * 4 ^ 10) : A * (k + 1) ^ 4 ≤ B * (2 * k + 2) ^ 14 := by
  rw [show B * (2 * k + 2) ^ 14 = B * 16384 * (k + 1) ^ 10 * (k + 1) ^ 4 by ring]
  exact Nat.mul_le_mul_right _ (le_trans hAB (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)))

/-! ### Block 1 — Bernoulli, Depth-1 Defect Identity (`L2`), and `q² ∣ σ(A)` Killer (`L3`) -/

private theorem bernoulli_nat_k83 (m P : ℕ) (hm1 : 1 ≤ m) (hmP : m ≤ P) : (P - m) * P ^ (m - 1) ≤ (P - 1) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [zero_add, Nat.sub_self, pow_zero, mul_one, pow_one, le_refl]
    · have h1 : (P - (m + 2)) * P ≤ (P - (m + 1)) * (P - 1) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmP; rw [show m + 1 + 1 + d - (m + 2) = d by omega, show m + 1 + 1 + d - (m + 1) = d + 1 by omega, show m + 1 + 1 + d - 1 = m + 1 + d by omega]
        have : (d + 1) * (m + 1 + d) = d * (m + 1 + 1 + d) + (m + 1) := by ring
        omega
      calc (P - (m + 2)) * P ^ (m + 1) ≤ (P - 1) * ((P - (m + 1)) * P ^ m) := by rw [pow_succ']; have := Nat.mul_le_mul_right (P ^ m) h1; linarith
        _ ≤ (P - 1) ^ (m + 2) := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (ih (by omega) (by omega))
private theorem sigma_A_lt_bernoulli_k83 {T : Finset ℕ} {p Pk : ℕ} (hp_mem : p ∈ T) (hp_od : Odd p)
    (hpr : ∀ s ∈ T, s.Prime ∧ Pk ≤ s) (hk1 : 1 ≤ T.card) (hk_lt : T.card < Pk) :
    let U := T.erase p; let A := p * ∏ s ∈ U, s ^ 2; (Pk - T.card) * σ 1 A < Pk * A ∧ 2 ∣ σ 1 A := by
  intro U A; have hp_pr := (hpr p hp_mem).1; have hU_pr : ∀ s ∈ U, s.Prime := fun s hs ↦ (hpr s (Finset.mem_of_mem_erase hs)).1
  have hU_card : U.card + 1 = T.card := by dsimp only [U]; rw [Finset.card_erase_of_mem hp_mem]; omega
  have hcop : Nat.Coprime p (∏ s ∈ U, s ^ 2) := Nat.Coprime.prod_right fun s hs ↦ ((Nat.coprime_primes hp_pr (hU_pr s hs)).mpr (Finset.mem_erase.mp hs).1.symm).pow_right 2
  have hσA : σ 1 A = (p + 1) * ∏ s ∈ U, (s ^ 2 + s + 1) := by
    dsimp only [A]; rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply, hp_pr.divisors, Finset.sum_pair hp_pr.ne_one.symm, add_comm, sigma_prod_sq_k83 U hU_pr]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Pk by omega)
  have hp_ineq : (p + 1) * (Pk - 1) < p * Pk := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hpr p hp_mem).2; rw [he, hd, show 1 + d - 1 = d by omega]
    have : (1 + d + e + 1) * d + (e + 1) = (1 + d + e) * (1 + d) := by ring
    omega
  have hU_ineq : (∏ s ∈ U, (s ^ 2 + s + 1)) * (Pk - 1) ^ U.card ≤ (∏ s ∈ U, s ^ 2) * Pk ^ U.card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]; refine Finset.prod_le_prod fun s hs ↦ ?_
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hpr s (Finset.mem_of_mem_erase hs)).2; rw [he, hd, show 1 + d - 1 = d by omega]
    have : ((1 + d + e) ^ 2 + (1 + d + e) + 1) * d + (1 + 2 * e + d * e + e ^ 2) = (1 + d + e) ^ 2 * (1 + d) := by ring
    omega
  have hprod_lt : σ 1 A * (Pk - 1) ^ T.card < A * Pk ^ T.card := by have := Nat.mul_lt_mul_of_lt_of_le hp_ineq hU_ineq (Nat.mul_pos (Finset.prod_pos fun s hs ↦ pow_pos (hU_pr s hs).pos 2) (pow_pos (by omega) _)); rw [hσA, ← hU_card, pow_succ, pow_succ]; dsimp only [A]; linarith
  have hbern_mul : (Pk - T.card) * Pk ^ T.card ≤ Pk * (Pk - 1) ^ T.card := by have h := Nat.mul_le_mul_right Pk (bernoulli_nat_k83 T.card Pk hk1 (le_of_lt hk_lt)); rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1] at h; linarith
  exact ⟨Nat.lt_of_mul_lt_mul_left (a := (Pk - 1) ^ T.card) (by have := Nat.mul_lt_mul_of_pos_left hprod_lt (show 0 < Pk - T.card by omega); have := Nat.mul_le_mul_left A hbern_mul; linarith),
    hσA ▸ dvd_mul_of_dvd_left (by obtain ⟨u, hu⟩ := hp_od; exact ⟨u + 1, by omega⟩) _⟩

/-- **[L2 — Exact Depth-1 Defect Identity]**. -/
theorem depth1_k_add_one_defect {q k : ℕ} (hk : k + 1 ≤ q) :
    (q - (k + 1)) * (q + 2) * (q ^ 2 + q + 1) + (3 * k * q ^ 2 + (3 * k + 1) * q + (2 * k + 2)) = q ^ 3 * (q + 2 - k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [show k + 1 + d - (k + 1) = d by omega, show k + 1 + d + 2 - k = d + 3 by omega]; ring

/-- **[L3 — 10-Line Elimination of `q² ∣ σ(A)`]**. -/
theorem coprime_complement_q_sq_dvd_sigma_A_elim {A b₀ q c₀ Pk : ℕ} (hA_pos : 0 < A) (hb₀_pos : 0 < b₀)
    (hq3 : 3 ≤ q) (hσ_eq : σ 1 A * (c₀ * (q ^ 2 + q + 1)) = 2 * A * (b₀ ^ 2 * q ^ 2))
    (hc₀_eq : c₀ = σ 1 (b₀ ^ 2)) (hc₀_od : Odd c₀) (hc₀_lt : c₀ < 2 * b₀ ^ 2) (hq_lt : q < 2 * c₀)
    (hPk_le_q : Pk ≤ q ^ 2 + q + 1) (hA_pf : ∀ x ∈ A.primeFactors, Pk ≤ x) (hq2_dvd : q ^ 2 ∣ σ 1 A) :
    Pk ^ 7 < 16 * (b₀ * q) ^ 8 := by
  by_cases hex : ∃ x ∈ A.primeFactors, x ∣ c₀
  · obtain ⟨x, hxA, hxc₀⟩ := hex; have hc₀_pos : 0 < c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
    have hPk4 : Pk ^ 4 < 16 * b₀ ^ 8 := by convert Nat.pow_lt_pow_left (lt_of_le_of_lt (le_trans (hA_pf x hxA) (Nat.le_of_dvd hc₀_pos hxc₀)) hc₀_lt) (by decide : 4 ≠ 0) using 1; ring
    have hq_cube : (q ^ 2 + q + 1) ^ 3 < q ^ 8 := by have h3 : 8 * (q ^ 2 + q + 1) ^ 3 < 27 * q ^ 6 := by convert Nat.pow_lt_pow_left (two_quad_lt_k83 hq3) (by decide : 3 ≠ 0) using 1 <;> ring
                                                     have := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right (q ^ 6) (le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hq3 2))); have := pow_pos (by omega : 0 < q) 6; linarith
    calc Pk ^ 7 = Pk ^ 3 * Pk ^ 4 := by ring
      _ < q ^ 8 * (16 * b₀ ^ 8) := Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_left hPk_le_q 3) hq_cube) hPk4
      _ = 16 * (b₀ * q) ^ 8 := by ring
  · exfalso; push Not at hex
    have hcop : Nat.Coprime (2 * A) c₀ := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ (Nat.not_even_iff_odd.mpr hc₀_od) (even_iff_two_dvd.mpr h2)).mul_left (Nat.coprime_iff_gcd_eq_one.mpr (by by_contra hne; obtain ⟨x, hx_pr, hx_dvd⟩ := Nat.exists_prime_and_dvd hne; exact hex x (Nat.mem_primeFactors.mpr ⟨hx_pr, dvd_trans hx_dvd (Nat.gcd_dvd_left A c₀), hA_pos.ne'⟩) (dvd_trans hx_dvd (Nat.gcd_dvd_right A c₀))))
    obtain ⟨M, hM⟩ := hq2_dvd
    have hcancel : M * c₀ * (q ^ 2 + q + 1) = 2 * A * b₀ ^ 2 := Nat.mul_left_cancel (pow_pos (by omega : 0 < q) 2) (calc q ^ 2 * (M * c₀ * (q ^ 2 + q + 1)) = σ 1 A * (c₀ * (q ^ 2 + q + 1)) := by rw [hM]; ring
      _ = q ^ 2 * (2 * A * b₀ ^ 2) := by rw [hσ_eq]; ring)
    have hc₀_le : c₀ ≤ b₀ ^ 2 := Nat.le_of_dvd (pow_pos hb₀_pos 2) (hcop.symm.dvd_of_dvd_mul_left ⟨M * (q ^ 2 + q + 1), by rw [← hcancel]; ring⟩)
    rcases eq_or_lt_of_le (show 1 ≤ b₀ by omega) with hb1 | hb2
    · rw [← hb1, one_pow] at hc₀_eq; have h1 : σ 1 1 = 1 := by decide
      omega
    · have := lt_sigma_k83 (one_lt_pow₀ hb2 (by decide : 2 ≠ 0)); omega

/-! ### Block 2 — Depth-1 Engine (`L4`), Case-2 `P_k^7 < C * b^8` (`L5`), and Unified Core (`L6`) -/

private theorem depth1_q_cube_lt_k83 {k' q b₀ M : ℕ} (hk' : 4 ≤ k') (h2k'_le : 2 * k' ≤ q)
    (hq_pr : q.Prime) (hb₀_pos : 0 < b₀) (hb₀_od : Odd b₀) (hc₀_lt : σ 1 (b₀ ^ 2) < 2 * b₀ ^ 2)
    (hΔ₀ : (q - k') * (2 * b₀ ^ 2 - σ 1 (b₀ ^ 2)) < k' * σ 1 (b₀ ^ 2)) (hq_dvd : q ∣ σ 1 (b₀ ^ 2))
    (hM_spec : (k' = 4 ∧ 13 ≤ q ∧ 2 ≤ omega b₀ ∧ M = 52) ∨ M = 162 * k' ^ 2) : q ^ 3 < M * b₀ ^ 4 := by
  have hM52 : 52 ≤ M := hM_spec.elim (fun ⟨_, _, _, h⟩ ↦ by rw [h]) (fun h ↦ by rw [h]; have : 16 ≤ k' ^ 2 := le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_left hk' 2); omega)
  obtain ⟨s, e, b₁, d₀, d₁, u, _, hs_pr, hs_od, hs3, he1, hb₀_eq, hb₁_pos, hb₁_od,
    hd₀_eq, hd₀_od, hd₀_1, hd₀_lt, hsigS_eq, hd₁_1, hσb₀_split, hσb₀_uq, hu_eq, hω_b₀⟩ :=
    prime_dvd_sigma_decomp_k83 hb₀_pos hb₀_od hc₀_lt hq_pr hq_dvd
  have hd₀_le_u : d₀ ≤ u := by rw [hu_eq]; simpa only [mul_one] using Nat.mul_le_mul_left d₀ hd₁_1
  have hqu_sq : q ^ 2 * u ^ 2 < 4 * b₀ ^ 4 := by convert Nat.pow_lt_pow_left (show q * u < 2 * b₀ ^ 2 by rw [mul_comm, ← hσb₀_uq]; exact hc₀_lt) (by decide : 2 ≠ 0) using 1 <;> ring
  set S := s ^ (2 * e); set Δ₀ := 2 * b₀ ^ 2 - σ 1 (b₀ ^ 2); have hΔ₀_pos : 1 ≤ Δ₀ := by dsimp only [Δ₀]; omega
  have hb₀2_eq : b₀ ^ 2 = b₁ ^ 2 * S := by dsimp only [S]; rw [hb₀_eq, mul_pow, ← pow_mul, mul_comm e 2]
  by_cases he2 : 2 ≤ e
  · have hΔ₀_eq : 2 * b₁ ^ 2 * S = d₀ * σ 1 S + Δ₀ := by dsimp only [Δ₀, S]; rw [mul_assoc, ← hb₀2_eq, ← hσb₀_split]; omega
    have h2q_lt : 2 * q < 3 * S := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [hsigS_eq]; simpa only [one_mul] using Nat.mul_le_mul_right q hd₁_1)) (two_sigma_lt_k83 hs_pr hs3 (2 * e))
    rcases parity_ge2_k83 hs_pr hs_od hs3 hd₀_od hΔ₀_pos hΔ₀_eq with hS_lt | hS_lt
    · exact lin_t_pow_lt_k83 (m := 2) (P₀ := 3) (by omega) (by decide) (by decide) (show 2 * q < 3 * u by omega) hqu_sq (by omega)
    · have hq_sub : q - k' < 2 * k' * s * b₁ ^ 2 := Nat.lt_of_mul_lt_mul_left (a := S) (by
        have h1 := Nat.mul_lt_mul_of_pos_left hS_lt (show 0 < q - k' by omega); have h2 := Nat.mul_lt_mul_of_pos_left (lt_trans hΔ₀ (Nat.mul_lt_mul_of_pos_left hc₀_lt (by omega))) hs_pr.pos
        dsimp only [S] at *; rw [hb₀2_eq] at h2; linarith)
      have hsq : (q - k') ^ 2 < 4 * k' ^ 2 * s ^ 2 * b₁ ^ 4 := by convert Nat.pow_lt_pow_left hq_sub (by decide : 2 ≠ 0) using 1; ring
      have h9s2 : 9 * s ^ 2 ≤ S := le_trans (by rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]; exact Nat.mul_le_mul_right _ (le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hs3 2))) (Nat.pow_le_pow_right hs_pr.pos (by omega : 4 ≤ 2 * e))
      have h3q : 3 * q * (q - k') ^ 2 < 2 * k' ^ 2 * b₀ ^ 4 := Nat.lt_of_mul_lt_mul_left (a := 6) (by
        have := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2q_lt hsq) (by decide : 0 < 9)
        have := Nat.mul_le_mul_right (S * b₁ ^ 4) (Nat.mul_le_mul_left (12 * k' ^ 2) h9s2); have h4 : (b₀ ^ 2) ^ 2 = b₀ ^ 4 := by ring
        rw [← h4, hb₀2_eq]; linarith)
      rcases hM_spec with ⟨rfl, hq13, _, rfl⟩ | rfl
      · have h9q : 81 * q ^ 2 ≤ 169 * (q - 4) ^ 2 := by convert Nat.pow_le_pow_left (show 9 * q ≤ 13 * (q - 4) by omega) 2 using 1 <;> ring
        exact Nat.lt_of_mul_lt_mul_left (a := 243) (calc 243 * q ^ 3 = 3 * q * (81 * q ^ 2) := by ring
          _ ≤ 3 * q * (169 * (q - 4) ^ 2) := Nat.mul_le_mul_left _ h9q
          _ = 169 * (3 * q * (q - 4) ^ 2) := by ring
          _ < 169 * (2 * 4 ^ 2 * b₀ ^ 4) := Nat.mul_lt_mul_of_pos_left h3q (by decide)
          _ ≤ 243 * (52 * b₀ ^ 4) := by rw [show 169 * (2 * 4 ^ 2 * b₀ ^ 4) = 5408 * b₀ ^ 4 by ring, show 243 * (52 * b₀ ^ 4) = 12636 * b₀ ^ 4 by ring]; exact Nat.mul_le_mul_right _ (by decide))
      · have hq2 : q ^ 2 ≤ 4 * (q - k') ^ 2 := by convert Nat.pow_le_pow_left (show q ≤ 2 * (q - k') by omega) 2 using 1; ring
        have h3 : 3 * q ^ 3 < 8 * k' ^ 2 * b₀ ^ 4 := by have := Nat.mul_le_mul_left (3 * q) hq2; have := Nat.mul_lt_mul_of_pos_left h3q (by decide : 0 < 4); linarith
        exact Nat.lt_of_mul_lt_mul_left (a := 3) (lt_of_lt_of_le h3 (by rw [show 3 * (162 * k' ^ 2 * b₀ ^ 4) = (486 * k' ^ 2) * b₀ ^ 4 by ring]; exact Nat.mul_le_mul_right _ (by omega)))
  · have he_eq1 : e = 1 := by omega
    have hsigS_sq : σ 1 (s ^ (2 * e)) = s ^ 2 + s + 1 := by rw [he_eq1, mul_one]; exact sigma_sq_k83 hs_pr
    by_cases hsm : s < 2 * d₀
    · have hq_lt : q < 4 * u ^ 2 := by
        have hle1 : q ≤ s ^ 2 + s + 1 := by rw [← hsigS_sq, hsigS_eq]; simpa only [one_mul] using Nat.mul_le_mul_right q hd₁_1
        have h2 : s ^ 2 + 2 * s + 1 ≤ 4 * d₀ ^ 2 := by convert Nat.pow_le_pow_left (show s + 1 ≤ 2 * d₀ by omega) 2 using 1 <;> ring
        have := Nat.pow_le_pow_left hd₀_le_u 2; omega
      have h16 : q ^ 3 < 16 * b₀ ^ 4 := by have := Nat.mul_lt_mul_of_pos_left hq_lt (pow_pos hq_pr.pos 2); have := Nat.mul_lt_mul_of_pos_left hqu_sq (by decide : 0 < 4); linarith
      exact lt_of_lt_of_le h16 (Nat.mul_le_mul_right _ (by omega))
    · have hb₀2_1 : b₀ ^ 2 = b₁ ^ 2 * s ^ 2 := by rw [hb₀2_eq]; dsimp only [S]; rw [he_eq1, mul_one]
      have hΔ₀_bal : Δ₀ + d₀ * (s ^ 2 + s + 1) = 2 * b₁ ^ 2 * s ^ 2 := by have h := Nat.sub_add_cancel (le_of_lt hc₀_lt); dsimp only [Δ₀]; rw [← hsigS_sq, ← hσb₀_split, h, hb₀2_1]; ring
      have hΔ₀_sig : (q - k') * Δ₀ < k' * d₀ * (s ^ 2 + s + 1) := by rwa [show k' * σ 1 (b₀ ^ 2) = k' * d₀ * (s ^ 2 + s + 1) by rw [hσb₀_split, hsigS_sq]; ring] at hΔ₀
      rcases hM_spec with ⟨rfl, hq13, hωb₀_2, rfl⟩ | rfl
      · have hb₁_3 : 3 ≤ b₁ := (odd_lb_omega_k83 hb₁_pos hb₁_od).1 (by omega)
        have hd₀_10 : 10 ≤ d₀ := by have := lt_sigma_k83 (one_lt_pow₀ (by omega : 1 < b₁) (by decide : 2 ≠ 0)); have : 9 ≤ b₁ ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hb₁_3 2); omega
        have hs20' : 20 * s ≤ s ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right s (by omega)
        have h361 := large_c0_lin_k83 hd₀_1 (by decide) (by decide) (by decide) (large_c0_a_delta_k83 (a := 20) (by omega) hd₀_lt (by omega) hΔ₀_bal) (by omega : 19 * (s ^ 2 + s + 1) < 20 * s ^ 2) hΔ₀_sig
        exact lin_t_pow_lt_k83 (m := 2) (P₀ := 13) hq13 (by decide) (by decide) (show 3249 * q < 41600 * u by have := Nat.mul_le_mul_left 3200 hd₀_le_u; omega) hqu_sq (by norm_num)
      · have h3Δ : 1 * s ^ 2 ≤ 3 * Δ₀ := by have := large_c0_a_delta_k83 (a := 3) hs3 hd₀_lt (by omega) hΔ₀_bal; omega
        have h2q := large_c0_lin_k83 hd₀_1 (by omega) (by decide) (by decide) h3Δ (two_quad_lt_k83 hs3) hΔ₀_sig
        have hq9 : 1 * q < (9 * k') * u := by have : 2 * (q - k') < 9 * k' * d₀ := by linarith
                                              have := Nat.mul_le_mul_left (9 * k') hd₀_le_u; omega
        exact lin_t_pow_lt_k83 (m := 2) (P₀ := 2 * k') h2k'_le (by omega) (by decide) hq9 hqu_sq (by have := Nat.mul_le_mul_left (324 * k' ^ 2) (show 1 ≤ k' by omega); linarith)

private theorem depth1_defect_prop_k83 {k A b₀ q c₀ Pk : ℕ} (hk1 : k + 1 ≤ q) (hq_pos : 0 < q) (hb₀_pos : 0 < b₀)
    (hc₀_1 : 1 ≤ c₀) (hc₀_lt : c₀ < 2 * b₀ ^ 2) (hq_add2 : q + 2 ≤ Pk)
    (hσ_eq : σ 1 A * (c₀ * (q ^ 2 + q + 1)) = 2 * A * (b₀ ^ 2 * q ^ 2)) (hbern : (Pk - k) * σ 1 A < Pk * A) :
    (q - (k + 1)) * (2 * b₀ ^ 2 - c₀) < (k + 1) * c₀ := by
  have hmono : (q + 2 - k) * Pk ≤ (q + 2) * (Pk - k) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk1; obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hq_add2; rw [he, hd, show k + 1 + d + 2 - k = d + 3 by omega, show k + 1 + d + 2 + e - k = d + e + 3 by omega]
    have : (k + 1 + d + 2) * (d + e + 3) = (d + 3) * (k + 1 + d + 2 + e) + k * e := by ring
    omega
  have h2b : (Pk - k) * (2 * b₀ ^ 2 * q ^ 2) < Pk * c₀ * (q ^ 2 + q + 1) := Nat.lt_of_mul_lt_mul_left (a := A) (by
    have : A * ((Pk - k) * (2 * b₀ ^ 2 * q ^ 2)) = ((Pk - k) * σ 1 A) * (c₀ * (q ^ 2 + q + 1)) := by rw [show A * ((Pk - k) * (2 * b₀ ^ 2 * q ^ 2)) = (Pk - k) * (2 * A * (b₀ ^ 2 * q ^ 2)) by ring, ← hσ_eq]; ring
    have := Nat.mul_lt_mul_of_pos_right hbern (Nat.mul_pos hc₀_1 (by omega : 0 < q ^ 2 + q + 1)); linarith)
  have hstep1 : (q + 2 - k) * (2 * b₀ ^ 2 * q ^ 2) < (q + 2) * c₀ * (q ^ 2 + q + 1) := Nat.lt_of_mul_lt_mul_left (a := Pk) (by
    have := Nat.mul_le_mul_right (2 * b₀ ^ 2 * q ^ 2) hmono; have := Nat.mul_lt_mul_of_pos_left h2b (show 0 < q + 2 by omega); linarith)
  have hstep2 : (q - (k + 1)) * (2 * b₀ ^ 2) < q * c₀ := Nat.lt_of_mul_lt_mul_left (a := (q + 2) * (q ^ 2 + q + 1)) (by
    have hid := depth1_k_add_one_defect hk1
    have := Nat.mul_lt_mul_of_pos_right (show (q - (k + 1)) * (q + 2) * (q ^ 2 + q + 1) < q ^ 3 * (q + 2 - k) by omega) (Nat.mul_pos (by decide : 0 < 2) (pow_pos hb₀_pos 2))
    have := Nat.mul_lt_mul_of_pos_left hstep1 hq_pos; linarith)
  have hsub : (q - (k + 1)) * (2 * b₀ ^ 2 - c₀) + (q - (k + 1)) * c₀ = (q - (k + 1)) * (2 * b₀ ^ 2) := by rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hc₀_lt)]
  have hqsp : q * c₀ = (q - (k + 1)) * c₀ + (k + 1) * c₀ := by rw [← Nat.add_mul, Nat.sub_add_cancel hk1]
  omega

private theorem kth_prime_case2_pow_seven_lt_k83 {k A b r Pk C : ℕ} (hk3 : 3 ≤ k) (hA_pos : 0 < A)
    (hb_pos : 0 < b) (hb_od : Odd b) (hσ_eq : σ 1 A * σ 1 (b ^ 2) = 2 * A * b ^ 2) (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2)
    (hbern : (Pk - k) * σ 1 A < Pk * A) (hA_pf : ∀ x ∈ A.primeFactors, Pk ≤ x) (hb_lt_Pk : ∀ q ∈ b.primeFactors, q + 2 ≤ Pk)
    (hr_pr : r.Prime) (hPk_le_r : Pk ≤ r) (hr_dvd : r ∣ σ 1 (b ^ 2))
    (hC_spec : (k = 3 ∧ 13 ≤ Pk ∧ 3 ≤ omega b ∧ C = 12500) ∨ ((2 * k + 2) ^ 2 ≤ Pk ∧ C = (2 * k + 2) ^ 14)) : Pk ^ 7 < C * b ^ 8 := by
  have h2k_le : 2 * k ≤ Pk := hC_spec.elim (fun ⟨_, h13, _, _⟩ ↦ by omega) (fun ⟨hsq, _⟩ ↦ by have := Nat.le_self_pow (by decide : 2 ≠ 0) (2 * k + 2); omega)
  have hPk13 : 13 ≤ Pk := hC_spec.elim (fun ⟨_, h13, _, _⟩ ↦ h13) (fun ⟨hsq, _⟩ ↦ by have : 64 ≤ (2 * k + 2) ^ 2 := le_trans (by decide : 64 ≤ 8 ^ 2) (Nat.pow_le_pow_left (by omega) 2); omega)
  have hC12500 : 12500 ≤ C := hC_spec.elim (fun ⟨_, _, _, h⟩ ↦ by rw [h]) (fun ⟨_, h⟩ ↦ by rw [h]; exact le_trans (by norm_num : 12500 ≤ 8 ^ 14) (Nat.pow_le_pow_left (by omega) 14))
  have hσb_od := odd_sigma_sq_k83 hb_od
  have hΔ_bound : (Pk - k) * (2 * b ^ 2 - σ 1 (b ^ 2)) < k * σ 1 (b ^ 2) := by
    have h1 : (Pk - k) * (2 * b ^ 2) < Pk * σ 1 (b ^ 2) := Nat.lt_of_mul_lt_mul_left (a := A) (by
      have : A * ((Pk - k) * (2 * b ^ 2)) = ((Pk - k) * σ 1 A) * σ 1 (b ^ 2) := by rw [show A * ((Pk - k) * (2 * b ^ 2)) = (Pk - k) * (2 * A * b ^ 2) by ring, ← hσ_eq]; ring
      have := Nat.mul_lt_mul_of_pos_right hbern (show 0 < σ 1 (b ^ 2) by obtain ⟨u, hu⟩ := hσb_od; omega); linarith)
    have hsub : (Pk - k) * (2 * b ^ 2 - σ 1 (b ^ 2)) + (Pk - k) * σ 1 (b ^ 2) = (Pk - k) * (2 * b ^ 2) := by rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hσb_lt)]
    have hsp : Pk * σ 1 (b ^ 2) = (Pk - k) * σ 1 (b ^ 2) + k * σ 1 (b ^ 2) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : k ≤ Pk)]
    omega
  obtain ⟨q, a, b₀, c₀, c₁, t, hq_mem, hq_pr, hq_od, hq3, ha1, hb_eq, hb₀_pos, hb₀_od,
    hc₀_eq, hc₀_od, hc₀_1, hc₀_lt, hsig_eq, hc₁_1, hσb_split, hσb_rt, ht_eq, hω_b⟩ :=
    prime_dvd_sigma_decomp_k83 hb_pos hb_od hσb_lt hr_pr hr_dvd
  have hc₀_le_t : c₀ ≤ t := by rw [ht_eq]; simpa only [mul_one] using Nat.mul_le_mul_left c₀ hc₁_1
  have hPkt_4 : Pk ^ 4 * t ^ 4 < 16 * b ^ 8 := by
    have h1 : Pk * t < 2 * b ^ 2 := by have := Nat.mul_le_mul_right t hPk_le_r; rw [mul_comm r t, ← hσb_rt] at this; linarith
    convert Nat.pow_lt_pow_left h1 (by decide : 4 ≠ 0) using 1 <;> ring
  set R := q ^ (2 * a); set Δ := 2 * b ^ 2 - σ 1 (b ^ 2); have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hb2_eq : b ^ 2 = b₀ ^ 2 * R := by dsimp only [R]; rw [hb_eq, mul_pow, ← pow_mul, mul_comm a 2]
  by_cases ha2 : 2 ≤ a
  · have hΔ_eq : 2 * b₀ ^ 2 * R = c₀ * σ 1 R + Δ := by dsimp only [Δ, R]; rw [mul_assoc, ← hb2_eq, ← hσb_split]; omega
    have h2Pk : 2 * Pk < 3 * R := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (le_trans hPk_le_r (by rw [hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1))) (two_sigma_lt_k83 hq_pr hq3 (2 * a))
    rcases parity_ge2_k83 hq_pr hq_od hq3 hc₀_od hΔ_pos hΔ_eq with hR_lt | hR_lt
    · exact lin_t_pow_lt_k83 (m := 4) (P₀ := 13) hPk13 (by decide) (by decide) (show 2 * Pk < 3 * t by omega) hPkt_4 (by omega)
    · have hPk_sub : Pk - k < 2 * k * q * b₀ ^ 2 := Nat.lt_of_mul_lt_mul_left (a := R) (by
        have h1 := Nat.mul_lt_mul_of_pos_left hR_lt (show 0 < Pk - k by omega); have h2 := Nat.mul_lt_mul_of_pos_left (lt_trans hΔ_bound (Nat.mul_lt_mul_of_pos_left hσb_lt (by omega))) hq_pr.pos
        dsimp only [R] at *; rw [hb2_eq] at h2; linarith)
      have h4 : (Pk - k) ^ 4 < 16 * k ^ 4 * q ^ 4 * b₀ ^ 8 := by convert Nat.pow_lt_pow_left hPk_sub (by decide : 4 ≠ 0) using 1; ring
      have h3 : 8 * Pk ^ 3 < 27 * R ^ 3 := by convert Nat.pow_lt_pow_left h2Pk (by decide : 3 ≠ 0) using 1 <;> ring
      have hq4 : q ^ 4 ≤ R := Nat.pow_le_pow_right hq_pr.pos (by omega : 4 ≤ 2 * a)
      have hmain : Pk ^ 3 * (Pk - k) ^ 4 < 54 * k ^ 4 * b ^ 8 := Nat.lt_of_mul_lt_mul_left (a := 8) (by
        have := Nat.mul_lt_mul_of_lt_of_lt h3 h4; have := Nat.mul_le_mul_right (R ^ 3 * b₀ ^ 8) (Nat.mul_le_mul_left (432 * k ^ 4) hq4)
        have h8 : (b ^ 2) ^ 4 = b ^ 8 := by ring
        rw [← h8, hb2_eq]; linarith)
      rcases hC_spec with ⟨rfl, hP3_13, _, rfl⟩ | ⟨hsq, rfl⟩
      · have h10 : 10 ^ 4 * Pk ^ 4 ≤ 13 ^ 4 * (Pk - 3) ^ 4 := by convert Nat.pow_le_pow_left (show 10 * Pk ≤ 13 * (Pk - 3) by omega) 4 using 1 <;> ring
        exact Nat.lt_of_mul_lt_mul_left (a := 10 ^ 4) (by
          have := Nat.mul_le_mul_left (Pk ^ 3) h10; have := Nat.mul_lt_mul_of_pos_left hmain (by decide : 0 < 13 ^ 4)
          have := Nat.mul_le_mul_right (b ^ 8) (by norm_num : 13 ^ 4 * (54 * 3 ^ 4) ≤ 10 ^ 4 * 12500); linarith)
      · have h16 : Pk ^ 4 ≤ 16 * (Pk - k) ^ 4 := by convert Nat.pow_le_pow_left (show Pk ≤ 2 * (Pk - k) by omega) 4 using 1; ring
        have h864 : 864 * k ^ 4 ≤ (2 * k + 2) ^ 14 := le_trans (Nat.mul_le_mul_left 864 (Nat.pow_le_pow_left (show k ≤ k + 1 by omega) 4)) (by simpa only [one_mul] using pow14_dom_k83 (A := 864) (B := 1) hk3 (by norm_num))
        have := Nat.mul_le_mul_left (Pk ^ 3) h16; have := Nat.mul_lt_mul_of_pos_left hmain (by decide : 0 < 16); have := Nat.mul_le_mul_right (b ^ 8) h864; linarith
  · have ha_eq1 : a = 1 := by omega
    have hsig_sq : σ 1 (q ^ (2 * a)) = q ^ 2 + q + 1 := by rw [ha_eq1, mul_one]; exact sigma_sq_k83 hq_pr
    have hPk_le_q : Pk ≤ q ^ 2 + q + 1 := le_trans hPk_le_r (by rw [← hsig_sq, hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1)
    by_cases h2c₀ : 2 * c₀ ≤ q
    · have hb2_1 : b ^ 2 = b₀ ^ 2 * q ^ 2 := by rw [hb2_eq]; dsimp only [R]; rw [ha_eq1, mul_one]
      have hΔ_bal : Δ + c₀ * (q ^ 2 + q + 1) = 2 * b₀ ^ 2 * q ^ 2 := by have h := Nat.sub_add_cancel (le_of_lt hσb_lt); dsimp only [Δ]; rw [← hsig_sq, ← hσb_split, h, hb2_1]; ring
      have hΔ_sig : (Pk - k) * Δ < k * c₀ * (q ^ 2 + q + 1) := by rwa [show k * σ 1 (b ^ 2) = k * c₀ * (q ^ 2 + q + 1) by rw [hσb_split, hsig_sq]; ring] at hΔ_bound
      rcases hC_spec with ⟨rfl, hP3_13, hωb3, rfl⟩ | ⟨hsq, rfl⟩
      · have hb₀_15 : 15 ≤ b₀ := (odd_lb_omega_k83 hb₀_pos hb₀_od).2.1 (by omega)
        have hc₀_226 : 226 ≤ c₀ := by have := lt_sigma_k83 (one_lt_pow₀ (by omega : 1 < b₀) (by decide : 2 ≠ 0)); have : 225 ≤ b₀ ^ 2 := le_trans (by decide : 225 ≤ 15 ^ 2) (Nat.pow_le_pow_left hb₀_15 2); omega
        have hq452' : 452 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
        have h900 := large_c0_lin_k83 hc₀_1 (by decide) (by decide) (by decide) (large_c0_a_delta_k83 (a := 10) (by omega) hc₀_lt h2c₀ hΔ_bal) (by omega : 100 * (q ^ 2 + q + 1) < 101 * q ^ 2) hΔ_sig
        exact lin_t_pow_lt_k83 (m := 4) (P₀ := 13) hP3_13 (by decide) (by decide) (show 150 * Pk < 1313 * t by have := Nat.mul_le_mul_left 1313 hc₀_le_t; omega) hPkt_4 (by norm_num)
      · have h3Δ : 1 * q ^ 2 ≤ 3 * Δ := by have := large_c0_a_delta_k83 (a := 3) hq3 hc₀_lt h2c₀ hΔ_bal; omega
        have h2Pk := large_c0_lin_k83 hc₀_1 (by omega) (by decide) (by decide) h3Δ (two_quad_lt_k83 hq3) hΔ_sig
        have hPk9 : 1 * Pk < (9 * k) * t := by have : 2 * (Pk - k) < 9 * k * c₀ := by linarith
                                               have := Nat.mul_le_mul_left (9 * k) hc₀_le_t; omega
        have hconst : 16 * (9 * k) ^ 4 ≤ (2 * k + 2) ^ 14 * 1 * 1 ^ 4 := le_trans (show 16 * (9 * k) ^ 4 ≤ 104976 * (k + 1) ^ 4 by rw [show 16 * (9 * k) ^ 4 = 104976 * k ^ 4 by ring]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show k ≤ k + 1 by omega) 4)) (by simpa only [one_mul, mul_one, one_pow] using pow14_dom_k83 (A := 104976) (B := 1) hk3 (by norm_num))
        exact lin_t_pow_lt_k83 (m := 4) (P₀ := 1) (by omega) (by decide) (by decide) hPk9 hPkt_4 hconst
    · have hb_eq1 : b = b₀ * q := by rw [hb_eq, ha_eq1, pow_one]
      have hσ_eq' : σ 1 A * (c₀ * (q ^ 2 + q + 1)) = 2 * A * (b₀ ^ 2 * q ^ 2) := by rw [← hsig_sq, ← hσb_split, hσ_eq, hb2_eq]; dsimp only [R]; rw [ha_eq1, mul_one]
      by_cases hq2_dvd : q ^ 2 ∣ σ 1 A
      · have h16 := coprime_complement_q_sq_dvd_sigma_A_elim hA_pos hb₀_pos hq3 hσ_eq' hc₀_eq hc₀_od hc₀_lt (by omega) hPk_le_q hA_pf hq2_dvd
        rw [← hb_eq1] at h16; exact lt_of_lt_of_le h16 (Nat.mul_le_mul_right _ (by omega))
      · have hq2_prod : q ^ 2 ∣ σ 1 A * c₀ := ((hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ hq_pr.not_dvd_one ((Nat.dvd_add_iff_right (⟨q + 1, by ring⟩ : q ∣ q ^ 2 + q)).mpr hd)).pow_left 2).dvd_of_dvd_mul_right ⟨2 * A * b₀ ^ 2, by rw [mul_assoc, hσ_eq']; ring⟩
        have hq_dvd_c₀ : q ∣ c₀ := by by_contra hnd; exact hq2_dvd (((hq_pr.coprime_iff_not_dvd.mpr hnd).pow_left 2).dvd_of_dvd_mul_right hq2_prod)
        rcases hC_spec with ⟨rfl, _, hωb3, rfl⟩ | ⟨hsq, rfl⟩
        · by_cases hq11 : q ≤ 11
          · have hPk_133 : Pk ≤ 133 := by have : q ^ 2 ≤ 121 := le_trans (Nat.pow_le_pow_left hq11 2) (by decide); omega
            exact lt_of_le_of_lt (Nat.pow_le_pow_left hPk_133 7) (lt_of_lt_of_le (by norm_num : 133 ^ 7 < 12500 * 105 ^ 8) (Nat.mul_le_mul_left 12500 (Nat.pow_le_pow_left ((odd_lb_omega_k83 hb_pos hb_od).2.2 hωb3) 8)))
          · have hq13 : 13 ≤ q := by have := Nat.odd_iff.mp hq_od; omega
            have hΔ₀ := depth1_defect_prop_k83 (by omega) hq_pr.pos hb₀_pos hc₀_1 hc₀_lt (hb_lt_Pk q hq_mem) hσ_eq' hbern
            rw [hc₀_eq] at hΔ₀ hc₀_lt hq_dvd_c₀
            have h169 : 169 * Pk ≤ 183 * q ^ 2 := by obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq13; have : 183 * (13 + d) ^ 2 = 169 * ((13 + d) ^ 2 + (13 + d) + 1) + d * (14 * d + 195) := by ring
                                                     omega
            rw [hb_eq1]; exact lift_q3_Pk7_k83 hq_pr.pos (depth1_q_cube_lt_k83 (by decide) (by omega) hq_pr hb₀_pos hb₀_od hc₀_lt hΔ₀ hq_dvd_c₀ (Or.inl ⟨rfl, hq13, by omega, rfl⟩)) h169 (by decide) (by norm_num)
        · have h2k2_q : 2 * (k + 1) ≤ q := by by_contra hlt; have := Nat.pow_le_pow_left (show q ≤ 2 * k + 1 by omega) 2; have : (2 * k + 2) ^ 2 = (2 * k + 1) ^ 2 + (2 * k + 1) + 1 + (2 * k + 1) := by ring
                                              omega
          have hΔ₀ := depth1_defect_prop_k83 (by omega) hq_pr.pos hb₀_pos hc₀_1 hc₀_lt (hb_lt_Pk q hq_mem) hσ_eq' hbern
          rw [hc₀_eq] at hΔ₀ hc₀_lt hq_dvd_c₀
          have hdom : 3 ^ 7 * (162 * (k + 1) ^ 2) ^ 2 ≤ 2 ^ 7 * (2 * k + 2) ^ 14 := by rw [show 3 ^ 7 * (162 * (k + 1) ^ 2) ^ 2 = 57395628 * (k + 1) ^ 4 by ring]; exact pow14_dom_k83 (A := 57395628) (B := 2 ^ 7) hk3 (by norm_num)
          rw [hb_eq1]; exact lift_q3_Pk7_k83 hq_pr.pos (depth1_q_cube_lt_k83 (by omega) h2k2_q hq_pr hb₀_pos hb₀_od hc₀_lt hΔ₀ hq_dvd_c₀ (Or.inr rfl)) (le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hPk_le_q) (two_quad_lt_k83 hq3))) (by decide) hdom

private theorem kth_prime_core_k83 (n k C : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hk3 : 3 ≤ k) (hkω : k ≤ omega n)
    (hC_spec : (k = 3 ∧ C = 12500) ∨ C = (2 * k + 2) ^ 14) : (nthLargestPrimeFactor n k) ^ (8 * k + 3) < C * n ^ 4 := by
  have hC12500 : 12500 ≤ C := hC_spec.elim (fun ⟨_, h⟩ ↦ by rw [h]) (fun h ↦ by rw [h]; exact le_trans (by norm_num : 12500 ≤ 8 ^ 14) (Nat.pow_le_pow_left (by omega) 14))
  have hspec := nthLargestPrimeFactor_spec n hodd hperf; set Pk := nthLargestPrimeFactor n k
  obtain ⟨_, hPk_pr, hPk_od, hPk_3, _⟩ := hspec.2.1 k (by omega) hkω
  by_cases hsmall : C = (2 * k + 2) ^ 14 ∧ Pk < (2 * k + 2) ^ 2
  · obtain ⟨rfl, hPk_lt⟩ := hsmall
    have hsq : Pk ^ (8 * k + 2) < 64 * k ^ 6 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left (odd_perfect_kth_prime_pow_bound n k hodd hperf hk3 hkω) (by decide : 2 ≠ 0)
      rw [← pow_mul, show (4 * k + 1) * 2 = 8 * k + 2 by ring, show (8 * k ^ 3 * n ^ 2) ^ 2 = 64 * k ^ 6 * n ^ 4 by ring] at h; exact h
    have hdom : 64 * k ^ 6 * (2 * k + 2) ^ 2 ≤ (2 * k + 2) ^ 14 := by have := Nat.mul_le_mul_right ((2 * k + 2) ^ 2) (le_trans (Nat.pow_le_pow_left (show 2 * k ≤ 2 * k + 2 by omega) 6) (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 12))); linarith
    calc Pk ^ (8 * k + 3) = Pk ^ (8 * k + 2) * Pk := by rw [pow_succ]
      _ < (64 * k ^ 6 * (2 * k + 2) ^ 2) * n ^ 4 := by have := Nat.mul_lt_mul_of_lt_of_lt hsq hPk_lt; linarith
      _ ≤ (2 * k + 2) ^ 14 * n ^ 4 := Nat.mul_le_mul_right _ hdom
  set T : Finset ℕ := (Finset.Icc 1 k).image (fun i ↦ nthLargestPrimeFactor n i)
  have hinj : Set.InjOn (fun i ↦ nthLargestPrimeFactor n i) (Finset.Icc 1 k : Set ℕ) := fun i hi j hj heq ↦ by have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi); have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj); by_contra hne; exact (lt_or_gt_of_ne hne).elim (fun h ↦ absurd heq (hspec.2.2 i j hi'.1 h (le_trans hj'.2 hkω)).ne') (fun h ↦ absurd heq (hspec.2.2 j i hj'.1 h (le_trans hi'.2 hkω)).ne)
  have hT_card : T.card = k := by dsimp only [T]; rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hT_sub : T ⊆ n.primeFactors := fun r hr ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr; exact (hspec.2.1 i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hkω)).1
  have hT_spec : ∀ r ∈ T, r.Prime ∧ Odd r ∧ Pk ≤ r := fun r hr ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr; have hi' := Finset.mem_Icc.mp hi; obtain ⟨_, hpr, hod, _, _⟩ := hspec.2.1 i hi'.1 (le_trans hi'.2 hkω); exact ⟨hpr, hod, if hik : i = k then hik ▸ le_rfl else le_of_lt (hspec.2.2 i k hi'.1 (by omega) hkω)⟩
  have hT_dvd : (∏ r ∈ T, r ^ n.factorization r) ∣ n := by have hself := Nat.prod_factorization_pow_eq_self hperf.2.ne'; rw [Finsupp.prod, Nat.support_factorization] at hself; exact ⟨∏ r ∈ n.primeFactors \ T, r ^ n.factorization r, by rw [mul_comm, Finset.prod_sdiff hT_sub, hself]⟩
  by_cases hsum_hi : 2 * k + 1 ≤ ∑ r ∈ T, n.factorization r
  · have hle_n : Pk ^ (2 * k + 1) ≤ n := le_trans (by rw [Finset.prod_pow_eq_pow_sum]; exact Nat.pow_le_pow_right hPk_pr.pos hsum_hi) (le_trans (Finset.prod_le_prod fun r hr ↦ Nat.pow_le_pow_left (hT_spec r hr).2.2 _) (Nat.le_of_dvd hperf.2 hT_dvd))
    have h4 : Pk ^ (8 * k + 4) ≤ n ^ 4 := by have h := Nat.pow_le_pow_left hle_n 4; rw [← pow_mul, show (2 * k + 1) * 4 = 8 * k + 4 by ring] at h; exact h
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right hPk_pr.one_lt (by omega)) (le_trans h4 (by simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 4) (by omega : 1 ≤ C)))
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf; have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hn_fact : ∀ r, n.factorization r = P.α * P.p.factorization r + 2 * P.m.factorization r := fun r ↦ by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'), add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hval_p : n.factorization P.p = P.α := by have hm_p : P.m.factorization P.p = 0 := by rw [Nat.factorization_eq_zero_iff]; exact Or.inr (Or.inl (P.hp_prime.coprime_iff_not_dvd.mp P.hcop))
                                                rw [hn_fact, P.hp_prime.factorization_self, hm_p]; ring
  have hval_ne : ∀ r ∈ n.primeFactors, r ≠ P.p → r ∈ P.m.primeFactors ∧ n.factorization r = 2 * P.m.factorization r ∧ 1 ≤ P.m.factorization r := fun r hr hne ↦ by
    have hr_m : r ∈ P.m.primeFactors := ((omega_and_radical_eq_of_params n P).1 ▸ hr |> Finset.mem_insert.mp).resolve_left hne
    have hp_r : P.p.factorization r = 0 := by rw [Nat.factorization_eq_zero_iff]; exact Or.inr (Or.inl fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) P.hp_prime).mp hd))
    exact ⟨hr_m, by rw [hn_fact, hp_r]; ring, ((Nat.prime_of_mem_primeFactors hr_m).dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)⟩
  have hsum_er : ∀ (S : Finset ℕ) (s : ℕ), s ∈ S → (∀ r ∈ S, 2 ≤ n.factorization r) → 2 * (S.card - 1) + n.factorization s ≤ ∑ r ∈ S, n.factorization r := fun S s hs hge ↦ by
    rw [← Finset.add_sum_erase S (fun r ↦ n.factorization r) hs, add_comm]; exact Nat.add_le_add_left (le_trans (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hs, mul_comm]) (Finset.sum_le_sum fun r hr ↦ hge r (Finset.mem_of_mem_erase hr))) _
  have hσ_n : σ 1 n = 2 * n := by rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  by_cases hp_in : P.p ∈ T
  · set U := T.erase P.p; have hU_card : U.card = k - 1 := by dsimp only [U]; rw [Finset.card_erase_of_mem hp_in, hT_card]
    have hU_ge2 : ∀ s ∈ U, 2 ≤ n.factorization s := fun s hs ↦ by obtain ⟨_, h2, h1⟩ := hval_ne s (hT_sub (Finset.mem_of_mem_erase hs)) (Finset.mem_erase.mp hs).1; omega
    have hsum_sp : ∑ r ∈ T, n.factorization r = P.α + ∑ s ∈ U, n.factorization s := by rw [← Finset.add_sum_erase T (fun r ↦ n.factorization r) hp_in, hval_p]
    have hsum_U : 2 * (k - 1) ≤ ∑ s ∈ U, n.factorization s := le_trans (by rw [Finset.sum_const, smul_eq_mul, hU_card, mul_comm]) (Finset.sum_le_sum hU_ge2)
    have hα1 : P.α = 1 := by have := P.hα4; omega
    have hU_eq2 : ∀ s ∈ U, s ∈ P.m.primeFactors ∧ P.m.factorization s = 1 := fun s hs ↦ by
      obtain ⟨hm, h2, h1⟩ := hval_ne s (hT_sub (Finset.mem_of_mem_erase hs)) (Finset.mem_erase.mp hs).1; have hse := hsum_er U s hs hU_ge2; rw [hU_card] at hse; exact ⟨hm, by omega⟩
    have hU_sub_m : U ⊆ P.m.primeFactors := fun s hs ↦ (hU_eq2 s hs).1
    set A := P.p * ∏ s ∈ U, s ^ 2; set b := ∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s
    have hb_pos : 0 < b := Finset.prod_pos fun s hs ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hs).1).pos _
    have hm_eq : P.m = (∏ s ∈ U, s) * b := by
      have hself := Nat.prod_factorization_pow_eq_self hm_pos.ne'; rw [Finsupp.prod, Nat.support_factorization] at hself
      have hUp : ∏ s ∈ U, s ^ P.m.factorization s = ∏ s ∈ U, s := Finset.prod_congr rfl fun s hs ↦ by rw [(hU_eq2 s hs).2, pow_one]
      rw [← hself, ← Finset.prod_sdiff hU_sub_m, hUp, mul_comm]
    have hn_eq : n = A * b ^ 2 := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = A * b ^ 2; dsimp only [A]; rw [hα1, pow_one, hm_eq, mul_pow, Finset.prod_pow]; ring
    have hb_od : Odd b := odd_dvd_k83 hodd ⟨A * b, by rw [hn_eq]; ring⟩
    have hcop_Ab : Nat.Coprime A (b ^ 2) := ((P.hcop.coprime_dvd_right ⟨∏ s ∈ U, s, by change P.m = b * _; rw [hm_eq, mul_comm]⟩).mul_left
      (Nat.Coprime.prod_left fun s hs ↦ Nat.Coprime.prod_right fun t ht ↦
        ((Nat.coprime_primes (hT_spec s (Finset.mem_of_mem_erase hs)).1 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1)).mpr fun heq ↦ (Finset.mem_sdiff.mp ht).2 (heq ▸ hs)).pow 2 _)).pow_right 2
    have hσ_eq : σ 1 A * σ 1 (b ^ 2) = 2 * A * b ^ 2 := by rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_Ab, ← hn_eq, hσ_n, hn_eq]; ring
    have hA_pos : 0 < A := Nat.mul_pos P.hp_prime.pos (Finset.prod_pos fun s hs ↦ pow_pos (hT_spec s (Finset.mem_of_mem_erase hs)).1.pos 2)
    have hA_ge : Pk ^ (2 * k - 1) ≤ A := by
      rw [show 2 * k - 1 = 1 + 2 * (k - 1) by omega, pow_add, pow_one]
      exact Nat.mul_le_mul (hT_spec P.p hp_in).2.2 (le_trans (by rw [Finset.prod_const, hU_card, ← pow_mul]) (Finset.prod_le_prod fun s hs ↦ Nat.pow_le_pow_left (hT_spec s (Finset.mem_of_mem_erase hs)).2.2 2))
    have hA_pf : ∀ x ∈ A.primeFactors, Pk ≤ x := fun x hx ↦ by
      have hx_pr := Nat.prime_of_mem_primeFactors hx
      rcases hx_pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hx) with hxp | hxU
      · rw [(Nat.prime_dvd_prime_iff_eq hx_pr P.hp_prime).mp hxp]; exact (hT_spec P.p hp_in).2.2
      · obtain ⟨s, hs, hxs⟩ := prime_dvd_prod_k83 U (fun y ↦ y ^ 2) hx_pr hxU
        rw [(Nat.prime_dvd_prime_iff_eq hx_pr (hT_spec s (Finset.mem_of_mem_erase hs)).1).mp (hx_pr.dvd_of_dvd_pow hxs)]; exact (hT_spec s (Finset.mem_of_mem_erase hs)).2.2
    have hb_pf : b.primeFactors = P.m.primeFactors \ U := by
      dsimp only [b]; ext s; rw [Finset.mem_sdiff, Nat.mem_primeFactors]; constructor
      · rintro ⟨hs_pr, hs_dvd, _⟩; obtain ⟨t, ht, hst⟩ := prime_dvd_prod_k83 (P.m.primeFactors \ U) _ hs_pr hs_dvd
        rw [(Nat.prime_dvd_prime_iff_eq hs_pr (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1)).mp (hs_pr.dvd_of_dvd_pow hst)]; exact Finset.mem_sdiff.mp ht
      · rintro ⟨hs_m, hs_notU⟩; have hs_pr := Nat.prime_of_mem_primeFactors hs_m; have hfa := (hs_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hs_m)
        exact ⟨hs_pr, dvd_trans (dvd_pow_self s (by omega)) (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hs_m, hs_notU⟩)), hb_pos.ne'⟩
    have hb_lt_Pk : ∀ q ∈ b.primeFactors, q + 2 ≤ Pk := fun q hq ↦ by
      rw [hb_pf, Finset.mem_sdiff] at hq
      have hq_n : q ∈ n.primeFactors := (omega_and_radical_eq_of_params n P).1 ▸ Finset.mem_insert_of_mem hq.1
      have hq_notT : q ∉ T := fun hqT ↦ hq.2 (Finset.mem_erase.mpr ⟨fun heq ↦ (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (heq ▸ Nat.dvd_of_mem_primeFactors hq.1), hqT⟩)
      have hq_lt : q < Pk := by
        by_contra hge; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hq_n)
        have hlen : (n.primeFactors.sort (· ≥ ·)).length = omega n := Finset.length_sort (· ≥ ·)
        have hnth : nthLargestPrimeFactor n (j + 1) = q := by unfold nthLargestPrimeFactor; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]; exact hj_eq
        by_cases hjk : k < j + 1
        · have := hspec.2.2 k (j + 1) (by omega) hjk (by omega); rw [hnth] at this; omega
        · exact hq_notT (Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnth⟩)
      exact odd_ge_k83 (odd_dvd_k83 hodd (Nat.dvd_of_mem_primeFactors hq_n)) hPk_od hq_lt
    have hωb_eq : omega b = omega n - k := by have hωn := (omega_and_radical_eq_of_params n P).2.2.1; unfold omega at hωn ⊢; rw [hb_pf, Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub_m]; omega
    have hC_spec' : (k = 3 ∧ 13 ≤ Pk ∧ 3 ≤ omega b ∧ C = 12500) ∨ ((2 * k + 2) ^ 2 ≤ Pk ∧ C = (2 * k + 2) ^ 14) :=
      hC_spec.elim (fun ⟨hk3', hC'⟩ ↦ by subst hk3'; subst hC'; obtain ⟨hω6, hP3_13⟩ := p3_ge_13_k83 n hodd hperf; exact Or.inl ⟨rfl, hP3_13, by omega, rfl⟩)
        (fun hC' ↦ Or.inr ⟨by by_contra hlt; exact hsmall ⟨hC', by omega⟩, hC'⟩)
    have h2k_le_Pk : 2 * k ≤ Pk := hC_spec'.elim (fun ⟨_, h13, _, _⟩ ↦ by omega) (fun ⟨hsq, _⟩ ↦ by have := Nat.le_self_pow (by decide : 2 ≠ 0) (2 * k + 2); omega)
    obtain ⟨hbern, h2σA⟩ : (Pk - k) * σ 1 A < Pk * A ∧ 2 ∣ σ 1 A := by have h := sigma_A_lt_bernoulli_k83 hp_in (hT_spec P.p hp_in).2.1 (fun s hs ↦ ⟨(hT_spec s hs).1, (hT_spec s hs).2.2⟩) (by omega) (by omega); rwa [hT_card] at h
    have hA_lt_σA : A < σ 1 A := lt_sigma_k83 (lt_of_lt_of_le P.hp_prime.one_lt (Nat.le_mul_of_pos_right P.p (Finset.prod_pos fun s hs ↦ pow_pos (hT_spec s (Finset.mem_of_mem_erase hs)).1.pos 2)))
    have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := Nat.lt_of_mul_lt_mul_left (a := A) (by have := Nat.mul_lt_mul_of_pos_right hA_lt_σA (show 0 < σ 1 (b ^ 2) by obtain ⟨u, hu⟩ := odd_sigma_sq_k83 hb_od; omega); linarith)
    have hex_r : ∃ r ∈ T, r ∣ σ 1 (b ^ 2) := by
      by_contra hno; push Not at hno
      have hcop_Aσ : Nat.Coprime A (σ 1 (b ^ 2)) := (P.hp_prime.coprime_iff_not_dvd.mpr (hno P.p hp_in)).mul_left
        (Nat.Coprime.prod_left fun s hs ↦ ((hT_spec s (Finset.mem_of_mem_erase hs)).1.coprime_iff_not_dvd.mpr (hno s (Finset.mem_of_mem_erase hs))).pow_left 2)
      obtain ⟨σh, hσh⟩ := h2σA; have hbal : σh * σ 1 (b ^ 2) = A * b ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) (by rw [← mul_assoc, ← hσh, hσ_eq]; ring)
      have hpos : 0 < σh := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hσh; omega
      have h2A : 2 * A ≤ σ 1 A := by have := Nat.le_of_dvd hpos (hcop_Aσ.dvd_of_dvd_mul_right ⟨b ^ 2, hbal⟩); omega
      have := Nat.lt_of_mul_lt_mul_left (show A * (2 * (Pk - k)) < A * Pk by have := lt_of_le_of_lt (Nat.mul_le_mul_left _ h2A) hbern; linarith); omega
    obtain ⟨r, hr_T, hr_dvd⟩ := hex_r
    have hPk7 := kth_prime_case2_pow_seven_lt_k83 hk3 hA_pos hb_pos hb_od hσ_eq hσb_lt hbern hA_pf hb_lt_Pk (hT_spec r hr_T).1 (hT_spec r hr_T).2.2 hr_dvd hC_spec'
    calc Pk ^ (8 * k + 3) = Pk ^ 7 * (Pk ^ (2 * k - 1)) ^ 4 := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ < (C * b ^ 8) * A ^ 4 := Nat.mul_lt_mul_of_lt_of_le hPk7 (Nat.pow_le_pow_left hA_ge 4) (pow_pos hA_pos 4)
      _ = C * n ^ 4 := by rw [hn_eq]; ring
  · have hT_ge2 : ∀ s ∈ T, 2 ≤ n.factorization s := fun s hs ↦ by obtain ⟨_, h2, h1⟩ := hval_ne s (hT_sub hs) (fun heq ↦ hp_in (heq ▸ hs)); omega
    have hT_eq2 : ∀ s ∈ T, n.factorization s = 2 := fun s hs ↦ by have hse := hsum_er T s hs hT_ge2; rw [hT_card] at hse; have := hT_ge2 s hs; omega
    set A := ∏ s ∈ T, s ^ 2; have hA_eq : ∏ s ∈ T, s ^ n.factorization s = A := Finset.prod_congr rfl fun s hs ↦ by rw [hT_eq2 s hs]
    have hA_dvd : A ∣ n := hA_eq ▸ hT_dvd; set B := n / A; have hn_eq : n = A * B := (Nat.mul_div_cancel' hA_dvd).symm
    have hA_pos : 0 < A := Finset.prod_pos fun s hs ↦ pow_pos (hT_spec s hs).1.pos 2; have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd hperf.2 hA_dvd) hA_pos
    have hcop_AB : Nat.Coprime A B := Nat.Coprime.prod_left fun s hs ↦ ((hT_spec s hs).1.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hs3 : s ^ 3 ∣ n := by rw [hn_eq, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun x ↦ x ^ 2) hs) hd
      have := ((hT_spec s hs).1.pow_dvd_iff_le_factorization hperf.2.ne').mp hs3; have := hT_eq2 s hs; omega).pow_left 2
    have hσ_eq : σ 1 A * σ 1 B = 2 * A * B := by rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_AB, ← hn_eq, hσ_n, hn_eq]; ring
    have hp_dvd_n : P.p ∣ A * B := by
      rw [← hn_eq]; conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
    have hp_dvd_B : P.p ∣ B := (Nat.Coprime.prod_right fun s hs ↦ ((Nat.coprime_primes P.hp_prime (hT_spec s hs).1).mpr fun heq ↦ hp_in (heq ▸ hs)).pow_right 2).dvd_of_dvd_mul_left hp_dvd_n
    have hB_lt : B < σ 1 B := lt_sigma_k83 (lt_of_lt_of_le P.hp_prime.one_lt (Nat.le_of_dvd hB_pos hp_dvd_B))
    have hA_ge : Pk ^ (2 * k) ≤ A := le_trans (by rw [Finset.prod_const, hT_card, ← pow_mul]) (Finset.prod_le_prod fun s hs ↦ Nat.pow_le_pow_left (hT_spec s hs).2.2 2)
    have hA_lt : A < σ 1 A := lt_sigma_k83 (lt_of_lt_of_le (one_lt_pow₀ hPk_pr.one_lt (by omega)) hA_ge)
    have hσA_lt : σ 1 A < 2 * A := Nat.lt_of_mul_lt_mul_left (a := B) (by have := Nat.mul_lt_mul_of_pos_left hB_lt (by omega : 0 < σ 1 A); linarith)
    have hσB_lt : σ 1 B < 2 * B := Nat.lt_of_mul_lt_mul_left (a := A) (by have := Nat.mul_lt_mul_of_pos_right hA_lt (by omega : 0 < σ 1 B); linarith)
    have hex_q : ∃ q ∈ T, q ∣ σ 1 B := by
      by_contra hno; push Not at hno
      obtain ⟨u, hu⟩ : A ∣ σ 1 A := (Nat.Coprime.prod_left fun s hs ↦ ((hT_spec s hs).1.coprime_iff_not_dvd.mpr (hno s hs)).pow_left 2).dvd_of_dvd_mul_right ⟨2 * B, by rw [hσ_eq]; ring⟩
      have hu1 : 1 < u := Nat.lt_of_mul_lt_mul_left (by rw [mul_one, ← hu]; exact hA_lt); have hu2 : u < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hu, mul_comm]; exact hσA_lt); omega
    obtain ⟨q, hq_T, hq_dvd⟩ := hex_q
    have h2k1 : Pk ^ (2 * k + 1) < 2 * n := by have := Nat.mul_lt_mul_of_le_of_lt hA_ge (lt_of_le_of_lt (le_trans (hT_spec q hq_T).2.2 (Nat.le_of_dvd (by omega) hq_dvd)) hσB_lt) hA_pos; rw [pow_succ]; linarith
    have h8k4 : Pk ^ (8 * k + 4) < 16 * n ^ 4 := by have h := Nat.pow_lt_pow_left h2k1 (by decide : 4 ≠ 0); rw [← pow_mul, show (2 * k + 1) * 4 = 8 * k + 4 by ring, mul_pow] at h; linarith
    have h3le : 3 * Pk ^ (8 * k + 3) ≤ Pk ^ (8 * k + 4) := by
      conv_rhs => rw [show 8 * k + 4 = (8 * k + 3) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_right _ hPk_3
    exact lt_of_lt_of_le (by omega : Pk ^ (8 * k + 3) < 6 * n ^ 4) (Nat.mul_le_mul_right _ (by omega))

/-! ### Block 3 — Public World-Record Theorems, Ochem–Rao Const-1, `37/62` Coupling, & Anti-Spoof -/

/-- **[Unconditional World Record on `P₃(n)` (`4/27 < 2/13`), ZERO Residual]**. -/
theorem odd_perfect_third_prime_pow_twentyseven_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 3) ^ 27 < 12500 * n ^ 4 :=
  kth_prime_core_k83 n 3 12500 hodd hperf le_rfl (by have := kuhnel_omega_ge_six n hodd hperf; omega) (Or.inl ⟨rfl, rfl⟩)

/-- **[Universal World Record on `P_k(n)` (`4/(8k+3) < 2/(4k+1)` for ALL `3 ≤ k ≤ ω(n)`)]**. -/
theorem odd_perfect_kth_prime_pow_eight_k_add_three_lt (n k : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (hk3 : 3 ≤ k) (hkω : k ≤ omega n) :
    (nthLargestPrimeFactor n k) ^ (8 * k + 3) < (2 * k + 2) ^ 14 * n ^ 4 :=
  kth_prime_core_k83 n k ((2 * k + 2) ^ 14) hodd hperf hk3 hkω (Or.inr rfl)

/-- **[Unconditional World Record on `P₄(n)` (`4/35 < 2/17`)]**. -/
theorem odd_perfect_fourth_prime_pow_thirtyfive_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 4) ^ 35 < 10 ^ 14 * n ^ 4 :=
  odd_perfect_kth_prime_pow_eight_k_add_three_lt n 4 hodd hperf (by decide) (by have := kuhnel_omega_ge_six n hodd hperf; omega)

private theorem const_one_lift_k83 {P n C k e : ℕ} (hP : 1 ≤ P) (hbound : P ^ (8 * k + 3) < C * n ^ 4)
    (hCe : C ^ (6 * k + 2) ≤ 10 ^ e) (he : e ≤ 2200) (hn : 10 ^ 2200 < n) : P ^ (6 * k + 2) < n ^ 3 ∧ P ^ (4 * k + 1) < n ^ 2 := by
  have hC : C ^ (6 * k + 2) ≤ n := le_trans hCe (le_trans (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 10) he) (le_of_lt hn))
  have hpow : (P ^ (6 * k + 2)) ^ (8 * k + 3) < (n ^ 3) ^ (8 * k + 3) :=
    calc (P ^ (6 * k + 2)) ^ (8 * k + 3) = (P ^ (8 * k + 3)) ^ (6 * k + 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (C * n ^ 4) ^ (6 * k + 2) := Nat.pow_lt_pow_left hbound (by omega)
      _ = C ^ (6 * k + 2) * n ^ (4 * (6 * k + 2)) := by rw [mul_pow, ← pow_mul]
      _ ≤ n * n ^ (4 * (6 * k + 2)) := Nat.mul_le_mul_right _ hC
      _ = (n ^ 3) ^ (8 * k + 3) := by rw [← pow_succ', ← pow_mul]; congr 1; ring
  have h3 : P ^ (6 * k + 2) < n ^ 3 := by by_contra hle; exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) _) hpow
  have h2 : P ^ (4 * k + 1) < n ^ 2 := by
    have hsq : (P ^ (4 * k + 1)) ^ 3 < (n ^ 2) ^ 3 :=
      calc (P ^ (4 * k + 1)) ^ 3 = P ^ (12 * k + 3) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (P ^ (6 * k + 2)) ^ 2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right hP (by omega)
        _ < (n ^ 3) ^ 2 := Nat.pow_lt_pow_left h3 (by decide : 2 ≠ 0)
        _ = (n ^ 2) ^ 3 := by ring
    by_contra hle; exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 3) hsq
  exact ⟨h3, h2⟩

/-- **[Ochem–Rao (`n > 10 ^ 2200`) Constant-1 Upgrades for `P₃, P₄, P₅`]**. -/
theorem odd_perfect_third_fourth_fifth_ochem_rao_const_one (hOR : OchemRaoUpdatedLowerBoundStmt) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 3) ^ 20 < n ^ 3 ∧ (nthLargestPrimeFactor n 4) ^ 26 < n ^ 3 ∧ (nthLargestPrimeFactor n 5) ^ 32 < n ^ 3 ∧
    (nthLargestPrimeFactor n 3) ^ 13 < n ^ 2 ∧ (nthLargestPrimeFactor n 4) ^ 17 < n ^ 2 ∧ (nthLargestPrimeFactor n 5) ^ 21 < n ^ 2 := by
  have hn := (hOR n hodd hperf).1; have hω6 := kuhnel_omega_ge_six n hodd hperf; have hspec := nthLargestPrimeFactor_spec n hodd hperf
  have h3 := const_one_lift_k83 (k := 3) (e := 5 * 20) (hspec.2.1 3 (by decide) (by omega)).2.1.pos (odd_perfect_third_prime_pow_twentyseven_lt n hodd hperf) (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) 20) (by decide) hn
  have h4 := const_one_lift_k83 (k := 4) (e := 14 * 26) (hspec.2.1 4 (by decide) (by omega)).2.1.pos (odd_perfect_fourth_prime_pow_thirtyfive_lt n hodd hperf) (by rw [pow_mul]) (by decide) hn
  have h5 := const_one_lift_k83 (k := 5) (e := 2 * 14 * 32) (hspec.2.1 5 (by decide) (by omega)).2.1.pos (odd_perfect_kth_prime_pow_eight_k_add_three_lt n 5 hodd hperf (by decide) (by omega)) (by rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) 14) 32) (by decide) hn
  exact ⟨h3.1, h4.1, h5.1, h3.2, h4.2, h5.2⟩

/-- **[Unconditional Coupling: `4/21`, `4/27`, `4/35` Individual Records + `37/62` Top-4 Product]**. -/
theorem odd_perfect_top_four_and_kth_prime_world_record_coupling (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 2) ^ 21 < 2700 * n ^ 4 ∧ (nthLargestPrimeFactor n 3) ^ 27 < 12500 * n ^ 4 ∧ (nthLargestPrimeFactor n 4) ^ 35 < 10 ^ 14 * n ^ 4 ∧
    15 ^ 62 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 62 < n ^ 37 ∧
    (NielsenOmegaGeTenStmt → 692835 ^ 62 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 * nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 62 < n ^ 37) := by
  have h62 := odd_perfect_top_k_and_top_four_prod_pow_62_lt n 4 hodd hperf
  exact ⟨odd_perfect_second_prime_pow_twentyone_lt n hodd hperf, odd_perfect_third_prime_pow_twentyseven_lt n hodd hperf, odd_perfect_fourth_prime_pow_thirtyfive_lt n hodd hperf, h62.2.1, h62.2.2⟩

/-- **[Anti-Spoof Filter on Descartes' Spoof (`198585576189 = 3²·7²·11²·13²·19²·61`)]**. -/
theorem descartesSpoof_kth_prime_world_record_filter :
    let N := (spoofValue descartesSpoof).natAbs
    N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    nthLargestPrimeFactor N 1 = 61 ∧ nthLargestPrimeFactor N 2 = 19 ∧ nthLargestPrimeFactor N 3 = 13 ∧ nthLargestPrimeFactor N 4 = 11 ∧
    (nthLargestPrimeFactor N 3) ^ 27 < 12500 * N ^ 4 ∧ (nthLargestPrimeFactor N 4) ^ 35 < 10 ^ 14 * N ^ 4 ∧
    15 ^ 62 * (nthLargestPrimeFactor N 1 * nthLargestPrimeFactor N 2 * nthLargestPrimeFactor N 3 * nthLargestPrimeFactor N 4) ^ 62 < N ^ 37 ∧
    N ^ 37 < (22021 * 13 * 11 * 7) ^ 62 := by
  intro N; obtain ⟨hN, hP1, hP2, hP3, hP4, _⟩ := descartesSpoof_second_prime_and_top_k_filter
  exact ⟨hN, by norm_num, by norm_num, hP1, hP2, hP3, hP4, by dsimp only [N]; rw [hP3, hN]; norm_num,
    by dsimp only [N]; rw [hP4, hN]; norm_num, by dsimp only [N]; rw [hP1, hP2, hP3, hP4, hN]; norm_num, by dsimp only [N]; rw [hN]; norm_num⟩

end Strategy.Proofs
