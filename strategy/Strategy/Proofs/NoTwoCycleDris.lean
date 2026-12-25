module

public import Strategy.CanonicalForm
public import Strategy.Proofs.AlphaGeFiveStructure
public import Assumptions.Proofs.Euler
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Pivot-set `H = 1` theorem (`5 ≤ α`, `H = 1` ⟹ `p ^ α < m`)

Notation: `n = p^α m²`, `h = σ(p^α)/2 = s v²`, `S_p` = primes `q ∣ m` with `p ∣ σ(q^{2 e_q})`,
`Q = ∏_{q ∈ S_p} q^{e_q}`, `b = m / Q`, `H = ∏_{q ∈ S_p} q^{v_q(h)}`.

Independent derivation (no gcd-bookkeeping `G, K', ρ` is needed):
with `σ(Q²) = p^α K` (valuation conservation) and `b² = h T` when `H = 1`:

* `K σ(b²) = Q² T` (from `σ(m²) = p^α s u²`, `m² = (s u²) h`);
* `σ(Q²) < 2 Q²` (from `σ(m²) < 2 m²` and `σ(b²) ≥ b²`), hence `K T p^{2α} < 4 m²`;
* `K T ≥ 5` gives `p^{2α} < m²`; otherwise `T = 1` (contradicts `s ≠ 1`, i.e. `α ≥ 5`
  via Ljunggren) or `(K, T) = (1, 3)` where `3 ∣ b`, `13 b² ≤ 9 σ(b²)` yields
  `39 p^{2α} < 36 m²`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped sigma

/-- Local copy of `σ(q^(k+1)) = σ(q^k) + q^(k+1)`. -/
theorem notwo_sigma_pow_succ {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ (k + 1)) = σ 1 (q ^ k) + q ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq, sum_range_succ _ (k + 1)]

/-- `σ(q^k) > 0`. -/
theorem notwo_sigma_pos {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_apply_prime_pow hq]
  exact Finset.sum_pos (fun i _ => pow_pos hq.pos i) ⟨0, mem_range.2 (Nat.succ_pos k)⟩

/-- `σ(q^{2e})` is odd. -/
theorem notwo_sigma_pow_even_odd {q : ℕ} (hq : q.Prime) (e : ℕ) : Odd (σ 1 (q ^ (2 * e))) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h2 : 2 * (e + 1) = (2 * e + 1) + 1 := by omega
    rw [h2, notwo_sigma_pow_succ hq, notwo_sigma_pow_succ hq, add_assoc]
    have hev : Even (q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1)) := by
      rcases Nat.even_or_odd q with h | h
      · exact Even.add (h.pow_of_ne_zero (by omega)) (h.pow_of_ne_zero (by omega))
      · exact Odd.add_odd (h.pow) (h.pow)
    exact ih.add_even hev

/-- `σ` of a product of prime powers (squared), prime-by-prime. -/
theorem notwo_sigma_prod_sq (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ) :
    σ 1 ((∏ q ∈ S, q ^ e q) ^ 2) = ∏ q ∈ S, σ 1 (q ^ (2 * e q)) := by
  have h1 : (∏ q ∈ S, q ^ e q) ^ 2 = ∏ q ∈ S, q ^ (2 * e q) := by
    rw [← Finset.prod_pow]
    exact prod_congr rfl fun q _ => by rw [← pow_mul, mul_comm]
  rw [h1]
  exact isMultiplicative_sigma.map_prod (fun q ↦ q ^ (2 * e q)) S
    fun p hp q hq hpq ↦ ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq).pow _ _

/-- `σ((∏ q^{e_q})²)` is odd. -/
theorem notwo_sigma_prod_sq_odd (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ) :
    Odd (σ 1 ((∏ q ∈ S, q ^ e q) ^ 2)) := by
  rw [notwo_sigma_prod_sq S hS e]
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one ?_
  exact fun q hq => notwo_sigma_pow_even_odd (hS q hq) _

/-- `N ≤ σ(N)`. -/
theorem notwo_le_sigma {N : ℕ} (hN : N ≠ 0) : N ≤ σ 1 N := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.2 ⟨dvd_refl N, hN⟩)

/-- `9 ∣ N → 13 N ≤ 9 σ(N)`. -/
theorem notwo_sigma_nine {N : ℕ} (hN : N ≠ 0) (h9 : 9 ∣ N) : 13 * N ≤ 9 * σ 1 N := by
  obtain ⟨M, rfl⟩ := h9
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  rw [sigma_one_apply]
  have hsub : ({M, 3 * M, 9 * M} : Finset ℕ) ⊆ (9 * M).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    rcases hd with rfl | rfl | rfl
    · exact ⟨9, by ring⟩
    · exact ⟨3, by ring⟩
    · exact dvd_refl _
  have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  have hsum : ∑ d ∈ ({M, 3 * M, 9 * M} : Finset ℕ), d = M + (3 * M + 9 * M) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  simp only [hsum] at hle
  omega

/-- `b² = s v²`, `s` squarefree ⟹ `s = 1`. -/
theorem notwo_sq_eq_mul_sq {s v b : ℕ} (hs : Squarefree s) (hv : 0 < v)
    (h : b ^ 2 = s * v ^ 2) : s = 1 := by
  have hvb : v ∣ b := by
    have : v ^ 2 ∣ b ^ 2 := ⟨s, by rw [h]; ring⟩
    exact (Nat.pow_dvd_pow_iff (by norm_num)).1 this
  obtain ⟨c, rfl⟩ := hvb
  have hs2 : s = c * c := by
    have : v ^ 2 * (c * c) = v ^ 2 * s := by rw [mul_pow] at h; linarith
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hv 2) this).symm
  have hc : IsUnit c := hs c (by rw [hs2])
  rw [hs2, Nat.isUnit_iff.1 hc]

/-- **Core arithmetic lemma** (pure `ℕ`): see the module docstring. -/
theorem notwo_core {a h Q b K T σB : ℕ} (hQ : 0 < Q) (hb : 0 < b)
    (hah : a < 2 * h) (hlt : a * K * σB < 2 * (Q ^ 2 * b ^ 2)) (hbσ : b ^ 2 ≤ σB)
    (hT : b ^ 2 = h * T) (hKσ : K * σB = Q ^ 2 * T)
    (hKodd : Odd K) (hσBodd : Odd σB) (hT1 : T ≠ 1)
    (h3 : 3 ∣ b → 13 * b ^ 2 ≤ 9 * σB) :
    a ^ 2 < (Q * b) ^ 2 := by
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have hQ2 : 0 < Q ^ 2 := pow_pos hQ 2
  have haK : a * K < 2 * Q ^ 2 := by
    have h1 : a * K * b ^ 2 < 2 * Q ^ 2 * b ^ 2 := by
      calc a * K * b ^ 2 ≤ a * K * σB := Nat.mul_le_mul_left _ hbσ
        _ < 2 * (Q ^ 2 * b ^ 2) := hlt
        _ = 2 * Q ^ 2 * b ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have haT : a * T < 2 * b ^ 2 := by
    have hTpos : 0 < T := by
      rcases Nat.eq_zero_or_pos T with h0 | h0
      · rw [h0, mul_zero] at hT; omega
      · exact h0
    calc a * T < 2 * h * T := Nat.mul_lt_mul_of_pos_right hah hTpos
      _ = 2 * b ^ 2 := by rw [hT]; ring
  have hA2 : K * T * a ^ 2 < 4 * (Q * b) ^ 2 := by
    have := Nat.mul_lt_mul'' haK haT
    calc K * T * a ^ 2 = (a * K) * (a * T) := by ring
      _ < 2 * Q ^ 2 * (2 * b ^ 2) := this
      _ = 4 * (Q * b) ^ 2 := by ring
  have hK1 : 1 ≤ K := by
    obtain ⟨k, hk⟩ := hKodd; omega
  have hTodd : Odd T := by
    have : Odd (Q ^ 2 * T) := hKσ ▸ hKodd.mul hσBodd
    exact (Nat.odd_mul.1 this).2
  have hT3 : 3 ≤ T := by
    obtain ⟨t, ht⟩ := hTodd; omega
  by_cases hKT : 5 ≤ K * T
  · have h5 : 5 * a ^ 2 ≤ K * T * a ^ 2 := Nat.mul_le_mul_right _ hKT
    linarith [Nat.zero_le (a ^ 2)]
  · have hKT' : K * T < 5 := by omega
    have hK1' : K = 1 := by
      obtain ⟨k, hk⟩ := hKodd
      by_contra hne
      have hk3 : 3 ≤ K := by omega
      have : 3 * 3 ≤ K * T := Nat.mul_le_mul hk3 hT3
      omega
    subst hK1'
    have hT3' : T = 3 := by
      obtain ⟨t, ht⟩ := hTodd
      omega
    subst hT3'
    have hσ : σB = Q ^ 2 * 3 := by simpa using hKσ
    have hb3 : 3 ∣ b := by
      have : 3 ∣ b ^ 2 := ⟨h, by rw [hT]; ring⟩
      exact Nat.prime_three.dvd_of_dvd_pow this
    have h13 := h3 hb3
    have h13a : 13 * b ^ 2 * a ≤ 9 * σB * a := Nat.mul_le_mul_right _ h13
    have h18 : 13 * a < 18 * Q ^ 2 := by
      have h1 : 13 * a * b ^ 2 < 18 * Q ^ 2 * b ^ 2 := by
        calc 13 * a * b ^ 2 = 13 * b ^ 2 * a := by ring
          _ ≤ 9 * σB * a := h13a
          _ = 9 * (a * 1 * σB) := by ring
          _ < 9 * (2 * (Q ^ 2 * b ^ 2)) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by norm_num)
            simpa using hlt
          _ = 18 * Q ^ 2 * b ^ 2 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have h2b : 3 * a < 2 * b ^ 2 := by rw [hT]; omega
    have := Nat.mul_lt_mul'' h18 h2b
    nlinarith

/-- Local copy of the deficiency inequality `σ(m²) < 2 m²`. -/
theorem notwo_sigma_m_lt {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, P.α = k + 1 := ⟨P.α - 1, by have := P.hα4; omega⟩
  have hsm := P.hsigma_m
  have hsp := P.hsigma_p
  have h1 := notwo_sigma_pow_succ P.hp_prime k
  rw [hk] at hsm hsp
  have h2 : σ 1 (P.p ^ k) + P.p ^ (k + 1) = 2 * P.s * P.v ^ 2 := by rw [← hsp, h1]
  have hm : P.m = P.s * P.u * P.v := rfl
  have hpos : 0 < σ 1 (P.p ^ k) := notwo_sigma_pos P.hp_prime k
  have hsu : 0 < P.s * P.u ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  rw [hsm, hm]
  calc P.p ^ (k + 1) * P.s * P.u ^ 2
      < P.s * P.u ^ 2 * (σ 1 (P.p ^ k) + P.p ^ (k + 1)) := by nlinarith
    _ = 2 * (P.s * P.u * P.v) ^ 2 := by rw [h2]; ring

/-- `p ^ α < σ(p ^ α) = 2 s v²`. -/
theorem notwo_pa_lt {n : ℕ} (P : OddPerfectParams n) : P.p ^ P.α < 2 * (P.s * P.v ^ 2) := by
  obtain ⟨k, hk⟩ : ∃ k, P.α = k + 1 := ⟨P.α - 1, by have := P.hα4; omega⟩
  have hsp := P.hsigma_p
  have h1 := notwo_sigma_pow_succ P.hp_prime k
  have hpos := notwo_sigma_pos P.hp_prime k
  rw [hk] at hsp ⊢
  have : σ 1 (P.p ^ (k + 1)) = 2 * (P.s * P.v ^ 2) := by rw [hsp]; ring
  omega

/-- **Core theorem** with an arbitrary splitting `S ⊆ primeFactors m` that contains every
pivot prime and avoids the prime divisors of `h = s v²`. -/
theorem notwo_main {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (S : Finset ℕ) (hS : S ⊆ P.m.primeFactors)
    (hnS : ∀ q ∈ P.m.primeFactors, q ∉ S →
      ¬ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (hH : ∀ q ∈ S, ¬ q ∣ P.s * P.v ^ 2) : P.p ^ P.α < P.m := by
  classical
  have hp := P.hp_prime
  have hm0 : P.m ≠ 0 := mul_ne_zero (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne'
  have hpf : ∀ q ∈ P.m.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = ∏ q ∈ S, q ^ P.m.factorization q := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = ∏ q ∈ P.m.primeFactors \ S, q ^ P.m.factorization q := ⟨_, rfl⟩
  have hmQb : P.m = Q * b := by
    have h1 : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hm0
    rw [hQdef, hbdef, mul_comm, Finset.prod_sdiff hS, h1]
  have hcop : Nat.Coprime Q b := by
    rw [hQdef, hbdef]
    refine Nat.Coprime.prod_left (fun q hq => Nat.Coprime.prod_right (fun r hr => ?_))
    have hqne : q ≠ r := fun h => (Finset.mem_sdiff.1 hr).2 (h ▸ hq)
    exact ((Nat.coprime_primes (hpf q (hS hq)) (hpf r (Finset.mem_sdiff.1 hr).1)).2 hqne).pow _ _
  have hQ0 : 0 < Q := by
    rw [hQdef]; exact Finset.prod_pos fun q hq => pow_pos (hpf q (hS hq)).pos _
  have hb0 : 0 < b := by
    rw [hbdef]
    exact Finset.prod_pos fun q hq => pow_pos (hpf q (Finset.mem_sdiff.1 hq).1).pos _
  have hSpr : ∀ q ∈ S, q.Prime := fun q hq => hpf q (hS hq)
  have hDpr : ∀ q ∈ P.m.primeFactors \ S, q.Prime := fun q hq => hpf q (Finset.mem_sdiff.1 hq).1
  have hσm : σ 1 (P.m ^ 2) = σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by
    rw [hmQb, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hpσB : ¬ P.p ∣ σ 1 (b ^ 2) := by
    rw [hbdef, notwo_sigma_prod_sq _ hDpr]
    intro hd
    obtain ⟨r, hr, hrd⟩ := hp.prime.exists_mem_finset_dvd hd
    exact hnS r (Finset.mem_sdiff.1 hr).1 (Finset.mem_sdiff.1 hr).2 hrd
  have hpαQ : P.p ^ P.α ∣ σ 1 (Q ^ 2) := by
    have h1 : P.p ^ P.α ∣ σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by
      rw [← hσm, P.hsigma_m]; exact ⟨P.s * P.u ^ 2, by ring⟩
    exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpσB)).dvd_of_dvd_mul_right h1
  obtain ⟨K, hK⟩ := hpαQ
  have hQodd : Odd (σ 1 (Q ^ 2)) := by
    rw [hQdef]; exact notwo_sigma_prod_sq_odd S hSpr _
  have hBodd : Odd (σ 1 (b ^ 2)) := by
    rw [hbdef]; exact notwo_sigma_prod_sq_odd _ hDpr _
  have hKodd : Odd K := by rw [hK] at hQodd; exact (Nat.odd_mul.1 hQodd).2
  -- `h ∣ b²`
  have hhcop : Nat.Coprime (P.s * P.v ^ 2) (Q ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [hQdef]
    refine Nat.Coprime.prod_right fun q hq => ?_
    exact (((Nat.Prime.coprime_iff_not_dvd (hSpr q hq)).2 (hH q hq)).symm).pow_right _
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by
    show (P.s * P.u * P.v) ^ 2 = _; ring
  have hhb : P.s * P.v ^ 2 ∣ b ^ 2 := by
    have h1 : P.s * P.v ^ 2 ∣ Q ^ 2 * b ^ 2 := by
      rw [← mul_pow, ← hmQb, hm2]; exact ⟨_, rfl⟩
    exact hhcop.dvd_of_dvd_mul_left h1
  obtain ⟨T, hT⟩ := hhb
  have hh0 : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hpa0 : 0 < P.p ^ P.α := pow_pos hp.pos _
  -- `K σ(b²) = s u² = Q² T`
  have hKs : K * σ 1 (b ^ 2) = P.s * P.u ^ 2 := by
    have h1 : P.p ^ P.α * (K * σ 1 (b ^ 2)) = P.p ^ P.α * (P.s * P.u ^ 2) := by
      calc P.p ^ P.α * (K * σ 1 (b ^ 2)) = σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by rw [hK]; ring
        _ = σ 1 (P.m ^ 2) := hσm.symm
        _ = P.p ^ P.α * (P.s * P.u ^ 2) := by rw [P.hsigma_m]; ring
    exact Nat.eq_of_mul_eq_mul_left hpa0 h1
  have hKQ : K * σ 1 (b ^ 2) = Q ^ 2 * T := by
    have h1 : (P.s * P.v ^ 2) * (P.s * P.u ^ 2) = (P.s * P.v ^ 2) * (Q ^ 2 * T) := by
      calc (P.s * P.v ^ 2) * (P.s * P.u ^ 2) = P.m ^ 2 := hm2.symm
        _ = Q ^ 2 * b ^ 2 := by rw [hmQb, mul_pow]
        _ = (P.s * P.v ^ 2) * (Q ^ 2 * T) := by rw [hT]; ring
    rw [hKs]; exact Nat.eq_of_mul_eq_mul_left hh0 h1
  have hT1 : T ≠ 1 := by
    rintro rfl
    have hs1 : P.s = 1 := notwo_sq_eq_mul_sq P.hs_squarefree P.hv_pos (by rw [hT]; ring)
    exact (alpha_ge_five_s_arith_structure n hodd hperf P hα5).1 hs1
  have hlt : P.p ^ P.α * K * σ 1 (b ^ 2) < 2 * (Q ^ 2 * b ^ 2) := by
    have h1 := notwo_sigma_m_lt P
    rw [hσm, hK, hmQb, mul_pow] at h1
    exact h1
  have hbσ : b ^ 2 ≤ σ 1 (b ^ 2) := notwo_le_sigma (pow_pos hb0 2).ne'
  have h3 : 3 ∣ b → 13 * b ^ 2 ≤ 9 * σ 1 (b ^ 2) := by
    intro h3b
    exact notwo_sigma_nine (pow_pos hb0 2).ne' (by
      obtain ⟨c, rfl⟩ := h3b; exact ⟨c ^ 2, by ring⟩)
  have hcore := notwo_core (a := P.p ^ P.α) (h := P.s * P.v ^ 2) hQ0 hb0 (notwo_pa_lt P)
    hlt hbσ hT hKQ hKodd hBodd hT1 h3
  rw [← hmQb] at hcore
  by_contra hcon
  have : P.m ^ 2 ≤ (P.p ^ P.α) ^ 2 := Nat.pow_le_pow_left (not_lt.1 hcon) 2
  omega

open Classical in
/-- Pivot set `S_p`: prime divisors `q` of `m` with `p ∣ σ(q^{2 e_q})`. -/
@[expose] noncomputable def pivotSet {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
  P.m.primeFactors.filter fun q => P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))

/-- `H = ∏_{q ∈ S_p} q ^ {v_q(h)}`, `h = σ(p^α)/2 = s v²`. -/
@[expose] noncomputable def pivotH {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  ∏ q ∈ pivotSet P, q ^ padicValNat q (P.s * P.v ^ 2)

/-- `H = 1` means no pivot prime divides `h`. -/
theorem pivotH_eq_one_imp {n : ℕ} (P : OddPerfectParams n) (hH : pivotH P = 1) :
    ∀ q ∈ pivotSet P, ¬ q ∣ P.s * P.v ^ 2 := by
  intro q hq hqd
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.1 hq).1
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have : Fact q.Prime := ⟨hqp⟩
  have hh0 : P.s * P.v ^ 2 ≠ 0 := (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
  have hdvd : q ^ padicValNat q (P.s * P.v ^ 2) ∣ 1 := by
    rw [← hH]; exact Finset.dvd_prod_of_mem _ hq
  have h1 : q ^ padicValNat q (P.s * P.v ^ 2) = 1 := Nat.dvd_one.1 hdvd
  have hv : padicValNat q (P.s * P.v ^ 2) = 0 := by
    rcases Nat.pow_eq_one.1 h1 with h | h
    · exact absurd h hqp.ne_one
    · exact h
  rw [Nat.padicValNat_def] at hv
  exact ((dvd_iff_multiplicity_ne_zero hh0).1 hqd) hv

/-- **THM A3** (`H = 1`): for an odd perfect number with `5 ≤ α` and `H = 1`, `p ^ α < m`. -/
theorem notwo_A3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hH : pivotH P = 1) : P.p ^ P.α < P.m := by
  refine notwo_main hodd hperf P hα5 (pivotSet P) (Finset.filter_subset _ _) ?_
    (pivotH_eq_one_imp P hH)
  intro q hq hnq hd
  exact hnq (Finset.mem_filter.2 ⟨hq, hd⟩)

/-- Integer geometric-sum identity `σ(x^n) (x - 1) = x^(n+1) - 1` for `x` prime. -/
theorem notwo_sigma_mul_pred_int {x : ℕ} (hx : x.Prime) (n : ℕ) :
    ((σ 1 (x ^ n) : ℕ) : ℤ) * ((x : ℤ) - 1) = (x : ℤ) ^ (n + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hx]
  push_cast
  exact geom_sum_mul (x : ℤ) (n + 1)

/-- **THM B1** (`|S_p| = 1`, `S_p = {q}`): with `σ(q^{2e}) = p^α k` and `c = v_q(h)`,
`q^c ∣ (q - 1) k + p` (in `ℤ`).  Needs no hypothesis on `α`. -/
theorem notwo_B1 {n : ℕ} (P : OddPerfectParams n) {q : ℕ} (hS : pivotSet P = {q}) :
    q.Prime ∧ q ≠ P.p ∧ ∃ k : ℕ, σ 1 (q ^ (2 * P.m.factorization q)) = P.p ^ P.α * k ∧
      ((q : ℤ) ^ padicValNat q (P.s * P.v ^ 2)) ∣ ((q : ℤ) - 1) * k + P.p := by
  classical
  have hp := P.hp_prime
  have hm0 : P.m ≠ 0 := mul_ne_zero (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne'
  have hqS : q ∈ pivotSet P := by rw [hS]; exact Finset.mem_singleton_self q
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.1 hqS).1
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hqne : q ≠ P.p := by
    rintro rfl
    have := Nat.Coprime.eq_one_of_dvd P.hcop (Nat.dvd_of_mem_primeFactors hqm)
    exact hqp.one_lt.ne' this
  have hpf : ∀ r ∈ P.m.primeFactors, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors hr
  -- divisibility `p^α ∣ σ(q^{2e})`
  have hsub : ({q} : Finset ℕ) ⊆ P.m.primeFactors := by
    rw [Finset.singleton_subset_iff]; exact hqm
  have hnS : ∀ r ∈ P.m.primeFactors, r ∉ ({q} : Finset ℕ) →
      ¬ P.p ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
    intro r hr hrq hd
    apply hrq
    rw [← hS]
    exact Finset.mem_filter.2 ⟨hr, hd⟩
  have hdivα : P.p ^ P.α ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
    obtain ⟨Q, hQdef⟩ : ∃ Q, Q = q ^ P.m.factorization q := ⟨_, rfl⟩
    obtain ⟨b, hbdef⟩ : ∃ b, b = ∏ r ∈ P.m.primeFactors \ {q}, r ^ P.m.factorization r :=
      ⟨_, rfl⟩
    have hmQb : P.m = Q * b := by
      have h1 : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hm0
      rw [hQdef, hbdef, mul_comm, ← Finset.prod_singleton (fun r => r ^ P.m.factorization r) q,
        Finset.prod_sdiff hsub, h1]
    have hcop : Nat.Coprime Q b := by
      rw [hQdef, hbdef]
      refine Nat.Coprime.prod_right (fun r hr => ?_)
      have hrq : q ≠ r := fun h => (Finset.mem_sdiff.1 hr).2 (by rw [← h]; exact Finset.mem_singleton_self q)
      exact ((Nat.coprime_primes hqp (hpf r (Finset.mem_sdiff.1 hr).1)).2 hrq).pow _ _
    have hDpr : ∀ r ∈ P.m.primeFactors \ {q}, r.Prime :=
      fun r hr => hpf r (Finset.mem_sdiff.1 hr).1
    have hσm : σ 1 (P.m ^ 2) = σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by
      rw [hmQb, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
    have hpσB : ¬ P.p ∣ σ 1 (b ^ 2) := by
      rw [hbdef, notwo_sigma_prod_sq _ hDpr]
      intro hd
      obtain ⟨r, hr, hrd⟩ := hp.prime.exists_mem_finset_dvd hd
      exact hnS r (Finset.mem_sdiff.1 hr).1 (Finset.mem_sdiff.1 hr).2 hrd
    have h1 : P.p ^ P.α ∣ σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by
      rw [← hσm, P.hsigma_m]; exact ⟨P.s * P.u ^ 2, by ring⟩
    have h2 := (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpσB)).dvd_of_dvd_mul_right h1
    have hQ2 : σ 1 (Q ^ 2) = σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [hQdef, ← pow_mul, mul_comm]
    rwa [hQ2] at h2
  obtain ⟨k, hk⟩ := hdivα
  refine ⟨hqp, hqne, k, hk, ?_⟩
  -- exponent bound `c ≤ 2e`
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by
    show (P.s * P.u * P.v) ^ 2 = _; ring
  have hcd : q ^ padicValNat q (P.s * P.v ^ 2) ∣ P.s * P.v ^ 2 := by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
  have hcm : q ^ padicValNat q (P.s * P.v ^ 2) ∣ P.m ^ 2 := by
    rw [hm2]; exact hcd.mul_right _
  have hfac2 : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
    rw [Nat.factorization_pow]; simp
  have hc : padicValNat q (P.s * P.v ^ 2) ≤ 2 * P.m.factorization q := by
    rw [← hfac2]
    exact (hqp.pow_dvd_iff_le_factorization (pow_pos (Nat.pos_of_ne_zero hm0) 2).ne').1 hcm
  have hX1 : q ^ padicValNat q (P.s * P.v ^ 2) ∣ q ^ (2 * P.m.factorization q + 1) :=
    pow_dvd_pow q (by omega)
  -- `q^c ∣ σ(p^α)` hence `q^c ∣ p^(α+1) - 1`
  have hX2n : q ^ padicValNat q (P.s * P.v ^ 2) ∣ σ 1 (P.p ^ P.α) := by
    rw [P.hsigma_p, mul_assoc]; exact hcd.mul_left 2
  have hX2 : ((q : ℤ) ^ padicValNat q (P.s * P.v ^ 2)) ∣ (P.p : ℤ) ^ (P.α + 1) - 1 := by
    rw [← notwo_sigma_mul_pred_int hp P.α]
    have : ((q ^ padicValNat q (P.s * P.v ^ 2) : ℕ) : ℤ) ∣ ((σ 1 (P.p ^ P.α) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 hX2n
    push_cast at this
    exact this.mul_right _
  have hX1' : ((q : ℤ) ^ padicValNat q (P.s * P.v ^ 2)) ∣ (q : ℤ) ^ (2 * P.m.factorization q + 1) := by
    have := Int.natCast_dvd_natCast.2 hX1
    push_cast at this; exact this
  have hid := notwo_sigma_mul_pred_int hqp (2 * P.m.factorization q)
  rw [hk] at hid
  push_cast at hid
  have hmain : ((q : ℤ) ^ padicValNat q (P.s * P.v ^ 2)) ∣
      (((q : ℤ) - 1) * k + P.p) * (P.p : ℤ) ^ P.α := by
    have : (((q : ℤ) - 1) * k + P.p) * (P.p : ℤ) ^ P.α =
        (q : ℤ) ^ (2 * P.m.factorization q + 1) + ((P.p : ℤ) ^ (P.α + 1) - 1) := by
      linear_combination hid
    rw [this]; exact dvd_add hX1' hX2
  have hcopZ : IsCoprime ((q : ℤ) ^ padicValNat q (P.s * P.v ^ 2)) ((P.p : ℤ) ^ P.α) := by
    have : Nat.Coprime (q ^ padicValNat q (P.s * P.v ^ 2)) (P.p ^ P.α) :=
      ((Nat.coprime_primes hqp hp).2 hqne).pow _ _
    have h := Nat.isCoprime_iff_coprime.2 this
    push_cast at h; exact h
  exact hcopZ.dvd_of_dvd_mul_right hmain

/-- **General-`H` identities (A1', A2')**.  For any splitting `S ⊆ primeFactors m` containing the
pivots (hypothesis `hnS`) and any factorisation `h = s v² = H * w` with `w` coprime to the
primes of `S` and the primes of `H` lying in `S`, with `Q = ∏_{q ∈ S} q^{e_q}`, `b = m / Q`,
`σ(Q²) = p^α K`, `b² = w T`:
`H ∣ Q²`, `H K σ(b²) = Q² T`, `Odd (K T)`, `p^α K < 2 Q²`, `p^α T < 2 H b²` and
`K T p^{2α} < 4 H m²`. -/
theorem notwo_general {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (S : Finset ℕ) (hS : S ⊆ P.m.primeFactors)
    (hnS : ∀ q ∈ P.m.primeFactors, q ∉ S →
      ¬ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (H w : ℕ) (hHw : P.s * P.v ^ 2 = H * w) (hwS : ∀ r ∈ S, ¬ r ∣ w)
    (hHS : ∀ r : ℕ, r.Prime → r ∣ H → r ∈ S) :
    ∃ Q b K T : ℕ, 0 < Q ∧ 0 < b ∧ P.m = Q * b ∧
      Q = ∏ r ∈ S, r ^ P.m.factorization r ∧
      σ 1 (Q ^ 2) = P.p ^ P.α * K ∧ b ^ 2 = w * T ∧ H ∣ Q ^ 2 ∧
      H * (K * σ 1 (b ^ 2)) = Q ^ 2 * T ∧ Odd (K * T) ∧
      P.p ^ P.α * K < 2 * Q ^ 2 ∧ P.p ^ P.α * T < 2 * H * b ^ 2 ∧
      K * T * (P.p ^ P.α) ^ 2 < 4 * H * P.m ^ 2 := by
  classical
  have hp := P.hp_prime
  have hm0 : P.m ≠ 0 := mul_ne_zero (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne'
  have hpf : ∀ q ∈ P.m.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = ∏ q ∈ S, q ^ P.m.factorization q := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = ∏ q ∈ P.m.primeFactors \ S, q ^ P.m.factorization q := ⟨_, rfl⟩
  have hmQb : P.m = Q * b := by
    have h1 : ∏ q ∈ P.m.primeFactors, q ^ P.m.factorization q = P.m := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hm0
    rw [hQdef, hbdef, mul_comm, Finset.prod_sdiff hS, h1]
  have hcop : Nat.Coprime Q b := by
    rw [hQdef, hbdef]
    refine Nat.Coprime.prod_left (fun q hq => Nat.Coprime.prod_right (fun r hr => ?_))
    have hqne : q ≠ r := fun h => (Finset.mem_sdiff.1 hr).2 (h ▸ hq)
    exact ((Nat.coprime_primes (hpf q (hS hq)) (hpf r (Finset.mem_sdiff.1 hr).1)).2 hqne).pow _ _
  have hQ0 : 0 < Q := by
    rw [hQdef]; exact Finset.prod_pos fun q hq => pow_pos (hpf q (hS hq)).pos _
  have hb0 : 0 < b := by
    rw [hbdef]
    exact Finset.prod_pos fun q hq => pow_pos (hpf q (Finset.mem_sdiff.1 hq).1).pos _
  have hSpr : ∀ q ∈ S, q.Prime := fun q hq => hpf q (hS hq)
  have hDpr : ∀ q ∈ P.m.primeFactors \ S, q.Prime := fun q hq => hpf q (Finset.mem_sdiff.1 hq).1
  have hσm : σ 1 (P.m ^ 2) = σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by
    rw [hmQb, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hpσB : ¬ P.p ∣ σ 1 (b ^ 2) := by
    rw [hbdef, notwo_sigma_prod_sq _ hDpr]
    intro hd
    obtain ⟨r, hr, hrd⟩ := hp.prime.exists_mem_finset_dvd hd
    exact hnS r (Finset.mem_sdiff.1 hr).1 (Finset.mem_sdiff.1 hr).2 hrd
  have hpαQ : P.p ^ P.α ∣ σ 1 (Q ^ 2) := by
    have h1 : P.p ^ P.α ∣ σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by
      rw [← hσm, P.hsigma_m]; exact ⟨P.s * P.u ^ 2, by ring⟩
    exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpσB)).dvd_of_dvd_mul_right h1
  obtain ⟨K, hK⟩ := hpαQ
  have hQodd : Odd (σ 1 (Q ^ 2)) := by
    rw [hQdef]; exact notwo_sigma_prod_sq_odd S hSpr _
  have hBodd : Odd (σ 1 (b ^ 2)) := by
    rw [hbdef]; exact notwo_sigma_prod_sq_odd _ hDpr _
  have hKodd : Odd K := by rw [hK] at hQodd; exact (Nat.odd_mul.1 hQodd).2
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by
    show (P.s * P.u * P.v) ^ 2 = _; ring
  have hh0 : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, mul_zero] at hHw; omega
    · exact h
  have hH0 : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · rw [h, zero_mul] at hHw; omega
    · exact h
  have hwcop : Nat.Coprime w (Q ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [hQdef]
    refine Nat.Coprime.prod_right fun q hq => ?_
    exact (((Nat.Prime.coprime_iff_not_dvd (hSpr q hq)).2 (hwS q hq)).symm).pow_right _
  have hwm : w ∣ Q ^ 2 * b ^ 2 := by
    rw [← mul_pow, ← hmQb, hm2, hHw]; exact ⟨H * (P.s * P.u ^ 2), by ring⟩
  have hwb : w ∣ b ^ 2 := hwcop.dvd_of_dvd_mul_left hwm
  obtain ⟨T, hT⟩ := hwb
  have hHb : Nat.Coprime H (b ^ 2) := by
    refine Nat.coprime_of_dvd fun r hr hrH hrb => ?_
    have hrS := hHS r hr hrH
    have hrb' : r ∣ b := hr.dvd_of_dvd_pow hrb
    have hrm : r ∣ P.m := Nat.dvd_of_mem_primeFactors (hS hrS)
    have hrQ : r ∣ Q := by
      rw [hQdef]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hrS)
      exact dvd_pow_self r (Nat.pos_iff_ne_zero.1
        (Nat.Prime.factorization_pos_of_dvd hr hm0 hrm))
    have := Nat.dvd_gcd hrQ hrb'
    rw [hcop.gcd_eq_one] at this
    exact hr.one_lt.ne' (Nat.dvd_one.1 this)
  have hHQ : H ∣ Q ^ 2 := by
    have h1 : H ∣ Q ^ 2 * b ^ 2 := by
      rw [← mul_pow, ← hmQb, hm2, hHw]; exact ⟨w * (P.s * P.u ^ 2), by ring⟩
    exact hHb.dvd_of_dvd_mul_right h1
  have hpa0 : 0 < P.p ^ P.α := pow_pos hp.pos _
  have hKs : K * σ 1 (b ^ 2) = P.s * P.u ^ 2 := by
    have h1 : P.p ^ P.α * (K * σ 1 (b ^ 2)) = P.p ^ P.α * (P.s * P.u ^ 2) := by
      calc P.p ^ P.α * (K * σ 1 (b ^ 2)) = σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by rw [hK]; ring
        _ = σ 1 (P.m ^ 2) := hσm.symm
        _ = P.p ^ P.α * (P.s * P.u ^ 2) := by rw [P.hsigma_m]; ring
    exact Nat.eq_of_mul_eq_mul_left hpa0 h1
  have hKQ : H * (K * σ 1 (b ^ 2)) = Q ^ 2 * T := by
    have h1 : w * (H * (P.s * P.u ^ 2)) = w * (Q ^ 2 * T) := by
      calc w * (H * (P.s * P.u ^ 2)) = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by rw [hHw]; ring
        _ = P.m ^ 2 := hm2.symm
        _ = Q ^ 2 * b ^ 2 := by rw [hmQb, mul_pow]
        _ = w * (Q ^ 2 * T) := by rw [hT]; ring
    rw [hKs]; exact Nat.eq_of_mul_eq_mul_left hw0 h1
  -- oddness of `T`
  have hHodd : Odd H := by
    have hHn : H ∣ n := by
      rw [P.hn_eq]
      refine dvd_mul_of_dvd_right ?_ _
      have : H ∣ P.s * P.v ^ 2 := ⟨w, hHw⟩
      exact this.trans (hm2 ▸ dvd_mul_right _ _ |>.trans (dvd_refl _))
    exact Odd.of_dvd_nat hodd hHn
  have hTodd : Odd T := by
    have : Odd (Q ^ 2 * T) := hKQ ▸ hHodd.mul (hKodd.mul hBodd)
    exact (Nat.odd_mul.1 this).2
  have hlt : P.p ^ P.α * K * σ 1 (b ^ 2) < 2 * (Q ^ 2 * b ^ 2) := by
    have h1 := notwo_sigma_m_lt P
    rw [hσm, hK, hmQb, mul_pow] at h1
    exact h1
  have hbσ : b ^ 2 ≤ σ 1 (b ^ 2) := notwo_le_sigma (pow_pos hb0 2).ne'
  have hb2 : 0 < b ^ 2 := pow_pos hb0 2
  have haK : P.p ^ P.α * K < 2 * Q ^ 2 := by
    have h1 : P.p ^ P.α * K * b ^ 2 < 2 * Q ^ 2 * b ^ 2 := by
      calc P.p ^ P.α * K * b ^ 2 ≤ P.p ^ P.α * K * σ 1 (b ^ 2) := Nat.mul_le_mul_left _ hbσ
        _ < 2 * (Q ^ 2 * b ^ 2) := hlt
        _ = 2 * Q ^ 2 * b ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, mul_zero] at hT; omega
    · exact h
  have haT : P.p ^ P.α * T < 2 * H * b ^ 2 := by
    have := notwo_pa_lt P
    rw [hHw] at this
    calc P.p ^ P.α * T < 2 * (H * w) * T := Nat.mul_lt_mul_of_pos_right this hT0
      _ = 2 * H * b ^ 2 := by rw [hT]; ring
  refine ⟨Q, b, K, T, hQ0, hb0, hmQb, hQdef, hK, hT, hHQ, hKQ, ?_, haK, haT, ?_⟩
  · exact hKodd.mul hTodd
  · have := Nat.mul_lt_mul'' haK haT
    calc K * T * (P.p ^ P.α) ^ 2 = (P.p ^ P.α * K) * (P.p ^ P.α * T) := by ring
      _ < 2 * Q ^ 2 * (2 * H * b ^ 2) := this
      _ = 4 * H * P.m ^ 2 := by rw [hmQb, mul_pow]; ring

/-- `q` is coprime to `σ(q^n)`. -/
theorem notwo_coprime_sigma {q : ℕ} (hq : q.Prime) (n : ℕ) : Nat.Coprime q (σ 1 (q ^ n)) := by
  rw [Nat.Prime.coprime_iff_not_dvd hq, sigma_one_apply_prime_pow hq, Finset.sum_range_succ']
  intro hd
  have h1 : q ∣ ∑ i ∈ range n, q ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self q (Nat.succ_ne_zero i)
  have h2 := (Nat.dvd_add_right h1).1 hd
  rw [pow_zero] at h2
  exact hq.one_lt.ne' (Nat.dvd_one.1 h2)

/-- Final arithmetic: `g X < 4 q M` with `q = g + 1 ≥ 3` gives `X < 6 M` (`< 5 M` if `q ≥ 5`). -/
theorem notwo_end1 {g q X M : ℕ} (hq3 : 3 ≤ q) (hg : q = g + 1) (h : g * X < 4 * q * M) :
    X < 6 * M ∧ (5 ≤ q → X < 5 * M) := by
  constructor
  · by_contra hx
    have hx' : 6 * M ≤ X := not_lt.1 hx
    have h1 : g * (6 * M) ≤ g * X := Nat.mul_le_mul_left _ hx'
    have h2 : 4 * q * M ≤ 6 * g * M := Nat.mul_le_mul_right M (by omega)
    nlinarith
  · intro h5
    by_contra hx
    have hx' : 5 * M ≤ X := not_lt.1 hx
    have h1 : g * (5 * M) ≤ g * X := Nat.mul_le_mul_left _ hx'
    have h2 : 4 * q * M ≤ 5 * g * M := Nat.mul_le_mul_right M (by omega)
    nlinarith

/-- **THM B2** (`|S_p| = {q}`, `5 ≤ α`): `p^{2α-1} < 6 m²`, and `< 5 m²` if `q ≥ 5`.

Cases: `c = v_q(h) = 0` (THM A3); `1 ≤ c`, `q^c ≤ 2p` (from `(q-1) K T p^{2α} < 2 q q^c m²`);
`2p < q^c` and `q ≤ p + 1`; `2p < q^c` and `q ≥ p + 2` (from `K ≡ p [MOD q]`,
and `K = p` excluded by Ljunggren). -/
theorem notwo_B2 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) {q : ℕ} (hS : pivotSet P = {q}) :
    P.p ^ (2 * P.α - 1) < 6 * P.m ^ 2 ∧ (5 ≤ q → P.p ^ (2 * P.α - 1) < 5 * P.m ^ 2) := by
  classical
  have hp := P.hp_prime
  obtain ⟨hqp, hqne, k, hk, hB1⟩ := notwo_B1 P hS
  have hm0 : P.m ≠ 0 := mul_ne_zero (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne'
  have hM0 : 0 < P.m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have hqS : q ∈ pivotSet P := by rw [hS]; exact Finset.mem_singleton_self q
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.1 hqS).1
  have hmn : P.m ∣ n :=
    (Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)
  have hqodd : Odd q := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors hqm).trans hmn)
  have hq3 : 3 ≤ q := by
    have := hqp.two_le
    obtain ⟨t, ht⟩ := hqodd
    omega
  have hp5 : 5 ≤ P.p := by have := hp.two_le; have := P.hp4; omega
  obtain ⟨g, hg⟩ : ∃ g, q = g + 1 := ⟨q - 1, by omega⟩
  have hgz : (g : ℤ) = (q : ℤ) - 1 := by rw [hg]; push_cast; ring
  have hα1 : 2 * P.α = (2 * P.α - 1) + 1 := by omega
  have hpX : P.p * P.p ^ (2 * P.α - 1) = (P.p ^ P.α) ^ 2 := by
    rw [← pow_succ', ← pow_mul, ← hα1, mul_comm]
  have hX0 : 0 < P.p ^ (2 * P.α - 1) := pow_pos hp.pos _
  obtain ⟨c, hcdef⟩ : ∃ c, c = padicValNat q (P.s * P.v ^ 2) := ⟨_, rfl⟩
  rw [← hcdef] at hB1
  by_cases hc0 : c = 0
  · -- `H = 1`
    have hH : pivotH P = 1 := by
      rw [pivotH, hS, Finset.prod_singleton, ← hcdef, hc0, pow_zero]
    have hlt := notwo_A3 hodd hperf P hα5 hH
    have h2 : (P.p ^ P.α) ^ 2 < P.m ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
    have h3 : P.p ^ (2 * P.α - 1) < P.m ^ 2 := by nlinarith
    exact ⟨by omega, fun _ => by omega⟩
  · -- general-`H` data with `H = q^c`, `w = h / q^c`
    have hh0 : P.s * P.v ^ 2 ≠ 0 := (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
    have hcd : q ^ c ∣ P.s * P.v ^ 2 := by
      rw [hcdef, Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
    have hHw : P.s * P.v ^ 2 = q ^ c * (P.s * P.v ^ 2 / q ^ c) := (Nat.mul_div_cancel' hcd).symm
    have hcfac : (P.s * P.v ^ 2).factorization q = c := by
      rw [hcdef, Nat.padicValNat_def]; exact Nat.factorization_def _ hqp
    have hwS : ∀ r ∈ ({q} : Finset ℕ), ¬ r ∣ P.s * P.v ^ 2 / q ^ c := by
      intro r hr
      rw [Finset.mem_singleton] at hr
      subst hr
      have := Nat.coprime_ordCompl hqp hh0
      rw [hcfac] at this
      exact (Nat.Prime.coprime_iff_not_dvd hqp).1 this
    have hHS : ∀ r : ℕ, r.Prime → r ∣ q ^ c → r ∈ ({q} : Finset ℕ) := by
      intro r hr hrd
      rw [Finset.mem_singleton]
      exact (Nat.prime_dvd_prime_iff_eq hr hqp).1 (hr.dvd_of_dvd_pow hrd)
    have hsub : ({q} : Finset ℕ) ⊆ P.m.primeFactors := by
      rw [Finset.singleton_subset_iff]; exact hqm
    have hnS : ∀ r ∈ P.m.primeFactors, r ∉ ({q} : Finset ℕ) →
        ¬ P.p ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
      intro r hr hrq hd
      apply hrq
      rw [← hS]
      exact Finset.mem_filter.2 ⟨hr, hd⟩
    obtain ⟨Q, b, K, T, hQ0, hb0, hmQb, hQdef, hK, hT, hHQ, hKQ, hKTodd, haK, haT, hA2⟩ :=
      notwo_general hodd P {q} hsub hnS (q ^ c) (P.s * P.v ^ 2 / q ^ c) hHw hwS hHS
    rw [Finset.prod_singleton] at hQdef
    have hQ2 : Q ^ 2 = q ^ (2 * P.m.factorization q) := by
      rw [hQdef, ← pow_mul, mul_comm]
    have hpa0 : 0 < P.p ^ P.α := pow_pos hp.pos _
    have hKk : K = k := by
      rw [hQ2, hk] at hK
      exact (Nat.eq_of_mul_eq_mul_left hpa0 hK).symm
    subst hKk
    have hT0 : 0 < T := by
      rcases Nat.eq_zero_or_pos T with h | h
      · rw [h, mul_zero] at hT; exact absurd hT (pow_pos hb0 2).ne'
      · exact h
    have hK0 : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h, mul_zero] at hK; rw [hQ2] at hK
        exact absurd hK (notwo_sigma_pos hqp _).ne'
      · exact h
    -- `K ∣ T`
    have hKT : K ∣ T := by
      have hc1 : Nat.Coprime q K :=
        (notwo_coprime_sigma hqp (2 * P.m.factorization q)).coprime_dvd_right
          (hQ2 ▸ ⟨P.p ^ P.α, by rw [hK]; ring⟩)
      have hc2 : Nat.Coprime K (Q ^ 2) := by rw [hQ2]; exact hc1.symm.pow_right _
      refine hc2.dvd_of_dvd_mul_left ?_
      rw [← hKQ]; exact ⟨q ^ c * σ 1 (b ^ 2), by ring⟩
    have hKTle : K ≤ T := Nat.le_of_dvd hT0 hKT
    -- (I): `(q-1) K T p^{2α} < 2 q q^c m²`
    have hAK : P.p ^ P.α * K * g < q * Q ^ 2 := by
      have hid := notwo_sigma_mul_pred_int hqp (2 * P.m.factorization q)
      rw [hk] at hid
      push_cast at hid
      have hid' : ((P.p : ℤ) ^ P.α * K * g) = (q : ℤ) ^ (2 * P.m.factorization q + 1) - 1 := by
        rw [hgz]; exact hid
      have hz : ((P.p ^ P.α * K * g : ℕ) : ℤ) < ((q * Q ^ 2 : ℕ) : ℤ) := by
        push_cast
        have hQ2z : (Q : ℤ) ^ 2 = (q : ℤ) ^ (2 * P.m.factorization q) := by exact_mod_cast hQ2
        rw [hid', hQ2z]
        have : (q : ℤ) ^ (2 * P.m.factorization q + 1) = q * q ^ (2 * P.m.factorization q) := by
          ring
        linarith
      exact_mod_cast hz
    have hI : g * (K * T) * (P.p ^ P.α) ^ 2 < 2 * q * q ^ c * P.m ^ 2 := by
      have := Nat.mul_lt_mul'' hAK haT
      calc g * (K * T) * (P.p ^ P.α) ^ 2 = (P.p ^ P.α * K * g) * (P.p ^ P.α * T) := by ring
        _ < q * Q ^ 2 * (2 * q ^ c * b ^ 2) := this
        _ = 2 * q * q ^ c * P.m ^ 2 := by rw [hmQb, mul_pow]; ring
    have hKTpos : 1 ≤ K * T := Nat.mul_pos hK0 hT0
    have hga : g * (P.p ^ P.α) ^ 2 ≤ g * (K * T) * (P.p ^ P.α) ^ 2 := by
      calc g * (P.p ^ P.α) ^ 2 = g * 1 * (P.p ^ P.α) ^ 2 := by ring
        _ ≤ g * (K * T) * (P.p ^ P.α) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKTpos)
    by_cases hcase : q ^ c ≤ 2 * P.p
    · -- Case A
      have h1 : g * (P.p ^ P.α) ^ 2 < 4 * q * P.p * P.m ^ 2 := by
        calc g * (P.p ^ P.α) ^ 2 < 2 * q * q ^ c * P.m ^ 2 := lt_of_le_of_lt hga hI
          _ ≤ 2 * q * (2 * P.p) * P.m ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcase)
          _ = 4 * q * P.p * P.m ^ 2 := by ring
      have h2 : g * P.p ^ (2 * P.α - 1) < 4 * q * P.m ^ 2 := by
        rw [← hpX] at h1
        have : P.p * (g * P.p ^ (2 * P.α - 1)) < P.p * (4 * q * P.m ^ 2) :=
          calc P.p * (g * P.p ^ (2 * P.α - 1)) = g * (P.p * P.p ^ (2 * P.α - 1)) := by ring
            _ < 4 * q * P.p * P.m ^ 2 := h1
            _ = P.p * (4 * q * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left this
      exact notwo_end1 hq3 hg h2
    · push Not at hcase
      -- `q^c ≤ g k + p`
      have hdvdN : q ^ c ∣ g * K + P.p := by
        have h1 : ((q ^ c : ℕ) : ℤ) ∣ ((g * K + P.p : ℕ) : ℤ) := by
          push_cast; rw [hgz]; exact hB1
        exact Int.natCast_dvd_natCast.1 h1
      have hle : q ^ c ≤ g * K + P.p := Nat.le_of_dvd (by omega) hdvdN
      have hlt2 : q ^ c < 2 * (g * K) := by omega
      have hII : T * (P.p ^ P.α) ^ 2 < 4 * q * P.m ^ 2 := by
        have hgK : 0 < g * K := Nat.mul_pos (by omega) hK0
        have h1 : g * K * (T * (P.p ^ P.α) ^ 2) < g * K * (4 * q * P.m ^ 2) := by
          calc g * K * (T * (P.p ^ P.α) ^ 2) = g * (K * T) * (P.p ^ P.α) ^ 2 := by ring
            _ < 2 * q * q ^ c * P.m ^ 2 := hI
            _ ≤ 2 * q * (2 * (g * K)) * P.m ^ 2 := by
              apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
            _ = g * K * (4 * q * P.m ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left h1
      have hTa : (P.p ^ P.α) ^ 2 ≤ T * (P.p ^ P.α) ^ 2 :=
        Nat.le_mul_of_pos_left _ hT0
      by_cases hqp1 : q ≤ P.p + 1
      · -- 3a
        have h1 : P.p * P.p ^ (2 * P.α - 1) < 4 * (P.p + 1) * P.m ^ 2 := by
          rw [hpX]
          calc (P.p ^ P.α) ^ 2 < 4 * q * P.m ^ 2 := lt_of_le_of_lt hTa hII
            _ ≤ 4 * (P.p + 1) * P.m ^ 2 := Nat.mul_le_mul_right _ (by omega)
        have h5 : P.p ^ (2 * P.α - 1) < 5 * P.m ^ 2 := by
          by_contra hx
          have hx' : 5 * P.m ^ 2 ≤ P.p ^ (2 * P.α - 1) := not_lt.1 hx
          have h2 : P.p * (5 * P.m ^ 2) ≤ P.p * P.p ^ (2 * P.α - 1) := Nat.mul_le_mul_left _ hx'
          have h3 : P.p * P.m ^ 2 < 4 * P.m ^ 2 := by nlinarith
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        exact ⟨by omega, fun _ => h5⟩
      · -- 3b
        push Not at hqp1
        have hq5 : 5 ≤ q := by omega
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
        have hqd : q ∣ g * K + P.p := (dvd_pow_self q hc0).trans hdvdN
        have hqdZ : (q : ℤ) ∣ (P.p : ℤ) - K := by
          have h1 : (q : ℤ) ∣ ((g * K + P.p : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hqd
          have h2 := dvd_sub h1 (dvd_mul_right (q : ℤ) (K : ℤ))
          have h3 : ((g * K + P.p : ℕ) : ℤ) - q * K = (P.p : ℤ) - K := by
            push_cast; rw [hgz]; ring
          rwa [h3] at h2
        have h4 : 4 * P.m ^ 2 > 0 := by omega
        rcases lt_trichotomy K P.p with hlt3 | heq | hgt
        · exfalso
          have := Int.le_of_dvd (by omega) hqdZ
          omega
        · exfalso
          subst heq
          have hx : σ 1 (q ^ (2 * P.m.factorization q + 1 - 1)) = (P.p ^ ((P.α + 1) / 2)) ^ 2 := by
            rw [Nat.add_sub_cancel, hk, ← pow_mul]
            have : P.α + 1 = 2 * ((P.α + 1) / 2) := by have := P.hα4; omega
            rw [mul_comm ((P.α + 1) / 2) 2, ← this, pow_succ]
          have he1 : 1 ≤ P.m.factorization q :=
            Nat.Prime.factorization_pos_of_dvd hqp hm0 (Nat.dvd_of_mem_primeFactors hqm)
          exact no_sq_sigma_prime_pow_even_of_prime_ge_five hqp hq5 (odd_two_mul_add_one _)
            (by omega) hx
        · have hqd2 : (q : ℤ) ∣ (K : ℤ) - P.p := by
            have := dvd_neg.2 hqdZ
            rwa [neg_sub] at this
          have hle2 := Int.le_of_dvd (by omega) hqd2
          have hTq : q < T := by omega
          have h1 : q * (P.p ^ P.α) ^ 2 < 4 * q * P.m ^ 2 := by
            calc q * (P.p ^ P.α) ^ 2 < T * (P.p ^ P.α) ^ 2 :=
                  Nat.mul_lt_mul_of_pos_right hTq (pow_pos hpa0 2)
              _ < 4 * q * P.m ^ 2 := hII
          have h2 : (P.p ^ P.α) ^ 2 < 4 * P.m ^ 2 := by
            have h1' : q * (P.p ^ P.α) ^ 2 < q * (4 * P.m ^ 2) := by
              calc q * (P.p ^ P.α) ^ 2 < 4 * q * P.m ^ 2 := h1
                _ = q * (4 * P.m ^ 2) := by ring
            exact Nat.lt_of_mul_lt_mul_left h1'
          rw [← hpX] at h2
          have h3 : P.p ^ (2 * P.α - 1) < 4 * P.m ^ 2 :=
            lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp.pos) h2
          exact ⟨by omega, fun _ => by omega⟩

end Strategy.Proofs
