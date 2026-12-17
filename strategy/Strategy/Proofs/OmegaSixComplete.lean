module

public import Assumptions.Proofs.SylvesterOmega
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Proofs.OmegaSixAndLowerBound
public import Strategy.Proofs.OmegaSixBase
public import Strategy.Proofs.OmegaSixRegimes
import Mathlib.Tactic.NormNum.Prime

/-!
# Kühnel (1949) complet (`ω(n) ≥ 6`) — Régime 4 (`P.p = q₅`) et assemblage

Complète `OmegaSixRegimes.lean` (Régimes 1–3) en éliminant le **Régime 4** (`P.p = q₅`) sur les
`181` paires survivantes de `five_primes_classification_k6` (**100 % sur `ℕ`**, zéro `ℝ`, zéro
`sorry`, zéro `axiom`, zéro `instance`) :
- **Slice 0** : témoins premiers, `non_euler_has_killer_with_dvd_k6c` (`q % r ≠ 1`), générateur
  friable `smooth4UpToK6C`, extracteur `oddPrimeDivsK6C`, correction de `hasKillerEdgeK6C`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Slice 0 — Socle killer (`q % r ≠ 1`), générateur friable, `oddPrimeDivsK6C` & témoins -/

@[expose] def extendByPrimeK6C (p lim : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, y => if y ≤ lim then y :: extendByPrimeK6C p lim f (y * p) else []

@[expose] def smooth4UpToK6C (q₃ q₄ lim : ℕ) : List ℕ :=
  [3, 5, q₃, q₄].foldl (fun acc p ↦ acc.flatMap (extendByPrimeK6C p lim 20)) [1]

@[expose] def oddPrimeDivsFuelK6C : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, d, m =>
    if m ≤ 1 then []
    else if m < d * d then [m]
    else if m % d == 0 then d :: oddPrimeDivsFuelK6C f (d + 2) (stripPowK6 d 32 m)
    else oddPrimeDivsFuelK6C f (d + 2) m

@[expose] def oddPrimeDivsK6C (m : ℕ) : List ℕ :=
  oddPrimeDivsFuelK6C 100 3 (stripPowK6 2 32 m)

@[expose] def hasKillerEdgeK6C (ps : List ℕ) (x : ℕ) : Bool :=
  ps.any fun r ↦
    (r != x) &&
    ((oddPrimeDivsK6C ((r - 1) / 2)).any fun d ↦
      (powModK6 x d r == 1) &&
      (x % r != 1) &&
      (if d == 3 then smoothListK6 ps (1 + x + x * x)
       else if d == 5 then smoothListK6 ps (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
       else !([1609, 3581, 24169, 35671].any fun w ↦
         !(ps.elem w) && powModK6 x d w == 1 && x % w != 1)))

private theorem wp_1609 : Nat.Prime 1609 := by norm_num
private theorem wp_3581 : Nat.Prime 3581 := by norm_num
private theorem wp_24169 : Nat.Prime 24169 := by norm_num
private theorem wp_35671 : Nat.Prime 35671 := by norm_num
private theorem wp_1093 : Nat.Prime 1093 := by norm_num
private theorem wp_547 : Nat.Prime 547 := by norm_num
private theorem wp_307 : Nat.Prime 307 := by norm_num
private theorem wp_127 : Nat.Prime 127 := by norm_num

private theorem geom_sum_mod_eq_of_mod_one_k6c {x d : ℕ} (hx : x % d = 1) :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, x ^ i) % d = m % d
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, geom_sum_mod_eq_of_mod_one_k6c hx m,
      Nat.pow_mod, hx, one_pow, ← Nat.add_mod]

private theorem non_euler_has_killer_with_dvd_k6c {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {q : ℕ} (hq : q ∈ n.primeFactors) (hqp : q ≠ P.p) :
    ∃ d r : ℕ, d.Prime ∧ Odd d ∧ d ∣ n.factorization q + 1 ∧
      r ∈ n.primeFactors ∧ r ≠ q ∧ (2 * d) ∣ (r - 1) ∧ q ^ d % r = 1 ∧
      σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ n.factorization q) ∧
      r ∣ σ 1 (q ^ (d - 1)) ∧ q % r ≠ 1 := by
  obtain ⟨_, hnon_euler, _⟩ := odd_perfect_factorization_spec_k6 hperf P
  obtain ⟨hq_ev, _⟩ := hnon_euler q hq hqp
  obtain ⟨hq_prime, hq_odd, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq
  have hsucc_odd : Odd (n.factorization q + 1) := by
    rcases hq_ev with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  set d : ℕ := (n.factorization q + 1).minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ n.factorization q + 1 := Nat.minFac_dvd _
  have hd_odd : Odd d := odd_of_dvd_odd_k6 hsucc_odd hd_dvd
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
    sigma_pow_sub_one_dvd_sigma_pow_k6 hq_prime hd3 hd_dvd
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
    sigma_even_exp_factors_in_n_k6 hperf hq hσ_sub_dvd hr_prime hr_odd hr_dvd_σd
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
  have hq_mod_ne1 : q % r ≠ 1 := by
    intro hq1
    have hσ_eq : σ 1 (q ^ (d - 1)) = ∑ i ∈ Finset.range d, q ^ i := by
      rw [sigma_one_prime_pow hq_prime]
      have hd_sub : d - 1 + 1 = d := by omega
      rw [hd_sub]
    have hmod0 : σ 1 (q ^ (d - 1)) % r = 0 := Nat.mod_eq_zero_of_dvd hr_dvd_σd
    rw [hσ_eq, geom_sum_mod_eq_of_mod_one_k6c hq1 d] at hmod0
    have hr_dvd_d : r ∣ d := Nat.dvd_of_mod_eq_zero hmod0
    have hr_le_d : r ≤ d := Nat.le_of_dvd (by omega) hr_dvd_d
    have hr1_pos : 0 < r - 1 := by have := hr_prime.two_le; omega
    have h2d_le : 2 * d ≤ r - 1 := Nat.le_of_dvd hr1_pos h2d_dvd_r1
    omega
  exact ⟨d, r, hd_prime, hd_odd, hd_dvd, hr_mem, hr_ne_q, h2d_dvd_r1, hpow_mod, hσ_sub_dvd,
    hr_dvd_σd, hq_mod_ne1⟩

private theorem extendByPrimeK6C_mem {p lim : ℕ} (hp : 1 ≤ p) :
    ∀ (k f y : ℕ), k < f → y * p ^ k ≤ lim →
      y * p ^ k ∈ extendByPrimeK6C p lim f y
  | 0, f + 1, y, _, hle => by
    simp only [pow_zero, mul_one] at hle ⊢
    simp only [extendByPrimeK6C, hle, ↓reduceIte, List.mem_cons, true_or]
  | k + 1, f + 1, y, hkf, hle => by
    have hy_le : y ≤ lim := by
      have hp_pow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hp
      exact le_trans (Nat.le_mul_of_pos_right y hp_pow) hle
    simp only [extendByPrimeK6C, hy_le, ↓reduceIte, List.mem_cons]
    right
    have hmul : (y * p) * p ^ k = y * p ^ (k + 1) := by ring
    have hih := extendByPrimeK6C_mem (lim := lim) hp k f (y * p) (by omega) (hmul.symm ▸ hle)
    rwa [hmul] at hih

private theorem stripPowK6_eq_pow_mul_k6c {p : ℕ} :
    ∀ f x : ℕ, ∃ k ≤ f, x = stripPowK6 p f x * p ^ k
  | 0, x => ⟨0, le_rfl, by simp only [stripPowK6, pow_zero, mul_one]⟩
  | f + 1, x => by
    simp only [stripPowK6]
    split_ifs with hmod
    · obtain ⟨k, hk, hmul⟩ := stripPowK6_eq_pow_mul_k6c (p := p) f (x / p)
      refine ⟨k + 1, by omega, ?_⟩
      have hx : p * (x / p) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      calc
        x = p * (x / p) := hx.symm
        _ = (x / p) * p := mul_comm _ _
        _ = (stripPowK6 p f (x / p) * p ^ k) * p := by conv_lhs => rw [hmul]
        _ = stripPowK6 p f (x / p) * p ^ (k + 1) := by rw [pow_succ, mul_assoc]
    · exact ⟨0, by omega, by simp only [pow_zero, mul_one]⟩

private theorem mem_foldl_extendByPrimeK6C (lim : ℕ) (hlim : lim < 2 ^ 20) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, 2 ≤ p) → ∀ (acc : List ℕ) (z x : ℕ),
      z ∈ acc → 0 < z → 0 < x → z * x ≤ lim →
      (∀ r : ℕ, r.Prime → r ∣ x → r ∈ ps) →
      z * x ∈ ps.foldl (fun a p ↦ a.flatMap (extendByPrimeK6C p lim 20)) acc
  | [], _hps, acc, z, x, hz, _, hx, _, hprimes => by
    have hx1 : x = 1 := by
      by_contra hne1
      obtain ⟨r, hr, hrx⟩ := Nat.exists_prime_and_dvd hne1
      exact List.not_mem_nil (hprimes r hr hrx)
    simpa only [List.foldl_nil, hx1, mul_one] using hz
  | p :: t, hps, acc, z, x, hz, hz_pos, hx_pos, hzx, hprimes => by
    have hp2 : 2 ≤ p := hps p List.mem_cons_self
    have ht2 : ∀ q ∈ t, 2 ≤ q := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    have hspec := stripPowK6_spec hp2 20 x hx_pos
    obtain ⟨k, hk_le, hmul_eq⟩ := stripPowK6_eq_pow_mul_k6c (p := p) 20 x
    set x' : ℕ := stripPowK6 p 20 x
    have hx_lt20 : x < 2 ^ 20 := by
      have h1 : x ≤ z * x := Nat.le_mul_of_pos_left x hz_pos
      omega
    have hk_lt20 : k < 20 := by
      by_contra hk20
      have h2_le : 2 ^ 20 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hp_ge : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
      have hx_ge : p ^ k ≤ x := by
        rw [hmul_eq]
        exact Nat.le_mul_of_pos_left (p ^ k) hspec.1
      omega
    have hzpk_le : z * p ^ k ≤ lim := by
      have h1 : z * p ^ k ≤ z * (x' * p ^ k) := by
        have h2 : p ^ k ≤ x' * p ^ k := Nat.le_mul_of_pos_left (p ^ k) hspec.1
        exact Nat.mul_le_mul_left z h2
      rw [← hmul_eq] at h1
      exact le_trans h1 hzx
    have hzpk_mem : z * p ^ k ∈ acc.flatMap (extendByPrimeK6C p lim 20) :=
      List.mem_flatMap.mpr ⟨z, hz, extendByPrimeK6C_mem (by omega) k 20 z hk_lt20 hzpk_le⟩
    have hzpk_pos : 0 < z * p ^ k := Nat.mul_pos hz_pos (pow_pos (by omega) k)
    have hprimes' : ∀ r : ℕ, r.Prime → r ∣ x' → r ∈ t := by
      intro r hr hrx'
      have hrx : r ∣ x := dvd_trans hrx' hspec.2.2.1
      rcases List.mem_cons.mp (hprimes r hr hrx) with rfl | hmem_t
      · exact absurd hrx' (hspec.2.2.2 hx_lt20)
      · exact hmem_t
    have hprod_eq : (z * p ^ k) * x' = z * x := by
      calc
        (z * p ^ k) * x' = z * (x' * p ^ k) := by ring
        _ = z * x := by rw [← hmul_eq]
    have hih := mem_foldl_extendByPrimeK6C lim hlim t ht2
      (acc.flatMap (extendByPrimeK6C p lim 20)) (z * p ^ k) x'
      hzpk_mem hzpk_pos hspec.1 (by rwa [hprod_eq]) hprimes'
    simpa only [List.foldl_cons, hprod_eq] using hih

private theorem mem_smooth4UpToK6C {q₃ q₄ lim y : ℕ}
    (hy_pos : 0 < y) (hy_le : y ≤ lim) (hlim : lim < 2 ^ 20)
    (hq3 : 2 ≤ q₃) (hq4 : 2 ≤ q₄)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ y → p ∈ [3, 5, q₃, q₄]) :
    y ∈ smooth4UpToK6C q₃ q₄ lim := by
  have hmem := mem_foldl_extendByPrimeK6C lim hlim [3, 5, q₃, q₄] (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega) [1] 1 y
    List.mem_cons_self (by decide) hy_pos (by simpa only [one_mul] using hy_le) hprimes
  simpa only [smooth4UpToK6C, one_mul] using hmem

private theorem dvd_stripPowK6_of_prime_dvd_k6c {p r : ℕ} (hr : r.Prime) :
    ∀ f y : ℕ, r ∣ y → r ∣ p ∨ r ∣ stripPowK6 p f y
  | 0, y, hry => Or.inr hry
  | f + 1, y, hry => by
    simp only [stripPowK6]
    split_ifs with hmod
    · have hy_eq : p * (y / p) = y := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [← hy_eq] at hry
      rcases hr.dvd_mul.mp hry with hrp | hryp
      · exact Or.inl hrp
      · exact dvd_stripPowK6_of_prime_dvd_k6c hr f (y / p) hryp
    · exact Or.inr hry

private theorem eq_of_lt_sq_of_all_ge_k6c {m d r : ℕ} (hm_pos : 0 < m) (hr : r.Prime) (hrm : r ∣ m)
    (hm_lt : m < d * d) (hall : ∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) : r = m := by
  have hm1 : 1 < m := lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd hm_pos hrm)
  have hm_prime : m.Prime := by
    by_contra hnp
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hpsq : p * p ≤ m := by
      have := Nat.minFac_sq_le_self hm_pos hnp
      rwa [sq] at this
    have hdp : d ≤ p := hall p hp hpm
    have hdd : d * d ≤ p * p := Nat.mul_le_mul hdp hdp
    omega
  exact (Nat.prime_dvd_prime_iff_eq hr hm_prime).mp hrm

private theorem mem_oddPrimeDivsFuelK6C :
    ∀ f d m r : ℕ, r.Prime → Odd r → r ∣ m → Odd m → m < 2 ^ 32 →
      m < (d + 2 * f) * (d + 2 * f) → 3 ≤ d → Odd d →
      (∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) →
      r ∈ oddPrimeDivsFuelK6C (f + 1) d m
  | 0, d, m, r, hr, _, hrm, hm_odd, _, hm_bound, _, _, hall => by
    simp only [mul_zero, add_zero] at hm_bound
    have hm_pos : 0 < m := by rcases hm_odd with ⟨t, ht⟩; omega
    have hm_nle1 : ¬ m ≤ 1 := by
      have := Nat.le_of_dvd hm_pos hrm
      have := hr.two_le
      omega
    simp only [oddPrimeDivsFuelK6C, hm_nle1, hm_bound, ↓reduceIte, List.mem_singleton]
    exact eq_of_lt_sq_of_all_ge_k6c hm_pos hr hrm hm_bound hall
  | f + 1, d, m, r, hr, hr_odd, hrm, hm_odd, hm_lt, hm_bound, hd3, hd_odd, hall => by
    have hm_pos : 0 < m := by rcases hm_odd with ⟨t, ht⟩; omega
    have hm_nle1 : ¬ m ≤ 1 := by
      have := Nat.le_of_dvd hm_pos hrm
      have := hr.two_le
      omega
    rw [oddPrimeDivsFuelK6C]
    simp only [hm_nle1, ↓reduceIte]
    split_ifs with hlt hmod
    · simp only [List.mem_singleton]
      exact eq_of_lt_sq_of_all_ge_k6c hm_pos hr hrm hlt hall
    · simp only [beq_iff_eq] at hmod
      by_cases hrd : r = d
      · rw [hrd]; exact List.mem_cons_self
      · have hr_not_dvd_d : ¬ (r ∣ d) := by
          intro h
          have hr_le : r ≤ d := Nat.le_of_dvd (by omega) h
          have hd_le : d ≤ r := hall r hr hrm
          omega
        have hr_strip : r ∣ stripPowK6 d 32 m := by
          rcases dvd_stripPowK6_of_prime_dvd_k6c hr 32 m hrm with h | h
          · exact absurd h hr_not_dvd_d
          · exact h
        have hspec := stripPowK6_spec (by omega : 2 ≤ d) 32 m hm_pos
        have hm'_odd : Odd (stripPowK6 d 32 m) := odd_of_dvd_odd_k6 hm_odd hspec.2.2.1
        have hm'_lt : stripPowK6 d 32 m < 2 ^ 32 := lt_of_le_of_lt hspec.2.1 hm_lt
        have hm'_bound : stripPowK6 d 32 m < (d + 2 + 2 * f) * (d + 2 + 2 * f) := by
          have hsq_eq : d + 2 + 2 * f = d + 2 * (f + 1) := by ring
          rw [hsq_eq]
          exact lt_of_le_of_lt hspec.2.1 hm_bound
        have hd2_odd : Odd (d + 2) := by rcases hd_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
        have hall' : ∀ p : ℕ, p.Prime → p ∣ stripPowK6 d 32 m → d + 2 ≤ p := by
          intro p hp hp_strip
          have hp_m : p ∣ m := dvd_trans hp_strip hspec.2.2.1
          have hdp : d ≤ p := hall p hp hp_m
          have hp_ne_d : p ≠ d := by
            intro heq
            rw [heq] at hp_strip
            exact hspec.2.2.2 hm_lt hp_strip
          have hp_odd : Odd p := odd_of_dvd_odd_k6 hm_odd hp_m
          have := Nat.odd_iff.mp hp_odd
          have := Nat.odd_iff.mp hd_odd
          omega
        exact List.mem_cons_of_mem d (mem_oddPrimeDivsFuelK6C f (d + 2) (stripPowK6 d 32 m) r
          hr hr_odd hr_strip hm'_odd hm'_lt hm'_bound (by omega) hd2_odd hall')
    · simp only [beq_iff_eq] at hmod
      have hm'_bound : m < (d + 2 + 2 * f) * (d + 2 + 2 * f) := by
        have hsq_eq : d + 2 + 2 * f = d + 2 * (f + 1) := by ring
        rwa [hsq_eq]
      have hd2_odd : Odd (d + 2) := by rcases hd_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      have hall' : ∀ p : ℕ, p.Prime → p ∣ m → d + 2 ≤ p := by
        intro p hp hpm
        have hdp : d ≤ p := hall p hp hpm
        have hp_ne_d : p ≠ d := by
          intro heq
          rw [heq] at hpm
          exact hmod (Nat.mod_eq_zero_of_dvd hpm)
        have hp_odd : Odd p := odd_of_dvd_odd_k6 hm_odd hpm
        have := Nat.odd_iff.mp hp_odd
        have := Nat.odd_iff.mp hd_odd
        omega
      exact mem_oddPrimeDivsFuelK6C f (d + 2) m r hr hr_odd hrm hm_odd hm_lt hm'_bound
        (by omega) hd2_odd hall'

private theorem mem_oddPrimeDivsK6C {m r : ℕ} (hm_pos : 0 < m) (hm_lt : m < 40401)
    (hr : r.Prime) (hr_odd : Odd r) (hrm : r ∣ m) : r ∈ oddPrimeDivsK6C m := by
  have hspec := stripPowK6_spec (by decide : 2 ≤ 2) 32 m hm_pos
  have hm_lt32 : m < 2 ^ 32 := lt_trans hm_lt (by decide)
  have hm'_odd : Odd (stripPowK6 2 32 m) := by
    by_contra hev
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hev
    exact hspec.2.2.2 hm_lt32 hev
  have hr_strip : r ∣ stripPowK6 2 32 m := by
    rcases dvd_stripPowK6_of_prime_dvd_k6c hr 32 m hrm with h | h
    · have := hr.two_le; have h2 : r ≤ 2 := Nat.le_of_dvd (by decide) h; have := Nat.odd_iff.mp hr_odd; omega
    · exact h
  have hm'_lt40401 : stripPowK6 2 32 m < 40401 := lt_of_le_of_lt hspec.2.1 hm_lt
  exact mem_oddPrimeDivsFuelK6C 99 3 (stripPowK6 2 32 m) r hr hr_odd hr_strip hm'_odd
    (lt_trans hm'_lt40401 (by decide)) (lt_of_lt_of_le hm'_lt40401 (by decide))
    (by decide) (by decide) fun p hp hpm ↦ by
      have hp_odd : Odd p := odd_of_dvd_odd_k6 hm'_odd hpm
      have := hp.two_le
      have := Nat.odd_iff.mp hp_odd
      omega

private theorem witness_dvd_sigma_k6c {x d w : ℕ} (hx : x.Prime) (hd : 3 ≤ d)
    (hw : w.Prime) (hpow : x ^ d % w = 1) (hxw : x % w ≠ 1) :
    w ∣ σ 1 (x ^ (d - 1)) := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hx (d - 1)
  have hd_sub : d - 1 + 1 = d := by omega
  rw [hd_sub] at hgeom
  have hw_dvd_pow_sub : w ∣ x ^ d - 1 := by
    refine ⟨x ^ d / w, ?_⟩
    have hdiv := Nat.div_add_mod (x ^ d) w
    have hw_gt1 : 1 < w := hw.one_lt
    have hpow_pos : 1 ≤ x ^ d := Nat.one_le_pow d x hx.pos
    omega
  have hw_dvd_mul : w ∣ (x - 1) * σ 1 (x ^ (d - 1)) := by
    have h1 : (x - 1) * σ 1 (x ^ (d - 1)) = x ^ d - 1 := by omega
    rwa [h1]
  rcases hw.dvd_mul.mp hw_dvd_mul with hwx | hwσ
  · exfalso
    rcases hwx with ⟨t, ht⟩
    have hx_gt1 : 1 ≤ x := hx.one_le
    have hx_eq : x = w * t + 1 := by omega
    rw [hx_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hw.one_lt] at hxw
    exact hxw rfl
  · exact hwσ

private theorem hasKillerEdgeK6C_true_of_non_euler_k6c {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hq4_le : q₄ ≤ 509) (hq5_le : q₅ ≤ 65535) (hp_eq : P.p = q₅)
    {x : ℕ} (hx_mem : x ∈ ([3, 5, q₃, q₄] : List ℕ)) :
    hasKillerEdgeK6C [3, 5, q₃, q₄, q₅] x = true := by
  set ps : List ℕ := [3, 5, q₃, q₄, q₅]
  have hx_pf : x ∈ n.primeFactors := by
    rw [hpf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx_mem with rfl | rfl | rfl | rfl <;> omega
  have hxp : x ≠ P.p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨hx_prime, hx_odd, hx3⟩ := odd_prime_mem_primeFactors_k6 hodd hx_pf
  have hx_le509 : x ≤ 509 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨d, r, hd_prime, hd_odd, _, hr_mem, hr_ne_x, h2d_dvd_r1, hpow_mod, hσ_sub_dvd,
    _, hxr_ne1⟩ := non_euler_has_killer_with_dvd_k6c hodd hperf P hx_pf hxp
  have hr_ps : r ∈ ps := by
    rw [hpf] at hr_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false]
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl <;> tauto
  have hr_le : r ≤ 65535 := by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hr_ps
    rcases hr_ps with rfl | rfl | rfl | rfl | rfl <;> omega
  have hd3 : 3 ≤ d := by
    have := hd_prime.two_le
    have := Nat.odd_iff.mp hd_odd
    omega
  have hr_ge3 : 3 ≤ r := (odd_prime_mem_primeFactors_k6 hodd hr_mem).2.2
  have h2d_le : 2 * d ≤ r - 1 := Nat.le_of_dvd (by omega) h2d_dvd_r1
  have hm_pos : 0 < (r - 1) / 2 := by omega
  have hm_lt : (r - 1) / 2 < 40401 := by omega
  have hd_dvd_m : d ∣ (r - 1) / 2 := by
    rcases h2d_dvd_r1 with ⟨k, hk⟩
    exact ⟨k, by rw [hk, mul_assoc, Nat.mul_div_right _ (by decide)]⟩
  have hd_in_divs : d ∈ oddPrimeDivsK6C ((r - 1) / 2) :=
    mem_oddPrimeDivsK6C hm_pos hm_lt hd_prime hd_odd hd_dvd_m
  have hd_lt32 : d < 2 ^ 32 := by omega
  have hps2 : ∀ q ∈ ps, 2 ≤ q := by
    intro q hq
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega
  have htail :
      (if d == 3 then smoothListK6 ps (1 + x + x * x)
       else if d == 5 then smoothListK6 ps (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
       else !([1609, 3581, 24169, 35671].any fun w ↦
         !(ps.elem w) && powModK6 x d w == 1 && x % w != 1)) = true := by
    by_cases hd_eq3 : d = 3
    · subst hd_eq3
      simp only [beq_self_eq_true, ↓reduceIte]
      have hval_lt : 1 + x + x * x < 2 ^ 45 := by nlinarith
      refine smoothListK6_eq_true_of_primes_mem hps2 _ (by omega) hval_lt fun t ht htd ↦ ?_
      have hσ2 : σ 1 (x ^ (3 - 1)) = 1 + x + x * x := by
        change σ 1 (x ^ 2) = 1 + x + x * x
        rw [sigma_one_pow_two_k6 hx_prime, sq]
      have hval_odd : Odd (1 + x + x * x) := by
        rcases hx_odd with ⟨k, hk⟩
        exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
      have ht_odd : Odd t := odd_of_dvd_odd_k6 hval_odd htd
      have ht_mem := (sigma_even_exp_factors_in_n_k6 (e := 2) hperf hx_pf
        hσ_sub_dvd ht ht_odd (by rw [hσ2]; exact htd)).1
      rw [hpf] at ht_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false]
      rcases ht_mem with rfl | rfl | rfl | rfl | rfl <;> tauto
    · have hbeq3 : (d == 3) = false := beq_false_of_ne hd_eq3
      simp only [hbeq3]
      by_cases hd_eq5 : d = 5
      · subst hd_eq5
        simp only [beq_self_eq_true, ↓reduceIte]
        have hval_lt : 1 + x + x ^ 2 + x ^ 3 + x ^ 4 < 2 ^ 45 := by
          have h1 : x ^ 2 ≤ 509 ^ 2 := Nat.pow_le_pow_left hx_le509 2
          have h2 : x ^ 3 ≤ 509 ^ 3 := Nat.pow_le_pow_left hx_le509 3
          have h3 : x ^ 4 ≤ 509 ^ 4 := Nat.pow_le_pow_left hx_le509 4
          omega
        refine smoothListK6_eq_true_of_primes_mem hps2 _ (by omega) hval_lt fun t ht htd ↦ ?_
        have hσ4 : σ 1 (x ^ (5 - 1)) = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 :=
          sigma_one_pow_four_k6 hx_prime
        have hval_odd : Odd (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := by
          rcases hx_odd with ⟨k, hk⟩
          exact ⟨8 * k ^ 4 + 20 * k ^ 3 + 20 * k ^ 2 + 10 * k + 2, by rw [hk]; ring⟩
        have ht_odd : Odd t := odd_of_dvd_odd_k6 hval_odd htd
        have ht_mem := (sigma_even_exp_factors_in_n_k6 (e := 4) hperf hx_pf
          hσ_sub_dvd ht ht_odd (by rw [hσ4]; exact htd)).1
        rw [hpf] at ht_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
        simp only [ps, List.mem_cons, List.not_mem_nil, or_false]
        rcases ht_mem with rfl | rfl | rfl | rfl | rfl <;> tauto
      · have hbeq5 : (d == 5) = false := beq_false_of_ne hd_eq5
        simp only [hbeq5, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
        by_contra hnot
        have hany : ([1609, 3581, 24169, 35671].any fun w ↦
            !(ps.elem w) && powModK6 x d w == 1 && x % w != 1) = true := by
          cases hb : ([1609, 3581, 24169, 35671].any fun w ↦
              !(ps.elem w) && powModK6 x d w == 1 && x % w != 1)
          · rw [hb] at hnot; contradiction
          · rfl
        rw [List.any_eq_true] at hany
        obtain ⟨w, hw_mem, hw_cond⟩ := hany
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq] at hw_cond
        rcases hw_cond with ⟨⟨hw_not_elem, hw_pow⟩, hw_mod_ne1⟩
        rw [powModK6_eq hd_lt32] at hw_pow
        have hw_not_ps : w ∉ ps := by
          intro hmem
          have helem : ps.elem w = true := List.elem_eq_true_of_mem hmem
          rw [helem] at hw_not_elem
          contradiction
        have hw_prime_odd : w.Prime ∧ Odd w := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem
          rcases hw_mem with rfl | rfl | rfl | rfl
          · exact ⟨wp_1609, by decide⟩
          · exact ⟨wp_3581, by decide⟩
          · exact ⟨wp_24169, by decide⟩
          · exact ⟨wp_35671, by decide⟩
        have hw_dvd_σ : w ∣ σ 1 (x ^ (d - 1)) :=
          witness_dvd_sigma_k6c hx_prime hd3 hw_prime_odd.1 hw_pow hw_mod_ne1
        have hw_n : w ∈ n.primeFactors :=
          (sigma_even_exp_factors_in_n_k6 hperf hx_pf hσ_sub_dvd hw_prime_odd.1
            hw_prime_odd.2 hw_dvd_σ).1
        rw [hpf] at hw_n
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_n
        apply hw_not_ps
        simp only [ps, List.mem_cons, List.not_mem_nil, or_false]
        rcases hw_n with rfl | rfl | rfl | rfl | rfl <;> tauto
  refine List.any_eq_true.mpr ⟨r, hr_ps, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hr_ne_x, List.any_eq_true.mpr ⟨d, hd_in_divs, ?_⟩⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨?_, hxr_ne1⟩, htail⟩
  rw [beq_iff_eq, powModK6_eq hd_lt32, hpow_mod]

/-! ### Slice 1 — Fermeture unifiée des `102` paires bornées + `(29, 31, 213)` -/

@[expose] def checkBoundedPairK6C (t : ℕ × ℕ × ℕ) : Bool :=
  let q₃ := t.1
  let q₄ := t.2.1
  let m₅ := t.2.2
  (smooth4UpToK6C q₃ q₄ ((m₅ + 1) / 2)).all fun y ↦
    let q₅ := 2 * y - 1
    if q₄ < q₅ && q₅ ≤ m₅ && q₅ % 4 == 1 && isPrimeK6 q₅ then
      let ps := [3, 5, q₃, q₄, q₅]
      !([3, 5, q₃, q₄].all (hasKillerEdgeK6C ps))
    else true

private theorem contradiction_of_checkBoundedPairK6C {n q₃ q₄ q₅ m₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hp_eq : P.p = q₅)
    (hq4_le : q₄ ≤ 509) (hm5_le : m₅ ≤ 65535) (hq5_le : q₅ ≤ m₅)
    (hchk : checkBoundedPairK6C (q₃, q₄, m₅) = true) : False := by
  have hq5_mem : q₅ ∈ n.primeFactors := by
    rw [hpf]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  obtain ⟨hq5_prime, _, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq5_mem
  have hq5_mod4 : q₅ % 4 = 1 := hp_eq ▸ P.hp4
  set y : ℕ := (q₅ + 1) / 2
  have hy_pos : 0 < y := by omega
  have hy_eq : 2 * y - 1 = q₅ := by omega
  have hy_le : y ≤ (m₅ + 1) / 2 := by omega
  have hlim_lt : (m₅ + 1) / 2 < 2 ^ 20 := by omega
  have hy_odd : Odd y := Nat.odd_iff.mpr (by omega)
  have hy_primes : ∀ p : ℕ, p.Prime → p ∣ y → p ∈ ([3, 5, q₃, q₄] : List ℕ) := by
    intro p hp hpy
    have hp_odd : Odd p := odd_of_dvd_odd_k6 hy_odd hpy
    have hp_dvd_p1 : p ∣ P.p + 1 :=
      dvd_trans hpy ⟨2, by rw [hp_eq]; omega⟩
    obtain ⟨hp_mem, hp_ne⟩ := euler_succ_mem_k6 hperf P hp hp_odd hp_dvd_p1
    rw [hpf] at hp_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hp_eq.symm hp_ne
  have hy_mem : y ∈ smooth4UpToK6C q₃ q₄ ((m₅ + 1) / 2) :=
    mem_smooth4UpToK6C hy_pos hy_le hlim_lt (by omega) (by omega) hy_primes
  unfold checkBoundedPairK6C at hchk
  have hchk_y := List.all_eq_true.mp hchk y hy_mem
  dsimp only at hchk_y
  rw [hy_eq] at hchk_y
  have hcond : (q₄ < q₅ && q₅ ≤ m₅ && q₅ % 4 == 1 && isPrimeK6 q₅) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨h45, hq5_le⟩, hq5_mod4⟩, (isPrimeK6_sound q₅).mpr hq5_prime⟩
  simp only [hcond, ↓reduceIte, Bool.not_eq_true'] at hchk_y
  have hall : ([3, 5, q₃, q₄].all (hasKillerEdgeK6C [3, 5, q₃, q₄, q₅])) = true := by
    refine List.all_eq_true.mpr fun x hx ↦ ?_
    exact hasKillerEdgeK6C_true_of_non_euler_k6c hodd hperf P hpf h53 h34 h45 hq4_le
      (le_trans hq5_le hm5_le) hp_eq hx
  rw [hall] at hchk_y
  contradiction

private theorem bounded_ge17_b1_k6c :
    (boundedPairsGe17K6.take 30).all checkBoundedPairK6C = true := by decide
private theorem bounded_ge17_b2_k6c :
    ((boundedPairsGe17K6.drop 30).take 31).all checkBoundedPairK6C = true := by decide
private theorem bounded_ge17_b3_k6c :
    (boundedPairsGe17K6.drop 61).all checkBoundedPairK6C = true := by decide
private theorem bounded_q13_ok_k6c :
    boundedPairsQ13K6.all checkBoundedPairK6C = true := by decide
private theorem bounded_29_31_213_ok_k6c :
    checkBoundedPairK6C (29, 31, 213) = true := by decide

private theorem bounded_meta_ok_k6c :
    boundedPairsGe17K6.all (fun t ↦ t.2.1 ≤ 509 && t.2.2 ≤ 65535) = true ∧
      boundedPairsQ13K6.all (fun t ↦ t.2.1 ≤ 89 && t.2.2 ≤ 1370) = true := by
  constructor <;> decide

private theorem mem_three_batches_k6c {α : Type*} (L : List α) (f : α → Bool)
    (h1 : (L.take 30).all f = true) (h2 : ((L.drop 30).take 31).all f = true)
    (h3 : (L.drop 61).all f = true) : ∀ x ∈ L, f x = true := by
  intro x hx
  have hL : L = L.take 30 ++ ((L.drop 30).take 31 ++ L.drop 61) := by
    have h30 : (L.drop 30).take 31 ++ L.drop 61 = L.drop 30 := by
      rw [show L.drop 61 = (L.drop 30).drop 31 by rw [List.drop_drop], List.take_append_drop]
    rw [h30, List.take_append_drop]
  rw [hL] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.all_eq_true.mp h1 x h
  · rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp h2 x h
    · exact List.all_eq_true.mp h3 x h

private theorem regime4_bounded_ge17_contra_k6c {n q₃ q₄ q₅ m₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hp_eq : P.p = q₅)
    (hmem : (q₃, q₄, m₅) ∈ boundedPairsGe17K6) (hq5_le : q₅ ≤ m₅) : False := by
  have hmeta := List.all_eq_true.mp bounded_meta_ok_k6c.1 (q₃, q₄, m₅) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  have hchk := mem_three_batches_k6c boundedPairsGe17K6 checkBoundedPairK6C
    bounded_ge17_b1_k6c bounded_ge17_b2_k6c bounded_ge17_b3_k6c (q₃, q₄, m₅) hmem
  exact contradiction_of_checkBoundedPairK6C hodd hperf P hpf h53 h34 h45 hp_eq
    hmeta.1 hmeta.2 hq5_le hchk

private theorem regime4_bounded_q13_contra_k6c {n q₄ q₅ m₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, 13, q₄, q₅})
    (h34 : 13 < q₄) (h45 : q₄ < q₅) (hp_eq : P.p = q₅)
    (hmem : (13, q₄, m₅) ∈ boundedPairsQ13K6) (hq5_le : q₅ ≤ m₅) : False := by
  have hmeta := List.all_eq_true.mp bounded_meta_ok_k6c.2 (13, q₄, m₅) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  have hchk := List.all_eq_true.mp bounded_q13_ok_k6c (13, q₄, m₅) hmem
  exact contradiction_of_checkBoundedPairK6C hodd hperf P hpf (by decide) h34 h45 hp_eq
    (by omega) (by omega) hq5_le hchk

/-! ### Slice 2 — Fermeture unifiée des `79` paires non bornées -/

@[expose] def checkUnbGe17K6C (p : ℕ × ℕ) : Bool :=
  2 * (3 ^ 8 * 5 ^ 6 * p.1 ^ 4 * p.2 ^ 2) <
    9841 * 19531 * (1 + p.1 + p.1 ^ 2 + p.1 ^ 3 + p.1 ^ 4) * (1 + p.2 + p.2 ^ 2)

@[expose] def checkUnbQ13K6C (p : ℕ × ℕ) : Bool :=
  2 * (3 ^ 2 * 5 ^ 4 * p.1 ^ 2 * p.2 ^ 2) <
    13 * 781 * (1 + p.1 + p.1 ^ 2) * (1 + p.2 + p.2 ^ 2)

@[expose] def checkUnbV5TwoK6C (q₃ : ℕ) : Bool :=
  2 * (3 ^ 8 * 5 ^ 2 * q₃ ^ 4 * 31 ^ 2) <
    9841 * 31 * (1 + q₃ + q₃ ^ 2 + q₃ ^ 3 + q₃ ^ 4) * 993

private theorem sigma_three_pow_eight_k6c : σ 1 (3 ^ 8) = 9841 := by
  rw [sigma_one_prime_pow (by decide : Nat.Prime 3)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  norm_num

private theorem sigma_five_pow_six_k6c : σ 1 (5 ^ 6) = 19531 := by
  rw [sigma_one_pow_six_k6 (by decide : Nat.Prime 5)]
  norm_num

private theorem sigma_three_pow_six_k6c : σ 1 (3 ^ 6) = 1093 := by
  rw [sigma_one_pow_six_k6 (by decide : Nat.Prime 3)]
  norm_num

private theorem sigma_five_pow_four_k6c : σ 1 (5 ^ 4) = 781 := by
  rw [sigma_one_pow_four_k6 (by decide : Nat.Prime 5)]
  norm_num

private theorem sigma_three_pow_four_k6c : σ 1 (3 ^ 4) = 121 := by
  rw [sigma_one_pow_four_k6 (by decide : Nat.Prime 3)]
  norm_num

private theorem sigma_three_pow_two_k6c : σ 1 (3 ^ 2) = 13 := by
  rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 3)]
  norm_num

private theorem sigma_five_pow_two_k6c : σ 1 (5 ^ 2) = 31 := by
  rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 5)]
  norm_num

private theorem sigma_31_pow_two_k6c : σ 1 (31 ^ 2) = 993 := by
  rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 31)]
  norm_num

private theorem unb_meta_ok_k6c :
    unboundedPairsGe17K6.all
      (fun p ↦ (p.1 == 17 || p.1 == 19 || p.1 == 23 || p.1 == 29) &&
        p.2 ≤ 251 && (p.1 != 19 || p.2 ≤ 89)) = true := by decide

private theorem unb_abundancy_ok_k6c :
    unboundedPairsGe17K6.all checkUnbGe17K6C = true ∧
      unboundedPairsQ13K6.all checkUnbQ13K6C = true ∧
      checkUnbQ13K6C (11, 13) = true ∧
      ([17, 19, 23] : List ℕ).all checkUnbV5TwoK6C = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem mem_primeFactors_of_dvd_two_mul_k6c {n a t : ℕ} (hperf : Nat.Perfect n)
    (ha_odd : Odd a) (ha_dvd : a ∣ 2 * n) (ht : t.Prime) (hta : t ∣ a) :
    t ∈ n.primeFactors := by
  have ht_odd : Odd t := odd_of_dvd_odd_k6 ha_odd hta
  have ht_2n : t ∣ 2 * n := dvd_trans hta ha_dvd
  have ht_n : t ∣ n := ht_odd.coprime_two_right.dvd_of_dvd_mul_left ht_2n
  exact Nat.mem_primeFactors.mpr ⟨ht, ht_n, hperf.2.ne'⟩

private theorem sigma_prime_pow_dvd_two_mul_k6c {n q : ℕ} (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
  rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hperf.2.ne']
  exact Finset.dvd_prod_of_mem _ hq

private theorem regime4_unbounded_q11_q13_contra_k6c {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hp_eq : P.p = q₅)
    (hmem : (q₃, q₄) = (11, 13) ∨ (q₃ = 13 ∧ (13, q₄) ∈ unboundedPairsQ13K6)) : False := by
  have h3_m : (3 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq3_m : q₃ ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq3_prime : q₃.Prime := (odd_prime_mem_primeFactors_k6 hodd hq3_m).1
  have hq4_prime : q₄.Prime := (odd_prime_mem_primeFactors_k6 hodd hq4_m).1
  obtain ⟨_, hnon_euler, _⟩ := odd_perfect_factorization_spec_k6 hperf P
  have hv3 := hnon_euler 3 h3_m (by omega)
  have hv5 := hnon_euler 5 h5_m (by omega)
  have hvq3 := hnon_euler q₃ hq3_m (by omega)
  have hvq4 := hnon_euler q₄ hq4_m (by omega)
  by_cases hv5_eq2 : n.factorization 5 = 2
  · have hσ_dvd : σ 1 (5 ^ 2) ∣ 2 * n := by
      simpa only [hv5_eq2] using sigma_prime_pow_dvd_two_mul_k6c hperf h5_m
    rw [sigma_five_pow_two_k6c] at hσ_dvd
    have h31_m : (31 : ℕ) ∈ n.primeFactors :=
      mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd (by decide) dvd_rfl
    have h31_ne_q5 : 31 ≠ q₅ := by have := P.hp4; omega
    rw [hpf] at h31_m
    simp only [Finset.mem_insert, Finset.mem_singleton] at h31_m
    rcases hmem with h1113 | ⟨hq3_eq13, _⟩
    · have hq3_eq11 : q₃ = 11 := congrArg Prod.fst h1113
      have hq4_eq13 : q₄ = 13 := congrArg Prod.snd h1113
      rcases h31_m with h | h | h | h | h <;> omega
    · have hq4_eq31 : q₄ = 31 := by
        rcases h31_m with h | h | h | h | h <;> omega
      subst hq3_eq13 hq4_eq31
      refine abundancy_bound_four_k6 hperf h3_m h5_m hq3_m hq4_m
        (by decide) (by decide) (by decide) hv3.2 hv5.2 hvq3.2 hvq4.2 ?_
      rw [sigma_three_pow_two_k6c, sigma_five_pow_two_k6c,
        sigma_one_pow_two_k6 (by decide : Nat.Prime 13),
        sigma_one_pow_two_k6 (by decide : Nat.Prime 31)]
      norm_num
  · have hv5_ge4 : 4 ≤ n.factorization 5 := by
      rcases hv5.1 with ⟨k, hk⟩
      omega
    have hchk : checkUnbQ13K6C (q₃, q₄) = true := by
      rcases hmem with h1113 | ⟨hq3_eq13, hmem13⟩
      · rw [h1113]
        exact unb_abundancy_ok_k6c.2.2.1
      · rw [hq3_eq13]
        exact List.all_eq_true.mp unb_abundancy_ok_k6c.2.1 (13, q₄) hmem13
    unfold checkUnbQ13K6C at hchk
    simp only [decide_eq_true_eq] at hchk
    refine abundancy_bound_four_k6 hperf h3_m h5_m hq3_m hq4_m
      (by omega) (by omega) (by omega) hv3.2 hv5_ge4 hvq3.2 hvq4.2 ?_
    rw [sigma_three_pow_two_k6c, sigma_five_pow_four_k6c,
      sigma_one_pow_two_k6 hq3_prime, sigma_one_pow_two_k6 hq4_prime]
    exact hchk

private theorem regime4_unbounded_ge17_contra_k6c {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (hp_eq : P.p = q₅)
    (hmem : (q₃, q₄) ∈ unboundedPairsGe17K6) : False := by
  have hmeta := List.all_eq_true.mp unb_meta_ok_k6c (q₃, q₄) hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hmeta
  obtain ⟨⟨hq3_cases, hq4_le251⟩, hq19_le⟩ := hmeta
  have h3_m : (3 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
  have h5_m : (5 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq3_m : q₃ ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq4_m : q₄ ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq3_prime : q₃.Prime := (odd_prime_mem_primeFactors_k6 hodd hq3_m).1
  have hq4_prime : q₄.Prime := (odd_prime_mem_primeFactors_k6 hodd hq4_m).1
  have hq3_ge17 : 17 ≤ q₃ := by rcases hq3_cases with ((rfl | rfl) | rfl) | rfl <;> omega
  obtain ⟨_, hnon_euler, _⟩ := odd_perfect_factorization_spec_k6 hperf P
  have hv3 := hnon_euler 3 h3_m (by omega)
  have hv5 := hnon_euler 5 h5_m (by omega)
  have hvq3 := hnon_euler q₃ hq3_m (by omega)
  have hvq4 := hnon_euler q₄ hq4_m (by omega)
  have hv3_ge8 : 8 ≤ n.factorization 3 := by
    by_contra hlt8
    rcases hv3.1 with ⟨k, hk⟩
    have hcases : n.factorization 3 = 2 ∨ n.factorization 3 = 4 ∨ n.factorization 3 = 6 := by omega
    rcases hcases with hv3_eq | hv3_eq | hv3_eq
    · have hσ_dvd : σ 1 (3 ^ 2) ∣ 2 * n := by
        simpa only [hv3_eq] using sigma_prime_pow_dvd_two_mul_k6c hperf h3_m
      rw [sigma_three_pow_two_k6c] at hσ_dvd
      have h13_m : (13 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd (by decide) dvd_rfl
      rw [hpf] at h13_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h13_m
      rcases h13_m with h | h | h | h | h <;> omega
    · have hσ_dvd : σ 1 (3 ^ 4) ∣ 2 * n := by
        simpa only [hv3_eq] using sigma_prime_pow_dvd_two_mul_k6c hperf h3_m
      rw [sigma_three_pow_four_k6c] at hσ_dvd
      have h11_m : (11 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd (by decide)
          (by decide : 11 ∣ 121)
      rw [hpf] at h11_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h11_m
      rcases h11_m with h | h | h | h | h <;> omega
    · have hσ_dvd : σ 1 (3 ^ 6) ∣ 2 * n := by
        simpa only [hv3_eq] using sigma_prime_pow_dvd_two_mul_k6c hperf h3_m
      rw [sigma_three_pow_six_k6c] at hσ_dvd
      have h1093_m : (1093 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd wp_1093 dvd_rfl
      have h1093_eq_q5 : q₅ = 1093 := by
        rw [hpf] at h1093_m
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1093_m
        rcases h1093_m with h | h | h | h | h <;> omega
      have h547_dvd : 547 ∣ P.p + 1 := by rw [hp_eq, h1093_eq_q5]; decide
      have h547_m := (euler_succ_mem_k6 hperf P wp_547 (by decide) h547_dvd).1
      rw [hpf] at h547_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h547_m
      rcases h547_m with h | h | h | h | h <;> omega
  have hvq3_ge4 : 4 ≤ n.factorization q₃ := by
    by_contra hlt4
    rcases hvq3.1 with ⟨k, hk⟩
    have hvq3_eq2 : n.factorization q₃ = 2 := by omega
    have hσ_dvd : σ 1 (q₃ ^ 2) ∣ 2 * n := by
      simpa only [hvq3_eq2] using sigma_prime_pow_dvd_two_mul_k6c hperf hq3_m
    rcases hq3_cases with ((rfl | rfl) | rfl) | rfl
    · rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 17)] at hσ_dvd
      have h307_m : (307 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd wp_307 (by norm_num)
      have h307_ne_q5 : 307 ≠ q₅ := by have := P.hp4; omega
      rw [hpf] at h307_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h307_m
      rcases h307_m with h | h | h | h | h <;> omega
    · rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 19)] at hσ_dvd
      have h127_m : (127 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd wp_127 (by norm_num)
      have h127_ne_q5 : 127 ≠ q₅ := by have := P.hp4; omega
      have hq4_le89 : q₄ ≤ 89 := by rcases hq19_le with hne | hle; exact absurd rfl hne; exact hle
      rw [hpf] at h127_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h127_m
      rcases h127_m with h | h | h | h | h <;> omega
    · rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 23)] at hσ_dvd
      have h7_m : (7 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd (by decide) (by norm_num)
      rw [hpf] at h7_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h7_m
      rcases h7_m with h | h | h | h | h <;> omega
    · rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 29)] at hσ_dvd
      have h13_m : (13 : ℕ) ∈ n.primeFactors :=
        mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd (by decide) (by norm_num)
      rw [hpf] at h13_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h13_m
      rcases h13_m with h | h | h | h | h <;> omega
  have hv5_ne4 : n.factorization 5 ≠ 4 := by
    intro hv5_eq4
    have hσ_dvd : σ 1 (5 ^ 4) ∣ 2 * n := by
      simpa only [hv5_eq4] using sigma_prime_pow_dvd_two_mul_k6c hperf h5_m
    rw [sigma_five_pow_four_k6c] at hσ_dvd
    have h11_m : (11 : ℕ) ∈ n.primeFactors :=
      mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd (by decide) (by decide : 11 ∣ 781)
    rw [hpf] at h11_m
    simp only [Finset.mem_insert, Finset.mem_singleton] at h11_m
    rcases h11_m with h | h | h | h | h <;> omega
  by_cases hv5_eq2 : n.factorization 5 = 2
  · have hσ_dvd : σ 1 (5 ^ 2) ∣ 2 * n := by
      simpa only [hv5_eq2] using sigma_prime_pow_dvd_two_mul_k6c hperf h5_m
    rw [sigma_five_pow_two_k6c] at hσ_dvd
    have h31_m : (31 : ℕ) ∈ n.primeFactors :=
      mem_primeFactors_of_dvd_two_mul_k6c hperf (by decide) hσ_dvd (by decide) dvd_rfl
    have h31_ne_q5 : 31 ≠ q₅ := by have := P.hp4; omega
    have hq4_eq31 : q₄ = 31 := by
      rw [hpf] at h31_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at h31_m
      rcases h31_m with h | h | h | h | h <;> omega
    subst hq4_eq31
    rcases hq3_cases with ((rfl | rfl) | rfl) | rfl
    · have hchk := List.all_eq_true.mp unb_abundancy_ok_k6c.2.2.2 17 (by decide)
      unfold checkUnbV5TwoK6C at hchk
      simp only [decide_eq_true_eq] at hchk
      refine abundancy_bound_four_k6 hperf h3_m h5_m hq3_m hq4_m
        (by decide) (by decide) (by decide) hv3_ge8 hv5.2 hvq3_ge4 hvq4.2 ?_
      rw [sigma_three_pow_eight_k6c, sigma_five_pow_two_k6c,
        sigma_one_pow_four_k6 hq3_prime, sigma_31_pow_two_k6c]
      exact hchk
    · have hchk := List.all_eq_true.mp unb_abundancy_ok_k6c.2.2.2 19 (by decide)
      unfold checkUnbV5TwoK6C at hchk
      simp only [decide_eq_true_eq] at hchk
      refine abundancy_bound_four_k6 hperf h3_m h5_m hq3_m hq4_m
        (by decide) (by decide) (by decide) hv3_ge8 hv5.2 hvq3_ge4 hvq4.2 ?_
      rw [sigma_three_pow_eight_k6c, sigma_five_pow_two_k6c,
        sigma_one_pow_four_k6 hq3_prime, sigma_31_pow_two_k6c]
      exact hchk
    · have hchk := List.all_eq_true.mp unb_abundancy_ok_k6c.2.2.2 23 (by decide)
      unfold checkUnbV5TwoK6C at hchk
      simp only [decide_eq_true_eq] at hchk
      refine abundancy_bound_four_k6 hperf h3_m h5_m hq3_m hq4_m
        (by decide) (by decide) (by decide) hv3_ge8 hv5.2 hvq3_ge4 hvq4.2 ?_
      rw [sigma_three_pow_eight_k6c, sigma_five_pow_two_k6c,
        sigma_one_pow_four_k6 hq3_prime, sigma_31_pow_two_k6c]
      exact hchk
    · have hne : (n.primeFactors.erase 5).Nonempty := ⟨3, Finset.mem_erase.mpr ⟨by decide, h3_m⟩⟩
      have hub := abundancy_upper_bound_exact_one_k6 hperf h5_m hne
      have her : n.primeFactors.erase 5 = {3, 29, 31, q₅} := by
        ext x
        rw [Finset.mem_erase, hpf]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [her, prod_four_of_lt_k6 (by decide) (by decide) h45,
        prod_four_of_lt_k6 (by decide) (by decide) h45, hv5_eq2, sigma_five_pow_two_k6c] at hub
      have hq5_le213 : q₅ ≤ 213 := by
        have h3s : (3 : ℕ) - 1 = 2 := by decide
        have h29s : (29 : ℕ) - 1 = 28 := by decide
        have h31s : (31 : ℕ) - 1 = 30 := by decide
        rw [h3s, h29s, h31s] at hub
        omega
      exact contradiction_of_checkBoundedPairK6C hodd hperf P hpf (by decide) (by decide) h45
        hp_eq (by decide) (by decide) hq5_le213 bounded_29_31_213_ok_k6c
  · have hv5_ge6 : 6 ≤ n.factorization 5 := by
      rcases hv5.1 with ⟨k, hk⟩
      omega
    have hchk := List.all_eq_true.mp unb_abundancy_ok_k6c.1 (q₃, q₄) hmem
    unfold checkUnbGe17K6C at hchk
    simp only [decide_eq_true_eq] at hchk
    refine abundancy_bound_four_k6 hperf h3_m h5_m hq3_m hq4_m
      (by decide) h53 h34 hv3_ge8 hv5_ge6 hvq3_ge4 hvq4.2 ?_
    rw [sigma_three_pow_eight_k6c, sigma_five_pow_six_k6c,
      sigma_one_pow_four_k6 hq3_prime, sigma_one_pow_two_k6 hq4_prime]
    exact hchk

/-! ### Slice 3 — Assemblage final `kuhnel_omega_ge_six` & filtre anti-*spoof* -/

private theorem pairwise_lt_sort_k6c (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem eq_quintuple_lt_of_card_five_k6c {s : Finset ℕ} (hs : s.card = 5) :
    ∃ q₁ q₂ q₃ q₄ q₅, q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧ q₄ < q₅ ∧ s = {q₁, q₂, q₃, q₄, q₅} := by
  have hlen : (s.sort (· ≤ ·)).length = 5 := by rw [Finset.length_sort, hs]
  have hpw : (s.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort_k6c s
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

/-- **[T1b — Régime 4 complet]** Aucun nombre parfait impair n'a `n.primeFactors = {3, 5, q₃, q₄, q₅}`
avec `5 < q₃ < q₄ < q₅` et premier d'Euler `P.p = q₅`. -/
theorem regime4_euler_eq_q5_contra_k6c {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hp_eq : P.p = q₅) : False := by
  obtain ⟨hq3_mem, hge17, hq13, hq11⟩ :=
    five_primes_classification_k6 hodd hperf P hpf h53 h34 h45
  have hp_ne5 : P.p ≠ 5 := by omega
  have hq3_cases : q₃ = 11 ∨ q₃ = 13 ∨ 17 ≤ q₃ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_mem
    rcases hq3_mem with rfl | rfl | h <;> omega
  rcases hq3_cases with rfl | rfl | h17
  · rcases hq11 rfl with rfl | ⟨hp5, _⟩
    · exact regime4_unbounded_q11_q13_contra_k6c hodd hperf P hpf h53 h34 h45 hp_eq (Or.inl rfl)
    · exact absurd hp5 hp_ne5
  · rcases (hq13 rfl).1 with hmem | ⟨m₅, hmem, hq5_le⟩
    · exact regime4_unbounded_q11_q13_contra_k6c hodd hperf P hpf h53 h34 h45 hp_eq
        (Or.inr ⟨rfl, hmem⟩)
    · exact regime4_bounded_q13_contra_k6c hodd hperf P hpf h34 h45 hp_eq hmem hq5_le
  · rcases hge17 h17 with hmem | ⟨m₅, hmem, hq5_le⟩
    · exact regime4_unbounded_ge17_contra_k6c hodd hperf P hpf h53 h34 h45 hp_eq hmem
    · exact regime4_bounded_ge17_contra_k6c hodd hperf P hpf h53 h34 h45 hp_eq hmem hq5_le

/-- **[T1b — Version paramétrée compilable avant fusion T1a]** Élimination de `{3, 5, q₃, q₄, q₅}`
dès que les Régimes 1–3 imposent `P.p = q₅`. -/
theorem not_five_primes_three_five_of_euler_eq_q5_k6c {n q₃ q₄ q₅ : ℕ}
    (hreg123 : ∀ {m a b c : ℕ}, Odd m → Nat.Perfect m → ∀ Q : OddPerfectParams m,
      m.primeFactors = {3, 5, a, b, c} → 5 < a → a < b → b < c → Q.p = c)
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) : False := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  exact regime4_euler_eq_q5_contra_k6c hodd hperf P hpf h53 h34 h45
    (hreg123 hodd hperf P hpf h53 h34 h45)

/-- **[T1b — Kühnel (1949) paramétré par T1a]** `6 ≤ omega n` pour tout nombre parfait impair. -/
theorem kuhnel_omega_ge_six_of_euler_eq_q5_k6c
    (hreg123 : ∀ {m a b c : ℕ}, Odd m → Nat.Perfect m → ∀ Q : OddPerfectParams m,
      m.primeFactors = {3, 5, a, b, c} → 5 < a → a < b → b < c → Q.p = c)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    6 ≤ omega n := by
  have hω5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  by_contra hlt
  have hω : omega n = 5 := by omega
  have h3 : 3 ∣ n := by
    by_contra hnot3
    have hω8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf hnot3
    omega
  have h5 : 5 ∣ n := by
    by_contra hnot5
    have hω6 : 6 ≤ omega n := six_le_omega_of_not_five_dvd n hodd hperf hnot5
    omega
  obtain ⟨q₁, q₂, q₃, q₄, q₅, h12, h23, h34, h45, hpf⟩ := eq_quintuple_lt_of_card_five_k6c hω
  have hmem3 : (3 : ℕ) ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hperf.2.ne'⟩
  have hmem5 : (5 : ℕ) ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hperf.2.ne'⟩
  have hmem1 : q₁ ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
  have hq1_ge3 : 3 ≤ q₁ := (odd_prime_mem_primeFactors_k6 hodd hmem1).2.2
  have hq1_eq3 : q₁ = 3 := by
    rw [hpf] at hmem3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
    rcases hmem3 with h | h | h | h | h <;> omega
  have hmem2 : q₂ ∈ n.primeFactors := by
    rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq2_odd := (odd_prime_mem_primeFactors_k6 hodd hmem2).2.1
  have hq2_eq5 : q₂ = 5 := by
    have := Nat.odd_iff.mp hq2_odd
    rw [hpf] at hmem5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5
    rcases hmem5 with h | h | h | h | h <;> omega
  have hpf' : n.primeFactors = {3, 5, q₃, q₄, q₅} := by
    rw [hpf, hq1_eq3, hq2_eq5]
  have h53 : 5 < q₃ := by omega
  exact not_five_primes_three_five_of_euler_eq_q5_k6c hreg123 hodd hperf hpf' h53 h34 h45

/-- Élimination de `{3, 5, q₃, q₄, q₅}` pour tout nombre parfait impair (`5 < q₃ < q₄ < q₅`). -/
theorem not_five_primes_three_five_k6 {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) : False :=
  not_five_primes_three_five_of_euler_eq_q5_k6c five_primes_forces_euler_eq_q5_k6r
    hodd hperf hpf h53 h34 h45

/-- **Théorème complet de Kühnel (1949)** : tout nombre parfait impair possède au moins `6`
facteurs premiers distincts (`6 ≤ omega n`). -/
theorem kuhnel_omega_ge_six (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    6 ≤ omega n :=
  kuhnel_omega_ge_six_of_euler_eq_q5_k6c five_primes_forces_euler_eq_q5_k6r n hodd hperf

/-- **[Filtre anti-*spoof* sur `descartesSpoof`]** : montre à la fois que `descartesSpoof`
est hors champ de `kuhnel_omega_ge_six` (`5 ∤ N`, `ω(N) = 6`, `22021 = 19² · 61` non premier)
et pourquoi ses `3` bases formelles `7, 11, 13` échouent `hasKillerEdgeK6C [3, 7, 11, 13]`
tout en se partageant les facteurs propres `19, 61` de `22021`. -/
theorem descartesSpoof_kuhnel_complete_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
    6 ≤ omega (spoofValue descartesSpoof).natAbs ∧
    smoothListK6 [3, 7, 11, 13] ((22021 + 1) / 2) = true ∧
    hasKillerEdgeK6C [3, 7, 11, 13] 7 = false ∧
    hasKillerEdgeK6C [3, 7, 11, 13] 11 = false ∧
    hasKillerEdgeK6C [3, 7, 11, 13] 13 = false ∧
    19 ^ 2 * 61 = 22021 ∧ 19 ∣ (1 + 7 + 7 ^ 2) ∧ 19 ∣ (1 + 11 + 11 ^ 2) ∧
    61 ∣ (1 + 13 + 13 ^ 2) := by
  obtain ⟨hval, hnp22021, hnp_perf, h5, hω, _⟩ := descartesSpoof_kuhnel_and_lower_bound_filter
  refine ⟨hval, hnp22021, hnp_perf, h5, by omega, by decide, by decide, by decide, by decide,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end Strategy.Proofs
