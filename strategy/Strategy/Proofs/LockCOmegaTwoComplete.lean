module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.AssemblyStatusV3
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou C complet (`α = 1`, strate `ω(d) = 2`) — Fermeture 100 % sous *abc* (`T10`)

Formalisation intégrale en Lean 4 (`0` trou, `0` primitive non standard, `0` instance) :

## Auxiliaires privés (`_lc2c`)
- Positivité, parité et sommes `σ 1` (`m_pos_lc2c`, `index_pos_lc2c`, `odd_of_dvd_odd_lc2c`,
  `v_odd_lc2c`, `sigma_prime_pow_pos_lc2c`, `prime_pow_lt_sigma_lc2c`,
  `sigma_one_sq_eq_prod_primeFactors_lc2c`, `sigma_even_strictMono_base_lc2c`,
  `prime_of_sigma_prime_pow_prime_lc2c`, `pair_eq_of_lt_lc2c`,
  `three_lt_K_one_twentyfourth_lc2c`, `exists_effective_abc_of_abc_lc2c`).

## Bloc 1 — Partition canonique, Goormaghtigh 3-termes & bornes `(q₁, v₀, D)`
- `alpha_one_omega_two_survivor_v_partition` (`Thm 1`) ;
- `goormaghtigh_prime_abc_bound` (`Thm 2`) ;
- `sv_large_or_cube_bounds_q1_v0_D` (`Thm 3`).

## Bloc 2 — Fermeture complète du survivant `S1` (`e₀ = 1`)
- `s1_e_star_eq_one_nat_bound_lc2c` (moteur 100 % `ℕ`, `e* = 1`) ;
- `s1_e_star_ge_two_abc_bound_lc2c` (moteur *abc* `ε = 1 / 24`, `2 ≤ e*`) ;
- `s1_effective_abc_bound` (`Thm 4`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Auxiliaires privés (`_lc2c`) -/

private theorem m_pos_lc2c {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc2c {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_lc2c {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem v_odd_lc2c {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.v := by
  have hv_dvd_n : P.v ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hv_dvd_m : P.v ∣ P.m := by
      dsimp only [OddPerfectParams.m]
      exact ⟨P.s * P.u, by ring⟩
    exact dvd_mul_of_dvd_right (dvd_trans hv_dvd_m (dvd_pow_self P.m (by decide : 2 ≠ 0))) _
  exact odd_of_dvd_odd_lc2c hodd hv_dvd_n

private theorem sigma_prime_pow_pos_lc2c {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_lc2c {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_one_sq_eq_prod_primeFactors_lc2c {M : ℕ} (hM : 0 < M) :
    σ 1 (M ^ 2) = ∏ q ∈ M.primeFactors, σ 1 (q ^ (2 * M.factorization q)) := by
  have hM_prod : M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := by
    rw [← Nat.support_factorization M]
    exact (Nat.prod_factorization_pow_eq_self hM.ne').symm
  have hM2_prod : M ^ 2 = ∏ q ∈ M.primeFactors, q ^ (2 * M.factorization q) := by
    conv_lhs => rw [hM_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hpair : (M.primeFactors : Set ℕ).Pairwise
      (Function.onFun Nat.Coprime fun q ↦ q ^ (2 * M.factorization q)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁)
      (Nat.prime_of_mem_primeFactors hq₂)).mpr hne).pow _ _
  rw [hM2_prod, isMultiplicative_sigma.map_prod _ _ hpair]

private theorem sigma_even_strictMono_base_lc2c {r₁ r₂ e : ℕ} (he : 1 ≤ e)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hlt : r₁ < r₂) :
    σ 1 (r₁ ^ (2 * e)) < σ 1 (r₂ ^ (2 * e)) := by
  rw [sigma_one_prime_pow hr₁, sigma_one_prime_pow hr₂]
  refine Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i) ?_
  refine ⟨2 * e, Finset.mem_range.mpr (by omega), ?_⟩
  exact Nat.pow_lt_pow_left hlt (by omega)

private theorem prime_of_sigma_prime_pow_prime_lc2c
    {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e) (hσp : (σ 1 (r ^ (2 * e))).Prime) :
    (2 * e + 1).Prime := by
  by_contra hnp
  set d : ℕ := (2 * e + 1).minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ 2 * e + 1 := Nat.minFac_dvd (2 * e + 1)
  have hd_ne : d ≠ 2 * e + 1 := fun heq ↦ hnp (heq ▸ hd_prime)
  have hd_le : d ≤ 2 * e + 1 := Nat.le_of_dvd (by omega) hd_dvd
  have hd_lt : d < 2 * e + 1 := lt_of_le_of_ne hd_le hd_ne
  have hd_ge2 : 2 ≤ d := hd_prime.two_le
  have hdvd_σ : σ 1 (r ^ (d - 1)) ∣ σ 1 (r ^ (2 * e)) := by
    apply Int.natCast_dvd_natCast.mp
    rw [cyclotomic_sigma_factorization r (d - 1) hr, cyclotomic_sigma_factorization r (2 * e) hr]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    have hsucc : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    rw [hsucc]
    exact Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (by omega) hd_dvd)
  have h1_lt_σd : 1 < σ 1 (r ^ (d - 1)) := by
    have hlt := prime_pow_lt_sigma_lc2c hr (by omega : 1 ≤ d - 1)
    have h1 : 1 ≤ r ^ (d - 1) := Nat.one_le_pow (d - 1) r hr.pos
    omega
  have hσd_lt : σ 1 (r ^ (d - 1)) < σ 1 (r ^ (2 * e)) := by
    rw [sigma_one_prime_pow hr, sigma_one_prime_pow hr]
    refine Finset.sum_lt_sum_of_subset (Finset.range_mono (by omega))
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.not.mpr (by omega))
      (pow_pos hr.pos (2 * e)) (fun i _ _ ↦ Nat.zero_le _)
  rcases hσp.eq_one_or_self_of_dvd _ hdvd_σ with h1 | heq
  · omega
  · omega

private theorem pair_eq_of_lt_lc2c {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset ℕ) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset ℕ) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hc : c ∈ ({a, b} : Finset ℕ) := h.symm ▸ Finset.mem_insert_self c {d}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

private theorem three_lt_K_one_twentyfourth_lc2c (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) : (3 : ℝ) < K (1 / 24) := by
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have hcop : Nat.Coprime 3 125 := by decide
  have habc := hABC_bound 3 125 128 (by decide) (by decide) (by decide) hcop
  have hrad_le : radical (3 * 125 * 128) ≤ 30 := by
    refine radical_le_of_primeFactors_dvd (by decide : 0 < 30) fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 3 * 125 * 128 := Nat.dvd_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp hp_dvd with h3125 | h128
    · rcases hp_prime.dvd_mul.mp h3125 with h3 | h125
      · exact dvd_trans h3 (by decide : 3 ∣ 30)
      · have h5 : p ∣ 5 := hp_prime.dvd_of_dvd_pow
          (by simpa only [show (125 : ℕ) = 5 ^ 3 by decide] using h125)
        exact dvd_trans h5 (by decide : 5 ∣ 30)
    · have h2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow
        (by simpa only [show (128 : ℕ) = 2 ^ 7 by decide] using h128)
      exact dvd_trans h2 (by decide : 2 ∣ 30)
  have hrad_r : (radical (3 * 125 * 128) : ℝ) ≤ (30 : ℝ) := by exact_mod_cast hrad_le
  have hstep : ((128 : ℕ) : ℝ) < K (1 / 24) * (30 : ℝ) ^ ((25 : ℝ) / 24) := by
    have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
    rw [h25] at habc
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 25 / 24)
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
  have hpow24 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (30 : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (30 : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((30 : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (by norm_num)]
    have h25 : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25, Real.rpow_natCast]
  rw [hR24] at hpow24
  have hnat : 3 ^ 24 * 30 ^ 25 < 128 ^ 24 := by
    have h35 : 3 ^ 5 < 2 ^ 8 := by decide
    have h345 : 3 ^ 4 * 5 < 2 ^ 9 := by decide
    have h53 : 5 ^ 3 < 2 ^ 7 := by decide
    have h3_45 : 3 ^ 45 < 2 ^ 72 := by
      calc 3 ^ 45 = (3 ^ 5) ^ 9 := by rw [← pow_mul]
        _ < (2 ^ 8) ^ 9 := Nat.pow_lt_pow_left h35 (by decide : 9 ≠ 0)
        _ = 2 ^ 72 := by rw [← pow_mul]
    have h5_24 : 5 ^ 24 < 2 ^ 56 := by
      calc 5 ^ 24 = (5 ^ 3) ^ 8 := by rw [← pow_mul]
        _ < (2 ^ 7) ^ 8 := Nat.pow_lt_pow_left h53 (by decide : 8 ≠ 0)
        _ = 2 ^ 56 := by rw [← pow_mul]
    have hcore : 3 ^ 49 * 5 ^ 25 < 2 ^ 137 := by
      calc 3 ^ 49 * 5 ^ 25 = 3 ^ 45 * (3 ^ 4 * 5) * 5 ^ 24 := by ring
        _ < 2 ^ 72 * 2 ^ 9 * 2 ^ 56 :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h3_45 h345) h5_24
        _ = 2 ^ 137 := by rw [← pow_add, ← pow_add]
    calc 3 ^ 24 * 30 ^ 25 = 2 ^ 25 * (3 ^ 49 * 5 ^ 25) := by
          rw [show (30 : ℕ) = 2 * 3 * 5 by decide]; ring
      _ < 2 ^ 25 * 2 ^ 137 := Nat.mul_lt_mul_of_pos_left hcore (pow_pos (by decide) 25)
      _ = 2 ^ 162 := (pow_add 2 25 137).symm
      _ ≤ 2 ^ 168 := Nat.pow_le_pow_right (by decide) (by decide)
      _ = 128 ^ 24 := by rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
  have hreal : (3 : ℝ) ^ 24 * (30 : ℝ) ^ 25 < ((128 : ℕ) : ℝ) ^ 24 := by exact_mod_cast hnat
  have hpow_lt : (3 : ℝ) ^ 24 * (30 : ℝ) ^ 25 < K (1 / 24) ^ 24 * (30 : ℝ) ^ 25 :=
    lt_trans hreal hpow24
  have h24_lt : (3 : ℝ) ^ 24 < K (1 / 24) ^ 24 :=
    lt_of_mul_lt_mul_right hpow_lt (by positivity)
  exact lt_of_pow_lt_pow_left₀ 24 hK_pos.le h24_lt

private theorem exists_effective_abc_of_abc_lc2c (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-! ### Bloc 1 — Partition canonique, Goormaghtigh 3-termes & bornes `(q₁, v₀, D)` -/

/-- **[Bloc 1 — Thm 1]** Partition canonique de `P.v` pour les survivants `S1` (`e₀ = 1`) et
`S2` (`e₀ = 2`) de `P.α = 1 ∧ omega P.index = 2` :
- `¬ (q₁ ∣ P.v) ∧ ¬ (q₀ ∣ P.v)` et `∀ r ∈ P.v.primeFactors, P.m.factorization r = P.v.factorization r` ;
- partition canonique `P.v.primeFactors = W_v ⊔ S_v`, `P.v = v₀ * w`, `Nat.Coprime v₀ w` ;
- sur `S_v`, tout `c_fn r` est impair `≥ 1` avec `σ 1 (r ^ (2 * v_r)) = q₁ ^ (c_fn r)` ;
- identités exactes `∏ S_v = q₁ ^ D` et `∏ W_v = q₁ ^ t * q₀ ^ (2 * e₀ - 1)` avec `D + t = 2 * e₁`
  et `1 ≤ W_v.card ≤ 2 * e₀ - 1`. -/
theorem alpha_one_omega_two_survivor_v_partition
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2) :
    let e₁ := P.m.factorization q₁
    let e₀ := P.m.factorization q₀
    let W_v := P.v.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r)))
    let S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r))))
    let v₀ := ∏ r ∈ S_v, r ^ P.v.factorization r
    let w := ∏ r ∈ W_v, r ^ P.v.factorization r
    let c_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q₁
    let D := ∑ r ∈ S_v, c_fn r
    let t := 2 * e₁ - D
    q₁.Prime ∧ q₀.Prime ∧ Odd q₁ ∧ Odd q₀ ∧ 13 ≤ q₁ ∧ 169 < q₀ ∧
    P.s = 1 ∧ eulerGeneratorCofactor P q₀ = 1 ∧
    P.u ^ 2 = q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀) ∧
    ¬ (q₁ ∣ P.v) ∧ ¬ (q₀ ∣ P.v) ∧
    (∀ r ∈ P.v.primeFactors, P.m.factorization r = P.v.factorization r) ∧
    Disjoint W_v S_v ∧ W_v ∪ S_v = P.v.primeFactors ∧
    0 < v₀ ∧ 0 < w ∧ Odd v₀ ∧ Odd w ∧ P.v = v₀ * w ∧ Nat.Coprime v₀ w ∧
    1 ≤ W_v.card ∧ W_v.card ≤ 2 * e₀ - 1 ∧
    D + t = 2 * e₁ ∧ S_v.card ≤ D ∧
    (∀ r ∈ S_v, r.Prime ∧ Odd r ∧ 1 ≤ P.v.factorization r ∧
      Odd (c_fn r) ∧ 1 ≤ c_fn r ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q₁ ^ c_fn r) ∧
    (∏ r ∈ S_v, σ 1 (r ^ (2 * P.v.factorization r))) = q₁ ^ D ∧
    (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) = q₁ ^ t * q₀ ^ (2 * e₀ - 1) := by
  intro e₁ e₀ W_v S_v v₀ w c_fn D t
  have hm_pos := m_pos_lc2c P
  have hd_pos := index_pos_lc2c P
  have hv_odd := v_odd_lc2c hodd P
  have hq₁_mem_d : q₁ ∈ P.index.primeFactors := by
    rw [hpf]; exact Finset.mem_insert_self q₁ {q₀}
  have hq₀_mem_d : q₀ ∈ P.index.primeFactors := by
    rw [hpf]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₀)
  have hq₁_prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_mem_d
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem_d
  have hd_odd : Odd P.index := by
    have hd_dvd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]
        exact ⟨P.s * P.v ^ 2, by ring⟩
      exact dvd_mul_of_dvd_right hd_dvd_m2 _
    exact odd_of_dvd_odd_lc2c hodd hd_dvd_n
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_lc2c hd_odd (Nat.dvd_of_mem_primeFactors hq₁_mem_d)
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lc2c hd_odd (Nat.dvd_of_mem_primeFactors hq₀_mem_d)
  have hstruct_common :
      eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧
      P.index.factorization q₁ = 2 * e₁ ∧ P.index.factorization q₀ = 2 * e₀ ∧
      13 ≤ q₁ ∧ 1 ≤ e₁ := by
    rcases he₀ with he₀1 | he₀2
    · have hs1 := alpha_one_omega_two_survivor_s1_structure n hodd hperf P hα1 hω2 hpf hlt
        hq₀_m hp_dvd hc₁ he₀1
      dsimp only at hs1
      obtain ⟨hg1_1, hs1_1, _, _, ha1_1, ha2_1, _, _, _, _, _, _, _, _, hq1_13,
        _, _, _, he1_23, _⟩ := hs1
      exact ⟨hg1_1, hs1_1, ha1_1, by rw [ha2_1]; dsimp only [e₀]; rw [he₀1],
        hq1_13, by omega⟩
    · have hs2 := alpha_one_omega_two_survivor_s2_structure n hodd hperf P hα1 hω2 hpf hlt
        hq₀_m hp_dvd hc₁ he₀2
      dsimp only at hs2
      obtain ⟨hg1_2, hs1_2, _, _, ha1_2, ha2_2, _, _, _, hq1_13, _, hodd_e1, _⟩ := hs2
      have he₁_ge1 : 1 ≤ e₁ := by
        rcases hodd_e1 with ⟨k, hk⟩
        omega
      exact ⟨hg1_2, hs1_2, ha1_2, by rw [ha2_2]; dsimp only [e₀]; rw [he₀2],
        hq1_13, he₁_ge1⟩
  obtain ⟨hg1, hs1, ha₁_eq, ha₂_eq, hq₁_ge13, he₁_ge1⟩ := hstruct_common
  have hq₀_gt169 : 169 < q₀ := by
    have hpow : 169 ≤ q₁ ^ (2 * e₁) := by
      calc 169 = 13 ^ 2 := by decide
        _ ≤ q₁ ^ 2 := Nat.pow_le_pow_left hq₁_ge13 2
        _ ≤ q₁ ^ (2 * e₁) := Nat.pow_le_pow_right hq₁_prime.pos (by omega)
    have hlt_σ := prime_pow_lt_sigma_lc2c hq₁_prime (by omega : 1 ≤ 2 * e₁)
    rw [hc₁] at hlt_σ
    omega
  have hd_u2 : P.index = P.u ^ 2 := by
    dsimp only [OddPerfectParams.index]
    rw [hs1, one_mul]
  have hm_uv : P.m = P.u * P.v := by
    dsimp only [OddPerfectParams.m]
    rw [hs1, one_mul]
  have hu2_fac : P.u ^ 2 = q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀) := by
    rw [← hd_u2]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hlt.ne, ha₁_eq, ha₂_eq]
  have hnv1 : ¬ (q₁ ∣ P.v) := by
    intro hq₁v
    have hu_fact : P.index.factorization q₁ = 2 * P.u.factorization q₁ := by
      rw [hd_u2, Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hm_fact : P.m.factorization q₁ = P.u.factorization q₁ + P.v.factorization q₁ := by
      rw [hm_uv, Nat.factorization_mul P.hu_pos.ne' P.hv_pos.ne', FunLike.coe_add, Pi.add_apply]
    have hv_fact : 1 ≤ P.v.factorization q₁ :=
      (hq₁_prime.dvd_iff_one_le_factorization P.hv_pos.ne').mp hq₁v
    change P.index.factorization q₁ = 2 * P.m.factorization q₁ at ha₁_eq
    omega
  have hnv0 : ¬ (q₀ ∣ P.v) := by
    intro hq₀v
    have hu_fact : P.index.factorization q₀ = 2 * P.u.factorization q₀ := by
      rw [hd_u2, Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hm_fact : P.m.factorization q₀ = P.u.factorization q₀ + P.v.factorization q₀ := by
      rw [hm_uv, Nat.factorization_mul P.hu_pos.ne' P.hv_pos.ne', FunLike.coe_add, Pi.add_apply]
    have hv_fact : 1 ≤ P.v.factorization q₀ :=
      (hq₀_prime.dvd_iff_one_le_factorization P.hv_pos.ne').mp hq₀v
    change P.index.factorization q₀ = 2 * P.m.factorization q₀ at ha₂_eq
    omega
  have hu_pf : P.u.primeFactors = {q₁, q₀} := by
    rwa [hd_u2, Nat.primeFactors_pow P.u (by decide : 2 ≠ 0)] at hpf
  have hm_v_fact : ∀ r ∈ P.v.primeFactors, P.m.factorization r = P.v.factorization r := by
    intro r hr_v
    have hr_dvd_v : r ∣ P.v := Nat.dvd_of_mem_primeFactors hr_v
    have hr_ne1 : r ≠ q₁ := fun heq ↦ hnv1 (heq ▸ hr_dvd_v)
    have hr_ne0 : r ≠ q₀ := fun heq ↦ hnv0 (heq ▸ hr_dvd_v)
    have hr_notin_u : r ∉ P.u.primeFactors := by
      rw [hu_pf, Finset.mem_insert, Finset.mem_singleton]
      exact fun h ↦ h.elim hr_ne1 hr_ne0
    have hr_ndvd_u : ¬ (r ∣ P.u) := by
      intro hru
      exact hr_notin_u (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hr_v, hru, P.hu_pos.ne'⟩)
    have hu_z : P.u.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_ndvd_u
    rw [hm_uv, Nat.factorization_mul P.hu_pos.ne' P.hv_pos.ne', FunLike.coe_add, Pi.add_apply,
      hu_z, zero_add]
  have hdisj : Disjoint W_v S_v :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : W_v ∪ S_v = P.v.primeFactors := by
    ext r
    simp only [W_v, S_v, Finset.mem_union, Finset.mem_filter]
    tauto
  have hv₀_pos : 0 < v₀ := by
    refine Finset.prod_pos fun r hr ↦ ?_
    have hr_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    exact pow_pos hr_prime.pos _
  have hw_pos : 0 < w := by
    refine Finset.prod_pos fun r hr ↦ ?_
    have hr_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    exact pow_pos hr_prime.pos _
  have hv_eq_mul : P.v = v₀ * w := by
    have hv_prod : P.v = ∏ r ∈ P.v.primeFactors, r ^ P.v.factorization r := by
      rw [← Nat.support_factorization P.v]
      exact (Nat.prod_factorization_pow_eq_self P.hv_pos.ne').symm
    conv_lhs => rw [hv_prod, ← hunion, Finset.prod_union hdisj]
    rw [mul_comm]
  have hv₀_odd : Odd v₀ := odd_of_dvd_odd_lc2c hv_odd ⟨w, hv_eq_mul⟩
  have hw_odd : Odd w := odd_of_dvd_odd_lc2c hv_odd ⟨v₀, by rw [hv_eq_mul, mul_comm]⟩
  have hcop_v₀w : Nat.Coprime v₀ w := by
    refine Nat.coprime_prod_left_iff.mpr fun r₁ hr₁ ↦
      Nat.coprime_prod_right_iff.mpr fun r₂ hr₂ ↦ ?_
    have hr₁_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr₁).1
    have hr₂_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr₂).1
    have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_right.mp hdisj hr₁ (heq ▸ hr₂)
    exact ((Nat.coprime_primes hr₁_p hr₂_p).mpr hne).pow _ _
  -- Produit global sur P.v.primeFactors
  have hp_lt : P.p < P.m := (alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2).1.1
  have hlg := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀_m hp_dvd hg1
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  set m₀ := nonGeneratorPart P q₀
  have hm₀_pos : 0 < m₀ := hm₀_spec.1
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  have hm₀_fact : ∀ q ∈ m₀.primeFactors, m₀.factorization q = P.m.factorization q :=
    hm₀_spec.2.2.2.2.2.2.1
  have hd_eq_σm₀ : P.index = σ 1 (m₀ ^ 2) := hlg.1.2.1
  have hm_pf : P.m.primeFactors = insert q₁ (insert q₀ P.v.primeFactors) := by
    rw [hm_uv, Nat.primeFactors_mul P.hu_pos.ne' P.hv_pos.ne', hu_pf,
      Finset.insert_union, Finset.singleton_union]
  have hq₁_notin_v : q₁ ∉ P.v.primeFactors := fun h ↦ hnv1 (Nat.dvd_of_mem_primeFactors h)
  have hq₀_notin_v : q₀ ∉ P.v.primeFactors := fun h ↦ hnv0 (Nat.dvd_of_mem_primeFactors h)
  have hm₀_pf_v : m₀.primeFactors = insert q₁ P.v.primeFactors := by
    rw [hm₀_pf, hm_pf, Finset.erase_insert_of_ne hlt.ne, Finset.erase_insert hq₀_notin_v]
  have hσm₀_prod : σ 1 (m₀ ^ 2) =
      σ 1 (q₁ ^ (2 * e₁)) * ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)) := by
    rw [sigma_one_sq_eq_prod_primeFactors_lc2c hm₀_pos]
    have hcongr : ∏ r ∈ m₀.primeFactors, σ 1 (r ^ (2 * m₀.factorization r)) =
        ∏ r ∈ m₀.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [hm₀_fact r hr]
    rw [hcongr, hm₀_pf_v, Finset.prod_insert hq₁_notin_v]
    congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by rw [hm_v_fact r hr]
  have he₀_ge1 : 1 ≤ 2 * e₀ := by omega
  have hprod_v :
      (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r))) =
        q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀ - 1) := by
    have hmul : q₀ * (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r))) =
        q₀ * (q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀ - 1)) := by
      calc
        q₀ * (∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)))
            = σ 1 (q₁ ^ (2 * e₁)) *
                ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)) := by rw [hc₁]
        _ = σ 1 (m₀ ^ 2) := hσm₀_prod.symm
        _ = P.index := hd_eq_σm₀.symm
        _ = P.u ^ 2 := hd_u2
        _ = q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀) := hu2_fac
        _ = q₁ ^ (2 * e₁) * (q₀ ^ (2 * e₀ - 1) * q₀) := by
            rw [← pow_succ, Nat.sub_add_cancel he₀_ge1]
        _ = q₀ * (q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀ - 1)) := by ring
    exact Nat.mul_left_cancel hq₀_prime.pos hmul
  have hprod_split :
      (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) *
      (∏ r ∈ S_v, σ 1 (r ^ (2 * P.v.factorization r))) =
        q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀ - 1) := by
    rw [← Finset.prod_union hdisj, hunion, hprod_v]
  -- Spécification complète sur S_v
  have hS_spec : ∀ r ∈ S_v, r.Prime ∧ Odd r ∧ 1 ≤ P.v.factorization r ∧
      Odd (c_fn r) ∧ 1 ≤ c_fn r ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q₁ ^ c_fn r := by
    intro r hr_S
    rcases Finset.mem_filter.mp hr_S with ⟨hr_v, hndvd_q₀⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_v
    have hr_odd : Odd r := odd_of_dvd_odd_lc2c hv_odd (Nat.dvd_of_mem_primeFactors hr_v)
    have he_r : 1 ≤ P.v.factorization r :=
      (hr_prime.dvd_iff_one_le_factorization P.hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_v)
    have hr_dvd_prod : σ 1 (r ^ (2 * P.v.factorization r)) ∣
        ∏ x ∈ P.v.primeFactors, σ 1 (x ^ (2 * P.v.factorization x)) :=
      Finset.dvd_prod_of_mem _ hr_v
    rw [hprod_v] at hr_dvd_prod
    have hcop_q₀ : Nat.Coprime (σ 1 (r ^ (2 * P.v.factorization r))) (q₀ ^ (2 * e₀ - 1)) :=
      (hq₀_prime.coprime_iff_not_dvd.mpr hndvd_q₀).symm.pow_right (2 * e₀ - 1)
    have hr_dvd_q₁ : σ 1 (r ^ (2 * P.v.factorization r)) ∣ q₁ ^ (2 * e₁) :=
      hcop_q₀.dvd_of_dvd_mul_right hr_dvd_prod
    obtain ⟨c, _, hc_eq⟩ := (Nat.dvd_prime_pow hq₁_prime).mp hr_dvd_q₁
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have hcz : c = 0 := by omega
      rw [hcz, pow_zero] at hc_eq
      have hlt_σ := prime_pow_lt_sigma_lc2c hr_prime (by omega : 1 ≤ 2 * P.v.factorization r)
      have h1 := Nat.one_le_pow (2 * P.v.factorization r) r hr_prime.pos
      omega
    have hc_odd : Odd c := by
      by_contra hc_even_not
      rcases Nat.not_odd_iff_even.mp hc_even_not with ⟨k, hk⟩
      have hsq : σ 1 (r ^ (2 * P.v.factorization r)) = (q₁ ^ k) ^ 2 := by
        rw [hc_eq, hk, show k + k = 2 * k by ring, mul_comm 2 k, pow_mul]
      by_cases hr5 : 5 ≤ r
      · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_prime hr5
          ⟨P.v.factorization r, rfl⟩ (by omega) (by simpa only [Nat.add_sub_cancel] using hsq)
      · have hr3 : r = 3 := by
          have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        rw [hr3] at hsq he_r
        rcases sq_sigma_three_pow_even_iff.mp hsq with ⟨he0, _⟩ | ⟨_, hk11⟩
        · omega
        · have hk_ge1 : 1 ≤ k := by
            by_contra hk0
            have hkz : k = 0 := by omega
            rw [hkz, pow_zero] at hk11
            omega
          have hq₁_dvd11 : q₁ ∣ 11 := hk11 ▸ dvd_pow_self q₁ (by omega)
          have hq₁_11 : q₁ = 11 :=
            (Nat.prime_dvd_prime_iff_eq hq₁_prime (by norm_num : Nat.Prime 11)).mp hq₁_dvd11
          omega
    have hc_fn_eq : c_fn r = c := by
      dsimp only [c_fn]
      rw [hc_eq, hq₁_prime.factorization_pow, Finsupp.single_eq_same]
    rw [← hc_fn_eq] at hc_odd hc1 hc_eq
    exact ⟨hr_prime, hr_odd, he_r, hc_odd, hc1, hc_eq⟩
  have hS_prod : (∏ r ∈ S_v, σ 1 (r ^ (2 * P.v.factorization r))) = q₁ ^ D := by
    calc
      (∏ r ∈ S_v, σ 1 (r ^ (2 * P.v.factorization r)))
          = ∏ r ∈ S_v, q₁ ^ c_fn r :=
            Finset.prod_congr rfl fun r hr ↦ (hS_spec r hr).2.2.2.2.2
      _ = q₁ ^ D := by rw [← Finset.prod_pow_eq_pow_sum]
  have hS_card_le_D : S_v.card ≤ D := by
    calc
      S_v.card = ∑ _r ∈ S_v, 1 := Finset.card_eq_sum_ones S_v
      _ ≤ ∑ r ∈ S_v, c_fn r := Finset.sum_le_sum fun r hr ↦ (hS_spec r hr).2.2.2.2.1
  have hD_le : D ≤ 2 * e₁ := by
    have hD_dvd : q₁ ^ D ∣ q₁ ^ (2 * e₁) := by
      have hmul : q₁ ^ D ∣ q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀ - 1) := by
        rw [← hprod_split, hS_prod]
        exact dvd_mul_left _ _
      have hcop : Nat.Coprime (q₁ ^ D) (q₀ ^ (2 * e₀ - 1)) :=
        ((Nat.coprime_primes hq₁_prime hq₀_prime).mpr hlt.ne).pow _ _
      exact hcop.dvd_of_dvd_mul_right hmul
    exact (Nat.pow_dvd_pow_iff_le_right hq₁_prime.one_lt).mp hD_dvd
  have hDt_eq : D + t = 2 * e₁ := Nat.add_sub_of_le hD_le
  have hW_prod : (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) = q₁ ^ t * q₀ ^ (2 * e₀ - 1) := by
    have hqD_pos : 0 < q₁ ^ D := pow_pos hq₁_prime.pos D
    have hmul : (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) * q₁ ^ D =
        (q₁ ^ t * q₀ ^ (2 * e₀ - 1)) * q₁ ^ D := by
      calc
        (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) * q₁ ^ D
            = (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) *
                (∏ r ∈ S_v, σ 1 (r ^ (2 * P.v.factorization r))) := by rw [hS_prod]
        _ = q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀ - 1) := hprod_split
        _ = (q₁ ^ D * q₁ ^ t) * q₀ ^ (2 * e₀ - 1) := by rw [← pow_add, hDt_eq]
        _ = (q₁ ^ t * q₀ ^ (2 * e₀ - 1)) * q₁ ^ D := by ring
    exact Nat.mul_right_cancel hqD_pos hmul
  have hW_le : W_v.card ≤ 2 * e₀ - 1 := by
    have hW_dvd : q₀ ^ W_v.card ∣ ∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r)) := by
      have h1 : ∏ _r ∈ W_v, q₀ ∣ ∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r)) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
      simpa only [Finset.prod_const] using h1
    rw [hW_prod] at hW_dvd
    have hcop : Nat.Coprime (q₀ ^ W_v.card) (q₁ ^ t) :=
      ((Nat.coprime_primes hq₀_prime hq₁_prime).mpr hlt.ne.symm).pow _ _
    have hW_dvd_q₀ := hcop.dvd_of_dvd_mul_left hW_dvd
    exact (Nat.pow_dvd_pow_iff_le_right hq₀_prime.one_lt).mp hW_dvd_q₀
  have hW_ge1 : 1 ≤ W_v.card := by
    by_contra h0
    have hW_empty : W_v = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hW_empty, Finset.prod_empty] at hW_prod
    have hge_q₀ : q₀ ≤ q₁ ^ t * q₀ ^ (2 * e₀ - 1) := by
      have h1 : 1 ≤ q₁ ^ t := Nat.one_le_pow t q₁ hq₁_prime.pos
      have h2 : q₀ ≤ q₀ ^ (2 * e₀ - 1) := by
        calc q₀ = q₀ ^ 1 := (pow_one q₀).symm
          _ ≤ q₀ ^ (2 * e₀ - 1) := Nat.pow_le_pow_right hq₀_prime.pos (by omega)
      calc q₀ = 1 * q₀ := (one_mul q₀).symm
        _ ≤ q₁ ^ t * q₀ ^ (2 * e₀ - 1) := Nat.mul_le_mul h1 h2
    omega
  exact ⟨hq₁_prime, hq₀_prime, hq₁_odd, hq₀_odd, hq₁_ge13, hq₀_gt169, hs1, hg1, hu2_fac,
    hnv1, hnv0, hm_v_fact, hdisj, hunion, hv₀_pos, hw_pos, hv₀_odd, hw_odd, hv_eq_mul, hcop_v₀w,
    hW_ge1, hW_le, hDt_eq, hS_card_le_D, hS_spec, hS_prod, hW_prod⟩

/-- **[Bloc 1 — Thm 2]** Équation de Goormaghtigh à 3 termes (`ε = 1 / 24`, Sonde B) :
si `r₁, r₂ ≥ 3` sont premiers, `7 ≤ n₂ < n₁`, `11 ≤ n₁`, `σ(r₁^(n₁-1)) = q₁` et
`σ(r₂^(n₂-1)) = q₁`, alors `r₁ < r₂` et `q₁ ^ 13 < K (1 / 24) ^ 48`. -/
theorem goormaghtigh_prime_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {r₁ r₂ n₁ n₂ q₁ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hr₁_ge3 : 3 ≤ r₁) (hr₂_ge3 : 3 ≤ r₂)
    (hn₂ : 7 ≤ n₂) (hn₁ : 11 ≤ n₁) (hn_lt : n₂ < n₁)
    (hσ₁ : σ 1 (r₁ ^ (n₁ - 1)) = q₁) (hσ₂ : σ 1 (r₂ ^ (n₂ - 1)) = q₁) :
    r₁ < r₂ ∧ ((q₁ : ℝ) ^ 13 < K (1 / 24) ^ 48) := by
  have _ := hr₂_ge3
  have hpow_lt_sigma : ∀ {r k : ℕ}, r.Prime → 1 ≤ k → r ^ k < σ 1 (r ^ k) := by
    intro r k hr hk
    rw [sigma_one_prime_pow hr, Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range k, r ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr hk⟩
    omega
  -- 1. Monotonie stricte : n₂ < n₁ et σ(r₁^(n₁-1)) = σ(r₂^(n₂-1)) ⟹ r₁ < r₂
  have hr_lt : r₁ < r₂ := by
    by_contra hlt
    have hge : r₂ ≤ r₁ := Nat.le_of_not_lt hlt
    have hle_sum : ∑ i ∈ Finset.range n₂, r₂ ^ i ≤ ∑ i ∈ Finset.range n₂, r₁ ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hge i
    have hlt_sum : ∑ i ∈ Finset.range n₂, r₁ ^ i < ∑ i ∈ Finset.range n₁, r₁ ^ i :=
      Finset.sum_lt_sum_of_subset (Finset.range_mono hn_lt.le)
        (Finset.mem_range.mpr (by omega : n₂ < n₁))
        (Finset.mem_range.not.mpr (by omega : ¬ (n₂ < n₂)))
        (pow_pos hr₁.pos n₂) (fun _ _ _ ↦ Nat.zero_le _)
    have h1 : σ 1 (r₁ ^ (n₁ - 1)) = ∑ i ∈ Finset.range n₁, r₁ ^ i := by
      rw [sigma_one_prime_pow hr₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
    have h2 : σ 1 (r₂ ^ (n₂ - 1)) = ∑ i ∈ Finset.range n₂, r₂ ^ i := by
      rw [sigma_one_prime_pow hr₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)]
    omega
  -- 2. Sommes géométriques
  have hgeom₁ : 1 + (r₁ - 1) * q₁ = r₁ ^ n₁ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₁ (n₁ - 1)
    rwa [hσ₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)] at h
  have hgeom₂ : 1 + (r₂ - 1) * q₁ = r₂ ^ n₂ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₂ (n₂ - 1)
    rwa [hσ₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)] at h
  -- 3. Identité de Goormaghtigh à 3 termes : A + B = C
  set A : ℕ := r₂ ^ n₂ * (r₁ - 1)
  set B : ℕ := r₂ - r₁
  set C : ℕ := r₁ ^ n₁ * (r₂ - 1)
  have hABC_eq : A + B = C := by
    dsimp only [A, B, C]
    rw [← hgeom₁, ← hgeom₂]
    have hsub : (r₁ - 1) + (r₂ - r₁) = r₂ - 1 := by omega
    calc
      (1 + (r₂ - 1) * q₁) * (r₁ - 1) + (r₂ - r₁)
          = ((r₁ - 1) + (r₂ - r₁)) + (r₂ - 1) * (r₁ - 1) * q₁ := by ring
      _ = (r₂ - 1) + (r₂ - 1) * (r₁ - 1) * q₁ := by rw [hsub]
      _ = (1 + (r₁ - 1) * q₁) * (r₂ - 1) := by ring
  have hA_pos : 0 < A := Nat.mul_pos (pow_pos hr₂.pos n₂) (by omega)
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hC_pos : 0 < C := by omega
  -- 4. Réduction copremière par G = gcd(A, B)
  set G : ℕ := Nat.gcd A B
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
  have hG_dvd_A : G ∣ A := Nat.gcd_dvd_left A B
  have hG_dvd_B : G ∣ B := Nat.gcd_dvd_right A B
  have hG_dvd_C : G ∣ C := hABC_eq ▸ dvd_add hG_dvd_A hG_dvd_B
  set a : ℕ := A / G
  set b : ℕ := B / G
  set c : ℕ := C / G
  have ha_mul : G * a = A := Nat.mul_div_cancel' hG_dvd_A
  have hb_mul : G * b = B := Nat.mul_div_cancel' hG_dvd_B
  have hc_mul : G * c = C := Nat.mul_div_cancel' hG_dvd_C
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA_pos hG_dvd_A) hG_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB_pos hG_dvd_B) hG_pos
  have hab_eq : a + b = c := by
    apply Nat.mul_left_cancel hG_pos
    rw [mul_add, ha_mul, hb_mul, hc_mul, hABC_eq]
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG_pos
  -- 5. Minoration q₁ < c
  have hG_le : G ≤ r₂ - r₁ := Nat.le_of_dvd hB_pos hG_dvd_B
  have hG_lt : G < r₂ - 1 := by omega
  have hq₁_pos : 0 < q₁ := by
    have h1 : 1 ≤ r₁ ^ (n₁ - 1) := Nat.one_le_pow (n₁ - 1) r₁ hr₁.pos
    have h2 : r₁ ^ (n₁ - 1) < q₁ := hσ₁ ▸ hpow_lt_sigma hr₁ (by omega)
    omega
  have hq₁_lt_c : q₁ < c := by
    have hGq_lt_C : G * q₁ < G * c := by
      rw [hc_mul]
      dsimp only [C]
      rw [← hgeom₁]
      have h1 : G * q₁ < (r₂ - 1) * q₁ := Nat.mul_lt_mul_of_pos_right hG_lt hq₁_pos
      have hr1_m1 : 2 ≤ r₁ - 1 := by omega
      have h2 : q₁ < 1 + (r₁ - 1) * q₁ := by nlinarith
      have h3 : (r₂ - 1) * q₁ < (1 + (r₁ - 1) * q₁) * (r₂ - 1) := by
        rw [mul_comm (r₂ - 1) q₁]
        exact Nat.mul_lt_mul_of_pos_right h2 (by omega)
      exact lt_trans h1 h3
    exact Nat.lt_of_mul_lt_mul_left hGq_lt_C
  -- 6. Majoration du radical : rad(a * b * c) < r₁ ^ 2 * r₂ ^ 3
  have habc_dvd_ABC : a * b * c ∣ A * B * C := by
    have ha_dvd : a ∣ A := ⟨G, by rw [mul_comm, ha_mul]⟩
    have hb_dvd : b ∣ B := ⟨G, by rw [mul_comm, hb_mul]⟩
    have hc_dvd : c ∣ C := ⟨G, by rw [mul_comm, hc_mul]⟩
    exact mul_dvd_mul (mul_dvd_mul ha_dvd hb_dvd) hc_dvd
  set R_bnd : ℕ := r₁ * r₂ * (r₁ - 1) * (r₂ - r₁) * (r₂ - 1)
  have hRbnd_pos : 0 < R_bnd := by
    dsimp only [R_bnd]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr₁.pos hr₂.pos) (by omega))
      (by omega)) (by omega)
  have hrad_le_Rbnd : radical (a * b * c) ≤ R_bnd := by
    refine radical_le_of_primeFactors_dvd hRbnd_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ A * B * C := dvd_trans (Nat.dvd_of_mem_primeFactors hp) habc_dvd_ABC
    dsimp only [A, B, C, R_bnd] at hp_dvd ⊢
    rcases hp_prime.dvd_mul.mp hp_dvd with hAB | hC
    · rcases hp_prime.dvd_mul.mp hAB with hA | hB
      · rcases hp_prime.dvd_mul.mp hA with hr2p | hr1m
        · have hr2d : p ∣ r₂ := hp_prime.dvd_of_dvd_pow hr2p
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hr2d _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr1m _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB _) _
    · rcases hp_prime.dvd_mul.mp hC with hr1p | hr2m
      · have hr1d : p ∣ r₁ := hp_prime.dvd_of_dvd_pow hr1p
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hr1d _) _) _) _
      · exact dvd_mul_of_dvd_right hr2m _
  have hrad_lt : radical (a * b * c) < r₁ ^ 2 * r₂ ^ 3 := by
    have hRbnd_lt : R_bnd < r₁ ^ 2 * r₂ ^ 3 := by
      dsimp only [R_bnd]
      have h1 : r₁ - 1 < r₁ := by omega
      have h2 : r₂ - r₁ < r₂ := by omega
      have h3 : r₂ - 1 < r₂ := by omega
      have h4 : (r₁ - 1) * (r₂ - r₁) < r₁ * r₂ :=
        Nat.mul_lt_mul'' h1 h2
      have h5 : (r₁ - 1) * (r₂ - r₁) * (r₂ - 1) < r₁ * r₂ * r₂ :=
        Nat.mul_lt_mul'' h4 h3
      calc
        r₁ * r₂ * (r₁ - 1) * (r₂ - r₁) * (r₂ - 1)
            = r₁ * r₂ * ((r₁ - 1) * (r₂ - r₁) * (r₂ - 1)) := by ring
        _ < r₁ * r₂ * (r₁ * r₂ * r₂) :=
            Nat.mul_lt_mul_of_pos_left h5 (Nat.mul_pos hr₁.pos hr₂.pos)
        _ = r₁ ^ 2 * r₂ ^ 3 := by ring
    exact lt_of_le_of_lt hrad_le_Rbnd hRbnd_lt
  -- 7. Majoration rad^10 < q₁^7 (car r₁^10 < q₁ et r₂^6 < q₁)
  have hr₁_10 : r₁ ^ 10 < q₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hr₁.pos (by omega)) (hσ₁ ▸ hpow_lt_sigma hr₁ (by omega))
  have hr₂_6 : r₂ ^ 6 < q₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hr₂.pos (by omega)) (hσ₂ ▸ hpow_lt_sigma hr₂ (by omega))
  have hrad10_lt : radical (a * b * c) ^ 10 < q₁ ^ 7 := by
    calc
      radical (a * b * c) ^ 10
          < (r₁ ^ 2 * r₂ ^ 3) ^ 10 := Nat.pow_lt_pow_left hrad_lt (by decide : 10 ≠ 0)
      _ = (r₁ ^ 10) ^ 2 * (r₂ ^ 6) ^ 5 := by ring
      _ < q₁ ^ 2 * q₁ ^ 5 :=
          Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hr₁_10 (by decide : 2 ≠ 0))
            (Nat.pow_lt_pow_left hr₂_6 (by decide : 5 ≠ 0))
      _ = q₁ ^ 7 := by rw [← pow_add]
  -- 8. Application d'abc à ε = 1 / 24 ==> q₁^13 < K(1/24)^48
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have habc := hABC_bound a b c ha_pos hb_pos hab_eq hcop
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hq₁_lt_R : (q₁ : ℝ) < K (1 / 24) * (radical (a * b * c) : ℝ) ^ ((25 : ℝ) / 24) :=
    lt_trans (Nat.cast_lt.mpr hq₁_lt_c) habc
  have hpow24 := pow_lt_pow_left₀ hq₁_lt_R (Nat.cast_nonneg _) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (radical (a * b * c) : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (radical (a * b * c) : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((radical (a * b * c) : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h25' : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25', Real.rpow_natCast]
  rw [hR24] at hpow24
  have hpow48 := pow_lt_pow_left₀ hpow24 (by positivity) (by decide : 2 ≠ 0)
  have hrad10_r : (radical (a * b * c) : ℝ) ^ 10 < (q₁ : ℝ) ^ 7 := by exact_mod_cast hrad10_lt
  have hrad50_r : (radical (a * b * c) : ℝ) ^ 50 < (q₁ : ℝ) ^ 35 := by
    have h := pow_lt_pow_left₀ hrad10_r (by positivity) (by decide : 5 ≠ 0)
    calc
      (radical (a * b * c) : ℝ) ^ 50 = ((radical (a * b * c) : ℝ) ^ 10) ^ 5 := by ring
      _ < ((q₁ : ℝ) ^ 7) ^ 5 := h
      _ = (q₁ : ℝ) ^ 35 := by ring
  have h48_lt : (q₁ : ℝ) ^ 48 < K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 35 := by
    calc
      (q₁ : ℝ) ^ 48 = ((q₁ : ℝ) ^ 24) ^ 2 := by ring
      _ < (K (1 / 24) ^ 24 * (radical (a * b * c) : ℝ) ^ 25) ^ 2 := hpow48
      _ = K (1 / 24) ^ 48 * (radical (a * b * c) : ℝ) ^ 50 := by ring
      _ < K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 35 :=
          mul_lt_mul_of_pos_left hrad50_r (pow_pos hK_pos 48)
  have hq₁_35_pos : (0 : ℝ) < (q₁ : ℝ) ^ 35 := pow_pos (Nat.cast_pos.mpr hq₁_pos) 35
  have h48_split : (q₁ : ℝ) ^ 13 * (q₁ : ℝ) ^ 35 < K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 35 := by
    simpa [← pow_add] using h48_lt
  exact ⟨hr_lt, lt_of_mul_lt_mul_right h48_split hq₁_35_pos.le⟩

/-- **[Bloc 1 — Thm 3]** Bornes uniformes sur `(q₁, v₀, D)` dès que `S_v` possède un cube
`3 ≤ c r` ou au moins `4` premiers distincts (`4 ≤ S_v.card`) :
`4 ≤ M₀`, `q₁ < M₀ ^ 9`, `r ^ (2 * e r) < M₀ ^ 14`, `c r < M₀ ^ 14`,
`S_v.card ≤ M₀ ^ 14`, `v₀ ≤ (M₀ ^ 14) ^ (M₀ ^ 14)` et `D ≤ M₀ ^ 28`. -/
theorem sv_large_or_cube_bounds_q1_v0_D (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    {q₁ : ℕ} (hq₁ : q₁.Prime) (hq₁_ge3 : 3 ≤ q₁)
    (S_v : Finset ℕ) (e c : ℕ → ℕ)
    (hS : ∀ r ∈ S_v, r.Prime ∧ Odd r ∧ 1 ≤ e r ∧ Odd (c r) ∧ 1 ≤ c r ∧
      σ 1 (r ^ (2 * e r)) = q₁ ^ (c r))
    (hbig : (∃ r ∈ S_v, 3 ≤ c r) ∨ 4 ≤ S_v.card) :
    4 ≤ M₀ ∧ q₁ < M₀ ^ 9 ∧
    (∀ r ∈ S_v, r ^ (2 * e r) < M₀ ^ 14 ∧ c r < M₀ ^ 14) ∧
    S_v.card ≤ M₀ ^ 14 ∧
    (∏ r ∈ S_v, r ^ (e r)) ≤ (M₀ ^ 14) ^ (M₀ ^ 14) ∧
    (∑ r ∈ S_v, c r) ≤ M₀ ^ 28 := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have h3_lt_M₀ : (3 : ℝ) < (M₀ : ℝ) := lt_trans (three_lt_K_one_twentyfourth_lc2c K hABC) hM₀
  have hM₀_ge4 : 4 ≤ M₀ := by
    have h3n : 3 < M₀ := Nat.cast_lt.mp h3_lt_M₀
    omega
  have hq₁_lt_M9 : q₁ < M₀ ^ 9 := by
    by_cases hcube : ∃ r ∈ S_v, 3 ≤ c r
    · obtain ⟨r, hr_S, hcr3⟩ := hcube
      obtain ⟨hr_p, hr_odd, her, _, _, hσ⟩ := hS r hr_S
      have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
      have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr3 hq₁ hq₁_ge3 her hcr3 hσ).2
      have hK9 : K (1 / 24) ^ 9 < ((M₀ ^ 9 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact pow_lt_pow_left₀ hM₀ hK_pos.le (by decide : 9 ≠ 0)
      have hrq_lt : r * q₁ < M₀ ^ 9 := Nat.cast_lt.mp (lt_trans hnl hK9)
      have hq_le : q₁ ≤ r * q₁ := Nat.le_mul_of_pos_left q₁ hr_p.pos
      omega
    · have hc_all1 : ∀ r ∈ S_v, c r = 1 := by
        intro r hr_S
        have hnot3 : ¬ (3 ≤ c r) := fun h ↦ hcube ⟨r, hr_S, h⟩
        obtain ⟨_, _, _, hc_odd, hc1, _⟩ := hS r hr_S
        rcases hc_odd with ⟨k, hk⟩
        omega
      have hcard4 : 4 ≤ S_v.card := hbig.elim (fun h ↦ absurd h hcube) id
      let f : ℕ → ℕ := fun r ↦ 2 * e r + 1
      have hf_inj : Set.InjOn f S_v := by
        intro r₁ hr₁ r₂ hr₂ heq
        have he_eq : e r₁ = e r₂ := by dsimp only [f] at heq; omega
        obtain ⟨hr₁_p, _, he₁, _, _, hσ₁⟩ := hS r₁ hr₁
        obtain ⟨hr₂_p, _, _, _, _, hσ₂⟩ := hS r₂ hr₂
        rw [hc_all1 r₁ hr₁, pow_one] at hσ₁
        rw [hc_all1 r₂ hr₂, pow_one, ← he_eq] at hσ₂
        rcases lt_trichotomy r₁ r₂ with hlt | heq' | hgt
        · have hlt_σ := sigma_even_strictMono_base_lc2c he₁ hr₁_p hr₂_p hlt
          omega
        · exact heq'
        · have hlt_σ := sigma_even_strictMono_base_lc2c he₁ hr₂_p hr₁_p hgt
          omega
      set I : Finset ℕ := S_v.image f
      have hI_card : 4 ≤ I.card := by
        rw [Finset.card_image_of_injOn hf_inj]
        exact hcard4
      have hI_spec : ∀ k ∈ I, k.Prime ∧ Odd k ∧ 3 ≤ k ∧
          ∃ r ∈ S_v, 2 * e r + 1 = k ∧ σ 1 (r ^ (k - 1)) = q₁ := by
        intro k hkI
        obtain ⟨r, hr_S, hfr⟩ := Finset.mem_image.mp hkI
        obtain ⟨hr_p, _, he_r, _, _, hσ⟩ := hS r hr_S
        have hk_eq : 2 * e r + 1 = k := hfr
        have hσ' : σ 1 (r ^ (2 * e r)) = q₁ := by rw [hσ, hc_all1 r hr_S, pow_one]
        have hk_prime : k.Prime := by
          rw [← hk_eq]
          exact prime_of_sigma_prime_pow_prime_lc2c hr_p he_r (hσ' ▸ hq₁)
        have hk_ge3 : 3 ≤ k := by omega
        have hk_odd : Odd k := ⟨e r, by omega⟩
        have hσ'' : σ 1 (r ^ (k - 1)) = q₁ := by
          simpa only [show k - 1 = 2 * e r by omega] using hσ'
        exact ⟨hk_prime, hk_odd, hk_ge3, r, hr_S, hk_eq, hσ''⟩
      set J : Finset ℕ := I.filter (fun k ↦ 7 ≤ k)
      set I_small : Finset ℕ := I.filter (fun k ↦ ¬ (7 ≤ k))
      have hI_part : J.card + I_small.card = I.card :=
        Finset.card_filter_add_card_filter_not (s := I) (fun k ↦ 7 ≤ k)
      have hI_small_sub : I_small ⊆ ({3, 5} : Finset ℕ) := by
        intro k hk
        obtain ⟨hkI, hk_lt7⟩ := Finset.mem_filter.mp hk
        obtain ⟨_, hk_odd, hk3, _⟩ := hI_spec k hkI
        rcases hk_odd with ⟨m, hm⟩
        have hk_cases : k = 3 ∨ k = 5 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hk_cases
      have hI_small_card : I_small.card ≤ 2 :=
        le_trans (Finset.card_le_card hI_small_sub) (by decide)
      have hJ_card : 2 ≤ J.card := by omega
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
      set n₂ : ℕ := J.min' hJ_ne
      set n₁ : ℕ := J.max' hJ_ne
      have hn₂_mem : n₂ ∈ J := Finset.min'_mem J hJ_ne
      have hn₁_mem : n₁ ∈ J := Finset.max'_mem J hJ_ne
      have hn₂_le : n₂ ≤ n₁ := Finset.min'_le J n₁ hn₁_mem
      have hn₂_ne : n₂ ≠ n₁ := by
        intro heq
        have hJ_sub : J ⊆ {n₂} := fun k hk ↦ by
          have h1 : n₂ ≤ k := Finset.min'_le J k hk
          have h2 : k ≤ n₁ := Finset.le_max' J k hk
          exact Finset.mem_singleton.mpr (by omega)
        have hle1 := Finset.card_le_card hJ_sub
        rw [Finset.card_singleton] at hle1
        omega
      have hn_lt : n₂ < n₁ := lt_of_le_of_ne hn₂_le hn₂_ne
      obtain ⟨hn₂_I, hn₂_ge7⟩ := Finset.mem_filter.mp hn₂_mem
      obtain ⟨hn₁_I, _⟩ := Finset.mem_filter.mp hn₁_mem
      obtain ⟨_, _, _, r₂, hr₂_S, _, hσ₂⟩ := hI_spec n₂ hn₂_I
      obtain ⟨hn₁_p, _, _, r₁, hr₁_S, _, hσ₁⟩ := hI_spec n₁ hn₁_I
      have hn₁_ge11 : 11 ≤ n₁ := by
        have hge8 : 8 ≤ n₁ := by omega
        have hne8 : n₁ ≠ 8 := fun h ↦ absurd (h ▸ hn₁_p) (by decide)
        have hne9 : n₁ ≠ 9 := fun h ↦ absurd (h ▸ hn₁_p) (by decide)
        have hne10 : n₁ ≠ 10 := fun h ↦ absurd (h ▸ hn₁_p) (by decide)
        omega
      obtain ⟨hr₁_p, hr₁_odd, _⟩ := hS r₁ hr₁_S
      obtain ⟨hr₂_p, hr₂_odd, _⟩ := hS r₂ hr₂_S
      have hr₁_ge3 : 3 ≤ r₁ := by have := hr₁_p.two_le; have := Nat.odd_iff.mp hr₁_odd; omega
      have hr₂_ge3 : 3 ≤ r₂ := by have := hr₂_p.two_le; have := Nat.odd_iff.mp hr₂_odd; omega
      have hgm := (goormaghtigh_prime_abc_bound K hABC hr₁_p hr₂_p hr₁_ge3 hr₂_ge3
        hn₂_ge7 hn₁_ge11 hn_lt hσ₁ hσ₂).2
      have hK48 : K (1 / 24) ^ 48 < ((M₀ ^ 4 : ℕ) : ℝ) ^ 13 := by
        calc
          K (1 / 24) ^ 48 < (M₀ : ℝ) ^ 48 :=
              pow_lt_pow_left₀ hM₀ hK_pos.le (by decide : 48 ≠ 0)
          _ ≤ (M₀ : ℝ) ^ 52 :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M₀)) (by decide : 48 ≤ 52)
          _ = ((M₀ ^ 4 : ℕ) : ℝ) ^ 13 := by rw [Nat.cast_pow, ← pow_mul]
      have hq₁_13 : (q₁ : ℝ) ^ 13 < ((M₀ ^ 4 : ℕ) : ℝ) ^ 13 := lt_trans hgm hK48
      have hq₁_lt_M4 : q₁ < M₀ ^ 4 :=
        Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 13 (Nat.cast_nonneg _) hq₁_13)
      have hM4_le_M9 : M₀ ^ 4 ≤ M₀ ^ 9 := Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 9)
      omega
  have hpointwise : ∀ r ∈ S_v, r ^ (2 * e r) < M₀ ^ 14 ∧ c r < M₀ ^ 14 := by
    intro r hr_S
    obtain ⟨hr_p, hr_odd, he_r, hc_odd, hc1, hσ⟩ := hS r hr_S
    have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
    by_cases hc3 : 3 ≤ c r
    · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr3 hq₁ hq₁_ge3 he_r hc3 hσ).1
      have hK27 : K (1 / 24) ^ 27 < ((M₀ ^ 14 : ℕ) : ℝ) ^ 2 := by
        calc
          K (1 / 24) ^ 27 < (M₀ : ℝ) ^ 27 :=
              pow_lt_pow_left₀ hM₀ hK_pos.le (by decide : 27 ≠ 0)
          _ ≤ (M₀ : ℝ) ^ 28 :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M₀)) (by decide : 27 ≤ 28)
          _ = ((M₀ ^ 14 : ℕ) : ℝ) ^ 2 := by rw [Nat.cast_pow, ← pow_mul]
      have hpow_lt : r ^ (2 * e r + 1) < M₀ ^ 14 :=
        Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) (lt_trans hnl hK27))
      have h2e_lt : r ^ (2 * e r) < r ^ (2 * e r + 1) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hr2e_lt : r ^ (2 * e r) < M₀ ^ 14 := lt_trans h2e_lt hpow_lt
      have hσ_lt : σ 1 (r ^ (2 * e r)) < r ^ (2 * e r + 1) := by
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * e r)
        have h2_le : 2 ≤ r - 1 := by omega
        have hmul : σ 1 (r ^ (2 * e r)) ≤ (r - 1) * σ 1 (r ^ (2 * e r)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hc_lt_2pow : c r < 2 ^ c r := Nat.lt_two_pow_self
      have h2pow_le : 2 ^ c r ≤ q₁ ^ c r := Nat.pow_le_pow_left (by omega) (c r)
      have hc_lt : c r < M₀ ^ 14 := by omega
      exact ⟨hr2e_lt, hc_lt⟩
    · have hc_eq1 : c r = 1 := by
        rcases hc_odd with ⟨k, hk⟩
        omega
      have hr2e_lt : r ^ (2 * e r) < M₀ ^ 14 := by
        have hlt_σ := prime_pow_lt_sigma_lc2c hr_p (by omega : 1 ≤ 2 * e r)
        rw [hσ, hc_eq1, pow_one] at hlt_σ
        have hM9_le : M₀ ^ 9 ≤ M₀ ^ 14 := Nat.pow_le_pow_right (by omega) (by decide : 9 ≤ 14)
        omega
      have hc_lt : c r < M₀ ^ 14 := by
        have h1_lt : 1 < 4 ^ 14 := by decide
        have h4_le : 4 ^ 14 ≤ M₀ ^ 14 := Nat.pow_le_pow_left hM₀_ge4 14
        omega
      exact ⟨hr2e_lt, hc_lt⟩
  have hS_card_le : S_v.card ≤ M₀ ^ 14 := by
    have hsub : S_v ⊆ Finset.range (M₀ ^ 14) := by
      intro r hr_S
      obtain ⟨_, _, he_r, _⟩ := hS r hr_S
      have hle_pow : r ≤ r ^ (2 * e r) := by
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ (2 * e r) := Nat.pow_le_pow_right (hS r hr_S).1.pos (by omega)
      exact Finset.mem_range.mpr (lt_of_le_of_lt hle_pow (hpointwise r hr_S).1)
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hv₀_le : (∏ r ∈ S_v, r ^ (e r)) ≤ (M₀ ^ 14) ^ (M₀ ^ 14) := by
    have hprod_le : (∏ r ∈ S_v, r ^ (e r)) ≤ ∏ _r ∈ S_v, M₀ ^ 14 := by
      refine Finset.prod_le_prod fun r hr_S ↦ ?_
      have hr_p := (hS r hr_S).1
      have hpow_le : r ^ e r ≤ r ^ (2 * e r) := Nat.pow_le_pow_right hr_p.pos (by omega)
      exact le_of_lt (lt_of_le_of_lt hpow_le (hpointwise r hr_S).1)
    rw [Finset.prod_const] at hprod_le
    exact le_trans hprod_le (Nat.pow_le_pow_right (by positivity) hS_card_le)
  have hD_le : (∑ r ∈ S_v, c r) ≤ M₀ ^ 28 := by
    have hsum_le : (∑ r ∈ S_v, c r) ≤ ∑ _r ∈ S_v, M₀ ^ 14 :=
      Finset.sum_le_sum fun r hr_S ↦ le_of_lt (hpointwise r hr_S).2
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    calc
      (∑ r ∈ S_v, c r) ≤ S_v.card * M₀ ^ 14 := hsum_le
      _ ≤ M₀ ^ 14 * M₀ ^ 14 := Nat.mul_le_mul_right _ hS_card_le
      _ = M₀ ^ 28 := by rw [← pow_add]
  exact ⟨hM₀_ge4, hq₁_lt_M9, hpointwise, hS_card_le, hv₀_le, hD_le⟩

/-! ### Bloc 2 — Fermeture complète du survivant `S1` (`e₀ = 1`) -/

private theorem s1_e_star_eq_one_nat_bound_lc2c
    {q₀ q₁ v₀ rstar D t : ℕ} (hq₁ : q₁.Prime) (hv₀ : 0 < v₀)
    (hσ_q₀ : q₀ = σ 1 (q₁ ^ (D + t)))
    (h2v2 : 2 * v₀ ^ 2 * rstar ^ 2 = q₀ ^ 2 + q₀ + 2)
    (hσ_r : rstar ^ 2 + rstar + 1 = q₀ * q₁ ^ t) :
    q₀ < 2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1) := by
  have hq₁_ge2 : 2 ≤ q₁ := hq₁.two_le
  by_cases hsmall : q₀ ≤ 2 * v₀ ^ 2 + 2
  · have h1 : 2 * v₀ ^ 2 + 2 < 2 * v₀ ^ 2 * (2 * v₀ + 1) := by
      have hv1 : 1 ≤ v₀ := hv₀
      have hv2 : 1 ≤ v₀ ^ 2 := one_le_pow₀ hv1
      nlinarith
    have h2 : 2 * v₀ ^ 2 * (2 * v₀ + 1) ≤ 2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1) := by
      have hqm1 : 1 ≤ q₁ - 1 := by omega
      have hmul : 2 * v₀ ^ 2 * 1 ≤ 2 * v₀ ^ 2 * (q₁ - 1) := Nat.mul_le_mul_left _ hqm1
      simpa only [mul_one] using Nat.mul_le_mul_right (2 * v₀ + 1) hmul
    omega
  · have hsmall : 2 * v₀ ^ 2 + 2 < q₀ := Nat.lt_of_not_ge hsmall
    have hv1 : 1 ≤ v₀ := hv₀
    have hv2_ge1 : 1 ≤ v₀ ^ 2 := one_le_pow₀ hv1
    have hq₀_ge5 : 5 ≤ q₀ := by nlinarith
    have hvr_lt : v₀ * rstar < q₀ := by
      have hsq : (v₀ * rstar) ^ 2 < q₀ ^ 2 := by
        have h1 : 2 * (v₀ * rstar) ^ 2 = q₀ ^ 2 + q₀ + 2 := by
          calc
            2 * (v₀ * rstar) ^ 2 = 2 * v₀ ^ 2 * rstar ^ 2 := by ring
            _ = q₀ ^ 2 + q₀ + 2 := h2v2
        nlinarith
      nlinarith
    have hsum : q₀ ^ 2 + q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1) = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := by
      calc
        q₀ ^ 2 + q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1)
            = 2 * v₀ ^ 2 * rstar ^ 2 + 2 * v₀ ^ 2 * (rstar + 1) := by rw [h2v2]
        _ = 2 * v₀ ^ 2 * (rstar ^ 2 + rstar + 1) := by ring
        _ = 2 * v₀ ^ 2 * (q₀ * q₁ ^ t) := by rw [hσ_r]
        _ = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := by ring
    have hq₀_lt_lhs : q₀ + 1 < 2 * v₀ ^ 2 * q₁ ^ t := by
      have hmul : q₀ * (q₀ + 1) < q₀ * (2 * v₀ ^ 2 * q₁ ^ t) := by
        calc
          q₀ * (q₀ + 1) = q₀ ^ 2 + q₀ := by ring
          _ < q₀ ^ 2 + q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1) := by omega
          _ = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := hsum
          _ = q₀ * (2 * v₀ ^ 2 * q₁ ^ t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    set M : ℕ := 2 * v₀ ^ 2 * q₁ ^ t - q₀
    have hM_ge2 : 2 ≤ M := by dsimp only [M]; omega
    have hM_add : q₀ + M = 2 * v₀ ^ 2 * q₁ ^ t := by dsimp only [M]; omega
    have hq₀M : q₀ * M = q₀ + 2 + 2 * v₀ ^ 2 * (rstar + 1) := by
      have h1 : q₀ * (q₀ + M) = 2 * v₀ ^ 2 * q₀ * q₁ ^ t := by
        rw [hM_add]; ring
      nlinarith
    have hM_le : M ≤ 2 * v₀ + 1 := by
      have hmul : q₀ * M < q₀ * (2 * v₀ + 2) := by
        have hvr_mul : 2 * v₀ * (v₀ * rstar) < 2 * v₀ * q₀ :=
          Nat.mul_lt_mul_of_pos_left hvr_lt (by omega)
        have hre : 2 * v₀ ^ 2 * (rstar + 1) = 2 * v₀ * (v₀ * rstar) + 2 * v₀ ^ 2 := by ring
        nlinarith
      have hlt : M < 2 * v₀ + 2 := Nat.lt_of_mul_lt_mul_left hmul
      omega
    have hgeom : 1 + (q₁ - 1) * q₀ = q₁ ^ (D + 1) * q₁ ^ t := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq₁ (D + t)
      rw [← hσ_q₀, show D + t + 1 = (D + 1) + t by omega, pow_add] at h
      exact h
    have hid : 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1 = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by
      have h1 : (q₁ - 1) * (q₀ + M) = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) :=
        congrArg ((q₁ - 1) * ·) hM_add
      calc
        2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1
            = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) + 1 := by ring
        _ = (q₁ - 1) * (q₀ + M) + 1 := by rw [← h1]
        _ = (1 + (q₁ - 1) * q₀) + (q₁ - 1) * M := by ring
        _ = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by rw [hgeom]
    have hqm1_M_ge2 : 2 ≤ (q₁ - 1) * M := by
      have hqm1 : 1 ≤ q₁ - 1 := by omega
      nlinarith
    have hqD1_lt : q₁ ^ (D + 1) < 2 * v₀ ^ 2 * (q₁ - 1) := by
      have hmul : q₁ ^ (D + 1) * q₁ ^ t < (2 * v₀ ^ 2 * (q₁ - 1)) * q₁ ^ t := by omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    set Δ : ℕ := 2 * v₀ ^ 2 * (q₁ - 1) - q₁ ^ (D + 1)
    have hΔ_ge1 : 1 ≤ Δ := by dsimp only [Δ]; omega
    have hΔ_eq : Δ * q₁ ^ t + 1 = (q₁ - 1) * M := by
      have hsub : Δ + q₁ ^ (D + 1) = 2 * v₀ ^ 2 * (q₁ - 1) := by dsimp only [Δ]; omega
      have hmul : (Δ + q₁ ^ (D + 1)) * q₁ ^ t = 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t :=
        congrArg (· * q₁ ^ t) hsub
      rw [add_mul] at hmul
      omega
    have hqt_lt : q₁ ^ t < (q₁ - 1) * M := by
      have hle : q₁ ^ t ≤ Δ * q₁ ^ t := by
        simpa only [one_mul] using Nat.mul_le_mul_right (q₁ ^ t) hΔ_ge1
      omega
    have hmul_q₀ : (q₁ - 1) * q₀ < (q₁ - 1) * (2 * v₀ ^ 2 * (q₁ - 1) * M) := by
      calc
        (q₁ - 1) * q₀ < 1 + (q₁ - 1) * q₀ := by omega
        _ = q₁ ^ (D + 1) * q₁ ^ t := hgeom
        _ < (2 * v₀ ^ 2 * (q₁ - 1)) * ((q₁ - 1) * M) := Nat.mul_lt_mul'' hqD1_lt hqt_lt
        _ = (q₁ - 1) * (2 * v₀ ^ 2 * (q₁ - 1) * M) := by ring
    have hq₀_lt_M : q₀ < 2 * v₀ ^ 2 * (q₁ - 1) * M := Nat.lt_of_mul_lt_mul_left hmul_q₀
    exact lt_of_lt_of_le hq₀_lt_M (Nat.mul_le_mul_left _ hM_le)

private theorem s1_e_star_ge_two_abc_bound_lc2c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ v₀ rstar estar : ℕ} (hv₀ : 0 < v₀) (hrstar : 0 < rstar)
    (hestar : 2 ≤ estar) (hndvd7 : ¬ (7 ∣ v₀ * rstar ^ estar))
    (heq : 7 + (2 * q₀ + 1) ^ 2 = 8 * v₀ ^ 2 * rstar ^ (2 * estar)) :
    ((q₀ : ℝ) ^ 42 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100) ∧
    (∀ M₀ : ℕ, K (1 / 24) < (M₀ : ℝ) → q₀ < M₀ ^ 3 * (14 * v₀) ^ 3) := by
  set a_abc : ℕ := 7
  set b_abc : ℕ := (2 * q₀ + 1) ^ 2
  set c_abc : ℕ := 8 * v₀ ^ 2 * rstar ^ (2 * estar)
  have ha_pos : 0 < a_abc := by decide
  have hb_pos : 0 < b_abc := pow_pos (by omega) 2
  have hc_pos : 0 < c_abc := by dsimp only [c_abc]; positivity
  have hab_eq : a_abc + b_abc = c_abc := heq
  have h7_prime : Nat.Prime 7 := by norm_num
  have hcop : Nat.Coprime a_abc b_abc := by
    dsimp only [a_abc, b_abc]
    refine Nat.Coprime.pow_right 2 ?_
    rw [h7_prime.coprime_iff_not_dvd]
    intro h7
    have h7_b : 7 ∣ (2 * q₀ + 1) ^ 2 := dvd_pow h7 (by decide : 2 ≠ 0)
    have h7_c : 7 ∣ 8 * v₀ ^ 2 * rstar ^ (2 * estar) := by
      change 7 ∣ c_abc
      rw [← hab_eq]
      exact dvd_add (dvd_refl 7) h7_b
    have h7_sq : 7 ∣ 8 * (v₀ * rstar ^ estar) ^ 2 := by
      have hre : 8 * (v₀ * rstar ^ estar) ^ 2 = 8 * v₀ ^ 2 * rstar ^ (2 * estar) := by
        rw [mul_pow, ← pow_mul, mul_comm estar 2]; ring
      rwa [hre]
    rcases h7_prime.dvd_mul.mp h7_sq with h78 | h7v
    · exact absurd h78 (by decide)
    · exact hndvd7 (h7_prime.dvd_of_dvd_pow h7v)
  have hB_pos : 0 < 14 * v₀ * (2 * q₀ + 1) * rstar := by positivity
  have hrad_le : radical (a_abc * b_abc * c_abc) ≤ 14 * v₀ * (2 * q₀ + 1) * rstar := by
    refine radical_le_of_primeFactors_dvd hB_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ a_abc * b_abc * c_abc := Nat.dvd_of_mem_primeFactors hp
    dsimp only [a_abc, b_abc, c_abc] at hp_dvd
    rcases hp_prime.dvd_mul.mp hp_dvd with hab | hc
    · rcases hp_prime.dvd_mul.mp hab with h7 | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_trans h7 (by decide : 7 ∣ 14)) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hb) _) _
    · rcases hp_prime.dvd_mul.mp hc with h8v2 | hrp
      · rcases hp_prime.dvd_mul.mp h8v2 with h8 | hv2
        · have hp2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow
            (by simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using h8)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hp2 (by decide : 2 ∣ 14)) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hv2) _) _) _
      · exact dvd_mul_of_dvd_right (hp_prime.dvd_of_dvd_pow hrp) _
  have hb_lt_c : b_abc < c_abc := by omega
  have hr4_le_c : rstar ^ 4 ≤ c_abc := by
    dsimp only [c_abc]
    have hpow : rstar ^ 4 ≤ rstar ^ (2 * estar) :=
      Nat.pow_le_pow_right hrstar (by omega : 4 ≤ 2 * estar)
    have h8v : 1 ≤ 8 * v₀ ^ 2 := by
      have : 1 ≤ v₀ ^ 2 := one_le_pow₀ hv₀
      omega
    calc
      rstar ^ 4 ≤ rstar ^ (2 * estar) := hpow
      _ = 1 * rstar ^ (2 * estar) := (one_mul _).symm
      _ ≤ (8 * v₀ ^ 2) * rstar ^ (2 * estar) := Nat.mul_le_mul_right _ h8v
  have hrad4_lt : radical (a_abc * b_abc * c_abc) ^ 4 < (14 * v₀) ^ 4 * c_abc ^ 3 := by
    have hb2_lt : b_abc ^ 2 < c_abc ^ 2 := Nat.pow_lt_pow_left hb_lt_c (by decide : 2 ≠ 0)
    have hbr_lt : b_abc ^ 2 * rstar ^ 4 < c_abc ^ 3 := by
      calc
        b_abc ^ 2 * rstar ^ 4 < c_abc ^ 2 * rstar ^ 4 :=
            Nat.mul_lt_mul_of_pos_right hb2_lt (pow_pos hrstar 4)
        _ ≤ c_abc ^ 2 * c_abc := Nat.mul_le_mul_left _ hr4_le_c
        _ = c_abc ^ 3 := by ring
    calc
      radical (a_abc * b_abc * c_abc) ^ 4
          ≤ (14 * v₀ * (2 * q₀ + 1) * rstar) ^ 4 := Nat.pow_le_pow_left hrad_le 4
      _ = (14 * v₀) ^ 4 * (b_abc ^ 2 * rstar ^ 4) := by dsimp only [b_abc]; ring
      _ < (14 * v₀) ^ 4 * c_abc ^ 3 :=
          Nat.mul_lt_mul_of_pos_left hbr_lt (pow_pos (by positivity) 4)
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have habc := hABC_bound a_abc b_abc c_abc ha_pos hb_pos hab_eq hcop
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hpow24 := pow_lt_pow_left₀ habc (Nat.cast_nonneg _) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h25' : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25', Real.rpow_natCast]
  rw [hR24] at hpow24
  have hpow96 := pow_lt_pow_left₀ hpow24 (by positivity) (by decide : 4 ≠ 0)
  have hrad4_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 4 <
      ((14 * v₀ : ℕ) : ℝ) ^ 4 * (c_abc : ℝ) ^ 3 := by exact_mod_cast hrad4_lt
  have hrad100_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 <
      ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by
    have h := pow_lt_pow_left₀ hrad4_r (by positivity) (by decide : 25 ≠ 0)
    calc
      (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100
          = ((radical (a_abc * b_abc * c_abc) : ℝ) ^ 4) ^ 25 := by rw [← pow_mul]
      _ < (((14 * v₀ : ℕ) : ℝ) ^ 4 * (c_abc : ℝ) ^ 3) ^ 25 := h
      _ = ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hc96_lt : (c_abc : ℝ) ^ 96 <
      K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by
    calc
      (c_abc : ℝ) ^ 96 = ((c_abc : ℝ) ^ 24) ^ 4 := by rw [← pow_mul]
      _ < (K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25) ^ 4 := hpow96
      _ = K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ < K (1 / 24) ^ 96 * (((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75) :=
          mul_lt_mul_of_pos_left hrad100_r (pow_pos hK_pos 96)
      _ = K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 * (c_abc : ℝ) ^ 75 := by ring
  have hc21_lt : (c_abc : ℝ) ^ 21 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 := by
    have hsplit : (c_abc : ℝ) ^ 21 * (c_abc : ℝ) ^ 75 <
        (K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100) * (c_abc : ℝ) ^ 75 := by
      simpa [← pow_add] using hc96_lt
    exact lt_of_mul_lt_mul_right hsplit (pow_nonneg (Nat.cast_nonneg _) 75)
  have hq2_lt_c : q₀ ^ 2 < c_abc := by
    have h1 : 4 * q₀ ^ 2 < 7 + (2 * q₀ + 1) ^ 2 := by nlinarith
    have h2 : q₀ ^ 2 ≤ 4 * q₀ ^ 2 := by nlinarith
    omega
  have hq42_lt_c21 : (q₀ : ℝ) ^ 42 < (c_abc : ℝ) ^ 21 := by
    have hq2_r : (q₀ : ℝ) ^ 2 < (c_abc : ℝ) := by exact_mod_cast hq2_lt_c
    have h := pow_lt_pow_left₀ hq2_r (by positivity) (by decide : 21 ≠ 0)
    simpa only [← pow_mul] using h
  have hpart1 : (q₀ : ℝ) ^ 42 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 :=
    lt_trans hq42_lt_c21 hc21_lt
  refine ⟨hpart1, fun M₀ hM₀ ↦ ?_⟩
  have hM₀_pos : 0 < M₀ := by
    have : (0 : ℝ) < (M₀ : ℝ) := lt_trans hK_pos hM₀
    exact Nat.cast_pos.mp this
  have hM₀_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_pos
  have h14v_ge1 : (1 : ℝ) ≤ ((14 * v₀ : ℕ) : ℝ) := by
    have : 1 ≤ 14 * v₀ := by omega
    exact_mod_cast this
  have hK96_lt : K (1 / 24) ^ 96 < (M₀ : ℝ) ^ 126 := by
    calc
      K (1 / 24) ^ 96 < (M₀ : ℝ) ^ 96 := pow_lt_pow_left₀ hM₀ hK_pos.le (by decide : 96 ≠ 0)
      _ ≤ (M₀ : ℝ) ^ 126 := pow_le_pow_right₀ hM₀_ge1 (by decide : 96 ≤ 126)
  have hv100_le : ((14 * v₀ : ℕ) : ℝ) ^ 100 ≤ ((14 * v₀ : ℕ) : ℝ) ^ 126 :=
    pow_le_pow_right₀ h14v_ge1 (by decide : 100 ≤ 126)
  have h42_lt : (q₀ : ℝ) ^ 42 < ((M₀ ^ 3 * (14 * v₀) ^ 3 : ℕ) : ℝ) ^ 42 := by
    calc
      (q₀ : ℝ) ^ 42 < K (1 / 24) ^ 96 * ((14 * v₀ : ℕ) : ℝ) ^ 100 := hpart1
      _ < (M₀ : ℝ) ^ 126 * ((14 * v₀ : ℕ) : ℝ) ^ 100 :=
          mul_lt_mul_of_pos_right hK96_lt (by positivity)
      _ ≤ (M₀ : ℝ) ^ 126 * ((14 * v₀ : ℕ) : ℝ) ^ 126 :=
          mul_le_mul_of_nonneg_left hv100_le (by positivity)
      _ = ((M₀ : ℝ) ^ 3 * ((14 * v₀ : ℕ) : ℝ) ^ 3) ^ 42 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = ((M₀ ^ 3 * (14 * v₀) ^ 3 : ℕ) : ℝ) ^ 42 := by push_cast; rfl
  have hq₀_r : (q₀ : ℝ) < ((M₀ ^ 3 * (14 * v₀) ^ 3 : ℕ) : ℝ) :=
    lt_of_pow_lt_pow_left₀ 42 (Nat.cast_nonneg _) h42_lt
  exact Nat.cast_lt.mp hq₀_r

/-- **[Bloc 2 — Thm 4]** Fermeture complète 100 % sous *abc* (`ε = 1 / 24`) du survivant `S1`
(`P.m.factorization q₀ = 1`) :
pour `B_v₀ := (M₀ ^ 14) ^ (M₀ ^ 14)`, on obtient `q₀ < M₀ ^ 9 * (14 * B_v₀) ^ 3 ∧ n < 2 * q₀ ^ 7`. -/
theorem s1_effective_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 1) :
    let B_v₀ := (M₀ ^ 14) ^ (M₀ ^ 14)
    q₀ < M₀ ^ 9 * (14 * B_v₀) ^ 3 ∧ n < 2 * q₀ ^ 7 := by
  intro B_v₀
  have hpart := alpha_one_omega_two_survivor_v_partition n hodd hperf P hα1 hω2 hpf hlt
    hq₀_m hp_dvd hc₁ (Or.inl he₀)
  dsimp only at hpart
  set e₁ := P.m.factorization q₁
  set W_v := P.v.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r)))
  set S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r))))
  set v₀ := ∏ r ∈ S_v, r ^ P.v.factorization r
  set w := ∏ r ∈ W_v, r ^ P.v.factorization r
  set c_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q₁
  set D := ∑ r ∈ S_v, c_fn r
  set t := 2 * e₁ - D
  obtain ⟨hq₁_p, _, _, _, hq₁_ge13, hq₀_gt169, hs1, _, hu2_fac, _, _, _, hdisj, hunion,
    hv₀_pos, _, _, _, hv_eq_mul, _, hW_ge1, hW_le, hDt_eq, _, hS_spec, _, hW_prod⟩ := hpart
  have hs1_struct := alpha_one_omega_two_survivor_s1_structure n hodd hperf P hα1 hω2 hpf hlt
    hq₀_m hp_dvd hc₁ he₀
  have hp_eq : P.p = q₀ ^ 2 + q₀ + 1 := hs1_struct.2.2.1
  have h2v2_eq : 2 * P.v ^ 2 = q₀ ^ 2 + q₀ + 2 := hs1_struct.2.2.2.1
  have h7_ndvd_n : ¬ (7 ∣ n) := hs1_struct.2.2.2.2.2.2.2.2.1
  have hωv_ge24 : 24 ≤ omega P.v := hs1_struct.2.2.2.2.2.2.2.2.2.2.1
  have hW_card1 : W_v.card = 1 := by
    rw [he₀] at hW_le
    omega
  have hS_card23 : 23 ≤ S_v.card := by
    have hcard_sum : W_v.card + S_v.card = P.v.primeFactors.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hωv_eq : omega P.v = P.v.primeFactors.card := rfl
    omega
  have hsv_bnds := sv_large_or_cube_bounds_q1_v0_D K hABC M₀ hM₀ hq₁_p (by omega)
    S_v (fun r ↦ P.v.factorization r) c_fn
    (fun r hr ↦ (hS_spec r hr)) (Or.inr (by omega))
  obtain ⟨hM₀_ge4, hq₁_lt_M9, _, _, hv₀_le_B, _⟩ := hsv_bnds
  have hv₀_le : v₀ ≤ B_v₀ := hv₀_le_B
  obtain ⟨rstar, hW_eq⟩ := Finset.card_eq_one.mp hW_card1
  have hrstar_mem : rstar ∈ W_v := by rw [hW_eq]; exact Finset.mem_singleton_self rstar
  have hrstar_v : rstar ∈ P.v.primeFactors := (Finset.mem_filter.mp hrstar_mem).1
  have hrstar_p : rstar.Prime := Nat.prime_of_mem_primeFactors hrstar_v
  set estar : ℕ := P.v.factorization rstar
  have hestar_ge1 : 1 ≤ estar :=
    (hrstar_p.dvd_iff_one_le_factorization P.hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors hrstar_v)
  have hw_eq : w = rstar ^ estar := by
    dsimp only [w]
    rw [hW_eq, Finset.prod_singleton]
  have hσ_rstar : σ 1 (rstar ^ (2 * estar)) = q₀ * q₁ ^ t := by
    have h1 := hW_prod
    rw [hW_eq, Finset.prod_singleton, he₀, mul_one, show 2 - 1 = 1 by decide, pow_one,
      mul_comm (q₁ ^ t) q₀] at h1
    exact h1
  have h2v2_rstar : 2 * v₀ ^ 2 * rstar ^ (2 * estar) = q₀ ^ 2 + q₀ + 2 := by
    calc
      2 * v₀ ^ 2 * rstar ^ (2 * estar)
          = 2 * (v₀ * rstar ^ estar) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm estar 2]; ring
      _ = 2 * P.v ^ 2 := by rw [← hw_eq, ← hv_eq_mul]
      _ = q₀ ^ 2 + q₀ + 2 := h2v2_eq
  have hq₀_lt_bnd : q₀ < M₀ ^ 9 * (14 * B_v₀) ^ 3 := by
    by_cases he1 : estar = 1
    · have hσ_q₀ : q₀ = σ 1 (q₁ ^ (D + t)) := by
        rw [hDt_eq, hc₁]
      have h2v2_1 : 2 * v₀ ^ 2 * rstar ^ 2 = q₀ ^ 2 + q₀ + 2 := by
        simpa only [he1, mul_one] using h2v2_rstar
      have hσ_r_1 : rstar ^ 2 + rstar + 1 = q₀ * q₁ ^ t := by
        have h := hσ_rstar
        rw [he1, mul_one, sigma_one_prime_pow hrstar_p 2] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
        linarith [h]
      have hnat := s1_e_star_eq_one_nat_bound_lc2c hq₁_p hv₀_pos hσ_q₀ h2v2_1 hσ_r_1
      have hqm1_lt : q₁ - 1 < M₀ ^ 9 := by omega
      have h2v_lt : 2 * v₀ ^ 2 * (2 * v₀ + 1) < (14 * B_v₀) ^ 3 := by
        have h6 : 2 * v₀ ^ 2 * (2 * v₀ + 1) ≤ 6 * v₀ ^ 3 := by
          have : 2 * v₀ + 1 ≤ 3 * v₀ := by omega
          calc
            2 * v₀ ^ 2 * (2 * v₀ + 1) ≤ 2 * v₀ ^ 2 * (3 * v₀) := Nat.mul_le_mul_left _ this
            _ = 6 * v₀ ^ 3 := by ring
        have hv3 : v₀ ^ 3 ≤ B_v₀ ^ 3 := Nat.pow_le_pow_left hv₀_le 3
        have h6_14 : 6 * v₀ ^ 3 < 14 ^ 3 * B_v₀ ^ 3 := by
          have h1 : 6 * v₀ ^ 3 ≤ 6 * B_v₀ ^ 3 := Nat.mul_le_mul_left 6 hv3
          have hB3_pos : 0 < B_v₀ ^ 3 := pow_pos (by positivity) 3
          have h2 : 6 * B_v₀ ^ 3 < 14 ^ 3 * B_v₀ ^ 3 :=
            Nat.mul_lt_mul_of_pos_right (by decide : 6 < 14 ^ 3) hB3_pos
          exact lt_of_le_of_lt h1 h2
        rw [mul_pow]
        omega
      calc
        q₀ < 2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1) := hnat
        _ = (q₁ - 1) * (2 * v₀ ^ 2 * (2 * v₀ + 1)) := by ring
        _ < M₀ ^ 9 * (14 * B_v₀) ^ 3 := Nat.mul_lt_mul'' hqm1_lt h2v_lt
    · have he2 : 2 ≤ estar := by omega
      have heq7 : 7 + (2 * q₀ + 1) ^ 2 = 8 * v₀ ^ 2 * rstar ^ (2 * estar) := by
        have h1 : 4 * (q₀ ^ 2 + q₀ + 2) = 7 + (2 * q₀ + 1) ^ 2 := by ring
        calc
          7 + (2 * q₀ + 1) ^ 2 = 4 * (q₀ ^ 2 + q₀ + 2) := h1.symm
          _ = 4 * (2 * v₀ ^ 2 * rstar ^ (2 * estar)) := by rw [h2v2_rstar]
          _ = 8 * v₀ ^ 2 * rstar ^ (2 * estar) := by ring
      have hndvd7_v : ¬ (7 ∣ v₀ * rstar ^ estar) := by
        intro h7v
        apply h7_ndvd_n
        rw [P.hn_eq]
        have hv_dvd_m : P.v ∣ P.m := by
          dsimp only [OddPerfectParams.m]
          exact ⟨P.s * P.u, by ring⟩
        rw [hv_eq_mul, hw_eq] at hv_dvd_m
        exact dvd_mul_of_dvd_right (dvd_pow (dvd_trans h7v hv_dvd_m) (by decide : 2 ≠ 0)) _
      have habc_ge2 := (s1_e_star_ge_two_abc_bound_lc2c K hABC hv₀_pos hrstar_p.pos he2
        hndvd7_v heq7).2 M₀ hM₀
      have hM3_le : M₀ ^ 3 ≤ M₀ ^ 9 := Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 9)
      have h14_le : (14 * v₀) ^ 3 ≤ (14 * B_v₀) ^ 3 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 14 hv₀_le) 3
      calc
        q₀ < M₀ ^ 3 * (14 * v₀) ^ 3 := habc_ge2
        _ ≤ M₀ ^ 9 * (14 * B_v₀) ^ 3 := Nat.mul_le_mul hM3_le h14_le
  have hn_lt : n < 2 * q₀ ^ 7 := by
    have hq₁_pow_lt : q₁ ^ (2 * e₁) < q₀ := by
      have h := prime_pow_lt_sigma_lc2c hq₁_p (by omega : 1 ≤ 2 * e₁)
      change q₁ ^ (2 * e₁) < σ 1 (q₁ ^ (2 * e₁)) at h
      rwa [hc₁] at h
    have hu2_lt : P.u ^ 2 < q₀ ^ 3 := by
      rw [hu2_fac, he₀, mul_one]
      calc
        q₁ ^ (2 * e₁) * q₀ ^ 2 < q₀ * q₀ ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hq₁_pow_lt (pow_pos (by omega) 2)
        _ = q₀ ^ 3 := by ring
    have hv2_lt : P.v ^ 2 < q₀ ^ 2 := by
      have hq0_sq : q₀ + 2 < q₀ ^ 2 := by
        calc
          q₀ + 2 < 169 * q₀ := by omega
          _ < q₀ * q₀ := Nat.mul_lt_mul_of_pos_right hq₀_gt169 (by omega)
          _ = q₀ ^ 2 := (sq q₀).symm
      have h2v2_lt : 2 * P.v ^ 2 < 2 * q₀ ^ 2 := by omega
      omega
    have hm2_lt : P.m ^ 2 < q₀ ^ 5 := by
      have hm_eq : P.m ^ 2 = P.u ^ 2 * P.v ^ 2 := by
        dsimp only [OddPerfectParams.m]
        rw [hs1, one_mul, mul_pow]
      rw [hm_eq]
      calc
        P.u ^ 2 * P.v ^ 2 < q₀ ^ 3 * q₀ ^ 2 := Nat.mul_lt_mul'' hu2_lt hv2_lt
        _ = q₀ ^ 5 := by ring
    have hp_lt : P.p < 2 * q₀ ^ 2 := by
      have hq0_sq : q₀ + 1 < q₀ ^ 2 := by
        calc
          q₀ + 1 < 169 * q₀ := by omega
          _ < q₀ * q₀ := Nat.mul_lt_mul_of_pos_right hq₀_gt169 (by omega)
          _ = q₀ ^ 2 := (sq q₀).symm
      omega
    calc
      n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ = P.p * P.m ^ 2 := by rw [hα1, pow_one]
      _ < (2 * q₀ ^ 2) * q₀ ^ 5 := Nat.mul_lt_mul'' hp_lt hm2_lt
      _ = 2 * q₀ ^ 7 := by ring
  exact ⟨hq₀_lt_bnd, hn_lt⟩

/-! ### Bloc 3 — Fermeture complète du survivant `S2` (`e₀ = 2`) -/

private theorem prod_lt_prod_pos_lc2c {s : Finset ℕ} (hs : s.Nonempty) (f g : ℕ → ℕ)
    (hf_pos : ∀ r ∈ s, 0 < f r) (hlt : ∀ r ∈ s, f r < g r) :
    ∏ r ∈ s, f r < ∏ r ∈ s, g r := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_mem : a ∈ Finset.cons a s ha := Finset.mem_cons_self a s
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa only [Finset.prod_empty, mul_one] using hlt a ha_mem
    · have ih' := ih hs_ne (fun r hr ↦ hf_pos r (Finset.mem_cons_of_mem hr))
        (fun r hr ↦ hlt r (Finset.mem_cons_of_mem hr))
      exact Nat.mul_lt_mul'' (hlt a ha_mem) ih'

/-- **[Bloc 3 — Thm 5]** Borne *abc* (`ε = 1 / 24`, Sonde C) pour le Cas 1 de `S2` :
si un premier `r ∈ W_v` vérifie `r ^ 4 < q₀`, alors
`q₀ ^ 5 < (9 / 4) ^ 25 * K (1 / 24) ^ 96 < 3 ^ 25 * K (1 / 24) ^ 96`. -/
theorem s2_small_w_prime_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ v r f : ℕ} (hq₀_odd : Odd q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hv_pos : 0 < v) (h2v2 : 2 * v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrf_dvd : r ^ f ∣ v)
    (hq₀_dvd : q₀ ∣ σ 1 (r ^ (2 * f))) (hr4_lt : r ^ 4 < q₀) :
    ((q₀ : ℝ) ^ 5 < ((9 : ℝ) / 4) ^ 25 * K (1 / 24) ^ 96) ∧
    ((q₀ : ℝ) ^ 5 < (3 : ℝ) ^ 25 * K (1 / 24) ^ 96) := by
  -- 1. 2 * σ(r^(2f)) < 3 * r^(2f) (car r ≥ 3)
  have h2σ_lt : 2 * σ 1 (r ^ (2 * f)) < 3 * r ^ (2 * f) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hr (2 * f)
    have hstep : 2 * ((r - 1) * σ 1 (r ^ (2 * f))) < 3 * ((r - 1) * r ^ (2 * f)) := by
      have h1 : (r - 1) * σ 1 (r ^ (2 * f)) < r * r ^ (2 * f) := by
        rw [← pow_succ']
        omega
      have h2 : 2 * r ≤ 3 * (r - 1) := by omega
      calc
        2 * ((r - 1) * σ 1 (r ^ (2 * f)))
            < 2 * (r * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 * r) * r ^ (2 * f) := by ring
        _ ≤ (3 * (r - 1)) * r ^ (2 * f) := Nat.mul_le_mul_right _ h2
        _ = 3 * ((r - 1) * r ^ (2 * f)) := by ring
    have hre : (r - 1) * (2 * σ 1 (r ^ (2 * f))) < (r - 1) * (3 * r ^ (2 * f)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hre
  have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
    rw [sigma_one_prime_pow hr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hq₀_le_σ : q₀ ≤ σ 1 (r ^ (2 * f)) := Nat.le_of_dvd hσ_pos hq₀_dvd
  have h2q₀_lt : 2 * q₀ < 3 * r ^ (2 * f) := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq₀_le_σ) h2σ_lt
  -- 2. r^4 < q₀ force 2 ≤ f, puis 4 * q₀ < 9 * (r^(f - 1))^4
  have hf_ge2 : 2 ≤ f := by
    by_contra hlt2
    have hf_cases : f = 0 ∨ f = 1 := by omega
    rcases hf_cases with rfl | rfl
    · rw [mul_zero, pow_zero] at hq₀_dvd
      have hσ1 : σ 1 1 = 1 := by decide
      rw [hσ1] at hq₀_dvd
      have := Nat.le_of_dvd one_pos hq₀_dvd
      omega
    · have : 2 * r ^ 4 < 3 * r ^ 2 := by
        calc
          2 * r ^ 4 < 2 * q₀ := Nat.mul_lt_mul_of_pos_left hr4_lt (by decide)
          _ < 3 * r ^ 2 := h2q₀_lt
      have hr2_ge9 : 9 ≤ r ^ 2 := by nlinarith
      have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      nlinarith
  have h4q₀_lt : 4 * q₀ < 9 * (r ^ (f - 1)) ^ 4 := by
    have hexp : 2 * f ≤ (f - 1) * 4 := by omega
    have hpow : r ^ (2 * f) ≤ (r ^ (f - 1)) ^ 4 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hr.pos hexp
    calc
      4 * q₀ = 2 * (2 * q₀) := by ring
      _ < 2 * (3 * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h2q₀_lt (by decide)
      _ = 6 * r ^ (2 * f) := by ring
      _ ≤ 9 * r ^ (2 * f) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 9 * (r ^ (f - 1)) ^ 4 := Nat.mul_le_mul_left 9 hpow
  -- 3. v < q₀^2 (pour q₀ ≥ 3) et rad(v) * r^(f - 1) ≤ v ==> 4 * rad(v)^4 < 9 * q₀^7
  have hv_lt_q₀2 : v < q₀ ^ 2 := by
    have hsq : v ^ 2 < (q₀ ^ 2) ^ 2 := by
      have hq3 : 3 ≤ q₀ := hq₀_ge3
      have hpoly : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 4 := by
        have h1 : q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < q₀ ^ 4 := by
          have : 3 * q₀ ^ 3 ≤ q₀ ^ 4 := by
            calc 3 * q₀ ^ 3 ≤ q₀ * q₀ ^ 3 := Nat.mul_le_mul_right _ hq3
              _ = q₀ ^ 4 := by ring
          have : q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 3 := by nlinarith
          omega
        omega
      nlinarith
    nlinarith
  have hrad_v_mul : radical v * r ^ (f - 1) ≤ v := by
    obtain ⟨k, hk⟩ := hrf_dvd
    have hk_pos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hrad_le_rk : radical v ≤ r * k := by
      refine radical_le_of_primeFactors_dvd (Nat.mul_pos hr.pos hk_pos) fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ r ^ f * k := hk ▸ Nat.dvd_of_mem_primeFactors hp
      rcases hp_prime.dvd_mul.mp hp_dvd with hrf | hpk
      · exact dvd_mul_of_dvd_left (hp_prime.dvd_of_dvd_pow hrf) k
      · exact dvd_mul_of_dvd_right hpk r
    calc
      radical v * r ^ (f - 1) ≤ (r * k) * r ^ (f - 1) := Nat.mul_le_mul_right _ hrad_le_rk
      _ = (r ^ (f - 1) * r) * k := by ring
      _ = r ^ f * k := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ f)]
      _ = v := hk.symm
  have h4rad_v4 : 4 * radical v ^ 4 < 9 * q₀ ^ 7 := by
    have hrf1_pos : 0 < (r ^ (f - 1)) ^ 4 := pow_pos (pow_pos hr.pos (f - 1)) 4
    have hmul : (4 * radical v ^ 4) * (q₀ * (r ^ (f - 1)) ^ 4) <
        (9 * q₀ ^ 7) * (q₀ * (r ^ (f - 1)) ^ 4) := by
      have hrv4 : radical v ^ 4 * (r ^ (f - 1)) ^ 4 < q₀ ^ 8 := by
        calc
          radical v ^ 4 * (r ^ (f - 1)) ^ 4 = (radical v * r ^ (f - 1)) ^ 4 := by ring
          _ ≤ v ^ 4 := Nat.pow_le_pow_left hrad_v_mul 4
          _ < (q₀ ^ 2) ^ 4 := Nat.pow_lt_pow_left hv_lt_q₀2 (by decide : 4 ≠ 0)
          _ = q₀ ^ 8 := by ring
      calc
        (4 * radical v ^ 4) * (q₀ * (r ^ (f - 1)) ^ 4)
            = (4 * q₀) * (radical v ^ 4 * (r ^ (f - 1)) ^ 4) := by ring
        _ < (9 * (r ^ (f - 1)) ^ 4) * q₀ ^ 8 := Nat.mul_lt_mul'' h4q₀_lt hrv4
        _ = (9 * q₀ ^ 7) * (q₀ * (r ^ (f - 1)) ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- 4. Triplet abc copremier : q₀^5 + (q₀ - 2) = 2 * (q₀ - 1) * v^2
  set a_abc : ℕ := q₀ ^ 5
  set b_abc : ℕ := q₀ - 2
  set c_abc : ℕ := 2 * (q₀ - 1) * v ^ 2
  have ha_pos : 0 < a_abc := pow_pos (by omega) 5
  have hb_pos : 0 < b_abc := by dsimp only [b_abc]; omega
  have hab_eq : a_abc + b_abc = c_abc := by
    dsimp only [a_abc, b_abc, c_abc]
    have hmul : 2 * (q₀ - 1) * v ^ 2 = (q₀ - 1) * (2 * v ^ 2) := by ring
    rw [hmul, h2v2]
    zify [show 1 ≤ q₀ by omega, show 2 ≤ q₀ by omega]
    ring
  have hcop : Nat.Coprime a_abc b_abc := by
    dsimp only [a_abc, b_abc]
    refine Nat.Coprime.pow_left 5 ?_
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set g := Nat.gcd q₀ (q₀ - 2)
    have hp : g.minFac.Prime := Nat.minFac_prime hne1
    have hd1 : g.minFac ∣ q₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have hd2 : g.minFac ∣ q₀ - 2 := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    have hd_sub : g.minFac ∣ 2 := by
      have hadd : (q₀ - 2) + 2 = q₀ := by omega
      exact (Nat.dvd_add_right hd2).mp (hadd ▸ hd1)
    have h2 : g.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd_sub
    have heven : 2 ∣ q₀ := h2 ▸ hd1
    rcases hq₀_odd with ⟨t, ht⟩
    omega
  -- 5. rad(a_abc * b_abc * c_abc) < q₀^3 * rad(v) ==> 4 * rad^4 < 9 * q₀^19
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
    rcases hq₀_odd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have hrad_v_pos : 0 < radical v := (radical_dvd_self hv_pos.ne').2
  have hrad_abc_le : radical (a_abc * b_abc * c_abc) ≤ q₀ * (q₀ - 2) * (q₀ - 1) * radical v := by
    have hB_pos : 0 < q₀ * (q₀ - 2) * (q₀ - 1) * radical v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hrad_v_pos
    refine radical_le_of_primeFactors_dvd hB_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ a_abc * b_abc * c_abc := Nat.dvd_of_mem_primeFactors hp
    dsimp only [a_abc, b_abc, c_abc] at hp_dvd
    rcases hp_prime.dvd_mul.mp hp_dvd with hab | hc
    · rcases hp_prime.dvd_mul.mp hab with ha | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (hp_prime.dvd_of_dvd_pow ha) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) _
    · rcases hp_prime.dvd_mul.mp hc with h2qm1 | hv2
      · rcases hp_prime.dvd_mul.mp h2qm1 with hp2 | hqm1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hp2 h2_dvd_qm1) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) _
      · have hpv : p ∣ v := hp_prime.dvd_of_dvd_pow hv2
        have hmem_v : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpv, hv_pos.ne'⟩
        have hp_rad : p ∣ radical v := Finset.dvd_prod_of_mem id hmem_v
        exact dvd_mul_of_dvd_right hp_rad _
  have hrad_abc_lt : radical (a_abc * b_abc * c_abc) < q₀ ^ 3 * radical v := by
    have h1 : q₀ * (q₀ - 2) * (q₀ - 1) < q₀ ^ 3 := by
      have hlt1 : q₀ - 2 < q₀ := by omega
      have hlt2 : q₀ - 1 < q₀ := by omega
      have hmul1 : (q₀ - 2) * (q₀ - 1) < q₀ * q₀ := Nat.mul_lt_mul'' hlt1 hlt2
      calc
        q₀ * (q₀ - 2) * (q₀ - 1) = q₀ * ((q₀ - 2) * (q₀ - 1)) := by ring
        _ < q₀ * (q₀ * q₀) := Nat.mul_lt_mul_of_pos_left hmul1 (by omega)
        _ = q₀ ^ 3 := by ring
    exact lt_of_le_of_lt hrad_abc_le (Nat.mul_lt_mul_of_pos_right h1 hrad_v_pos)
  have h4rad_abc4 : 4 * radical (a_abc * b_abc * c_abc) ^ 4 < 9 * q₀ ^ 19 := by
    calc
      4 * radical (a_abc * b_abc * c_abc) ^ 4
          < 4 * (q₀ ^ 3 * radical v) ^ 4 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hrad_abc_lt (by decide : 4 ≠ 0)) (by decide)
      _ = q₀ ^ 12 * (4 * radical v ^ 4) := by ring
      _ < q₀ ^ 12 * (9 * q₀ ^ 7) := Nat.mul_lt_mul_of_pos_left h4rad_v4 (pow_pos (by omega) 12)
      _ = 9 * q₀ ^ 19 := by ring
  -- 6. Application d'abc à ε = 1 / 24 ==> q₀^5 < (9/4)^25 * K(1/24)^96 < 3^25 * K(1/24)^96
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have habc := hABC_bound a_abc b_abc c_abc ha_pos hb_pos hab_eq hcop
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hq5_lt_c : a_abc < c_abc := by omega
  have hq5_lt_R : ((q₀ : ℝ) ^ 5) < K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24) := by
    have hcast : ((q₀ : ℝ) ^ 5) < (c_abc : ℝ) := by exact_mod_cast hq5_lt_c
    exact lt_trans hcast habc
  have hpow24 := pow_lt_pow_left₀ hq5_lt_R (by positivity) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h25' : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25', Real.rpow_natCast]
  rw [hR24] at hpow24
  have hpow96 := pow_lt_pow_left₀ hpow24 (by positivity) (by decide : 4 ≠ 0)
  have h4rad4_r : (4 : ℝ) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 4 < (9 : ℝ) * (q₀ : ℝ) ^ 19 := by
    exact_mod_cast h4rad_abc4
  have h4rad100_r : (4 : ℝ) ^ 25 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 <
      (9 : ℝ) ^ 25 * (q₀ : ℝ) ^ 475 := by
    have h := pow_lt_pow_left₀ h4rad4_r (by positivity) (by decide : 25 ≠ 0)
    calc
      (4 : ℝ) ^ 25 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100
          = ((4 : ℝ) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 4) ^ 25 := by ring
      _ < ((9 : ℝ) * (q₀ : ℝ) ^ 19) ^ 25 := h
      _ = (9 : ℝ) ^ 25 * (q₀ : ℝ) ^ 475 := by ring
  have h480_lt : (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 480 <
      (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 * (q₀ : ℝ) ^ 475 := by
    have h1 : (q₀ : ℝ) ^ 480 < K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 := by
      calc
        (q₀ : ℝ) ^ 480 = (((q₀ : ℝ) ^ 5) ^ 24) ^ 4 := by ring
        _ < (K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25) ^ 4 := hpow96
        _ = K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 := by ring
    calc
      (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 480
          < (4 : ℝ) ^ 25 * (K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
      _ = K (1 / 24) ^ 96 * ((4 : ℝ) ^ 25 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100) := by ring
      _ < K (1 / 24) ^ 96 * ((9 : ℝ) ^ 25 * (q₀ : ℝ) ^ 475) :=
            mul_lt_mul_of_pos_left h4rad100_r (pow_pos hK_pos 96)
      _ = (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 * (q₀ : ℝ) ^ 475 := by ring
  have hq475_pos : (0 : ℝ) < (q₀ : ℝ) ^ 475 := pow_pos (by positivity) 475
  have h4_q5 : (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 5 < (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 := by
    have hsplit : ((4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 5) * (q₀ : ℝ) ^ 475 <
        ((9 : ℝ) ^ 25 * K (1 / 24) ^ 96) * (q₀ : ℝ) ^ 475 := by
      calc
        ((4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 5) * (q₀ : ℝ) ^ 475 = (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 480 := by ring
        _ < (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 * (q₀ : ℝ) ^ 475 := h480_lt
    exact lt_of_mul_lt_mul_right hsplit hq475_pos.le
  have h94_lt : (q₀ : ℝ) ^ 5 < ((9 : ℝ) / 4) ^ 25 * K (1 / 24) ^ 96 := by
    rw [div_pow]
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ 25 := by positivity
    have hmul : (q₀ : ℝ) ^ 5 * (4 : ℝ) ^ 25 < ((9 : ℝ) ^ 25 / (4 : ℝ) ^ 25 * K (1 / 24) ^ 96) * (4 : ℝ) ^ 25 := by
      have hR : ((9 : ℝ) ^ 25 / (4 : ℝ) ^ 25 * K (1 / 24) ^ 96) * (4 : ℝ) ^ 25 =
          (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 := by
        field_simp [h4_pos.ne']
      rw [hR, mul_comm]
      exact h4_q5
    exact lt_of_mul_lt_mul_right hmul h4_pos.le
  have h3_lt : (q₀ : ℝ) ^ 5 < (3 : ℝ) ^ 25 * K (1 / 24) ^ 96 := by
    have h94_lt_3 : ((9 : ℝ) / 4) ^ 25 < (3 : ℝ) ^ 25 :=
      pow_lt_pow_left₀ (by norm_num : (9 : ℝ) / 4 < 3) (by positivity) (by decide : 25 ≠ 0)
    exact lt_trans h94_lt (mul_lt_mul_of_pos_right h94_lt_3 (pow_pos hK_pos 96))
  exact ⟨h94_lt, h3_lt⟩

private theorem s2_large_w_primes_nat_bound_lc2c
    {q₀ q₁ v₀ w R D t : ℕ} (hq₁_prime : q₁.Prime) (hq₁ : 13 ≤ q₁)
    (h2v2 : 2 * (v₀ * w) ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2)
    (hσ : q₀ = σ 1 (q₁ ^ (D + t)))
    (hR : 17 ≤ R) (hq₀_le : q₀ ≤ R ^ 4)
    (hlow : q₀ ^ 3 * q₁ ^ t * (R - 1) ^ 3 < R ^ 3 * w ^ 2)
    (hhigh : w ^ 2 < q₀ ^ 3 * q₁ ^ t) :
    q₀ < 2 ^ 16 * q₁ ^ (4 * D + 4) := by
  have hq₁_pos : 0 < q₁ := by omega
  by_cases hq₀_ge3 : 3 ≤ q₀
  · have hq₀_pos : 0 < q₀ := by omega
    have hv₀_pos : 0 < v₀ := by
      by_contra hv0
      have : v₀ = 0 := by omega
      rw [this, zero_mul] at h2v2
      omega
    have h2v2_split : 2 * v₀ ^ 2 * w ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
      calc
        2 * v₀ ^ 2 * w ^ 2 = 2 * (v₀ * w) ^ 2 := by ring
        _ = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := h2v2
    have hq₀_plus1_lt : q₀ + 1 < 2 * v₀ ^ 2 * q₁ ^ t := by
      have hmul : q₀ ^ 3 * (q₀ + 1) < q₀ ^ 3 * (2 * v₀ ^ 2 * q₁ ^ t) := by
        calc
          q₀ ^ 3 * (q₀ + 1) = q₀ ^ 4 + q₀ ^ 3 := by ring
          _ < q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by omega
          _ = 2 * v₀ ^ 2 * w ^ 2 := h2v2_split.symm
          _ < 2 * v₀ ^ 2 * (q₀ ^ 3 * q₁ ^ t) :=
              Nat.mul_lt_mul_of_pos_left hhigh (by positivity)
          _ = q₀ ^ 3 * (2 * v₀ ^ 2 * q₁ ^ t) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    set M : ℕ := 2 * v₀ ^ 2 * q₁ ^ t - q₀
    have hM_ge2 : 2 ≤ M := by dsimp only [M]; omega
    have hM_add : q₀ + M = 2 * v₀ ^ 2 * q₁ ^ t := by dsimp only [M]; omega
    have hstep1 : q₀ ^ 3 * (q₀ + M) * (R - 1) ^ 3 < R ^ 3 * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) := by
      calc
        q₀ ^ 3 * (q₀ + M) * (R - 1) ^ 3
            = q₀ ^ 3 * (2 * v₀ ^ 2 * q₁ ^ t) * (R - 1) ^ 3 := by rw [hM_add]
        _ = (2 * v₀ ^ 2) * (q₀ ^ 3 * q₁ ^ t * (R - 1) ^ 3) := by ring
        _ < (2 * v₀ ^ 2) * (R ^ 3 * w ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hlow (by positivity)
        _ = R ^ 3 * (2 * v₀ ^ 2 * w ^ 2) := by ring
        _ = R ^ 3 * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) := by rw [h2v2_split]
    have hR_diff : R ^ 3 ≤ (R - 1) ^ 3 + 3 * R ^ 2 := by
      have hsub : (R - 1) + 1 = R := by omega
      have hcub : R ^ 3 = (R - 1) ^ 3 + 3 * (R - 1) ^ 2 + 3 * (R - 1) + 1 := by
        calc
          R ^ 3 = ((R - 1) + 1) ^ 3 := by rw [hsub]
          _ = (R - 1) ^ 3 + 3 * (R - 1) ^ 2 + 3 * (R - 1) + 1 := by ring
      have hle : (R - 1) ^ 2 + (R - 1) < R ^ 2 := by nlinarith
      nlinarith
    have hq_tail : q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 3 := by
      have h1 : q₀ ^ 2 + q₀ + 2 < q₀ ^ 3 := by nlinarith
      omega
    have hstep2 : M * (R - 1) ^ 3 < 3 * R ^ 2 * q₀ + 2 * R ^ 3 := by
      have hmul : (M * (R - 1) ^ 3) * q₀ ^ 3 < (3 * R ^ 2 * q₀ + 2 * R ^ 3) * q₀ ^ 3 := by
        have hA : R ^ 3 * q₀ ^ 4 ≤ (R - 1) ^ 3 * q₀ ^ 4 + 3 * R ^ 2 * q₀ ^ 4 := by
          have := Nat.mul_le_mul_right (q₀ ^ 4) hR_diff
          rwa [add_mul] at this
        have hB : R ^ 3 * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) < R ^ 3 * (2 * q₀ ^ 3) :=
          Nat.mul_lt_mul_of_pos_left hq_tail (pow_pos (by omega) 3)
        have hL : q₀ ^ 3 * (q₀ + M) * (R - 1) ^ 3 =
            (R - 1) ^ 3 * q₀ ^ 4 + (M * (R - 1) ^ 3) * q₀ ^ 3 := by ring
        have hR' : R ^ 3 * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) =
            R ^ 3 * q₀ ^ 4 + R ^ 3 * (q₀ ^ 3 + q₀ ^ 2 + q₀ + 2) := by ring
        have hT : (3 * R ^ 2 * q₀ + 2 * R ^ 3) * q₀ ^ 3 =
            3 * R ^ 2 * q₀ ^ 4 + R ^ 3 * (2 * q₀ ^ 3) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    have h34 : 3 * R ^ 3 ≤ 4 * (R - 1) ^ 3 := by
      set u : ℕ := R - 11
      have hRu : R = u + 11 := by omega
      have hRm1 : R - 1 = u + 10 := by omega
      rw [hRm1, hRu]
      nlinarith [sq_nonneg u]
    have h23 : 2 * R ^ 3 ≤ 3 * (R - 1) ^ 3 := by
      set u : ℕ := R - 11
      have hRu : R = u + 11 := by omega
      have hRm1 : R - 1 = u + 10 := by omega
      rw [hRm1, hRu]
      nlinarith [sq_nonneg u]
    have hMR_lt : M * R < 4 * q₀ + 3 * R := by
      have hmul : (M * R) * (R - 1) ^ 3 < (4 * q₀ + 3 * R) * (R - 1) ^ 3 := by
        have h1 : (M * R) * (R - 1) ^ 3 < (3 * R ^ 3) * q₀ + (2 * R ^ 3) * R := by
          have := Nat.mul_lt_mul_of_pos_right hstep2 (by omega : 0 < R)
          calc
            (M * R) * (R - 1) ^ 3 = M * (R - 1) ^ 3 * R := by ring
            _ < (3 * R ^ 2 * q₀ + 2 * R ^ 3) * R := this
            _ = (3 * R ^ 3) * q₀ + (2 * R ^ 3) * R := by ring
        have h2 : (3 * R ^ 3) * q₀ ≤ (4 * (R - 1) ^ 3) * q₀ := Nat.mul_le_mul_right q₀ h34
        have h3 : (2 * R ^ 3) * R ≤ (3 * (R - 1) ^ 3) * R := Nat.mul_le_mul_right R h23
        have h4 : (4 * (R - 1) ^ 3) * q₀ + (3 * (R - 1) ^ 3) * R =
            (4 * q₀ + 3 * R) * (R - 1) ^ 3 := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hgeom : 1 + (q₁ - 1) * q₀ = q₁ ^ (D + 1) * q₁ ^ t := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq₁_prime (D + t)
      rw [← hσ, show D + t + 1 = (D + 1) + t by omega, pow_add] at h
      exact h
    have hid : 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1 = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by
      have h1 : (q₁ - 1) * (q₀ + M) = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) :=
        congrArg ((q₁ - 1) * ·) hM_add
      calc
        2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t + 1
            = (q₁ - 1) * (2 * v₀ ^ 2 * q₁ ^ t) + 1 := by ring
        _ = (q₁ - 1) * (q₀ + M) + 1 := by rw [← h1]
        _ = (1 + (q₁ - 1) * q₀) + (q₁ - 1) * M := by ring
        _ = q₁ ^ (D + 1) * q₁ ^ t + (q₁ - 1) * M := by rw [hgeom]
    have hqm1_M_ge2 : 2 ≤ (q₁ - 1) * M := by
      have hqm1 : 1 ≤ q₁ - 1 := by omega
      nlinarith
    have hqD1_lt : q₁ ^ (D + 1) < 2 * v₀ ^ 2 * (q₁ - 1) := by
      have hmul : q₁ ^ (D + 1) * q₁ ^ t < (2 * v₀ ^ 2 * (q₁ - 1)) * q₁ ^ t := by omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    set Δ : ℕ := 2 * v₀ ^ 2 * (q₁ - 1) - q₁ ^ (D + 1)
    have hΔ_ge1 : 1 ≤ Δ := by dsimp only [Δ]; omega
    have hΔ_eq : Δ * q₁ ^ t + 1 = (q₁ - 1) * M := by
      have hsub : Δ + q₁ ^ (D + 1) = 2 * v₀ ^ 2 * (q₁ - 1) := by dsimp only [Δ]; omega
      have hmul : (Δ + q₁ ^ (D + 1)) * q₁ ^ t = 2 * v₀ ^ 2 * (q₁ - 1) * q₁ ^ t :=
        congrArg (· * q₁ ^ t) hsub
      rw [add_mul] at hmul
      omega
    have hqt_lt : q₁ ^ t < (q₁ - 1) * M := by
      have hle : q₁ ^ t ≤ Δ * q₁ ^ t := by
        simpa only [one_mul] using Nat.mul_le_mul_right (q₁ ^ t) hΔ_ge1
      omega
    have hq₀_lt_qD1M : q₀ < q₁ ^ (D + 1) * M := by
      have hmul : (q₁ - 1) * q₀ < (q₁ - 1) * (q₁ ^ (D + 1) * M) := by
        calc
          (q₁ - 1) * q₀ < 1 + (q₁ - 1) * q₀ := by omega
          _ = q₁ ^ (D + 1) * q₁ ^ t := hgeom
          _ < q₁ ^ (D + 1) * ((q₁ - 1) * M) :=
              Nat.mul_lt_mul_of_pos_left hqt_lt (pow_pos hq₁_pos (D + 1))
          _ = (q₁ - 1) * (q₁ ^ (D + 1) * M) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    by_cases hM3 : M ≤ 3
    · have hpow_le : q₁ ^ (D + 1) ≤ q₁ ^ (4 * D + 4) :=
        Nat.pow_le_pow_right hq₁_pos (by omega : D + 1 ≤ 4 * D + 4)
      calc
        q₀ < q₁ ^ (D + 1) * M := hq₀_lt_qD1M
        _ ≤ q₁ ^ (D + 1) * 3 := Nat.mul_le_mul_left _ hM3
        _ = 3 * q₁ ^ (D + 1) := by ring
        _ < 2 ^ 16 * q₁ ^ (D + 1) :=
            Nat.mul_lt_mul_of_pos_right (by decide : 3 < 2 ^ 16) (pow_pos hq₁_pos (D + 1))
        _ ≤ 2 ^ 16 * q₁ ^ (4 * D + 4) := Nat.mul_le_mul_left _ hpow_le
    · have hM_ge4 : 4 ≤ M := by omega
      have hM_le4 : M ≤ 4 * (M - 3) := by omega
      have hsub_lt : (M - 3) * R < 4 * q₀ := by
        have hre : (M - 3) * R + 3 * R = M * R := by
          rw [← add_mul, Nat.sub_add_cancel (by omega : 3 ≤ M)]
        omega
      have hMR_16 : M * R < 16 * q₀ := by
        calc
          M * R ≤ 4 * (M - 3) * R := Nat.mul_le_mul_right R hM_le4
          _ = 4 * ((M - 3) * R) := by ring
          _ < 4 * (4 * q₀) := Nat.mul_lt_mul_of_pos_left hsub_lt (by decide)
          _ = 16 * q₀ := by ring
      have hM4_lt : M ^ 4 < 2 ^ 16 * q₀ ^ 3 := by
        have hpow4 : (M * R) ^ 4 < (16 * q₀) ^ 4 :=
          Nat.pow_lt_pow_left hMR_16 (by decide : 4 ≠ 0)
        have hmul : M ^ 4 * q₀ < (2 ^ 16 * q₀ ^ 3) * q₀ := by
          calc
            M ^ 4 * q₀ ≤ M ^ 4 * R ^ 4 := Nat.mul_le_mul_left (M ^ 4) hq₀_le
            _ = (M * R) ^ 4 := (mul_pow M R 4).symm
            _ < (16 * q₀) ^ 4 := hpow4
            _ = (2 ^ 16 * q₀ ^ 3) * q₀ := by
                rw [mul_pow, show (16 : ℕ) ^ 4 = 2 ^ 16 by decide]; ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hq4_lt : q₀ ^ 4 < (2 ^ 16 * q₁ ^ (4 * D + 4)) * q₀ ^ 3 := by
        have hpow4 := Nat.pow_lt_pow_left hq₀_lt_qD1M (by decide : 4 ≠ 0)
        have hexp : (q₁ ^ (D + 1)) ^ 4 = q₁ ^ (4 * D + 4) := by
          rw [← pow_mul]; congr 1; omega
        calc
          q₀ ^ 4 < (q₁ ^ (D + 1) * M) ^ 4 := hpow4
          _ = q₁ ^ (4 * D + 4) * M ^ 4 := by rw [mul_pow, hexp]
          _ < q₁ ^ (4 * D + 4) * (2 ^ 16 * q₀ ^ 3) :=
              Nat.mul_lt_mul_of_pos_left hM4_lt (pow_pos hq₁_pos (4 * D + 4))
          _ = (2 ^ 16 * q₁ ^ (4 * D + 4)) * q₀ ^ 3 := by ring
      have hsplit : q₀ * q₀ ^ 3 < (2 ^ 16 * q₁ ^ (4 * D + 4)) * q₀ ^ 3 := by
        simpa only [show q₀ ^ 4 = q₀ * q₀ ^ 3 by ring] using hq4_lt
      exact Nat.lt_of_mul_lt_mul_right hsplit
  · have hq1_pow_ge1 : 1 ≤ q₁ ^ (4 * D + 4) := Nat.one_le_pow _ _ hq₁_pos
    have h216 : 3 ≤ 2 ^ 16 := by decide
    nlinarith

private theorem s2_case2b_three_in_sv_abc_bound_lc2c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ v e₃ M₂₃₉ : ℕ} (hq₀_odd : Odd q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hv_pos : 0 < v) (h2v2 : 2 * v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2)
    (he₃ : 1 ≤ e₃) (h3_dvd : 3 ^ e₃ ∣ v)
    (hq₀_lt : q₀ < 2 ^ 32 * 3 ^ (32 * e₃))
    (hM : K (1 / 239) < (M₂₃₉ : ℝ)) :
    q₀ < max (2 ^ 160) (3 ^ 240 * M₂₃₉ ^ 239) := by
  by_cases hside : 3 ^ (40 * e₃) < q₀
  · have h3_8e : 3 ^ (8 * e₃) < 2 ^ 32 := by
      have hmul : 3 ^ (8 * e₃) * 3 ^ (32 * e₃) < 2 ^ 32 * 3 ^ (32 * e₃) := by
        calc
          3 ^ (8 * e₃) * 3 ^ (32 * e₃) = 3 ^ (40 * e₃) := by
            rw [← pow_add]; congr 1; omega
          _ < q₀ := hside
          _ < 2 ^ 32 * 3 ^ (32 * e₃) := hq₀_lt
      exact Nat.lt_of_mul_lt_mul_right hmul
    have h3_32e : 3 ^ (32 * e₃) < 2 ^ 128 := by
      have h4 := Nat.pow_lt_pow_left h3_8e (by decide : 4 ≠ 0)
      calc
        3 ^ (32 * e₃) = (3 ^ (8 * e₃)) ^ 4 := by rw [← pow_mul]; congr 1; omega
        _ < (2 ^ 32) ^ 4 := h4
        _ = 2 ^ 128 := by rw [← pow_mul]
    have hq₀_160 : q₀ < 2 ^ 160 := by
      calc
        q₀ < 2 ^ 32 * 3 ^ (32 * e₃) := hq₀_lt
        _ < 2 ^ 32 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left h3_32e (pow_pos (by decide) 32)
        _ = 2 ^ 160 := by rw [← pow_add]
    exact lt_of_lt_of_le hq₀_160 (le_max_left _ _)
  · have hq₀_le_3 : q₀ ≤ 3 ^ (40 * e₃) := Nat.le_of_not_lt hside
    have hq₀_pos : 0 < q₀ := by omega
    have hv_lt_q₀2 : v < q₀ ^ 2 := by
      have hsq : v ^ 2 < (q₀ ^ 2) ^ 2 := by
        have hpoly : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 4 := by
          have h1 : 3 * q₀ ^ 3 ≤ q₀ ^ 4 := by
            calc
              3 * q₀ ^ 3 ≤ q₀ * q₀ ^ 3 := Nat.mul_le_mul_right _ hq₀_ge3
              _ = q₀ ^ 4 := by ring
          have h2 : q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 3 := by nlinarith
          omega
        nlinarith
      nlinarith
    have hrad_v_3 : radical v * 3 ^ e₃ < 3 * q₀ ^ 2 := by
      obtain ⟨k, hk⟩ := h3_dvd
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hrad_le_3k : radical v ≤ 3 * k := by
        refine radical_le_of_primeFactors_dvd (Nat.mul_pos (by decide) hk_pos) fun p hp ↦ ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ 3 ^ e₃ * k := hk ▸ Nat.dvd_of_mem_primeFactors hp
        rcases hp_prime.dvd_mul.mp hp_dvd with h3p | hpk
        · exact dvd_mul_of_dvd_left (hp_prime.dvd_of_dvd_pow h3p) k
        · exact dvd_mul_of_dvd_right hpk 3
      have hmul_e1 : radical v * 3 ^ (e₃ - 1) ≤ v := by
        calc
          radical v * 3 ^ (e₃ - 1) ≤ (3 * k) * 3 ^ (e₃ - 1) := Nat.mul_le_mul_right _ hrad_le_3k
          _ = (3 ^ (e₃ - 1) * 3) * k := by ring
          _ = 3 ^ e₃ * k := by rw [← pow_succ, Nat.sub_add_cancel he₃]
          _ = v := hk.symm
      have h3_eq : 3 ^ e₃ = 3 * 3 ^ (e₃ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel he₃]
      calc
        radical v * 3 ^ e₃ = 3 * (radical v * 3 ^ (e₃ - 1)) := by rw [h3_eq]; ring
        _ ≤ 3 * v := Nat.mul_le_mul_left 3 hmul_e1
        _ < 3 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hv_lt_q₀2 (by decide)
    set a_abc : ℕ := q₀ ^ 5
    set b_abc : ℕ := q₀ - 2
    set c_abc : ℕ := 2 * (q₀ - 1) * v ^ 2
    have ha_pos : 0 < a_abc := pow_pos hq₀_pos 5
    have hb_pos : 0 < b_abc := by dsimp only [b_abc]; omega
    have hab_eq : a_abc + b_abc = c_abc := by
      dsimp only [a_abc, b_abc, c_abc]
      have hmul : 2 * (q₀ - 1) * v ^ 2 = (q₀ - 1) * (2 * v ^ 2) := by ring
      rw [hmul, h2v2]
      zify [show 1 ≤ q₀ by omega, show 2 ≤ q₀ by omega]
      ring
    have hcop : Nat.Coprime a_abc b_abc := by
      dsimp only [a_abc, b_abc]
      refine Nat.Coprime.pow_left 5 ?_
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      set g := Nat.gcd q₀ (q₀ - 2)
      have hp : g.minFac.Prime := Nat.minFac_prime hne1
      have hd1 : g.minFac ∣ q₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
      have hd2 : g.minFac ∣ q₀ - 2 := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
      have hd_sub : g.minFac ∣ 2 := by
        have hadd : (q₀ - 2) + 2 = q₀ := by omega
        exact (Nat.dvd_add_right hd2).mp (hadd ▸ hd1)
      have h2 : g.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd_sub
      have heven : 2 ∣ q₀ := h2 ▸ hd1
      rcases hq₀_odd with ⟨k, hk⟩
      omega
    have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
      rcases hq₀_odd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hrad_v_pos : 0 < radical v := (radical_dvd_self hv_pos.ne').2
    have hrad_abc_le : radical (a_abc * b_abc * c_abc) ≤ q₀ * (q₀ - 2) * (q₀ - 1) * radical v := by
      have hB_pos : 0 < q₀ * (q₀ - 2) * (q₀ - 1) * radical v :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_pos (by omega)) (by omega)) hrad_v_pos
      refine radical_le_of_primeFactors_dvd hB_pos fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ a_abc * b_abc * c_abc := Nat.dvd_of_mem_primeFactors hp
      dsimp only [a_abc, b_abc, c_abc] at hp_dvd
      rcases hp_prime.dvd_mul.mp hp_dvd with hab | hc
      · rcases hp_prime.dvd_mul.mp hab with ha | hb
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (hp_prime.dvd_of_dvd_pow ha) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) _
      · rcases hp_prime.dvd_mul.mp hc with h2qm1 | hv2
        · rcases hp_prime.dvd_mul.mp h2qm1 with hp2 | hqm1
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hp2 h2_dvd_qm1) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) _
        · have hpv : p ∣ v := hp_prime.dvd_of_dvd_pow hv2
          have hmem_v : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpv, hv_pos.ne'⟩
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hmem_v) _
    have hrad_abc_lt : radical (a_abc * b_abc * c_abc) < q₀ ^ 3 * radical v := by
      have h1 : q₀ * (q₀ - 2) * (q₀ - 1) < q₀ ^ 3 := by
        have hmul1 : (q₀ - 2) * (q₀ - 1) < q₀ * q₀ :=
          Nat.mul_lt_mul'' (by omega : q₀ - 2 < q₀) (by omega : q₀ - 1 < q₀)
        calc
          q₀ * (q₀ - 2) * (q₀ - 1) = q₀ * ((q₀ - 2) * (q₀ - 1)) := by ring
          _ < q₀ * (q₀ * q₀) := Nat.mul_lt_mul_of_pos_left hmul1 hq₀_pos
          _ = q₀ ^ 3 := by ring
      exact lt_of_le_of_lt hrad_abc_le (Nat.mul_lt_mul_of_pos_right h1 hrad_v_pos)
    have hrad_3e_lt : radical (a_abc * b_abc * c_abc) * 3 ^ e₃ < 3 * q₀ ^ 5 := by
      calc
        radical (a_abc * b_abc * c_abc) * 3 ^ e₃
            < (q₀ ^ 3 * radical v) * 3 ^ e₃ :=
              Nat.mul_lt_mul_of_pos_right hrad_abc_lt (pow_pos (by decide) e₃)
        _ = q₀ ^ 3 * (radical v * 3 ^ e₃) := by ring
        _ < q₀ ^ 3 * (3 * q₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hrad_v_3 (pow_pos hq₀_pos 3)
        _ = 3 * q₀ ^ 5 := by ring
    have hrad40_lt : radical (a_abc * b_abc * c_abc) ^ 40 < 3 ^ 40 * q₀ ^ 199 := by
      have hpow40 := Nat.pow_lt_pow_left hrad_3e_lt (by decide : 40 ≠ 0)
      have hmul : radical (a_abc * b_abc * c_abc) ^ 40 * q₀ < (3 ^ 40 * q₀ ^ 199) * q₀ := by
        calc
          radical (a_abc * b_abc * c_abc) ^ 40 * q₀
              ≤ radical (a_abc * b_abc * c_abc) ^ 40 * 3 ^ (40 * e₃) :=
                Nat.mul_le_mul_left _ hq₀_le_3
          _ = (radical (a_abc * b_abc * c_abc) * 3 ^ e₃) ^ 40 := by
                rw [mul_pow, ← pow_mul, mul_comm e₃ 40]
          _ < (3 * q₀ ^ 5) ^ 40 := hpow40
          _ = 3 ^ 40 * q₀ ^ 200 := by rw [mul_pow, ← pow_mul]
          _ = (3 ^ 40 * q₀ ^ 199) * q₀ := by rw [mul_assoc, ← pow_succ]
      exact Nat.lt_of_mul_lt_mul_right hmul
    obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 239) (by norm_num)
    have habc := hABC_bound a_abc b_abc c_abc ha_pos hb_pos hab_eq hcop
    have h240 : (1 : ℝ) + 1 / 239 = 240 / 239 := by norm_num
    rw [h240] at habc
    have hq5_lt_c : a_abc < c_abc := by omega
    have hq5_lt_R : ((q₀ : ℝ) ^ 5) <
        K (1 / 239) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((240 : ℝ) / 239) := by
      have hcast : ((q₀ : ℝ) ^ 5) < (c_abc : ℝ) := by exact_mod_cast hq5_lt_c
      exact lt_trans hcast habc
    have hpow239 := pow_lt_pow_left₀ hq5_lt_R (by positivity) (by decide : 239 ≠ 0)
    have hR239 : (K (1 / 239) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((240 : ℝ) / 239)) ^ 239 =
        K (1 / 239) ^ 239 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240 := by
      rw [mul_pow,
        ← Real.rpow_natCast ((radical (a_abc * b_abc * c_abc) : ℝ) ^ ((240 : ℝ) / 239)) 239,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h240' : (240 : ℝ) / 239 * (239 : ℕ) = (240 : ℕ) := by norm_num
      rw [h240', Real.rpow_natCast]
    rw [hR239] at hpow239
    have hrad40_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 40 <
        (3 : ℝ) ^ 40 * (q₀ : ℝ) ^ 199 := by exact_mod_cast hrad40_lt
    have hrad240_r : (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240 <
        (3 : ℝ) ^ 240 * (q₀ : ℝ) ^ 1194 := by
      have h6 := pow_lt_pow_left₀ hrad40_r (by positivity) (by decide : 6 ≠ 0)
      calc
        (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240
            = ((radical (a_abc * b_abc * c_abc) : ℝ) ^ 40) ^ 6 := by rw [← pow_mul]
        _ < ((3 : ℝ) ^ 40 * (q₀ : ℝ) ^ 199) ^ 6 := h6
        _ = (3 : ℝ) ^ 240 * (q₀ : ℝ) ^ 1194 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have h1195_lt : (q₀ : ℝ) * (q₀ : ℝ) ^ 1194 <
        ((3 : ℝ) ^ 240 * K (1 / 239) ^ 239) * (q₀ : ℝ) ^ 1194 := by
      calc
        (q₀ : ℝ) * (q₀ : ℝ) ^ 1194 = (q₀ : ℝ) ^ 1195 := (pow_succ' (q₀ : ℝ) 1194).symm
        _ = ((q₀ : ℝ) ^ 5) ^ 239 := by rw [← pow_mul]
        _ < K (1 / 239) ^ 239 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 240 := hpow239
        _ < K (1 / 239) ^ 239 * ((3 : ℝ) ^ 240 * (q₀ : ℝ) ^ 1194) :=
            mul_lt_mul_of_pos_left hrad240_r (pow_pos hK_pos 239)
        _ = ((3 : ℝ) ^ 240 * K (1 / 239) ^ 239) * (q₀ : ℝ) ^ 1194 := by
            rw [← mul_assoc, mul_comm (K (1 / 239) ^ 239) ((3 : ℝ) ^ 240)]
    have hq₀_lt_K : (q₀ : ℝ) < (3 : ℝ) ^ 240 * K (1 / 239) ^ 239 :=
      lt_of_mul_lt_mul_right h1195_lt (pow_nonneg (Nat.cast_nonneg _) 1194)
    have hK239_lt : K (1 / 239) ^ 239 < (M₂₃₉ : ℝ) ^ 239 :=
      pow_lt_pow_left₀ hM hK_pos.le (by decide : 239 ≠ 0)
    have hq₀_lt_M_r : (q₀ : ℝ) < ((3 ^ 240 * M₂₃₉ ^ 239 : ℕ) : ℝ) := by
      calc
        (q₀ : ℝ) < (3 : ℝ) ^ 240 * K (1 / 239) ^ 239 := hq₀_lt_K
        _ < (3 : ℝ) ^ 240 * (M₂₃₉ : ℝ) ^ 239 :=
            mul_lt_mul_of_pos_left hK239_lt (pow_pos (by norm_num) 240)
        _ = ((3 ^ 240 * M₂₃₉ ^ 239 : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact lt_of_lt_of_le (Nat.cast_lt.mp hq₀_lt_M_r) (le_max_right _ _)

/-- **[Bloc 3 — Thm 6]** Fermeture complète 100 % sous *abc* (`ε = 1 / 24` et `ε = 1 / 239`)
du survivant `S2` (`P.m.factorization q₀ = 2`) :
`q₀ < max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)` et `n < 2 * q₀ ^ 13`. -/
theorem s2_effective_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ M₂₃₉ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ)) (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 2) :
    q₀ < max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239) ∧
    n < 2 * q₀ ^ 13 := by
  have hpart := alpha_one_omega_two_survivor_v_partition n hodd hperf P hα1 hω2 hpf hlt
    hq₀_m hp_dvd hc₁ (Or.inr he₀)
  dsimp only at hpart
  set e₁ := P.m.factorization q₁
  set W_v := P.v.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r)))
  set S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r))))
  set v₀ := ∏ r ∈ S_v, r ^ P.v.factorization r
  set w := ∏ r ∈ W_v, r ^ P.v.factorization r
  set c_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q₁
  set D := ∑ r ∈ S_v, c_fn r
  set t := 2 * e₁ - D
  obtain ⟨hq₁_p, hq₀_p, _, hq₀_odd, hq₁_ge13, hq₀_gt169, hs1, _, hu2_fac, _, _, _,
    hdisj, hunion, _, _, _, hw_odd, hv_eq_mul, _, hW_ge1, hW_le, hDt_eq, _,
    hS_spec, _, hW_prod⟩ := hpart
  have hs2_struct := alpha_one_omega_two_survivor_s2_structure n hodd hperf P hα1 hω2 hpf hlt
    hq₀_m hp_dvd hc₁ he₀
  dsimp only at hs2_struct
  obtain ⟨_, _, hp_eq, h2v2_eq, _, _, _, _, _, _, _, he₁_odd, h5_ndvd_n, h7_ndvd_n, h11_ndvd_n,
    h13_ndvd_v, _, _, h3_branch⟩ := hs2_struct
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have h3_lt_M₀ : (3 : ℝ) < (M₀ : ℝ) := lt_trans (three_lt_K_one_twentyfourth_lc2c K hABC) hM₀
  have hM₀_ge4 : 4 ≤ M₀ := by
    have h3n : 3 < M₀ := Nat.cast_lt.mp h3_lt_M₀
    omega
  have hK239_pos : 0 < K (1 / 239) := (hABC (1 / 239) (by norm_num)).1
  have hM₂₃₉_ge1 : 1 ≤ M₂₃₉ := by
    have : (0 : ℝ) < (M₂₃₉ : ℝ) := lt_trans hK239_pos hM₂₃₉
    exact Nat.cast_pos.mp this
  have hq₀_lt_max : q₀ < max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239) := by
    by_cases hsmallW : ∃ r ∈ W_v, r ^ 4 < q₀
    · obtain ⟨r, hr_W, hr4_lt⟩ := hsmallW
      obtain ⟨hr_v, hq₀_dvd⟩ := Finset.mem_filter.mp hr_W
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_v
      have hr_odd : Odd r :=
        odd_of_dvd_odd_lc2c (v_odd_lc2c hodd P) (Nat.dvd_of_mem_primeFactors hr_v)
      have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
      have hrf_dvd : r ^ P.v.factorization r ∣ P.v := Nat.ordProj_dvd P.v r
      have hcas1 := (s2_small_w_prime_abc_bound K hABC hq₀_odd (by omega : 3 ≤ q₀) P.hv_pos
        h2v2_eq hr_p hr3 hrf_dvd hq₀_dvd hr4_lt).2
      have h3_lt_M₀_25 : (3 : ℝ) ^ 25 < (M₀ : ℝ) ^ 25 :=
        pow_lt_pow_left₀ h3_lt_M₀ (by norm_num) (by decide : 25 ≠ 0)
      have hK_lt_M₀_96 : K (1 / 24) ^ 96 < (M₀ : ℝ) ^ 96 :=
        pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 96 ≠ 0)
      have hM₀_r1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₀)
      have hq₀5_lt : (q₀ : ℝ) ^ 5 < ((M₀ ^ 25 : ℕ) : ℝ) ^ 5 := by
        calc
          (q₀ : ℝ) ^ 5 < (3 : ℝ) ^ 25 * K (1 / 24) ^ 96 := hcas1
          _ < (M₀ : ℝ) ^ 25 * (M₀ : ℝ) ^ 96 :=
              mul_lt_mul'' h3_lt_M₀_25 hK_lt_M₀_96 (by positivity) (by positivity)
          _ = (M₀ : ℝ) ^ 121 := (pow_add (M₀ : ℝ) 25 96).symm
          _ ≤ (M₀ : ℝ) ^ 125 := pow_le_pow_right₀ hM₀_r1 (by decide : 121 ≤ 125)
          _ = ((M₀ ^ 25 : ℕ) : ℝ) ^ 5 := by rw [Nat.cast_pow, ← pow_mul]
      have hq₀_lt_M25 : q₀ < M₀ ^ 25 :=
        Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 5 (Nat.cast_nonneg _) hq₀5_lt)
      have hM25_le : M₀ ^ 25 ≤ 2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) := by
        have hM25_le_M36 : M₀ ^ 25 ≤ (M₀ ^ 9) ^ 4 := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by decide : 25 ≤ 36)
        have h4_le_exp : 4 ≤ 4 * M₀ ^ 28 + 4 := by omega
        have hpow_le : (M₀ ^ 9) ^ 4 ≤ (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) :=
          Nat.pow_le_pow_right (pow_pos (by omega) 9) h4_le_exp
        have hmul_le : (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) ≤ 2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) :=
          Nat.le_mul_of_pos_left _ (by decide)
        exact le_trans hM25_le_M36 (le_trans hpow_le hmul_le)
      exact lt_of_lt_of_le (lt_of_lt_of_le hq₀_lt_M25 hM25_le) (le_max_left _ _)
    · have hlargeW : ∀ r ∈ W_v, q₀ ≤ r ^ 4 := fun r hr ↦ Nat.le_of_not_lt fun h ↦ hsmallW ⟨r, hr, h⟩
      have hW_ne : W_v.Nonempty := Finset.card_pos.mp (by omega)
      set R : ℕ := W_v.min' hW_ne
      have hR_mem : R ∈ W_v := Finset.min'_mem W_v hW_ne
      have hR_v : R ∈ P.v.primeFactors := (Finset.mem_filter.mp hR_mem).1
      have hR_p : R.Prime := Nat.prime_of_mem_primeFactors hR_v
      have hR_dvd_v : R ∣ P.v := Nat.dvd_of_mem_primeFactors hR_v
      have hR_odd : Odd R := odd_of_dvd_odd_lc2c (v_odd_lc2c hodd P) hR_dvd_v
      have hR_dvd_n : R ∣ n := by
        rw [P.hn_eq]
        have hR_m : R ∣ P.m := dvd_trans hR_dvd_v ⟨P.s * P.u, by
          dsimp only [OddPerfectParams.m]; ring⟩
        exact dvd_mul_of_dvd_right (dvd_trans hR_m (dvd_pow_self P.m (by decide : 2 ≠ 0))) _
      have hq₀_le_R4 : q₀ ≤ R ^ 4 := hlargeW R hR_mem
      have hR_ne3 : R ≠ 3 := by
        intro hR3
        rw [hR3] at hq₀_le_R4
        omega
      have hR_ne5 : R ≠ 5 := fun h ↦ h5_ndvd_n (h ▸ hR_dvd_n)
      have hR_ne7 : R ≠ 7 := fun h ↦ h7_ndvd_n (h ▸ hR_dvd_n)
      have hR_ne9 : R ≠ 9 := fun h ↦ absurd (h ▸ hR_p) (by decide)
      have hR_ne11 : R ≠ 11 := fun h ↦ h11_ndvd_n (h ▸ hR_dvd_n)
      have hR_ne13 : R ≠ 13 := fun h ↦ h13_ndvd_v (h ▸ hR_dvd_v)
      have hR_ne15 : R ≠ 15 := fun h ↦ absurd (h ▸ hR_p) (by decide)
      have hR_ge17 : 17 ≤ R := by
        rcases hR_odd with ⟨k, hk⟩
        have h2 : 2 ≤ R := hR_p.two_le
        omega
      have hw_sq_eq : w ^ 2 = ∏ r ∈ W_v, r ^ (2 * P.v.factorization r) := by
        dsimp only [w]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← pow_mul, mul_comm]
      have hW_σ_eq : (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) = q₀ ^ 3 * q₁ ^ t := by
        rw [hW_prod, he₀, show 2 * 2 - 1 = 3 by decide, mul_comm]
      have hhigh : w ^ 2 < q₀ ^ 3 * q₁ ^ t := by
        rw [hw_sq_eq, ← hW_σ_eq]
        refine prod_lt_prod_pos_lc2c hW_ne _ _ ?_ ?_
        · intro r hr
          have hr_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
          exact pow_pos hr_p.pos _
        · intro r hr
          have hr_v := (Finset.mem_filter.mp hr).1
          have hr_p := Nat.prime_of_mem_primeFactors hr_v
          have he_r : 1 ≤ P.v.factorization r :=
            (hr_p.dvd_iff_one_le_factorization P.hv_pos.ne').mp
              (Nat.dvd_of_mem_primeFactors hr_v)
          exact prime_pow_lt_sigma_lc2c hr_p (by omega)
      have hlow : q₀ ^ 3 * q₁ ^ t * (R - 1) ^ 3 < R ^ 3 * w ^ 2 := by
        have hstep_each : ∀ r ∈ W_v,
            (R - 1) * σ 1 (r ^ (2 * P.v.factorization r)) < R * r ^ (2 * P.v.factorization r) := by
          intro r hr
          have hr_v := (Finset.mem_filter.mp hr).1
          have hr_p := Nat.prime_of_mem_primeFactors hr_v
          have hR_le_r : R ≤ r := Finset.min'_le W_v r hr
          have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * P.v.factorization r)
          have h1 : (r - 1) * σ 1 (r ^ (2 * P.v.factorization r)) < r * r ^ (2 * P.v.factorization r) := by
            rw [← pow_succ']
            omega
          have h2 : (R - 1) * r ≤ R * (r - 1) := by
            have h17r : 17 ≤ r := le_trans hR_ge17 hR_le_r
            zify [show 1 ≤ R by omega, show 1 ≤ r by omega]
            nlinarith
          have hσ_pos := sigma_prime_pow_pos_lc2c hr_p (2 * P.v.factorization r)
          have hmul : ((R - 1) * σ 1 (r ^ (2 * P.v.factorization r))) * r <
              (R * r ^ (2 * P.v.factorization r)) * r := by
            calc
              ((R - 1) * σ 1 (r ^ (2 * P.v.factorization r))) * r
                  = ((R - 1) * r) * σ 1 (r ^ (2 * P.v.factorization r)) := by ring
              _ ≤ (R * (r - 1)) * σ 1 (r ^ (2 * P.v.factorization r)) :=
                  Nat.mul_le_mul_right _ h2
              _ = R * ((r - 1) * σ 1 (r ^ (2 * P.v.factorization r))) := by ring
              _ < R * (r * r ^ (2 * P.v.factorization r)) :=
                  Nat.mul_lt_mul_of_pos_left h1 (by omega)
              _ = (R * r ^ (2 * P.v.factorization r)) * r := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hprod_W : (R - 1) ^ W_v.card * (q₀ ^ 3 * q₁ ^ t) < R ^ W_v.card * w ^ 2 := by
          have hprod_lt := prod_lt_prod_pos_lc2c hW_ne
            (fun r ↦ (R - 1) * σ 1 (r ^ (2 * P.v.factorization r)))
            (fun r ↦ R * r ^ (2 * P.v.factorization r))
            (fun r hr ↦ Nat.mul_pos (by omega)
              (sigma_prime_pow_pos_lc2c (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) _))
            hstep_each
          rwa [Finset.prod_mul_distrib, Finset.prod_const, hW_σ_eq,
            Finset.prod_mul_distrib, Finset.prod_const, ← hw_sq_eq] at hprod_lt
        have hW_le3 : W_v.card ≤ 3 := by rw [he₀] at hW_le; omega
        have hpow_R : (R - 1) ^ (3 - W_v.card) ≤ R ^ (3 - W_v.card) :=
          Nat.pow_le_pow_left (by omega) _
        have hRm1_pos : 0 < (R - 1) ^ (3 - W_v.card) := pow_pos (by omega) _
        calc
          q₀ ^ 3 * q₁ ^ t * (R - 1) ^ 3
              = (R - 1) ^ (3 - W_v.card) * ((R - 1) ^ W_v.card * (q₀ ^ 3 * q₁ ^ t)) := by
                have hexp : (R - 1) ^ 3 = (R - 1) ^ (3 - W_v.card) * (R - 1) ^ W_v.card := by
                  rw [← pow_add, Nat.sub_add_cancel hW_le3]
                rw [hexp]; ring
          _ < (R - 1) ^ (3 - W_v.card) * (R ^ W_v.card * w ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hprod_W hRm1_pos
          _ ≤ R ^ (3 - W_v.card) * (R ^ W_v.card * w ^ 2) :=
                Nat.mul_le_mul_right _ hpow_R
          _ = R ^ 3 * w ^ 2 := by
                have hexp : R ^ 3 = R ^ (3 - W_v.card) * R ^ W_v.card := by
                  rw [← pow_add, Nat.sub_add_cancel hW_le3]
                rw [hexp]; ring
      have h2v2_split : 2 * (v₀ * w) ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 := by
        rw [← hv_eq_mul, h2v2_eq]
      have hσ_q₀ : q₀ = σ 1 (q₁ ^ (D + t)) := by
        rw [hDt_eq, hc₁]
      have hq₀_nat : q₀ < 2 ^ 16 * q₁ ^ (4 * D + 4) :=
        s2_large_w_primes_nat_bound_lc2c hq₁_p hq₁_ge13 h2v2_split hσ_q₀ hR_ge17 hq₀_le_R4 hlow hhigh
      by_cases hbig : (∃ r ∈ S_v, 3 ≤ c_fn r) ∨ 4 ≤ S_v.card
      · have hsv := sv_large_or_cube_bounds_q1_v0_D K hABC M₀ hM₀ hq₁_p (by omega)
          S_v (fun r ↦ P.v.factorization r) c_fn hS_spec hbig
        obtain ⟨_, hq₁_lt_M9, _, _, _, hD_le⟩ := hsv
        have hpow_q₁ : q₁ ^ (4 * D + 4) ≤ (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) := by
          have h1 : q₁ ^ (4 * D + 4) ≤ (M₀ ^ 9) ^ (4 * D + 4) :=
            Nat.pow_le_pow_left hq₁_lt_M9.le _
          have h2 : (M₀ ^ 9) ^ (4 * D + 4) ≤ (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) :=
            Nat.pow_le_pow_right (pow_pos (by omega) 9) (by omega)
          exact le_trans h1 h2
        have hq₀_2a : q₀ < 2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) :=
          lt_of_lt_of_le hq₀_nat (Nat.mul_le_mul_left _ hpow_q₁)
        exact lt_of_lt_of_le hq₀_2a (le_max_left _ _)
      · have hc_all1 : ∀ r ∈ S_v, c_fn r = 1 := by
          intro r hr_S
          have hnot3 : ¬ (3 ≤ c_fn r) := fun h ↦ hbig (Or.inl ⟨r, hr_S, h⟩)
          obtain ⟨_, _, _, hc_odd, hc1, _⟩ := hS_spec r hr_S
          change Odd (c_fn r) at hc_odd
          change 1 ≤ c_fn r at hc1
          rcases hc_odd with ⟨k, hk⟩
          omega
        have hS_le3 : S_v.card ≤ 3 := by omega
        have hW_le3 : W_v.card ≤ 3 := by rw [he₀] at hW_le; omega
        have hωv_le6 : omega P.v ≤ 6 := by
          have hcard : W_v.card + S_v.card = P.v.primeFactors.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hωv_eq : omega P.v = P.v.primeFactors.card := rfl
          omega
        have h3_dvd_v : 3 ∣ P.v := by
          rcases h3_branch with ⟨_, _, hωv24, _⟩ | ⟨h3v, _⟩
          · omega
          · exact h3v
        have h3_mem_v : 3 ∈ P.v.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd_v, P.hv_pos.ne'⟩
        have h3_notin_W : 3 ∉ W_v := by
          intro h3W
          have h3_le : q₀ ≤ 3 ^ 4 := hlargeW 3 h3W
          omega
        have h3_mem_S : 3 ∈ S_v := by
          have hmem_u : 3 ∈ W_v ∪ S_v := hunion ▸ h3_mem_v
          exact (Finset.mem_union.mp hmem_u).resolve_left h3_notin_W
        set e₃ : ℕ := P.v.factorization 3
        obtain ⟨_, _, he₃_ge1, _, _, hσ₃_eq⟩ := hS_spec 3 h3_mem_S
        have hσ₃_q₁ : σ 1 (3 ^ (2 * e₃)) = q₁ := by
          change σ 1 (3 ^ (2 * e₃)) = q₁ ^ c_fn 3 at hσ₃_eq
          rw [hσ₃_eq, hc_all1 3 h3_mem_S, pow_one]
        have hq₁_lt_2p3 : q₁ < 2 * 3 ^ (2 * e₃) := by
          have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
          rw [hσ₃_q₁, show (3 : ℕ) - 1 = 2 by decide, pow_succ'] at hgeom
          omega
        have hD_eq_card : D = S_v.card := by
          dsimp only [D]
          calc
            ∑ r ∈ S_v, c_fn r = ∑ _r ∈ S_v, 1 := Finset.sum_congr rfl hc_all1
            _ = S_v.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hD_le3 : D ≤ 3 := by omega
        have hq₀_lt_32 : q₀ < 2 ^ 32 * 3 ^ (32 * e₃) := by
          have hpow1 : q₁ ^ (4 * D + 4) ≤ q₁ ^ 16 :=
            Nat.pow_le_pow_right hq₁_p.pos (by omega : 4 * D + 4 ≤ 16)
          have hpow2 : q₁ ^ 16 < (2 * 3 ^ (2 * e₃)) ^ 16 :=
            Nat.pow_lt_pow_left hq₁_lt_2p3 (by decide : 16 ≠ 0)
          calc
            q₀ < 2 ^ 16 * q₁ ^ (4 * D + 4) := hq₀_nat
            _ ≤ 2 ^ 16 * q₁ ^ 16 := Nat.mul_le_mul_left _ hpow1
            _ < 2 ^ 16 * (2 * 3 ^ (2 * e₃)) ^ 16 :=
                Nat.mul_lt_mul_of_pos_left hpow2 (pow_pos (by decide) 16)
            _ = 2 ^ 32 * 3 ^ (32 * e₃) := by
                rw [mul_pow, ← pow_mul]; ring
        have h3_dvd : 3 ^ e₃ ∣ P.v := Nat.ordProj_dvd P.v 3
        have h2b := s2_case2b_three_in_sv_abc_bound_lc2c K hABC hq₀_odd (by omega : 3 ≤ q₀)
          P.hv_pos h2v2_eq he₃_ge1 h3_dvd hq₀_lt_32 hM₂₃₉
        have h2160_lt : 2 ^ 160 < 3 ^ 240 := by
          have h4_lt_27 : 4 < 27 := by decide
          calc
            2 ^ 160 = (2 ^ 2) ^ 80 := by rw [← pow_mul]
            _ < (3 ^ 3) ^ 80 := Nat.pow_lt_pow_left h4_lt_27 (by decide : 80 ≠ 0)
            _ = 3 ^ 240 := by rw [← pow_mul]
        have h2160_le : 2 ^ 160 ≤ 3 ^ 240 * M₂₃₉ ^ 239 := by
          have h1_le_M : 1 ≤ M₂₃₉ ^ 239 := Nat.one_le_pow 239 M₂₃₉ hM₂₃₉_ge1
          calc
            2 ^ 160 ≤ 3 ^ 240 := h2160_lt.le
            _ = 3 ^ 240 * 1 := (mul_one _).symm
            _ ≤ 3 ^ 240 * M₂₃₉ ^ 239 := Nat.mul_le_mul_left _ h1_le_M
        have hq₀_lt_3240 : q₀ < 3 ^ 240 * M₂₃₉ ^ 239 :=
          lt_of_lt_of_le h2b (max_le h2160_le (le_refl _))
        exact lt_of_lt_of_le hq₀_lt_3240 (le_max_right _ _)
  have hn_lt : n < 2 * q₀ ^ 13 := by
    have he₁_ge1 : 1 ≤ e₁ := by
      rcases he₁_odd with ⟨k, hk⟩
      change P.m.factorization q₁ = 2 * k + 1 at hk
      change 1 ≤ P.m.factorization q₁
      omega
    have hq₁_pow_lt : q₁ ^ (2 * e₁) < q₀ := by
      have h := prime_pow_lt_sigma_lc2c hq₁_p (by omega : 1 ≤ 2 * e₁)
      change q₁ ^ (2 * e₁) < σ 1 (q₁ ^ (2 * e₁)) at h
      rwa [hc₁] at h
    have hu2_lt : P.u ^ 2 < q₀ ^ 5 := by
      rw [hu2_fac, he₀, show 2 * 2 = 4 by decide]
      calc
        q₁ ^ (2 * e₁) * q₀ ^ 4 < q₀ * q₀ ^ 4 :=
            Nat.mul_lt_mul_of_pos_right hq₁_pow_lt (pow_pos (by omega) 4)
        _ = q₀ ^ 5 := by ring
    have hq₀_3_lt : q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < q₀ ^ 4 := by
      have h1 : 3 * q₀ ^ 3 ≤ q₀ ^ 4 := by
        calc 3 * q₀ ^ 3 ≤ q₀ * q₀ ^ 3 := Nat.mul_le_mul_right _ (by omega : 3 ≤ q₀)
          _ = q₀ ^ 4 := by ring
      have h2 : q₀ ^ 2 < q₀ ^ 3 := by
        calc q₀ ^ 2 = 1 * q₀ ^ 2 := (one_mul _).symm
          _ < q₀ * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega : 1 < q₀) (pow_pos (by omega) 2)
          _ = q₀ ^ 3 := by ring
      have h3 : q₀ + 2 < q₀ ^ 2 := by
        calc q₀ + 2 < 169 * q₀ := by omega
          _ < q₀ * q₀ := Nat.mul_lt_mul_of_pos_right hq₀_gt169 (by omega)
          _ = q₀ ^ 2 := (sq q₀).symm
      omega
    have hv2_lt : P.v ^ 2 < q₀ ^ 4 := by
      have h2v2_lt : 2 * P.v ^ 2 < 2 * q₀ ^ 4 := by omega
      omega
    have hm2_lt : P.m ^ 2 < q₀ ^ 9 := by
      have hm_eq : P.m ^ 2 = P.u ^ 2 * P.v ^ 2 := by
        dsimp only [OddPerfectParams.m]
        rw [hs1, one_mul, mul_pow]
      rw [hm_eq]
      calc
        P.u ^ 2 * P.v ^ 2 < q₀ ^ 5 * q₀ ^ 4 := Nat.mul_lt_mul'' hu2_lt hv2_lt
        _ = q₀ ^ 9 := by ring
    have hp_lt : P.p < 2 * q₀ ^ 4 := by omega
    calc
      n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ = P.p * P.m ^ 2 := by rw [hα1, pow_one]
      _ < (2 * q₀ ^ 4) * q₀ ^ 9 := Nat.mul_lt_mul'' hp_lt hm2_lt
      _ = 2 * q₀ ^ 13 := by ring
  exact ⟨hq₀_lt_max, hn_lt⟩

/-! ### Bloc 4 — Borne unifiée `S1 + S2`, finitude 4-variantes, réductions anti-`IMP-12` & filtre anti-*spoof* -/

/-- **[Bloc 4 — Thm 7]** Borne effective unifiée sur `S1` et `S2` (`IsLockCOmegaTwoSurvivorS1S2`) :
pour tout `M₀ > K (1 / 24)` et `M₂₃₉ > K (1 / 239)`,
`n < 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13`. -/
theorem s1_s2_unified_effective_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ M₂₃₉ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ)) (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) (hsurv : IsLockCOmegaTwoSurvivorS1S2 P) :
    n < 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 := by
  obtain ⟨q₁, q₀, hpf, hlt, hq₀_m, hp_dvd, hc₁, _, _, he₀_cases⟩ := hsurv
  have h3_lt_M₀ : (3 : ℝ) < (M₀ : ℝ) := lt_trans (three_lt_K_one_twentyfourth_lc2c K hABC) hM₀
  have hM₀_ge4 : 4 ≤ M₀ := by
    have h3n : 3 < M₀ := Nat.cast_lt.mp h3_lt_M₀
    omega
  set Q_bnd : ℕ := max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)
  rcases he₀_cases with he₀1 | he₀2
  · have hs1 := s1_effective_abc_bound K hABC M₀ hM₀ n hodd hperf P hα1 hω2 hpf hlt
      hq₀_m hp_dvd hc₁ he₀1
    dsimp only at hs1
    obtain ⟨hq₀_s1, hn_s1⟩ := hs1
    have h14_le : 14 ^ 3 ≤ 2 ^ 16 := by decide
    have hexp_le : 9 + 42 * M₀ ^ 14 ≤ 9 * (4 * M₀ ^ 28 + 4) := by
      have h42_le : 42 * M₀ ^ 14 ≤ 36 * M₀ ^ 28 := by
        have h42 : 42 ≤ 36 * M₀ ^ 14 := by
          have h4_le : 4 ≤ M₀ ^ 14 := by
            calc 4 ≤ M₀ := hM₀_ge4
              _ = M₀ ^ 1 := (pow_one M₀).symm
              _ ≤ M₀ ^ 14 := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 14)
          omega
        calc
          42 * M₀ ^ 14 ≤ (36 * M₀ ^ 14) * M₀ ^ 14 := Nat.mul_le_mul_right _ h42
          _ = 36 * (M₀ ^ 14 * M₀ ^ 14) := by ring
          _ = 36 * M₀ ^ 28 := by rw [← pow_add]
      omega
    have hBv_le : M₀ ^ 9 * (14 * (M₀ ^ 14) ^ (M₀ ^ 14)) ^ 3 ≤
        2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) := by
      have hpow_eq : M₀ ^ 9 * ((M₀ ^ 14) ^ (M₀ ^ 14)) ^ 3 = M₀ ^ (9 + 42 * M₀ ^ 14) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      have hpow_le : M₀ ^ (9 + 42 * M₀ ^ 14) ≤ (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) hexp_le
      calc
        M₀ ^ 9 * (14 * (M₀ ^ 14) ^ (M₀ ^ 14)) ^ 3
            = 14 ^ 3 * (M₀ ^ 9 * ((M₀ ^ 14) ^ (M₀ ^ 14)) ^ 3) := by
              rw [mul_pow]; ring
        _ = 14 ^ 3 * M₀ ^ (9 + 42 * M₀ ^ 14) := by rw [hpow_eq]
        _ ≤ 2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4) := Nat.mul_le_mul h14_le hpow_le
    have hq₀_lt_Q : q₀ < Q_bnd :=
      lt_of_lt_of_le (lt_of_lt_of_le hq₀_s1 hBv_le) (le_max_left _ _)
    have hq₀_pos : 1 ≤ q₀ := by
      have := hq₀_s1
      have hq₀_gt : 1 < q₀ := by
        have hpart := (alpha_one_omega_two_survivor_v_partition n hodd hperf P hα1 hω2 hpf hlt
          hq₀_m hp_dvd hc₁ (Or.inl he₀1)).2.2.2.2.2.1
        omega
      omega
    have hq7_le_q13 : q₀ ^ 7 ≤ q₀ ^ 13 := Nat.pow_le_pow_right hq₀_pos (by decide : 7 ≤ 13)
    have hq13_lt_Q13 : q₀ ^ 13 < Q_bnd ^ 13 := Nat.pow_lt_pow_left hq₀_lt_Q (by decide : 13 ≠ 0)
    calc
      n < 2 * q₀ ^ 7 := hn_s1
      _ ≤ 2 * q₀ ^ 13 := Nat.mul_le_mul_left 2 hq7_le_q13
      _ < 2 * Q_bnd ^ 13 := Nat.mul_lt_mul_of_pos_left hq13_lt_Q13 (by decide)
  · obtain ⟨hq₀_s2, hn_s2⟩ := s2_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉ n hodd hperf P
      hα1 hω2 hpf hlt hq₀_m hp_dvd hc₁ he₀2
    have hq13_lt_Q13 : q₀ ^ 13 < Q_bnd ^ 13 := Nat.pow_lt_pow_left hq₀_s2 (by decide : 13 ≠ 0)
    calc
      n < 2 * q₀ ^ 13 := hn_s2
      _ < 2 * Q_bnd ^ 13 := Nat.mul_lt_mul_of_pos_left hq13_lt_Q13 (by decide)

/-- **[Bloc 4 — Thm 8]** Borne effective et finitude complète de **toute** la strate
`P.α = 1 ∧ omega P.index = 2` sous les 4 variantes *abc*
(`EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC`). -/
theorem alpha_one_omega_two_complete_finite_of_abc :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite) ∧
    (BakerExplicitABCStmt →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite) := by
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite := by
    intro K hABC
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
    obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
    obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (M₀ ^ 9)
    set B_s1s2 : ℕ :=
      2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13
    set B : ℕ := max B_rad B_s1s2
    have hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B := by
      intro n hodd hperf P hα1 hω2
      rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
        hrad_lt | hsurv
      · exact lt_of_lt_of_le (hB_rad n hodd hperf P (le_of_lt hrad_lt)) (le_max_left _ _)
      · have hn_lt := s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉
          n hodd hperf P hα1 hω2 hsurv
        exact lt_of_lt_of_le hn_lt (le_max_right _ _)
    have hfin : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite := by
      refine (Set.finite_lt_nat B).subset ?_
      rintro n ⟨hodd, hperf, P, hα1, hω2⟩
      exact hbound n hodd hperf P hα1 hω2
    exact ⟨⟨B, hbound⟩, hfin⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ ?_, fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_lc2c hABC
    exact (heff K hEff).2
  · have hEff := effective_abc_of_nterm_abc K hNT
    exact heff (K 3) hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Bloc 4 — Thm 9 (Réduction anti-`IMP-12` pour `T8 → T10`)]** :
sous `EffectiveABCConjectureStmt K` et une **unique** borne finie `GoalNoOddPerfectBelowStmt B`,
élimine **100 %** de `hResC_omega2_s1` et `hResC_omega2_s2` de `LockCOmegaTwoDeep.lean`. -/
theorem no_odd_perfect_of_effective_abc_and_lock_c_omega2_complete (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ M₂₃₉ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  refine no_odd_perfect_of_effective_abc_and_lock_c_omega2_deep K hABC a b hb_pos hab R S
    B₁ B_p B₂ M₀ B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hR_M₀ hB_A hB_s hB_sB hB_sA hB_C hBelow
    hResB ?_ ?_ hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  · intro n hodd hperf P hα1 _ _ hω2 q₁ q₀ hpf hlt hq₀_m hp_dvd hc₁ hg1 hs1 he1 _ _ _ _ _ _ _ _
    have hsurv : IsLockCOmegaTwoSurvivorS1S2 P :=
      ⟨q₁, q₀, hpf, hlt, hq₀_m, hp_dvd, hc₁, hg1, hs1, Or.inl he1⟩
    have hn_lt := s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉
      n hodd hperf P hα1 hω2 hsurv
    exact hBelow n (lt_of_lt_of_le hn_lt hB_s1s2) hodd hperf
  · intro n hodd hperf P hα1 _ _ hω2 q₁ q₀ hpf hlt hq₀_m hp_dvd hc₁ hg1 hs1 he2 _ _ _ _ _ _ _ _ _ _
    have hsurv : IsLockCOmegaTwoSurvivorS1S2 P :=
      ⟨q₁, q₀, hpf, hlt, hq₀_m, hp_dvd, hc₁, hg1, hs1, Or.inr he2⟩
    have hn_lt := s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉
      n hodd hperf P hα1 hω2 hsurv
    exact hBelow n (lt_of_lt_of_le hn_lt hB_s1s2) hodd hperf

/-- **[Bloc 4 — Thm 10 (Réduction v3 anti-`IMP-12` sans `hResC_omega2` : 7 → 6 verrous)]** :
branche directement `T10` dans `no_odd_perfect_of_effective_abc_and_locks_v3` (`AssemblyStatusV3.lean`),
éliminant **100 %** de `hResC_omega2` sous une unique borne `B`. -/
theorem no_odd_perfect_of_effective_abc_and_locks_v3_no_omega2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B₀ M₂₃₉ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧ 5 * (s₁ * s₂) ≤ P.m ∧
        S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6) → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) →
      P.p ^ 2 < P.m → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) →
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) → False) :
    OddPerfectTarget := by
  refine no_odd_perfect_of_effective_abc_and_locks_v3 K hABC a b hb_pos hab R S
    B₁ B_p B₂ M₀ B₀ B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hB₀ hB_A hB_s hB_S hB_C hB_omega2 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 ?_ hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1
    hResC_alpha_ge5
  intro n hodd hperf P hα1 _ hrad hω2 _ _ _ _ _ _ _ _ _ _ _ _
  rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
    hrad_lt | hsurv
  · omega
  · have hn_lt := s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉
      n hodd hperf P hα1 hω2 hsurv
    exact hBelow n (lt_of_lt_of_le hn_lt hB_s1s2) hodd hperf

/-- **[Bloc 4 — Thm 11 (Filtre anti-*spoof* et témoins de bord 100 % symbolique `IMP-04`)]** :
vérifie symboliquement sur `descartesSpoof` et les témoins critiques de T10 :
- `descartesSpoof` (`198585576189`, `omega 819 = 3 ≠ 2`, `¬ Nat.Prime 22021`, `¬(22021 ∣ σ 1 (q^2))`) ;
- Goormaghtigh `31` et `90 ^ 2 + 90 + 1 = 8191 ∧ σ 1 (2 ^ 12) = 8191 ∧ Nat.Prime 8191 ∧ ¬ Nat.Prime 90` ;
- frontière `c_r = 2` (`σ 1 (3 ^ 4) = 11 ^ 2 ∧ 11 < 13`) ;
- bords `q₀ = 2` (`2 * 2^2 = 2^2 + 2 + 2`, `2 * (2^2)^2 = 2^4 + 2^3 + 2^2 + 2 + 2`) ;
- seuil exact `R = 3` (échec) vs `R = 17` (`3 * R^3 ≤ 4 * (R - 1)^3` et `2 * R^3 ≤ 3 * (R - 1)^3`). -/
theorem descartesSpoof_lock_c_omega_two_complete_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (omega 819 = 3 ∧ omega 819 ≠ 2) ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    (σ 1 (5 ^ 2) = 31 ∧ σ 1 (2 ^ 4) = 31 ∧ Nat.Prime 31) ∧
    (90 ^ 2 + 90 + 1 = 8191 ∧ σ 1 (2 ^ 12) = 8191 ∧ Nat.Prime 8191 ∧ ¬ Nat.Prime 90) ∧
    (σ 1 (3 ^ 4) = 11 ^ 2 ∧ 11 < 13) ∧
    (2 * 2 ^ 2 = 2 ^ 2 + 2 + 2 ∧ 2 * (2 ^ 2) ^ 2 = 2 ^ 4 + 2 ^ 3 + 2 ^ 2 + 2 + 2) ∧
    (8 * (3 - 1) ^ 3 < 3 * 3 ^ 3 ∧ 5 * (3 - 1) ^ 3 < 2 * 3 ^ 3 ∧
      3 * 17 ^ 3 ≤ 4 * (17 - 1) ^ 3 ∧ 2 * 17 ^ 3 ≤ 3 * (17 - 1) ^ 3) := by
  have hdeep := descartesSpoof_lock_c_omega_two_deep_filter
  have hσ2_4 : σ 1 (2 ^ 4) = 31 := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two 4
    omega
  have h31_prime : Nat.Prime 31 := by norm_num
  have hσ2_12 : σ 1 (2 ^ 12) = 8191 := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two 12
    omega
  have h8191_prime : Nat.Prime 8191 := by norm_num
  have h90_not_prime : ¬ Nat.Prime 90 := by norm_num
  have hσ3_4 : σ 1 (3 ^ 4) = 11 ^ 2 := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three 4
    omega
  exact ⟨hdeep.1, hdeep.2.1, hdeep.2.2.1, hdeep.2.2.2.1,
    ⟨hdeep.2.2.2.2.2.2.2.2.2.1, hσ2_4, h31_prime⟩,
    ⟨by decide, hσ2_12, h8191_prime, h90_not_prime⟩,
    ⟨hσ3_4, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩

end Strategy.Proofs

end
