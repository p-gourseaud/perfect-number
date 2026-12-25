module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatus
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCEoOneOmegaThreeB5Bounds
import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete
import Strategy.Proofs.LockCZeroPolyDeepClosure
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Lock C (`α = 1`, `ω(d) = 3`) — Unbounded-`g` Zero-`Poly` Collapse

Under `EffectiveABCConjectureStmt K` alone (0 `Poly`, unbounded `eulerGeneratorCofactor P q₀`,
complete proofs depending only on standard foundational axioms, zero new global typeclass
instances [`IMP-06`], strictly anti-`IMP-12`):
1. **Block 1 (`q₀ = q_min`, all `e₀ ≥ 1`)**: `lock_c_omega_three_q0_min_unbounded_g_closed_of_effective_abc`.
2. **Block 2 (`5 ≤ e₀`, all `q₀`)**: `lock_c_omega_three_e0_ge_five_unbounded_g_closed_of_effective_abc`.
3. **Block 3 (Master Collapse & Anti-Spoof)**: `lock_c_omega_three_unbounded_g_master_collapse_zero_poly`,
   `resLockC_omega_three_ggt1_unbounded_g_collapse_zero_poly`, `descartesSpoof_lockC_omega3_unbounded_g_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Private Arithmetic, Support & LP-Dual Helpers (`_ug`) -/

private theorem index_dvd_m_sq_ug {n : ℕ} (P : OddPerfectParams n) : P.index ∣ P.m ^ 2 :=
  ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩

private theorem prime_info_of_mem_index_ug {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (q : ℕ) (hq : q ∈ P.index.primeFactors) :
    q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp := Nat.prime_of_mem_primeFactors hq; have hqd := Nat.dvd_of_mem_primeFactors hq
  have hd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (index_dvd_m_sq_ug P) _
  have hqo := odd_of_dvd_odd_b5 (odd_of_dvd_odd_b5 hodd hd_n) hqd
  have hqm := hqp.dvd_of_dvd_pow (dvd_trans hqd (index_dvd_m_sq_ug P))
  exact ⟨hqp, hqo, by have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega,
    Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_b5 P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp hqm⟩

private theorem primeFactors_eq_triple_ug {d : ℕ} (hω3 : omega d = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ d.primeFactors = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hω3
  have hp : ∀ {u v w : ℕ}, ({x, y, z} : Finset ℕ) = {u, v, w} → d.primeFactors = {u, v, w} := hset.trans
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, hset⟩
  · exact ⟨x, z, y, h2, h3, hp (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
  · omega
  · exact ⟨z, x, y, h2, h1, hp (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
  · exact ⟨y, x, z, h1, h2, hp (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
  · omega
  · exact ⟨y, z, x, h3, h2, hp (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
  · exact ⟨z, y, x, h3, h1, hp (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩

private theorem radical_triple_ug {d a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hpf : d.primeFactors = {a, b, c}) : radical d = a * b * c := by
  unfold radical
  rw [hpf, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton, mul_assoc]

private theorem rad_lt_top_cube_ug {d a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hpf : d.primeFactors = {a, b, c}) : (radical d : ℝ) < (c : ℝ) ^ 3 := by
  exact_mod_cast (show radical d < c ^ 3 by
    rw [radical_triple_ug hab hbc hpf]
    calc a * b * c < c * c * c :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans hab hbc) hbc) (by omega)
      _ = c ^ 3 := by ring)

private theorem sum_fact_triple_ug {n a b c : ℕ} (P : OddPerfectParams n) (hab : a < b)
    (hbc : b < c) (hpf : P.index.primeFactors = {a, b, c}) :
    ∑ q ∈ P.index.primeFactors, P.m.factorization q =
      P.m.factorization a + P.m.factorization b + P.m.factorization c := by
  rw [hpf, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton, add_assoc]

private theorem fact_le_two_mul_m_ug {n x q : ℕ} (P : OddPerfectParams n)
    (hx : 0 < x) (hdvd : x ∣ P.index) : x.factorization q ≤ 2 * P.m.factorization q := by
  simpa only [Nat.factorization_pow, smul_apply, smul_eq_mul] using
    (Nat.factorization_le_iff_dvd hx.ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr
      (dvd_trans hdvd (index_dvd_m_sq_ug P)) q

private theorem nielsen_bound_of_bigOmega_le_ug {n q₀ k : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hk : bigOmega P.index ≤ k) :
    n < 2 ^ (4 ^ (k + 2)) :=
  lt_of_lt_of_le (alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀ hp_dvd).2.2
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem q0_mem_index_pf_ug {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) : q₀ ∈ P.index.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀,
    (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1,
    (index_pos_b5 P).ne'⟩

private theorem sigma_pp_supp_sub_ug {n q₀ q a b : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hq_ne : q ≠ q₀)
    (hpf_sub : ∀ r ∈ P.index.primeFactors, r = q ∨ r = a ∨ r = b) :
    (σ 1 (q ^ (2 * P.m.factorization q))).primeFactors ⊆ {a, b} := by
  have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀ hp_dvd hq_m hq_ne
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr; have hrσ := Nat.dvd_of_mem_primeFactors hr
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hpf_sub r (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrσ hσ_dvd, (index_pos_b5 P).ne'⟩) with
    rfl | rfl | rfl
  · exact absurd hrσ (not_dvd_sigma_self_b5 hrp)
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sigma_pow_abc_row_ug (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q e R N : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (he : 1 ≤ e) (hR : 0 < R) (hN : 2 ≤ N)
    (hsupp : ∀ r ∈ (σ 1 (q ^ (2 * e))).primeFactors, r ∣ R) :
    (q : ℝ) ^ ((2 * e - 1) * N - 2) < (max (K (1 / (N : ℝ))) 1) ^ N * (R : ℝ) ^ (N + 1) := by
  have hσ_pos := sigma_pp_pos_b5 hq (2 * e)
  set B : ℕ := (q - 1) * R * q
  have hrad : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ B := by
    refine radical_le_of_prime_dvd_b5 (Nat.mul_pos (Nat.mul_pos (by omega) hR) hq.pos) fun r hrp hrd ↦ ?_
    rw [one_mul] at hrd
    rcases hrp.dvd_mul.mp hrd with h1 | h2
    · rcases hrp.dvd_mul.mp h1 with hq1 | hrσ
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq1 R) q
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (hsupp r (Nat.mem_primeFactors.mpr ⟨hrp, hrσ, hσ_pos.ne'⟩)) _) q
    · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow h2) _
  have hB_lt : B < q ^ 2 * R := by
    calc B = ((q - 1) * q) * R := by dsimp only [B]; ring
      _ < q ^ 2 * R := Nat.mul_lt_mul_of_pos_right (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos) hR
  have habc := abc_nat_pow_e1o3 K hABC N Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos)
    (one_add_pred_mul_sigma_one_prime_pow hq (2 * e)) (Nat.coprime_one_left _) hrad (by omega)
  have hK_pos := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))).1
  rw [Nat.cast_pow, ← pow_mul] at habc
  have hpow := lt_of_lt_of_le (lt_trans habc (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by exact_mod_cast hB_lt : (B : ℝ) < (q : ℝ) ^ 2 * (R : ℝ))
      (Nat.cast_nonneg _) (by omega)) (pow_pos hK_pos N)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le (le_max_left _ (1 : ℝ)) N) (by positivity))
  have hexp : (2 * e + 1) * N = ((2 * e - 1) * N - 2) + 2 * (N + 1) := by
    have hge : 2 ≤ (2 * e - 1) * N := by have := Nat.mul_le_mul (by omega : 1 ≤ 2 * e - 1) hN; omega
    zify [hge, (by omega : 1 ≤ 2 * e)]; ring
  rw [hexp, pow_add, mul_pow, ← pow_mul] at hpow
  refine lt_of_mul_lt_mul_right (a := (q : ℝ) ^ (2 * (N + 1))) ?_ (by positivity)
  linarith [show (max (K (1 / (N : ℝ))) 1) ^ N * ((q : ℝ) ^ (2 * (N + 1)) * (R : ℝ) ^ (N + 1)) =
    (max (K (1 / (N : ℝ))) 1) ^ N * (R : ℝ) ^ (N + 1) * (q : ℝ) ^ (2 * (N + 1)) by ring]

private theorem sigma_pow_abc_96_pair_ug (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q e a b : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (he : 1 ≤ e) (ha : 0 < a) (hb : 0 < b)
    (hsub : (σ 1 (q ^ (2 * e))).primeFactors ⊆ {a, b}) :
    (q : ℝ) ^ ((2 * e - 1) * 96 - 2) < (max (K (1 / 96)) 1) ^ 96 * (a : ℝ) ^ 97 * (b : ℝ) ^ 97 := by
  have h := sigma_pow_abc_row_ug K hABC (N := 96) hq hq3 he (Nat.mul_pos ha hb) (by decide)
    fun r hr ↦ by
      have hm := hsub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact dvd_mul_right _ _; exact dvd_mul_left _ _
  rw [Nat.cast_mul, mul_pow, ← mul_assoc] at h; simpa only [Nat.cast_ofNat] using h

private theorem sigma_sq_abc_96_single_ug (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q q₀ u : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hq₀ : 0 < q₀) (heq : σ 1 (q ^ 2) = q₀ ^ u) :
    (q : ℝ) ^ 94 < (max (K (1 / 96)) 1) ^ 96 * (q₀ : ℝ) ^ 97 := by
  have h := sigma_pow_abc_row_ug K hABC (N := 96) hq hq3 (e := 1) le_rfl hq₀ (by decide)
    fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow
      (heq ▸ Nat.dvd_of_mem_primeFactors hr)
  simpa only [Nat.cast_ofNat] using h

private theorem elim_g_n96_row_ug (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (a b : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he5 : 5 ≤ P.m.factorization q₀) (hrad_eq : radical P.index = q₀ * a * b) :
    (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) <
      (max (K (1 / 96)) 1) ^ 288 * (a : ℝ) ^ 291 * (b : ℝ) ^ 291 := by
  have hq₀_p := Nat.prime_of_mem_primeFactors hq₀
  have hK_pos := (hABC (1 / 96) (by norm_num)).1
  set e₀ := P.m.factorization q₀; set M : ℝ := max (K (1 / 96)) 1
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd (1 / 96) (by norm_num)
  dsimp only at hu
  rw [show radical P.index / q₀ = a * b by rw [hrad_eq, mul_assoc, Nat.mul_div_right _ hq₀_p.pos]] at hu
  have hpow := pow_lt_pow_left₀ (lt_of_lt_of_le hu (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le (le_max_left _ (1 : ℝ)) 3) (by positivity))
    (by positivity))) (by positivity) (by decide : 96 ≠ 0)
  have h1 : (((a * b : ℕ) : ℝ) ^ (3 + 3 * (1 / 96 : ℝ))) ^ 96 = (a : ℝ) ^ 291 * (b : ℝ) ^ 291 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (3 + 3 * (1 / 96 : ℝ)) * (96 : ℕ) = ((291 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_mul, mul_pow]
  have h2 : ((q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96 : ℝ))) ^ 96 =
      (q₀ : ℝ) ^ ((2 * e₀ + 7) * 96 + (4 * e₀ + 8)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96 : ℝ)) * (96 : ℕ) =
        (((2 * e₀ + 7) * 96 + (4 * e₀ + 8) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [← pow_mul, mul_pow, mul_pow, ← pow_mul M 3 96, h1, h2,
    show (4 * e₀ + 2) * 96 = (188 * e₀ - 488) + ((2 * e₀ + 7) * 96 + (4 * e₀ + 8)) by omega, pow_add] at hpow
  refine lt_of_mul_lt_mul_right (a := (q₀ : ℝ) ^ ((2 * e₀ + 7) * 96 + (4 * e₀ + 8))) ?_ (by positivity)
  linarith [show M ^ (3 * 96) * ((a : ℝ) ^ 291 * (b : ℝ) ^ 291) * (q₀ : ℝ) ^ ((2 * e₀ + 7) * 96 + (4 * e₀ + 8)) =
    M ^ 288 * (a : ℝ) ^ 291 * (b : ℝ) ^ 291 * (q₀ : ℝ) ^ ((2 * e₀ + 7) * 96 + (4 * e₀ + 8)) by ring]

private theorem lp_dual3_rad_bound_ug {x y z M : ℝ}
    {a1 b1 c1 k1 a2 b2 c2 k2 a3 b3 c3 k3 v1 v2 v3 D E : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hM : 1 ≤ M)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0)
    (h1 : x ^ a1 < M ^ k1 * y ^ b1 * z ^ c1) (h2 : y ^ b2 < M ^ k2 * x ^ a2 * z ^ c2)
    (h3 : z ^ c3 < M ^ k3 * x ^ a3 * y ^ b3)
    (hx_e : D + (v2 * a2 + v3 * a3) ≤ v1 * a1) (hy_e : D + (v1 * b1 + v3 * b3) ≤ v2 * b2)
    (hz_e : D + (v1 * c1 + v2 * c2) ≤ v3 * c3) (hM_e : v1 * k1 + v2 * k2 + v3 * k3 ≤ E * D) :
    x * y * z < M ^ E := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hmul := mul_lt_mul'' (mul_lt_mul'' (pow_lt_pow_left₀ h1 (by positivity) hv1)
    (pow_lt_pow_left₀ h2 (by positivity) hv2) (by positivity) (by positivity))
    (pow_lt_pow_left₀ h3 (by positivity) hv3) (by positivity) (by positivity)
  set P : ℝ := x ^ (v2 * a2 + v3 * a3) * y ^ (v1 * b1 + v3 * b3) * z ^ (v1 * c1 + v2 * c2)
  have hL : (x * y * z) ^ D * P ≤ (x ^ a1) ^ v1 * (y ^ b2) ^ v2 * (z ^ c3) ^ v3 := by
    calc (x * y * z) ^ D * P
        = (x ^ D * x ^ (v2 * a2 + v3 * a3)) * (y ^ D * y ^ (v1 * b1 + v3 * b3)) *
            (z ^ D * z ^ (v1 * c1 + v2 * c2)) := by dsimp only [P]; rw [mul_pow, mul_pow]; ring
      _ ≤ x ^ (v1 * a1) * y ^ (v2 * b2) * z ^ (v3 * c3) :=
          mul_le_mul (mul_le_mul (pow_add x D _ ▸ pow_le_pow_right₀ hx hx_e)
            (pow_add y D _ ▸ pow_le_pow_right₀ hy hy_e) (by positivity) (by positivity))
            (pow_add z D _ ▸ pow_le_pow_right₀ hz hz_e) (by positivity) (by positivity)
      _ = (x ^ a1) ^ v1 * (y ^ b2) ^ v2 * (z ^ c3) ^ v3 := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm a1 v1, mul_comm b2 v2, mul_comm c3 v3]
  have hR : (M ^ k1 * y ^ b1 * z ^ c1) ^ v1 * (M ^ k2 * x ^ a2 * z ^ c2) ^ v2 *
        (M ^ k3 * x ^ a3 * y ^ b3) ^ v3 = M ^ (v1 * k1 + v2 * k2 + v3 * k3) * P := by
    dsimp only [P]; simp only [mul_pow, ← pow_mul]; rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    rw [mul_comm k1 v1, mul_comm k2 v2, mul_comm k3 v3, mul_comm a2 v2, mul_comm a3 v3,
      mul_comm b1 v1, mul_comm b3 v3, mul_comm c1 v1, mul_comm c2 v2]; ring
  exact lt_of_pow_lt_pow_left₀ D (by positivity) (lt_of_lt_of_le
    (lt_of_mul_lt_mul_right (hR ▸ lt_of_le_of_lt hL hmul) (by dsimp only [P]; positivity))
    (by rw [← pow_mul]; exact pow_le_pow_right₀ hM hM_e))

private theorem non_max_e3_ge_two_rad_bound_ug (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ a b q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hab : a < b) (hb3 : b < q₃) (hpf_d : P.index.primeFactors = {a, b, q₃})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq3_ne : q₃ ≠ q₀) (he3 : 2 ≤ P.m.factorization q₃) :
    (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 4 := by
  have hω3 : omega P.index = 3 := by
    unfold omega; rw [hpf_d,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
  have hq3_5 : (q₃ : ℝ) ^ 5 < (max (K (1 / 24)) 1) ^ 6 :=
    lt_of_lt_of_le ((alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
      (by decide) hω3 q₀ hq₀ hp_dvd q₃
      (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
      (fun q hq ↦ by rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      hq3_ne (by omega)).2 rfl).1
      (pow_le_pow_left₀ (hABC (1 / 24) (by norm_num)).1.le (le_max_left _ _) 6)
  refine lt_pow_of_pow_lt_pow_e1o3 (le_max_right _ _) (by decide : 0 < 5) ?_ (by decide : 18 ≤ 4 * 5)
  calc (radical P.index : ℝ) ^ 5
      < ((q₃ : ℝ) ^ 3) ^ 5 := pow_lt_pow_left₀ (rad_lt_top_cube_ug hab hb3 hpf_d) (Nat.cast_nonneg _) (by decide)
    _ = ((q₃ : ℝ) ^ 5) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < ((max (K (1 / 24)) 1) ^ 6) ^ 3 := pow_lt_pow_left₀ hq3_5 (by positivity) (by decide)
    _ = (max (K (1 / 24)) 1) ^ 18 := by rw [← pow_mul]

/-! ### Block 1 — `100%` Closure of `q₀ = q_min` (`q₀ < q₂ < q₃`, all `e₀ ≥ 1`, unbounded `g`) -/

private theorem q0_min_rad_or_bigOmega_ug (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀₂ : q₀ < q₂) (hq₂₃ : q₂ < q₃) (hpf_d : P.index.primeFactors = {q₀, q₂, q₃})
    (hq₀_m : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    (radical P.index : ℝ) < max ((max (K (1 / 24)) 1) ^ 10) ((max (K (1 / 96)) 1) ^ 102) ∨
    bigOmega P.index ≤ 34 := by
  set M24 : ℝ := max (K (1 / 24)) 1; set M96 : ℝ := max (K (1 / 96)) 1
  have hM24_1 : 1 ≤ M24 := le_max_right _ _; have hM96_1 : 1 ≤ M96 := le_max_right _ _
  obtain ⟨hq₀_p, hq₀_odd, _, _, _⟩ :=
    prime_info_of_mem_index_ug hodd P q₀ (by rw [hpf_d]; simp only [Finset.mem_insert, true_or])
  obtain ⟨hq₂_p, _, hq₂_3, hq₂_m, he₂_pos⟩ := prime_info_of_mem_index_ug hodd P q₂
    (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  obtain ⟨hq₃_p, _, hq₃_3, hq₃_m, he₃_pos⟩ := prime_info_of_mem_index_ug hodd P q₃
    (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  set e₀ := P.m.factorization q₀; set e₂ := P.m.factorization q₂; set e₃ := P.m.factorization q₃
  have hrad_eq : radical P.index = q₀ * q₂ * q₃ := radical_triple_ug hq₀₂ hq₂₃ hpf_d
  by_cases he3_ge2 : 2 ≤ e₃
  · exact Or.inl (lt_of_lt_of_le (lt_of_lt_of_le (non_max_e3_ge_two_rad_bound_ug K hABC hodd hperf P
      hα1 hq₀₂ hq₂₃ hpf_d hq₀_m hp_dvd (by omega) he3_ge2) (pow_le_pow_right₀ hM24_1 (by decide))) (le_max_left _ _))
  · have he3_eq1 : e₃ = 1 := by omega
    have hsub2 : (σ 1 (q₂ ^ (2 * e₂))).primeFactors ⊆ {q₀, q₃} :=
      sigma_pp_supp_sub_ug P hα1 hq₀_m hp_dvd hq₂_m (by omega) fun r hr ↦ by
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr; tauto
    have hsub3 : (σ 1 (q₃ ^ (2 * e₃))).primeFactors ⊆ {q₀, q₂} :=
      sigma_pp_supp_sub_ug P hα1 hq₀_m hp_dvd hq₃_m (by omega) fun r hr ↦ by
        rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr; tauto
    have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hq₂_m (by omega)
    have hσ3_dvd := sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hq₃_m (by omega)
    have hσ2_eq := sigma_eq_two_primes_b5 (by omega) (sigma_pp_pos_b5 hq₂_p (2 * e₂)) hsub2
    have hσ3_eq := sigma_eq_two_primes_b5 (by omega) (sigma_pp_pos_b5 hq₃_p (2 * e₃)) hsub3
    set u := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀; set a₃ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₃
    set a₀ := (σ 1 (q₃ ^ (2 * e₃))).factorization q₀; set b₂ := (σ 1 (q₃ ^ (2 * e₃))).factorization q₂
    have hu_le : u ≤ 2 * e₀ := fact_le_two_mul_m_ug P (sigma_pp_pos_b5 hq₂_p _) hσ2_dvd
    have ha3_le : a₃ ≤ 2 := by
      have h : a₃ ≤ 2 * e₃ := fact_le_two_mul_m_ug P (sigma_pp_pos_b5 hq₂_p _) hσ2_dvd; omega
    have hb2_le : b₂ ≤ 2 * e₂ := fact_le_two_mul_m_ug P (sigma_pp_pos_b5 hq₃_p _) hσ3_dvd
    by_cases he0_le7 : e₀ ≤ 7
    · by_cases he2_small : e₂ ≤ e₀ + 2
      · right
        have hΩ := (alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd).2.1
        rw [sum_fact_triple_ug P hq₀₂ hq₂₃ hpf_d] at hΩ; omega
      · left; refine lt_of_lt_of_le ?_ (le_max_left _ _)
        have hq2_cube_lt : q₂ ^ 3 < q₃ := by
          have h1 : q₂ ^ (2 * e₀ + 6) ≤ q₂ ^ (2 * e₂) := Nat.pow_le_pow_right hq₂_p.pos (by omega)
          have h2 : q₂ ^ (2 * e₂) < q₀ ^ u * q₃ ^ a₃ := hσ2_eq ▸ prime_pow_lt_sigma_b5 hq₂_p (by omega)
          have h3 : q₀ ^ u * q₃ ^ a₃ ≤ q₂ ^ (2 * e₀) * q₃ ^ 2 := Nat.mul_le_mul (le_trans
            (Nat.pow_le_pow_right hq₀_p.pos hu_le) (Nat.pow_le_pow_left hq₀₂.le (2 * e₀))) (Nat.pow_le_pow_right hq₃_p.pos ha3_le)
          have h4 : q₂ ^ (2 * e₀) * q₂ ^ 6 < q₂ ^ (2 * e₀) * q₃ ^ 2 := by rw [← pow_add]; omega
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le q₃) (by rw [← pow_mul]; exact Nat.lt_of_mul_lt_mul_left h4)
        have hrow3 := sigma_pow_abc_row_ug K hABC (N := 24) hq₃_p hq₃_3 he₃_pos (Nat.mul_pos hq₀_p.pos hq₂_p.pos)
          (by decide) fun r hr ↦ by
            have hm := hsub3 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl; exact dvd_mul_right _ _; exact dvd_mul_left _ _
        rw [he3_eq1] at hrow3
        have hq3_22 : (q₃ : ℝ) ^ 22 < M24 ^ 24 * (q₂ : ℝ) ^ 50 := by
          have hq02 : ((q₀ * q₂ : ℕ) : ℝ) < (q₂ : ℝ) ^ 2 := by
            exact_mod_cast (show q₀ * q₂ < q₂ ^ 2 by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hq₀₂ hq₂_p.pos)
          calc (q₃ : ℝ) ^ 22 < M24 ^ 24 * ((q₀ * q₂ : ℕ) : ℝ) ^ 25 := by simpa only [Nat.cast_ofNat] using hrow3
            _ < M24 ^ 24 * ((q₂ : ℝ) ^ 2) ^ 25 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq02 (Nat.cast_nonneg _) (by decide)) (by positivity)
            _ = M24 ^ 24 * (q₂ : ℝ) ^ 50 := by rw [← pow_mul]
        have hq2_lt : (q₂ : ℝ) < M24 ^ 2 := by
          have h66 : (q₂ : ℝ) ^ 16 * (q₂ : ℝ) ^ 50 < M24 ^ 24 * (q₂ : ℝ) ^ 50 := by
            rw [← pow_add]
            have hc := pow_lt_pow_left₀ (by exact_mod_cast hq2_cube_lt : (q₂ : ℝ) ^ 3 < (q₃ : ℝ)) (by positivity) (by decide : 22 ≠ 0)
            rw [← pow_mul] at hc; exact lt_trans hc hq3_22
          exact lt_pow_of_pow_lt_pow_e1o3 hM24_1 (by decide) (lt_of_mul_lt_mul_right h66 (by positivity)) (by decide)
        have hq3_lt : (q₃ : ℝ) < M24 ^ 6 := by
          have h124 : (q₃ : ℝ) ^ 22 < M24 ^ 124 := by
            have hpow := pow_lt_pow_left₀ hq2_lt (Nat.cast_nonneg _) (by decide : 50 ≠ 0); rw [← pow_mul] at hpow
            calc (q₃ : ℝ) ^ 22 < M24 ^ 24 * (q₂ : ℝ) ^ 50 := hq3_22
              _ < M24 ^ 24 * M24 ^ 100 := mul_lt_mul_of_pos_left hpow (by positivity)
              _ = M24 ^ 124 := by rw [← pow_add]
          exact lt_pow_of_pow_lt_pow_e1o3 hM24_1 (by decide) h124 (by decide)
        rw [show (radical P.index : ℝ) = (q₀ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by rw [hrad_eq]; push_cast; rfl]
        calc (q₀ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) < (q₂ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hq₀₂) (by positivity)) (by positivity)
          _ < M24 ^ 2 * M24 ^ 2 * M24 ^ 6 :=
              mul_lt_mul'' (mul_lt_mul'' hq2_lt hq2_lt (by positivity) (by positivity)) hq3_lt (by positivity) (by positivity)
          _ = M24 ^ 10 := by ring
    · left; refine lt_of_lt_of_le ?_ (le_max_right _ _)
      have hq0_1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
      have hq2_1 : (1 : ℝ) ≤ (q₂ : ℝ) := Nat.one_le_cast.mpr hq₂_p.one_le
      have hq3_1 : (1 : ℝ) ≤ (q₃ : ℝ) := Nat.one_le_cast.mpr hq₃_p.one_le
      have hrow0 : (q₀ : ℝ) ^ 1016 < M96 ^ 288 * (q₂ : ℝ) ^ 291 * (q₃ : ℝ) ^ 291 :=
        lt_of_le_of_lt (pow_le_pow_right₀ hq0_1 (by omega : 1016 ≤ 188 * e₀ - 488))
          (elim_g_n96_row_ug K hABC q₂ q₃ hodd hperf P hα1 hq₀_m hp_dvd (by omega) hrad_eq)
      have hrow3 : (q₃ : ℝ) ^ 94 < M96 ^ 96 * (q₀ : ℝ) ^ 97 * (q₂ : ℝ) ^ 97 := by
        have h := sigma_pow_abc_96_pair_ug K hABC hq₃_p hq₃_3 he₃_pos hq₀_p.pos hq₂_p.pos hsub3; rwa [he3_eq1] at h
      have hrad_cast : (radical P.index : ℝ) = (q₀ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) := by rw [hrad_eq]; push_cast; rfl
      by_cases he2_ge2 : 2 ≤ e₂
      · rw [hrad_cast] -- Case 1 (`e₀ ≥ 8, e₂ ≥ 2, e₃ = 1`): LP dual `[3, 10, 20]`.
        exact lp_dual3_rad_bound_ug (v1 := 3) (v2 := 10) (v3 := 20) (D := 37) (E := 102) hq0_1 hq2_1 hq3_1 hM96_1
          (by decide) (by decide) (by decide) hrow0
          (lt_of_le_of_lt (pow_le_pow_right₀ hq2_1 (by omega : 286 ≤ (2 * e₂ - 1) * 96 - 2))
            (sigma_pow_abc_96_pair_ug K hABC hq₂_p hq₂_3 he₂_pos hq₀_p.pos hq₃_p.pos hsub2))
          hrow3 (by decide) (by decide) (by decide) (by decide)
      · have he2_eq1 : e₂ = 1 := by omega
        by_cases ha3_0 : a₃ = 0
        · -- Case 2 (`e₀ ≥ 8, e₂ = 1, e₃ = 1, a₃ = 0`): LP dual `[3, 20, 10]`.
          have hrow2 : (q₂ : ℝ) ^ 94 < M96 ^ 96 * (q₀ : ℝ) ^ 97 * (q₃ : ℝ) ^ 0 := by
            simpa only [pow_zero, mul_one] using sigma_sq_abc_96_single_ug K hABC hq₂_p hq₂_3 hq₀_p.pos
              (by simpa only [he2_eq1, mul_one, ha3_0, pow_zero, mul_one] using hσ2_eq)
          rw [hrad_cast]
          exact lp_dual3_rad_bound_ug (v1 := 3) (v2 := 20) (v3 := 10) (D := 37) (E := 102) hq0_1 hq2_1 hq3_1 hM96_1
            (by decide) (by decide) (by decide) hrow0 hrow2 hrow3 (by decide) (by decide) (by decide) (by decide)
        · by_cases hb2_0 : b₂ = 0
          · -- Case 3 (`e₀ ≥ 8, e₂ = 1, e₃ = 1, b₂ = 0`): 2-var elimination ⇒ `q₃ < M₉₆^4`.
            have hrow3_q0 := sigma_sq_abc_96_single_ug K hABC hq₃_p hq₃_3 hq₀_p.pos
              (by simpa only [he3_eq1, mul_one, hb2_0, pow_zero, mul_one] using hσ3_eq)
            have hrow0_2 : (q₀ : ℝ) ^ 1016 < M96 ^ 288 * (q₃ : ℝ) ^ 582 := by
              have hq23_p := pow_lt_pow_left₀ (by exact_mod_cast hq₂₃ : (q₂ : ℝ) < (q₃ : ℝ)) (Nat.cast_nonneg _) (by decide : 291 ≠ 0)
              calc (q₀ : ℝ) ^ 1016 < M96 ^ 288 * (q₂ : ℝ) ^ 291 * (q₃ : ℝ) ^ 291 := hrow0
                _ < M96 ^ 288 * (q₃ : ℝ) ^ 291 * (q₃ : ℝ) ^ 291 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq23_p (by positivity)) (by positivity)
                _ = M96 ^ 288 * (q₃ : ℝ) ^ 582 := by rw [mul_assoc, ← pow_add]
            have helim := real_pow_elim_two_e1o3 (by positivity) (by positivity) (by positivity) (by positivity)
              (by decide) (by decide) hrow3_q0 hrow0_2 (by decide)
            rw [← pow_mul, ← pow_mul, ← pow_add] at helim
            have hq3_lt : (q₃ : ℝ) < M96 ^ 4 := lt_pow_of_pow_lt_pow_e1o3 hM96_1 (by decide) helim (by decide)
            calc (radical P.index : ℝ) < (q₃ : ℝ) ^ 3 := rad_lt_top_cube_ug hq₀₂ hq₂₃ hpf_d
              _ < (M96 ^ 4) ^ 3 := pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by decide)
              _ ≤ M96 ^ 102 := by rw [← pow_mul]; exact pow_le_pow_right₀ hM96_1 (by decide)
          · exfalso -- Pure `ℕ` mutual-`Φ₃` annihilation (`a₃ = 1, b₂ ∈ {1, 2}, a₀ ≥ 1`).
            have hphi : ∀ {p : ℕ}, p.Prime → σ 1 (p ^ 2) = p ^ 2 + p + 1 := fun hp ↦ by
              rw [sigma_one_prime_pow hp]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
            have heq1_raw : q₂ ^ 2 + q₂ + 1 = q₀ ^ u * q₃ ^ a₃ := by simpa only [he2_eq1, mul_one, hphi hq₂_p] using hσ2_eq
            have heq2_raw : q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q₂ ^ b₂ := by simpa only [he3_eq1, mul_one, hphi hq₃_p] using hσ3_eq
            have ha3_eq1 : a₃ = 1 := by
              by_contra hne1
              have := le_trans (Nat.pow_le_pow_right hq₃_p.pos (by omega : 2 ≤ a₃)) (Nat.le_mul_of_pos_left _ (pow_pos hq₀_p.pos u)); nlinarith
            have ha0_ge1 : 1 ≤ a₀ := by
              by_contra h0; rw [show a₀ = 0 by omega, pow_zero, one_mul] at heq2_raw
              have := Nat.pow_le_pow_right hq₂_p.pos (by omega : b₂ ≤ 2); nlinarith
            exact lock_c_sector2_eb1_e31_mutual_phi3_impossible_pure_nat hq₀_p hq₂_p hq₃_p
              hq₀_odd hq₀₂ hq₂₃ ha0_ge1 (by omega) (by rwa [ha3_eq1, pow_one] at heq1_raw) heq2_raw

/-- **Block 1 (0-`Poly`, Unbounded `g`, `100%` of `q₀ = q_min`)**:
Under `EffectiveABCConjectureStmt K` alone, every odd perfect number with `P.α = 1`,
`P.index.primeFactors = {q₀, q₂, q₃}` (`q₀ < q₂ < q₃`), and `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`
(all `e₀ ≥ 1`, unbounded cofactor `g`) satisfies `n < B`. -/
theorem lock_c_omega_three_q0_min_unbounded_g_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n q₀ q₂ q₃ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ < q₂ → q₂ < q₃ → P.index.primeFactors = {q₀, q₂, q₃} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → n < B := by
  obtain ⟨R, hR⟩ := exists_nat_gt (max ((max (K (1 / 24)) 1) ^ 10) ((max (K (1 / 96)) 1) ^ 102))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  refine ⟨max B_rad (2 ^ (4 ^ (34 + 2))), fun n q₀ q₂ q₃ hodd hperf P hα1 hq₀₂ hq₂₃ hpf hq₀ hp ↦ ?_⟩
  rcases q0_min_rad_or_bigOmega_ug K hABC hodd hperf P hα1 hq₀₂ hq₂₃ hpf hq₀ hp with hrad | hΩ
  · exact lt_of_lt_of_le (hB_rad n hodd hperf P (le_of_lt (Nat.cast_lt.mp (lt_trans hrad hR)))) (le_max_left _ _)
  · exact lt_of_lt_of_le (nielsen_bound_of_bigOmega_le_ug hodd hperf P hα1 hq₀ hp hΩ) (le_max_right _ _)

/-! ### Block 2 — `100%` Closure of `5 ≤ e₀` (`ω(d) = 3`, all `q₀`, unbounded `g`) -/

private theorem q0_mid_e0_ge_five_rad_or_bigOmega_ug (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₀ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₀ : q₁ < q₀) (hq₀₃ : q₀ < q₃) (hpf_d : P.index.primeFactors = {q₁, q₀, q₃})
    (hq₀_m : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he5 : 5 ≤ P.m.factorization q₀) :
    (radical P.index : ℝ) < max ((max (K (1 / 24)) 1) ^ 10) ((max (K (1 / 96)) 1) ^ 181) ∨
    bigOmega P.index ≤ 22 := by
  set M24 : ℝ := max (K (1 / 24)) 1; set M96 : ℝ := max (K (1 / 96)) 1
  have hM24_1 : 1 ≤ M24 := le_max_right _ _; have hM96_1 : 1 ≤ M96 := le_max_right _ _
  obtain ⟨hq₁_p, _, hq₁_3, hq₁_m, he₁_pos⟩ :=
    prime_info_of_mem_index_ug hodd P q₁ (by rw [hpf_d]; simp only [Finset.mem_insert, true_or])
  obtain ⟨hq₀_p, _, _, _, _⟩ := prime_info_of_mem_index_ug hodd P q₀
    (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  obtain ⟨hq₃_p, _, hq₃_3, hq₃_m, he₃_pos⟩ := prime_info_of_mem_index_ug hodd P q₃
    (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  set e₁ := P.m.factorization q₁; set e₀ := P.m.factorization q₀; set e₃ := P.m.factorization q₃
  have hrad_eq : radical P.index = q₁ * q₀ * q₃ := radical_triple_ug hq₁₀ hq₀₃ hpf_d
  by_cases he3_ge2 : 2 ≤ e₃
  · exact Or.inl (lt_of_lt_of_le (lt_of_lt_of_le (non_max_e3_ge_two_rad_bound_ug K hABC hodd hperf P
      hα1 hq₁₀ hq₀₃ hpf_d hq₀_m hp_dvd (by omega) he3_ge2) (pow_le_pow_right₀ hM24_1 (by decide))) (le_max_left _ _))
  · have he3_eq1 : e₃ = 1 := by omega
    have hq1_1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
    have hq0_1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
    have hq3_1 : (1 : ℝ) ≤ (q₃ : ℝ) := Nat.one_le_cast.mpr hq₃_p.one_le
    have hsub1 : (σ 1 (q₁ ^ (2 * e₁))).primeFactors ⊆ {q₀, q₃} := sigma_pp_supp_sub_ug P hα1 hq₀_m
      hp_dvd hq₁_m (by omega) fun r hr ↦ by rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr; tauto
    have hsub3 : (σ 1 (q₃ ^ (2 * e₃))).primeFactors ⊆ {q₁, q₀} := sigma_pp_supp_sub_ug P hα1 hq₀_m
      hp_dvd hq₃_m (by omega) fun r hr ↦ by rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr; tauto
    have hrow0_raw := elim_g_n96_row_ug K hABC q₁ q₃ hodd hperf P hα1 hq₀_m hp_dvd he5 (by rw [hrad_eq]; ring)
    have hrow3 : (q₃ : ℝ) ^ 94 < M96 ^ 96 * (q₁ : ℝ) ^ 97 * (q₀ : ℝ) ^ 97 := by
      have h := sigma_pow_abc_96_pair_ug K hABC hq₃_p hq₃_3 he₃_pos hq₁_p.pos hq₀_p.pos hsub3; rwa [he3_eq1] at h
    by_cases he0_ge8 : 8 ≤ e₀
    · left; refine lt_of_lt_of_le ?_ (le_max_right _ _) -- Case 4 (`e₀ ≥ 8`): 2-var elimination ⇒ `q₃ < M₉₆^11`.
      have hrow0_725 : (q₀ : ℝ) ^ 725 < M96 ^ 288 * (q₃ : ℝ) ^ 291 := by
        have hq10_p := pow_lt_pow_left₀ (by exact_mod_cast hq₁₀ : (q₁ : ℝ) < (q₀ : ℝ)) (Nat.cast_nonneg _) (by decide : 291 ≠ 0)
        refine lt_of_mul_lt_mul_right (a := (q₀ : ℝ) ^ 291) ?_ (by positivity)
        calc (q₀ : ℝ) ^ 725 * (q₀ : ℝ) ^ 291 = (q₀ : ℝ) ^ 1016 := by rw [← pow_add]
          _ < M96 ^ 288 * (q₁ : ℝ) ^ 291 * (q₃ : ℝ) ^ 291 :=
              lt_of_le_of_lt (pow_le_pow_right₀ hq0_1 (by omega : 1016 ≤ 188 * e₀ - 488)) hrow0_raw
          _ < M96 ^ 288 * (q₀ : ℝ) ^ 291 * (q₃ : ℝ) ^ 291 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq10_p (by positivity)) (by positivity)
          _ = M96 ^ 288 * (q₃ : ℝ) ^ 291 * (q₀ : ℝ) ^ 291 := by ring
      have hrow3_194 : (q₃ : ℝ) ^ 94 < M96 ^ 96 * (q₀ : ℝ) ^ 194 := by
        have hq10_p := pow_lt_pow_left₀ (by exact_mod_cast hq₁₀ : (q₁ : ℝ) < (q₀ : ℝ)) (Nat.cast_nonneg _) (by decide : 97 ≠ 0)
        calc (q₃ : ℝ) ^ 94 < M96 ^ 96 * (q₁ : ℝ) ^ 97 * (q₀ : ℝ) ^ 97 := hrow3
          _ < M96 ^ 96 * (q₀ : ℝ) ^ 97 * (q₀ : ℝ) ^ 97 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq10_p (by positivity)) (by positivity)
          _ = M96 ^ 96 * (q₀ : ℝ) ^ 194 := by rw [mul_assoc, ← pow_add]
      have helim := real_pow_elim_two_e1o3 (by positivity) (by positivity) (by positivity) (by positivity)
        (by decide) (by decide) hrow3_194 hrow0_725 (by decide)
      rw [← pow_mul, ← pow_mul, ← pow_add] at helim
      have hq3_lt : (q₃ : ℝ) < M96 ^ 11 := lt_pow_of_pow_lt_pow_e1o3 hM96_1 (by decide) helim (by decide)
      calc (radical P.index : ℝ) < (q₃ : ℝ) ^ 3 := rad_lt_top_cube_ug hq₁₀ hq₀₃ hpf_d
        _ < (M96 ^ 11) ^ 3 := pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by decide)
        _ ≤ M96 ^ 181 := by rw [← pow_mul]; exact pow_le_pow_right₀ hM96_1 (by decide)
    · by_cases hsmall : e₀ + e₁ ≤ 10 -- Farkas-fix Nielsen (`e₀ + e₁ ≤ 10 ⇒ Ω(d) ≤ 22`), else Cases 5 & 6.
      · right
        have hΩ := (alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd).2.1
        rw [sum_fact_triple_ug P hq₁₀ hq₀₃ hpf_d] at hΩ; omega
      · left; refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have hrow1_raw := sigma_pow_abc_96_pair_ug K hABC hq₁_p hq₁_3 he₁_pos hq₀_p.pos hq₃_p.pos hsub1
        rw [show (radical P.index : ℝ) = (q₁ : ℝ) * (q₀ : ℝ) * (q₃ : ℝ) by rw [hrad_eq]; push_cast; rfl]
        by_cases he0_ge6 : 6 ≤ e₀
        · exact lp_dual3_rad_bound_ug (v1 := 8) (v2 := 5) (v3 := 24) (D := 25) (E := 181) hq1_1 hq0_1 hq3_1 hM96_1
            (by decide) (by decide) (by decide)
            (lt_of_le_of_lt (pow_le_pow_right₀ hq1_1 (by omega : 478 ≤ (2 * e₁ - 1) * 96 - 2)) hrow1_raw)
            (lt_of_le_of_lt (pow_le_pow_right₀ hq0_1 (by omega : 640 ≤ 188 * e₀ - 488)) hrow0_raw)
            hrow3 (by decide) (by decide) (by decide) (by decide)
        · exact lt_of_lt_of_le (lp_dual3_rad_bound_ug (v1 := 4) (v2 := 6) (v3 := 23) (D := 28) (E := 155)
            hq1_1 hq0_1 hq3_1 hM96_1 (by decide) (by decide) (by decide)
            (lt_of_le_of_lt (pow_le_pow_right₀ hq1_1 (by omega : 1054 ≤ (2 * e₁ - 1) * 96 - 2)) hrow1_raw)
            (lt_of_le_of_lt (pow_le_pow_right₀ hq0_1 (by omega : 452 ≤ 188 * e₀ - 488)) hrow0_raw)
            hrow3 (by decide) (by decide) (by decide) (by decide)) (pow_le_pow_right₀ hM96_1 (by decide))

/-- **Block 2 (0-`Poly`, Unbounded `g`, `100%` of `5 ≤ e₀` across ALL `q₀`)**:
Under `EffectiveABCConjectureStmt K` alone, every odd perfect number with `P.α = 1`,
`omega P.index = 3`, `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`, and `5 ≤ e₀` (all `q₀ ∈ {q_min, q_mid, q_max}`,
unbounded cofactor `g`) satisfies `n < B`. -/
theorem lock_c_omega_three_e0_ge_five_unbounded_g_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → omega P.index = 3 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → 5 ≤ P.m.factorization q₀ → n < B := by
  obtain ⟨R, hR⟩ := exists_nat_gt (max ((max (K (1 / 24)) 1) ^ 10) ((max (K (1 / 96)) 1) ^ 181))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  refine ⟨max B_rad (2 ^ (4 ^ (34 + 2))), fun n q₀ hodd hperf P hα1 hω3 hq₀ hp he5 ↦ ?_⟩
  have hM96_1 : (1 : ℝ) ≤ max (K (1 / 96)) 1 := le_max_right _ _
  have hclose : (radical P.index : ℝ) < max ((max (K (1 / 24)) 1) ^ 10) ((max (K (1 / 96)) 1) ^ 181) →
      n < max B_rad (2 ^ (4 ^ (34 + 2))) := fun hrad ↦ lt_of_lt_of_le
    (hB_rad n hodd hperf P (le_of_lt (Nat.cast_lt.mp (lt_trans hrad hR)))) (le_max_left _ _)
  obtain ⟨a, b, c, hab, hbc, hpf⟩ := primeFactors_eq_triple_ug hω3
  have hq₀_d := q0_mem_index_pf_ug hodd hperf P hα1 hq₀ hp
  rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq₀_d
  rcases hq₀_d with rfl | rfl | rfl
  · rcases q0_min_rad_or_bigOmega_ug K hABC hodd hperf P hα1 hab hbc hpf hq₀ hp with h | hΩ
    · exact hclose (lt_of_lt_of_le h (max_le_max le_rfl (pow_le_pow_right₀ hM96_1 (by decide))))
    · exact lt_of_lt_of_le (nielsen_bound_of_bigOmega_le_ug hodd hperf P hα1 hq₀ hp hΩ) (le_max_right _ _)
  · rcases q0_mid_e0_ge_five_rad_or_bigOmega_ug K hABC hodd hperf P hα1 hab hbc hpf hq₀ hp he5 with h | hΩ
    · exact hclose h
    · exact lt_of_lt_of_le (nielsen_bound_of_bigOmega_le_ug hodd hperf P hα1 hq₀ hp (by omega)) (le_max_right _ _)
  · exact hclose (lt_of_lt_of_le (lt_of_lt_of_le (alpha_one_omega_three_e0_ge_five_any_g_abc K hABC
      n hodd hperf P hα1 a b q₀ hab hbc hpf hq₀ hp he5).2 (pow_le_pow_right₀ hM96_1 (by decide)))
      (le_max_right _ _))

/-! ### Block 3 — Master Unbounded-`g` Zero-`Poly` Collapse & Anti-Spoof Filter -/

/-- **Block 3 (Master Unbounded-`g` Zero-`Poly` Collapse for `α = 1, ω(d) = 3`)**:
Under `EffectiveABCConjectureStmt K` alone (0 `Poly`, unbounded `g ≥ 1`), every odd perfect
number `n ≥ B` with `P.α = 1`, `omega P.index = 3`, `q₀ ∈ P.m.primeFactors`, and
`P.p ∣ σ 1 (q₀ ^ (2 * e₀))` satisfies `q₀ ∈ {q_mid, q_max}`, `e₀ ∈ {2, 3}`, and
`q₀ = q_mid → e_max = 1`. -/
theorem lock_c_omega_three_unbounded_g_master_collapse_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → omega P.index = 3 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → B ≤ n →
      ∃ q₁ q₂ q₃ : ℕ,
        q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} ∧
        (q₀ = q₂ ∨ q₀ = q₃) ∧ (P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3) ∧
        (q₀ = q₂ → P.m.factorization q₃ = 1) := by
  set R_real : ℝ := max (max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33)
    ((max (K (1 / 96)) 1) ^ 181)) (K (1 / (480 : ℝ)) ^ 317)
  obtain ⟨R, hR⟩ := exists_nat_gt R_real
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  obtain ⟨B_qmin, hB_qmin⟩ := lock_c_omega_three_q0_min_unbounded_g_closed_of_effective_abc K hABC
  obtain ⟨B_e5, hB_e5⟩ := lock_c_omega_three_e0_ge_five_unbounded_g_closed_of_effective_abc K hABC
  refine ⟨max (max B_rad B_qmin) B_e5, fun n q₀ hodd hperf P hα1 hω3 hq₀ hp hnB ↦ ?_⟩
  have hM24_1 : (1 : ℝ) ≤ max (K (1 / 24)) 1 := le_max_right _ _
  have hM96_1 : (1 : ℝ) ≤ max (K (1 / 96)) 1 := le_max_right _ _
  have hkill_rad : (radical P.index : ℝ) < R_real → False := fun hlt ↦
    not_lt_of_ge (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnB)
      (hB_rad n hodd hperf P (le_of_lt (Nat.cast_lt.mp (lt_trans hlt hR))))
  obtain ⟨q₁, q₂, q₃, hq₁₂, hq₂₃, hpf⟩ := primeFactors_eq_triple_ug hω3
  have hq₀_pos : q₀ = q₂ ∨ q₀ = q₃ := by
    have hq₀_d := q0_mem_index_pf_ug hodd hperf P hα1 hq₀ hp
    rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq₀_d
    rcases hq₀_d with rfl | rfl | rfl
    · exact absurd (hB_qmin n q₀ q₂ q₃ hodd hperf P hα1 hq₁₂ hq₂₃ hpf hq₀ hp)
        (not_lt_of_ge (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnB))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have he₀_pos := ((Nat.prime_of_mem_primeFactors hq₀).dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp
    (Nat.dvd_of_mem_primeFactors hq₀)
  have he₀_ne1 : P.m.factorization q₀ ≠ 1 := fun he1 ↦ hkill_rad (lt_of_lt_of_le
    (alpha_one_omega_three_e0_one_complete_all_g_n480_abc K hABC hodd hperf P hα1 hω3 hq₀ hp he1) (le_max_right _ _))
  have he₀_ne4 : P.m.factorization q₀ ≠ 4 := fun he4 ↦ hkill_rad (lt_of_lt_of_le
    (alpha_one_omega_three_e0_four_all_q0_complete_abc K hABC hodd hperf P hα1 hω3 hq₀ hp he4)
    (le_trans (max_le_max le_rfl (pow_le_pow_right₀ hM96_1 (by decide))) (le_max_left _ _)))
  have he₀_lt5 : ¬ (5 ≤ P.m.factorization q₀) := fun he5 ↦
    not_lt_of_ge (le_trans (le_max_right _ _) hnB) (hB_e5 n q₀ hodd hperf P hα1 hω3 hq₀ hp he5)
  have he3_eq1 : q₀ = q₂ → P.m.factorization q₃ = 1 := fun hq02 ↦ by
    have he3_pos := (prime_info_of_mem_index_ug hodd P q₃
      (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])).2.2.2.2
    by_contra hne1
    exact hkill_rad (lt_of_lt_of_le (non_max_e3_ge_two_rad_bound_ug K hABC hodd hperf P hα1 hq₁₂
      hq₂₃ hpf hq₀ hp (by omega) (by omega)) (le_trans (le_trans (pow_le_pow_right₀ hM24_1 (by decide : 4 ≤ 33))
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 9 ^ 21))) (le_trans (le_max_left _ _) (le_max_left _ _))))
  exact ⟨q₁, q₂, q₃, hq₁₂, hq₂₃, hpf, hq₀_pos, by omega, he3_eq1⟩

/-- Specialization of `lock_c_omega_three_unbounded_g_master_collapse_zero_poly` directly to
`ResLockCOmegaGe3GGt1` (`ω(d) = 3`, unbounded `g > 1`, 0-`Poly`). -/
theorem resLockC_omega_three_ggt1_unbounded_g_collapse_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (R K_d M n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ResLockCOmegaGe3GGt1 R K_d M n P q₀ → omega P.index = 3 → B ≤ n →
      ∃ q₁ q₂ q₃ : ℕ,
        q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} ∧
        (q₀ = q₂ ∨ q₀ = q₃) ∧ (P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3) ∧
        (q₀ = q₂ → P.m.factorization q₃ = 1) := by
  obtain ⟨B, hB⟩ := lock_c_omega_three_unbounded_g_master_collapse_zero_poly K hABC
  exact ⟨B, fun _ _ _ n q₀ hodd hperf P hC hω3 hnB ↦
    hB n q₀ hodd hperf P hC.hα1 hω3 hC.hq₀_m hC.hp_dvd hnB⟩

/-- Anti-spoof filter on Descartes' spoof `N = 198585576189`: primality of `P.p` separates
`descartesSpoof` (`22021 = 19^2 * 61`) from the unbounded-`g` `ω(d) = 3` collapse. -/
theorem descartesSpoof_lockC_omega3_unbounded_g_filter :
    let N : ℕ := 198585576189
    ¬ Nat.Perfect N ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    N = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 22021 := by
  intro N
  have hval : (spoofValue descartesSpoof).natAbs = N := by
    dsimp only [N]; unfold descartesSpoof spoofValue; norm_num
  have h22021 : ¬ Nat.Prime 22021 := by
    rw [show (22021 : ℕ) = 19 ^ 2 * 61 by decide]
    exact Nat.not_prime_mul (by decide) (by decide)
  refine ⟨?_, h22021, by decide, by decide⟩
  rw [← hval]; exact descartesSpoof_true_radical_eq_and_not_perfect.2

end Strategy.Proofs

end
