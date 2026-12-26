module

public import Assumptions.ExternalConjectures
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadUniversalDescentAndGenus

import Assumptions.Proofs.Euler
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicValuations
import Strategy.Proofs.ImagQuadMinkowskiBounds
import Strategy.Proofs.PrimalityAblation
import Strategy.Proofs.UniformAndBoundedExpFiniteness

/-!
# Unbounded-Exponent Uniform Mordell Collapse & First Exploitation of GRH Littlewood Bounds

Pure-Mathlib (`v4.37.0`) formalization (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global `instance`, zero `abc`, zero `JRB`, zero `Poly`) combining:

1. **Unbounded-Exponent Divisible-`2f+1` Uniform Mordell Collapse**
   (`geom_sum_factor_dvd_sigma_of_dvd_succ`, `opn_divisible_exp_prime_count_of_uniform_mordell`):
   lifts `UniformMordellHyperellipticTwistStmt` from fixed `v_q(m) = e` to arbitrary unbounded
   exponents with `(2 * f + 1) ∣ (2 * v_q(m) + 1)` via `q ↦ q ^ t`, plus the sharper `P.α = 1`
   count outside the unique Euler-dividing prime `q₀`.
2. **Smooth-Exponent & Bounded-Exponent Finiteness under Uniform Mordell Alone**
   (`oddSmoothCoverFinset`, `odd_ge_seven_smooth_dvd_finite_cover`,
   `opn_smooth_exp_and_bounded_exp_finiteness_of_uniform_mordell`):
   finiteness of OPNs with `ω(P.index) ≤ K`, bounded count `M` of `v_q(m) ≤ 2` primes, and
   `B`-smooth `2 * v_q(m) + 1` (unbounded `v_q(m)` and unbounded `P.α`).
3. **Euler Composite-`k` Collapse & Lock B Unbounded-`α` Finiteness**
   (`opn_euler_composite_k_and_lockB_smooth_s_finiteness_of_uniform_mordell`):
   effective cardinality bound on `(P.p, P.α)` for `(2 * f + 1) ∣ (P.α + 1) / 2` and fixed
   squarefree `S` (via `P.s ∣ S` or `s_A = S`), and finiteness of Lock B OPNs (`P.m < P.p ^ P.α`,
   `13 ≤ P.α`) with `B_s`-smooth `P.s` and `B_k`-smooth `(P.α + 1) / 2`.
4. **First Exploitation of `ExplicitGRHLittlewoodClassNumberStmt`**
   (`opn_grh_littlewood_loglog_and_near_quad_growth`,
   `opn_grh_littlewood_uniform_mordell_coupled_finiteness`):
   genus-coupled `√d * log log (4d + 16)` growth, zero-calculus near-quadratic upgrade
   `(2 ^ (t - 1) * k) ^ 2 ≤ C_δ * d ^ (1 + δ)`, 6th-power reduction on exponent bounds
   (`69 * D ^ 3 → 2 * C * √D * log log (4 * D + 16)`), and coupled finiteness under
   `ExplicitGRHLittlewoodClassNumberStmt` + `UniformMordellHyperellipticTwistStmt`.
5. **Anti-Spoof & Concrete Witness Filter**
   (`descartes_voight_uniform_mordell_littlewood_filter`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Structural, Squarefree-Splitting & Counting Helpers -/

private theorem m_pos_umgl {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_umgl {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem prod_primes_pos_umgl {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    0 < ∏ r ∈ T, r :=
  Finset.prod_pos fun r hr ↦ (hT r hr).pos

private theorem primeFactors_prod_primes_umgl {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    (∏ r ∈ T, r).primeFactors = T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    rw [Nat.primeFactors_mul hap.ne_zero (prod_primes_pos_umgl hs).ne', hap.primeFactors, ih hs]
    rfl

private theorem squarefree_prod_primes_umgl {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    Squarefree (∏ r ∈ T, r) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime a (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr ↦
        (Nat.coprime_primes hap (hs r hr)).mpr (fun heq ↦ ha (heq ▸ hr))
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hap.squarefree, ih hs⟩

private theorem coprime_euler_prime_index_umgl {n : ℕ} (P : OddPerfectParams n) :
    Nat.Coprime P.p P.index := by
  have h1 : Nat.Coprime P.p (P.s * P.u) := (Nat.coprime_mul_iff_right.mp P.hcop).1
  have hs : Nat.Coprime P.p P.s := (Nat.coprime_mul_iff_right.mp h1).1
  have hu : Nat.Coprime P.p P.u := (Nat.coprime_mul_iff_right.mp h1).2
  exact hs.mul_right (hu.pow_right 2)

private theorem euler_prime_not_mem_index_primeFactors_umgl {n : ℕ} (P : OddPerfectParams n) :
    P.p ∉ P.index.primeFactors := by
  intro hp_mem
  have hdvd : P.p ∣ P.index := Nat.dvd_of_mem_primeFactors hp_mem
  have h1 : P.p ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl P.p) hdvd
    rwa [(coprime_euler_prime_index_umgl P).gcd_eq_one] at this
  exact P.hp_prime.not_dvd_one h1

private theorem eq_of_squarefree_mul_sq_eq_umgl {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have hle : ∀ {s : ℕ}, Squarefree s → s.factorization q ≤ 1 := fun {s} hs ↦ by
        by_contra h
        have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr (by omega)
        rw [sq] at hq2
        exact hq.not_isUnit (hs q hq2)
      have h1 := hle hs₁
      have h2 := hle hs₂
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁.ne_zero (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂.ne_zero (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq, Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁.ne_zero,
    ← Nat.prod_factorization_pow_eq_self hs₂.ne_zero, hfact]

private theorem squarefree_mul_split_of_gcd_dvd_umgl {A B s_B y ℓ : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hs_sf : Squarefree s_B) (hy_pos : 0 < y)
    (hgcd : Nat.gcd A B ∣ ℓ) (hAB : A * B = s_B * y ^ 2) :
    ∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧ Squarefree s₁ ∧ B = s₁ * z₁ ^ 2 ∧ s₁ ∣ ℓ * s_B := by
  obtain ⟨s₀, y₀, hs₀_pos, hy₀_pos, hA_raw, hs₀_sf⟩ := Nat.sq_mul_squarefree_of_pos hA
  obtain ⟨s₁, z₁, hs₁_pos, hz₁_pos, hB_raw, hs₁_sf⟩ := Nat.sq_mul_squarefree_of_pos hB
  have hA_eq : A = s₀ * y₀ ^ 2 := by rw [← hA_raw, mul_comm]
  have hB_eq : B = s₁ * z₁ ^ 2 := by rw [← hB_raw, mul_comm]
  set g : ℕ := Nat.gcd s₀ s₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s₁ hs₀_pos
  have hg_dvd_ℓ : g ∣ ℓ :=
    dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left s₀ s₁) ⟨y₀ ^ 2, hA_eq⟩)
      (dvd_trans (Nat.gcd_dvd_right s₀ s₁) ⟨z₁ ^ 2, hB_eq⟩)) hgcd
  set s₀' : ℕ := s₀ / g
  set s₁' : ℕ := s₁ / g
  have hs₀_fac : s₀ = g * s₀' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s₀ s₁)).symm
  have hs₁_fac : s₁ = g * s₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s₀ s₁)).symm
  have hprod_sf : Squarefree (s₀' * s₁') :=
    (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd hg_pos)).mpr
      ⟨hs₀_sf.squarefree_of_dvd ⟨g, hs₀_fac.trans (mul_comm g s₀')⟩,
       hs₁_sf.squarefree_of_dvd ⟨g, hs₁_fac.trans (mul_comm g s₁')⟩⟩
  have hmul_eq : (s₀' * s₁') * (g * y₀ * z₁) ^ 2 = s_B * y ^ 2 := by
    calc (s₀' * s₁') * (g * y₀ * z₁) ^ 2 = ((g * s₀') * y₀ ^ 2) * ((g * s₁') * z₁ ^ 2) := by ring
      _ = A * B := by rw [← hs₀_fac, ← hs₁_fac, ← hA_eq, ← hB_eq]
      _ = s_B * y ^ 2 := hAB
  have hsB_eq : s_B = s₀' * s₁' :=
    (eq_of_squarefree_mul_sq_eq_umgl hprod_sf hs_sf
      (Nat.mul_pos (Nat.mul_pos hg_pos hy₀_pos) hz₁_pos) hy_pos hmul_eq).symm
  exact ⟨s₁, z₁, hs₁_pos, hz₁_pos, hs₁_sf, hB_eq,
    by rw [hs₁_fac, hsB_eq]; exact mul_dvd_mul hg_dvd_ℓ ⟨s₀', mul_comm s₀' s₁'⟩⟩

private theorem gcd_geom_sum_mul_dvd_umgl {p t m : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) :
    Nat.gcd (∑ i ∈ Finset.range t, p ^ i) (∑ j ∈ Finset.range m, (p ^ t) ^ j) ∣ m := by
  set A := ∑ i ∈ Finset.range t, p ^ i
  set B := ∑ j ∈ Finset.range m, (p ^ t) ^ j
  set g := Nat.gcd A B
  have hpt : 1 + (p - 1) * A = p ^ t := by
    have h := one_add_pred_mul_geom_sum hp (t - 1)
    rwa [Nat.sub_add_cancel ht] at h
  have hmod_pt : p ^ t ≡ 1 [MOD g] := by
    rw [← hpt]
    have hdvd : g ∣ (p - 1) * A := dvd_mul_of_dvd_right (Nat.gcd_dvd_left A B) (p - 1)
    simpa only [add_zero] using (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr hdvd)
  have hmod_B : B ≡ m [MOD g] := by
    have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, (p ^ t) ^ j) ≡ k [MOD g] := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact ih.add (by simpa only [one_pow] using hmod_pt.pow k)
    exact hsum m
  exact Nat.modEq_zero_iff_dvd.mp
    (hmod_B.symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right A B)))

private theorem uniform_mordell_powerset_cover_umgl {f c W : ℕ} (hc2 : 2 ≤ c)
    (hcurve : ∀ d : ℕ, 1 ≤ d → Squarefree d →
      ∃ S : Finset ℕ,
        (∀ x : ℕ, 1 ≤ x →
          (∃ y : ℕ, d * y ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), x ^ j) → x ∈ S) ∧
        S.card ≤ c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + omega d)))
    {U : Finset ℕ} (hU_prime : ∀ r ∈ U, r.Prime) (hU_card : U.card ≤ W) :
    ∃ R : Finset ℕ,
      (∀ d x y : ℕ, 1 ≤ x → Squarefree d → d.primeFactors ⊆ U →
        d * y ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), x ^ j → x ∈ R) ∧
      R.card ≤ 2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)) := by
  classical
  let M : ℕ := c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W))
  have hexS : ∀ T : Finset ℕ, T ∈ U.powerset →
      ∃ S : Finset ℕ,
        (∀ x : ℕ, 1 ≤ x →
          (∃ y : ℕ, (∏ r ∈ T, r) * y ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), x ^ j) → x ∈ S) ∧
        S.card ≤ M := fun T hT ↦ by
    have hT_sub : T ⊆ U := Finset.mem_powerset.mp hT
    have hT_prime : ∀ r ∈ T, r.Prime := fun r hr ↦ hU_prime r (hT_sub hr)
    obtain ⟨S, hS_mem, hS_card⟩ :=
      hcurve (∏ r ∈ T, r) (prod_primes_pos_umgl hT_prime) (squarefree_prod_primes_umgl hT_prime)
    have hω_le : omega (∏ r ∈ T, r) ≤ W := by
      unfold omega
      rw [primeFactors_prod_primes_umgl hT_prime]
      exact (Finset.card_le_card hT_sub).trans hU_card
    have hexp_le : 1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + omega (∏ r ∈ T, r)) ≤
        1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (2 * (f - 1)) (by omega)) 1
    exact ⟨S, hS_mem, hS_card.trans (Nat.pow_le_pow_right (by omega) hexp_le)⟩
  let Sfun : Finset ℕ → Finset ℕ := fun T ↦
    if h : T ∈ U.powerset then Classical.choose (hexS T h) else ∅
  refine ⟨U.powerset.biUnion Sfun, fun d x y hx hd_sf hd_sub hdw ↦ ?_, ?_⟩
  · have hT_mem : d.primeFactors ∈ U.powerset := Finset.mem_powerset.mpr hd_sub
    refine Finset.mem_biUnion.mpr ⟨d.primeFactors, hT_mem, ?_⟩
    have hspec := Classical.choose_spec (hexS d.primeFactors hT_mem)
    have hd_prod : ∏ r ∈ d.primeFactors, r = d := Nat.prod_primeFactors_of_squarefree hd_sf
    dsimp only [Sfun]
    rw [dite_eq_left hT_mem]
    exact hspec.1 x hx ⟨y, by rw [hd_prod]; exact hdw⟩
  · calc (U.powerset.biUnion Sfun).card
        ≤ ∑ T ∈ U.powerset, (Sfun T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ U.powerset, M := Finset.sum_le_sum fun T hT ↦ by
          dsimp only [Sfun]; rw [dite_eq_left hT]; exact (Classical.choose_spec (hexS T hT)).2
      _ = 2 ^ U.card * M := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset]
      _ ≤ 2 ^ W * M := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) hU_card)

private theorem sigma_factor_dvd_sigma_m_sq_umgl {n : ℕ} (P : OddPerfectParams n)
    {q : ℕ} (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_umgl P).ne'
  have hprod := sigma_one_eq_prod_primeFactors hm2_ne
  have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
  have hfac : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd_m : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [hprod, ← hfac]
    exact Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (P.m ^ 2).factorization r)) (hpf ▸ hq)
  have hσm : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    rw [P.hsigma_m]; dsimp only [OddPerfectParams.index]; ring
  rwa [hσm] at hdvd_m

private theorem odd_m_of_params_umgl {n : ℕ} (P : OddPerfectParams n) : Odd P.m := by
  have hsum_mod : ∀ (r k N : ℕ), r % k = 1 → (∑ i ∈ Finset.range N, r ^ i) % k = N % k :=
    fun r k N hr ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]
  have hσ_sq_odd : ∀ m : ℕ, 0 < m → Odd (σ 1 (m ^ 2)) := fun m ↦
    Nat.recOnPosPrimePosCoprime (motive := fun m ↦ 0 < m → Odd (σ 1 (m ^ 2)))
      (fun r a hr _ _ ↦ by
        rw [← pow_mul, mul_comm a 2, ArithmeticFunction.sigma_one_apply_prime_pow hr]
        rcases hr.eq_two_or_odd with rfl | hrodd
        · rw [Finset.sum_range_succ', pow_zero]
          rcases Finset.dvd_sum (fun i _ ↦ dvd_pow_self 2 (Nat.succ_ne_zero i))
            (s := Finset.range (2 * a)) with ⟨k, hk⟩
          exact ⟨k, by rw [hk]⟩
        · exact Nat.odd_iff.mpr (by rw [hsum_mod r 2 _ hrodd]; omega))
      (fun h ↦ absurd h (by decide)) (fun _ ↦ by decide)
      (fun a b ha hb hcop iha ihb _ ↦ by
        rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          ((hcop.pow_left 2).pow_right 2)]
        exact (iha (by omega)).mul (ihb (by omega))) m
  have hσm := hσ_sq_odd P.m (m_pos_umgl P)
  rw [P.hsigma_m, Nat.odd_iff] at hσm
  have hs_odd : Odd P.s := Nat.odd_iff.mpr (by
    by_contra h
    have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
    omega)
  have hu_odd : Odd P.u := Nat.odd_iff.mpr (by
    by_contra h
    have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow (by omega : 2 ∣ P.u) (by decide)) _
    omega)
  have hv_odd : Odd P.v := Nat.odd_iff.mpr (by
    have hσp := P.hsigma_p
    rw [ArithmeticFunction.sigma_one_apply_prime_pow P.hp_prime] at hσp
    have hmod2 : (2 * P.s * P.v ^ 2) % 4 = 2 := by
      rw [← hσp, hsum_mod P.p 4 _ P.hp4]; have := P.hα4; omega
    by_contra h
    rcases (show 2 ∣ P.v by omega) with ⟨t, ht⟩
    have : 4 ∣ 2 * P.s * P.v ^ 2 := ⟨2 * P.s * t ^ 2, by rw [ht]; ring⟩
    omega)
  exact (hs_odd.mul hu_odd).mul hv_odd

private theorem omega_n_eq_card_m_add_one_umgl {n : ℕ} (P : OddPerfectParams n) :
    omega n = P.m.primeFactors.card + 1 := by
  have hm_pos : 0 < P.m := m_pos_umgl P
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.primeFactors_mul hpα0 hm20,
      Nat.primeFactors_prime_pow (by have := P.hα4; omega) P.hp_prime,
      Nat.primeFactors_pow P.m (by decide), Finset.singleton_union]
  have hp_not_m : P.p ∉ P.m.primeFactors := fun h ↦ P.hp_prime.not_dvd_one
    (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
  unfold omega
  rw [hpf, Finset.card_insert_of_notMem hp_not_m]

/-! ### Section 1 — Unbounded-Exponent `UniformMordellHyperellipticTwistStmt` Collapse -/

/-- **Block 1.1 (Geometric-sum divisor for `(2f+1) ∣ (2e+1)`)**:
for every prime `q`, `1 ≤ e`, `1 ≤ f`, and `(2 * f + 1) ∣ (2 * e + 1)`, setting
`t := (2 * e + 1) / (2 * f + 1)`, we have `1 ≤ t` and
`(∑ j ∈ Finset.range (2 * f + 1), (q ^ t) ^ j) ∣ σ 1 (q ^ (2 * e))`. -/
theorem geom_sum_factor_dvd_sigma_of_dvd_succ {q e f : ℕ}
    (hq : q.Prime) (he : 1 ≤ e) (_hf : 1 ≤ f) (hdvd : (2 * f + 1) ∣ (2 * e + 1)) :
    let t := (2 * e + 1) / (2 * f + 1)
    1 ≤ t ∧ (∑ j ∈ Finset.range (2 * f + 1), (q ^ t) ^ j) ∣ σ 1 (q ^ (2 * e)) := by
  dsimp only
  set t := (2 * e + 1) / (2 * f + 1)
  have hmul : t * (2 * f + 1) = 2 * e + 1 := Nat.div_mul_cancel hdvd
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hmul
    omega
  refine ⟨ht1, ?_⟩
  rw [sigma_one_prime_pow hq, ← hmul, geom_sum_range_mul_nat]
  exact dvd_mul_left _ _

/-- **Block 1.2 (Unbounded-exponent divisible-`2f+1` prime count under Uniform Mordell ALONE)**:
for every `f ≥ 3`, assuming `UniformMordellHyperellipticTwistStmt` (ZERO `abc`, `JRB`, `Poly`),
there exists `c ≥ 2` depending only on `f` such that for every OPN `P : OddPerfectParams n`:
1. `#{q ∈ P.m.primeFactors | (2f + 1) ∣ (2 * v_q(m) + 1)} ≤ 2 ^ (ω(index) + 1) * c ^ (1 + 2(f - 1)(3 + ω(2f + 1) + ω(index) + 1))`,
2. When `P.α = 1` and `q₀ ∈ P.m.primeFactors` satisfies `P.p ∣ σ(q₀ ^ (2 * v_{q₀}(m)))`,
   `#{q ∈ P.m.primeFactors.erase q₀ | (2f + 1) ∣ (2 * v_q(m) + 1)} ≤ 2 ^ ω(index) * c ^ (1 + 2(f - 1)(3 + ω(2f + 1) + ω(index)))`. -/
theorem opn_divisible_exp_prime_count_of_uniform_mordell
    (hUM : UniformMordellHyperellipticTwistStmt) {f : ℕ} (hf : 3 ≤ f) :
    ∃ c : ℕ, 2 ≤ c ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        (P.m.primeFactors.filter
          (fun q ↦ (2 * f + 1) ∣ (2 * P.m.factorization q + 1))).card ≤
          2 ^ (omega P.index + 1) *
            c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + omega P.index + 1)) ∧
        (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          ((P.m.primeFactors.erase q₀).filter
            (fun q ↦ (2 * f + 1) ∣ (2 * P.m.factorization q + 1))).card ≤
            2 ^ (omega P.index) *
              c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + omega P.index))) := by
  classical
  obtain ⟨c, hc2, hcurve⟩ := hUM f hf
  refine ⟨c, hc2, fun n _hodd _hperf P ↦ ?_⟩
  have hm_pos : 0 < P.m := m_pos_umgl P
  have hidx_pos : 0 < P.index := index_pos_umgl P
  let φ : ℕ → ℕ := fun q ↦ q ^ ((2 * P.m.factorization q + 1) / (2 * f + 1))
  have hcore : ∀ (Q U : Finset ℕ) (W : ℕ),
      Q ⊆ P.m.primeFactors.filter (fun q ↦ (2 * f + 1) ∣ (2 * P.m.factorization q + 1)) →
      (∀ r ∈ U, r.Prime) → U.card ≤ W →
      (∀ q ∈ Q, ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * P.m.factorization q)) → r ∈ U) →
      Q.card ≤ 2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)) := by
    intro Q U W hQ_sub hU_pr hU_card hQ_U
    obtain ⟨R, hR_mem, hR_card⟩ :=
      uniform_mordell_powerset_cover_umgl hc2 hcurve hU_pr hU_card
    have hinj : Set.InjOn φ (Q : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := Finset.mem_filter.mp (hQ_sub hq₁)
      have h2 := Finset.mem_filter.mp (hQ_sub hq₂)
      have hp1 : q₁.Prime := Nat.prime_of_mem_primeFactors h1.1
      have hp2 : q₂.Prime := Nat.prime_of_mem_primeFactors h2.1
      have he1 : 1 ≤ P.m.factorization q₁ :=
        hp1.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors h1.1)
      have he2 : 1 ≤ P.m.factorization q₂ :=
        hp2.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors h2.1)
      have ht1 : 1 ≤ (2 * P.m.factorization q₁ + 1) / (2 * f + 1) :=
        (geom_sum_factor_dvd_sigma_of_dvd_succ hp1 he1 (by omega) h1.2).1
      have hq1_dvd : q₁ ∣ φ q₂ := heq ▸ dvd_pow_self q₁ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp (hp1.dvd_of_dvd_pow hq1_dvd)
    have himg_sub : Q.image φ ⊆ R := by
      intro x hx
      obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hx
      have hqf := Finset.mem_filter.mp (hQ_sub hqQ)
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
      have heq : 1 ≤ P.m.factorization q :=
        hqp.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors hqf.1)
      obtain ⟨ht1, hB_dvd⟩ := geom_sum_factor_dvd_sigma_of_dvd_succ hqp heq (by omega) hqf.2
      have hB_pos : 0 < ∑ j ∈ Finset.range (2 * f + 1), (φ q) ^ j :=
        Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos hqp.pos _) j) ⟨0, by simp⟩
      obtain ⟨d, w, _, _, hdw_raw, hd_sf⟩ := Nat.sq_mul_squarefree_of_pos hB_pos
      have hdw : d * w ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), (φ q) ^ j := by
        rw [mul_comm, hdw_raw]
      have hd_sub : d.primeFactors ⊆ U := fun r hr ↦
        hQ_U q hqQ r (Nat.prime_of_mem_primeFactors hr)
          (dvd_trans (Nat.dvd_of_mem_primeFactors hr) (dvd_trans ⟨w ^ 2, hdw.symm⟩ hB_dvd))
      exact hR_mem d (φ q) w (Nat.one_le_pow _ _ hqp.pos) hd_sf hd_sub hdw
    calc Q.card = (Q.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ R.card := Finset.card_le_card himg_sub
      _ ≤ 2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)) := hR_card
  constructor
  · let U : Finset ℕ := insert P.p P.index.primeFactors
    have hU_pr : ∀ r ∈ U, r.Prime := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | h
      · exact P.hp_prime
      · exact Nat.prime_of_mem_primeFactors h
    have hU_card : U.card ≤ omega P.index + 1 := by
      rw [Finset.card_insert_of_notMem (euler_prime_not_mem_index_primeFactors_umgl P)]
      exact le_rfl
    exact hcore _ U (omega P.index + 1) Subset.rfl hU_pr hU_card fun q hq r hr hr_dvd ↦ by
      have hrd := dvd_trans hr_dvd (sigma_factor_dvd_sigma_m_sq_umgl P (Finset.mem_filter.mp hq).1)
      rcases hr.dvd_mul.mp hrd with hrpα | hridx
      · exact Finset.mem_insert.mpr
          (Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrpα)))
      · exact Finset.mem_insert.mpr
          (Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hridx, hidx_pos.ne'⟩))
  · intro hα1 q₀ hq₀ hp_dvd_q₀
    have hU_pr : ∀ r ∈ P.index.primeFactors, r.Prime := fun r hr ↦ Nat.prime_of_mem_primeFactors hr
    refine hcore _ P.index.primeFactors (omega P.index)
      (fun q hq ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
      hU_pr le_rfl fun q hq r hr hr_dvd ↦ ?_
    have hq_erase := (Finset.mem_filter.mp hq).1
    have hq_ne : q ≠ q₀ := Finset.ne_of_mem_erase hq_erase
    have hq_m : q ∈ P.m.primeFactors := Finset.mem_of_mem_erase hq_erase
    have hrd := dvd_trans hr_dvd (sigma_factor_dvd_sigma_m_sq_umgl P hq_m)
    rcases hr.dvd_mul.mp hrd with hrpα | hridx
    · exfalso
      have hr_eq : r = P.p :=
        (Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrpα)
      have hp_dvd_q : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := hr_eq ▸ hr_dvd
      have hprod_dvd :
          σ 1 (q₀ ^ (2 * P.m.factorization q₀)) * σ 1 (q ^ (2 * P.m.factorization q)) ∣
            P.p ^ P.α * P.index := by
        have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
        have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
        have hsub : ({q₀, q} : Finset ℕ) ⊆ (P.m ^ 2).primeFactors := by
          rw [hpf]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hq₀
          · rw [Finset.mem_singleton.mp hx']; exact hq_m
        have hpair : ∏ x ∈ ({q₀, q} : Finset ℕ), σ 1 (x ^ (P.m ^ 2).factorization x) ∣
            σ 1 (P.m ^ 2) := by
          rw [sigma_one_eq_prod_primeFactors hm2_ne]
          exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
        rw [Finset.prod_pair hq_ne.symm, Nat.factorization_pow, smul_apply, smul_eq_mul] at hpair
        have hσm : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
          rw [P.hsigma_m]; dsimp only [OddPerfectParams.index]; ring
        rwa [hσm] at hpair
      have hp2_dvd : P.p * P.p ∣ P.p * P.index := by
        have h := dvd_trans (mul_dvd_mul hp_dvd_q₀ hp_dvd_q) hprod_dvd
        rwa [hα1, pow_one] at h
      have hp_dvd_idx : P.p ∣ P.index := (mul_dvd_mul_iff_left P.hp_prime.ne_zero).mp hp2_dvd
      exact euler_prime_not_mem_index_primeFactors_umgl P
        (Nat.mem_primeFactors.mpr ⟨P.hp_prime, hp_dvd_idx, hidx_pos.ne'⟩)
    · exact Nat.mem_primeFactors.mpr ⟨hr, hridx, hidx_pos.ne'⟩

/-! ### Section 2 — Finite Odd Smooth Cover & Smooth/Bounded-Exponent OPN Finiteness -/

/-- Finite cover of all `B`-smooth odd integers `≥ 7`: every element is odd and `≥ 7`, and
every `B`-smooth odd `N ≥ 7` is divisible by some element of `oddSmoothCoverFinset B`. -/
@[expose] def oddSmoothCoverFinset (B : ℕ) : Finset ℕ :=
  ({9, 15, 25} : Finset ℕ) ∪ (Finset.Icc 7 B).filter Nat.Prime

/-- **Block 2.1 (Universal cover for odd `B`-smooth integers `≥ 7`)**:
every `m ∈ oddSmoothCoverFinset B` is odd with `7 ≤ m`, and every odd `N ≥ 7` whose prime
factors are all `≤ B` is divisible by some `m ∈ oddSmoothCoverFinset B`. -/
theorem odd_ge_seven_smooth_dvd_finite_cover (B : ℕ) :
    (∀ m ∈ oddSmoothCoverFinset B, Odd m ∧ 7 ≤ m) ∧
    (∀ N : ℕ, Odd N → 7 ≤ N → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ℓ ≤ B) →
      ∃ m ∈ oddSmoothCoverFinset B, m ∣ N) := by
  constructor
  · intro m hm
    unfold oddSmoothCoverFinset at hm
    rcases Finset.mem_union.mp hm with hbase | hpr
    · rcases Finset.mem_insert.mp hbase with rfl | h1525
      · exact ⟨⟨4, rfl⟩, by decide⟩
      · rcases Finset.mem_insert.mp h1525 with rfl | h25
        · exact ⟨⟨7, rfl⟩, by decide⟩
        · rw [Finset.mem_singleton.mp h25]; exact ⟨⟨12, rfl⟩, by decide⟩
    · have hIcc := (Finset.mem_filter.mp hpr).1
      have hprime := (Finset.mem_filter.mp hpr).2
      have hm7 : 7 ≤ m := (Finset.mem_Icc.mp hIcc).1
      have hodd : Odd m := hprime.odd_of_ne_two (by omega)
      exact ⟨hodd, hm7⟩
  · intro N hN_odd hN7 hsmooth
    by_cases hbig : ∃ ℓ : ℕ, ℓ.Prime ∧ 7 ≤ ℓ ∧ ℓ ∣ N
    · rcases hbig with ⟨ℓ, hℓ_pr, hℓ7, hℓ_dvd⟩
      refine ⟨ℓ, ?_, hℓ_dvd⟩
      unfold oddSmoothCoverFinset
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ7, hsmooth ℓ hℓ_pr hℓ_dvd⟩, hℓ_pr⟩)
    · push Not at hbig
      have hpf_sub : N.primeFactors ⊆ ({3, 5} : Finset ℕ) := by
        intro r hr
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
        have hr_ne2 : r ≠ 2 := fun h2 ↦ by
          subst h2
          exact (Nat.not_even_iff_odd.mpr hN_odd) (even_iff_two_dvd.mpr hr_dvd)
        have hr_lt7 : r < 7 := by
          by_contra hge; exact hbig r hr_pr (by omega) hr_dvd
        have hr_ne4 : r ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hr_pr)
        have hr_ne6 : r ≠ 6 := fun h6 ↦ (by decide : ¬ Nat.Prime 6) (h6 ▸ hr_pr)
        have := hr_pr.two_le
        have h35 : r = 3 ∨ r = 5 := by omega
        rcases h35 with rfl | rfl <;> decide
      have hN_ne0 : N ≠ 0 := by omega
      have hN_eq : N = 3 ^ N.factorization 3 * 5 ^ N.factorization 5 := by
        have hprod : N = ∏ r ∈ N.primeFactors, r ^ N.factorization r := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN_ne0]
          rw [Finsupp.prod, Nat.support_factorization]
        have hfull : ∏ r ∈ ({3, 5} : Finset ℕ), r ^ N.factorization r =
            ∏ r ∈ N.primeFactors, r ^ N.factorization r := by
          refine (Finset.prod_subset hpf_sub fun r _ hr_not ↦ ?_).symm
          have h0 : N.factorization r = 0 := by
            by_contra hne
            exact hr_not (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
          rw [h0, pow_zero]
        conv_lhs => rw [hprod, ← hfull, Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]
      by_cases h3 : 2 ≤ N.factorization 3
      · refine ⟨9, by unfold oddSmoothCoverFinset; exact Finset.mem_union_left _ (by decide), ?_⟩
        exact dvd_trans (show 9 ∣ 3 ^ N.factorization 3 from
          (by decide : 9 = 3 ^ 2) ▸ Nat.pow_dvd_pow 3 h3)
          ⟨5 ^ N.factorization 5, hN_eq⟩
      · by_cases h5 : 2 ≤ N.factorization 5
        · refine ⟨25, by unfold oddSmoothCoverFinset; exact Finset.mem_union_left _ (by decide), ?_⟩
          exact dvd_trans (show 25 ∣ 5 ^ N.factorization 5 from
            (by decide : 25 = 5 ^ 2) ▸ Nat.pow_dvd_pow 5 h5)
            ⟨3 ^ N.factorization 3, hN_eq.trans (mul_comm _ _)⟩
        · have h11 : N.factorization 3 = 1 ∧ N.factorization 5 = 1 := by
            have h3le : N.factorization 3 ≤ 1 := by omega
            have h5le : N.factorization 5 ≤ 1 := by omega
            interval_cases (N.factorization 3) <;> interval_cases (N.factorization 5) <;>
              simp only [pow_zero, pow_one, mul_one, one_mul] at hN_eq <;> omega
          refine ⟨15, by unfold oddSmoothCoverFinset; exact Finset.mem_union_left _ (by decide), ?_⟩
          rw [hN_eq, h11.1, h11.2]
          decide

/-- **Block 2.2 (Smooth-exponent & bounded-exponent finiteness under Uniform Mordell ALONE)**:
assuming `UniformMordellHyperellipticTwistStmt` (ZERO `abc`, `JRB`, `Poly`, `GRH`), for every
`K B M : ℕ`, the set of OPNs with `ω(P.index) ≤ K`, at most `M` primes `q ∣ m` having
`v_q(m) ≤ 2`, and all `2 * v_q(m) + 1` being `B`-smooth (with completely unbounded `v_q(m)` and
unbounded `P.α`) is **finite** — and likewise for every uniform bound `v_q(m) ≤ E` (unbounded `P.α`). -/
theorem opn_smooth_exp_and_bounded_exp_finiteness_of_uniform_mordell
    (hUM : UniformMordellHyperellipticTwistStmt) (K B M : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      omega P.index ≤ K ∧
      (P.m.primeFactors.filter (fun q ↦ P.m.factorization q ≤ 2)).card ≤ M ∧
      ∀ q ∈ P.m.primeFactors, ∀ ℓ : ℕ, ℓ.Prime →
        ℓ ∣ (2 * P.m.factorization q + 1) → ℓ ≤ B}.Finite ∧
    ∀ E : ℕ,
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        omega P.index ≤ K ∧
        (P.m.primeFactors.filter (fun q ↦ P.m.factorization q ≤ 2)).card ≤ M ∧
        ∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E}.Finite := by
  classical
  have hsmooth_fin : ∀ B₀ : ℕ,
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        omega P.index ≤ K ∧
        (P.m.primeFactors.filter (fun q ↦ P.m.factorization q ≤ 2)).card ≤ M ∧
        ∀ q ∈ P.m.primeFactors, ∀ ℓ : ℕ, ℓ.Prime →
          ℓ ∣ (2 * P.m.factorization q + 1) → ℓ ≤ B₀}.Finite := fun B₀ ↦ by
    set Cset : Finset ℕ := oddSmoothCoverFinset B₀
    have hcov := odd_ge_seven_smooth_dvd_finite_cover B₀
    have hexB : ∀ m ∈ Cset, ∃ B_m : ℕ,
        ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          omega P.index ≤ K →
          (P.m.primeFactors.filter (fun q ↦ m ∣ (2 * P.m.factorization q + 1))).card ≤ B_m := by
      intro m hm
      obtain ⟨hm_odd, hm7⟩ := hcov.1 m hm
      set f := (m - 1) / 2
      have h2f1 : 2 * f + 1 = m := by rcases hm_odd with ⟨u, hu⟩; omega
      obtain ⟨c, hc2, hbound⟩ := opn_divisible_exp_prime_count_of_uniform_mordell hUM (f := f) (by omega)
      refine ⟨2 ^ (K + 1) * c ^ (1 + 2 * (f - 1) * (3 + omega m + K + 1)),
        fun n hodd hperf P hωK ↦ ?_⟩
      have hb := (hbound n hodd hperf P).1
      rw [h2f1] at hb
      refine hb.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * (f - 1)) (by omega)) 1)))
    let Bfun : ℕ → ℕ := fun m ↦ if h : m ∈ Cset then Classical.choose (hexB m h) else 0
    refine (dickson_odd_perfect_omega_le_finite (1 + M + ∑ m ∈ Cset, Bfun m)).subset ?_
    rintro n ⟨hodd, hperf, P, hωK, hM, hsm⟩
    refine ⟨hodd, hperf, ?_⟩
    let Qsmall := P.m.primeFactors.filter (fun q ↦ P.m.factorization q ≤ 2)
    have hsub : P.m.primeFactors ⊆
        Qsmall ∪ Cset.biUnion
          (fun m ↦ P.m.primeFactors.filter (fun q ↦ m ∣ (2 * P.m.factorization q + 1))) := by
      intro q hq
      by_cases hle2 : P.m.factorization q ≤ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hle2⟩)
      · refine Finset.mem_union_right _ ?_
        obtain ⟨m, hm_C, hm_dvd⟩ := hcov.2 (2 * P.m.factorization q + 1)
          ⟨P.m.factorization q, rfl⟩ (by omega) (hsm q hq)
        exact Finset.mem_biUnion.mpr ⟨m, hm_C, Finset.mem_filter.mpr ⟨hq, hm_dvd⟩⟩
    have hcard_le : P.m.primeFactors.card ≤ M + ∑ m ∈ Cset, Bfun m := by
      calc P.m.primeFactors.card
          ≤ (Qsmall ∪ Cset.biUnion
              (fun m ↦ P.m.primeFactors.filter (fun q ↦ m ∣ (2 * P.m.factorization q + 1)))).card :=
            Finset.card_le_card hsub
        _ ≤ Qsmall.card +
              (Cset.biUnion
                (fun m ↦ P.m.primeFactors.filter (fun q ↦ m ∣ (2 * P.m.factorization q + 1)))).card :=
            Finset.card_union_le _ _
        _ ≤ M + ∑ m ∈ Cset,
              (P.m.primeFactors.filter (fun q ↦ m ∣ (2 * P.m.factorization q + 1))).card :=
            Nat.add_le_add hM Finset.card_biUnion_le
        _ ≤ M + ∑ m ∈ Cset, Bfun m :=
            Nat.add_le_add_left (Finset.sum_le_sum fun m hm ↦ by
              dsimp only [Bfun]; rw [dite_eq_left hm]
              exact Classical.choose_spec (hexB m hm) n hodd hperf P hωK) M
    rw [omega_n_eq_card_m_add_one_umgl P]
    omega
  refine ⟨hsmooth_fin B, fun E ↦ (hsmooth_fin (2 * E + 1)).subset ?_⟩
  rintro n ⟨hodd, hperf, P, hωK, hM, hE⟩
  refine ⟨hodd, hperf, P, hωK, hM, fun q hq ℓ _ hℓ_dvd ↦ ?_⟩
  have hle : ℓ ≤ 2 * P.m.factorization q + 1 := Nat.le_of_dvd (by omega) hℓ_dvd
  have := hE q hq
  omega

/-! ### Section 3 — Euler Composite-`k` & Lock B Smooth-`s` Finiteness under Uniform Mordell -/

/-- **Block 3 (Euler composite-`k` cardinality bound & Lock B unbounded-`α` finiteness)**:
under `UniformMordellHyperellipticTwistStmt` ALONE (ZERO `abc`, `JRB`, `Poly`, `GRH`):
1. For every `f ≥ 3`, `∃ c ≥ 2` such that for every squarefree `S ≥ 1`, there exists
   `T : Finset (ℕ × ℕ)` with
   `T.card ≤ 2 ^ (ω(2f + 1) + ω(S)) * c ^ (1 + 2(f - 1)(3 + 2ω(2f + 1) + ω(S)))`
   containing `(P.p, P.α)` for every OPN `P` with `(2f + 1) ∣ (P.α + 1) / 2` and
   `P.s ∣ S` (or `σ(P.p ^ ((P.α + 1)/2 - 1)) = S * x ^ 2`).
2. **Lock B Unbounded-`α` Finiteness (`P.m < P.p ^ P.α`)**: for every `B_s, B_k : ℕ`, the set
   of Lock B OPNs with `13 ≤ P.α`, `B_s`-smooth `P.s`, and `B_k`-smooth `(P.α + 1) / 2` is finite. -/
theorem opn_euler_composite_k_and_lockB_smooth_s_finiteness_of_uniform_mordell
    (hUM : UniformMordellHyperellipticTwistStmt) :
    (∀ f : ℕ, 3 ≤ f →
      ∃ c : ℕ, 2 ≤ c ∧
        ∀ S : ℕ, 1 ≤ S → Squarefree S →
          ∃ T : Finset (ℕ × ℕ),
            T.card ≤ 2 ^ (omega (2 * f + 1) + omega S) *
              c ^ (1 + 2 * (f - 1) * (3 + 2 * omega (2 * f + 1) + omega S)) ∧
            ∀ (n : ℕ) (P : OddPerfectParams n),
              (2 * f + 1) ∣ (P.α + 1) / 2 →
              (P.s ∣ S ∨ ∃ x : ℕ, σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = S * x ^ 2) →
              (P.p, P.α) ∈ T) ∧
    (∀ B_s B_k : ℕ,
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ^ P.α ∧ 13 ≤ P.α ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ P.s → ℓ ≤ B_s) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k)}.Finite) := by
  classical
  have hEuler : ∀ f : ℕ, 3 ≤ f →
      ∃ c : ℕ, 2 ≤ c ∧
        ∀ S : ℕ, 1 ≤ S → Squarefree S →
          ∃ T : Finset (ℕ × ℕ),
            T.card ≤ 2 ^ (omega (2 * f + 1) + omega S) *
              c ^ (1 + 2 * (f - 1) * (3 + 2 * omega (2 * f + 1) + omega S)) ∧
            ∀ (n : ℕ) (P : OddPerfectParams n),
              (2 * f + 1) ∣ (P.α + 1) / 2 →
              (P.s ∣ S ∨ ∃ x : ℕ, σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = S * x ^ 2) →
              (P.p, P.α) ∈ T := fun f hf ↦ by
    obtain ⟨c, hc2, hcurve⟩ := hUM f hf
    refine ⟨c, hc2, fun S hS1 hS_sf ↦ ?_⟩
    let U : Finset ℕ := (2 * f + 1).primeFactors ∪ S.primeFactors
    have hU_pr : ∀ r ∈ U, r.Prime := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with h1 | h2 <;> exact Nat.prime_of_mem_primeFactors ‹_›
    have hU_card : U.card ≤ omega (2 * f + 1) + omega S := Finset.card_union_le _ _
    obtain ⟨R, hR_mem, hR_card⟩ :=
      uniform_mordell_powerset_cover_umgl hc2 hcurve hU_pr hU_card
    let decode : ℕ → ℕ × ℕ :=
      fun Q ↦ (Q.minFac, 2 * ((2 * f + 1) * Q.factorization Q.minFac) - 1)
    refine ⟨R.image decode, ?_, fun n P hdvd hS_cond ↦ ?_⟩
    · calc (R.image decode).card ≤ R.card := Finset.card_image_le
        _ ≤ 2 ^ (omega (2 * f + 1) + omega S) *
              c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + (omega (2 * f + 1) + omega S))) :=
            hR_card
        _ = 2 ^ (omega (2 * f + 1) + omega S) *
              c ^ (1 + 2 * (f - 1) * (3 + 2 * omega (2 * f + 1) + omega S)) := by ring_nf
    · set k : ℕ := (P.α + 1) / 2
      have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
      have hk_pos : 0 < k := by have := P.hα4; omega
      have hk7 : 7 ≤ k := le_trans (by omega : 7 ≤ 2 * f + 1) (Nat.le_of_dvd hk_pos hdvd)
      have hα5 : 5 ≤ P.α := by omega
      set t : ℕ := k / (2 * f + 1)
      have htk : t * (2 * f + 1) = k := Nat.div_mul_cancel hdvd
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at htk; omega
      set Q : ℕ := P.p ^ t
      obtain ⟨s₀, x₀, hs₀_sf, hx₀_pos, hs₀_dvd_S, hσ_eq⟩ :
          ∃ s₀ x₀ : ℕ, Squarefree s₀ ∧ 0 < x₀ ∧ s₀ ∣ S ∧ σ 1 (P.p ^ (k - 1)) = s₀ * x₀ ^ 2 := by
        rcases hS_cond with hs_dvd | ⟨x, hx⟩
        · obtain ⟨_, _, _, sA, sB, x, _, _, _, hx_pos, _, hsA_sf, _, _, _, _, _,
              hs_eq, _, hσA, _, _, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
          exact ⟨sA, x, hsA_sf, hx_pos, dvd_trans ⟨sB, hs_eq⟩ hs_dvd, hσA⟩
        · have hσ_pos : 0 < σ 1 (P.p ^ (k - 1)) := by
            rw [sigma_one_prime_pow P.hp_prime]
            exact Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, by simp⟩
          have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, zero_pow (by decide), mul_zero] at hx; omega
          exact ⟨S, x, hS_sf, hx_pos, dvd_rfl, hx⟩
      set A : ℕ := ∑ i ∈ Finset.range t, P.p ^ i
      set B : ℕ := ∑ j ∈ Finset.range (2 * f + 1), Q ^ j
      have hAB : A * B = s₀ * x₀ ^ 2 := by
        rw [← hσ_eq, sigma_one_prime_pow P.hp_prime, Nat.sub_add_cancel hk_pos, ← htk,
          geom_sum_range_mul_nat]
      have hA_pos : 0 < A :=
        Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr ht1⟩
      have hB_pos : 0 < B :=
        Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos P.hp_prime.pos t) j) ⟨0, by simp⟩
      have hgcd : Nat.gcd A B ∣ 2 * f + 1 := gcd_geom_sum_mul_dvd_umgl P.hp_prime.one_le ht1
      obtain ⟨s₁, z₁, _, _, hs₁_sf, hB_eq, hs₁_dvd⟩ :=
        squarefree_mul_split_of_gcd_dvd_umgl hA_pos hB_pos hs₀_sf hx₀_pos hgcd hAB
      have hs₁_sub : s₁.primeFactors ⊆ U := by
        intro r hr
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_mul : r ∣ (2 * f + 1) * S :=
          dvd_trans (Nat.dvd_of_mem_primeFactors hr) (dvd_trans hs₁_dvd (mul_dvd_mul_left _ hs₀_dvd_S))
        rcases hr_pr.dvd_mul.mp hr_mul with h1 | h2
        · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hr_pr, h1, by omega⟩)
        · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hr_pr, h2, by omega⟩)
      have hQ_in : Q ∈ R :=
        hR_mem s₁ Q z₁ (Nat.one_le_pow t P.p P.hp_prime.pos) hs₁_sf hs₁_sub hB_eq.symm
      have hQ_gt1 : 1 < Q := one_lt_pow₀ P.hp_prime.one_lt (by omega)
      have hQ_minFac : Q.minFac = P.p :=
        (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by omega)) P.hp_prime).mp
          ((Nat.minFac_prime (by omega)).dvd_of_dvd_pow (Nat.minFac_dvd Q))
      have hQ_fact : Q.factorization Q.minFac = t := by
        rw [hQ_minFac]; dsimp only [Q]
        rw [P.hp_prime.factorization_pow, Finsupp.single_eq_same]
      have hdec : decode Q = (P.p, P.α) := by
        dsimp only [decode]
        rw [hQ_fact, hQ_minFac]
        exact Prod.ext rfl (by rw [mul_comm (2 * f + 1) t, htk, hk_eq]; omega)
      exact hdec ▸ Finset.mem_image_of_mem decode hQ_in
  refine ⟨hEuler, fun B_s B_k ↦ ?_⟩
  let P_s : Finset ℕ := (Finset.Icc 2 B_s).filter Nat.Prime
  have hPs_pr : ∀ r ∈ P_s, r.Prime := fun r hr ↦ (Finset.mem_filter.mp hr).2
  set S_max : ℕ := ∏ r ∈ P_s, r
  have hSmax_pos : 1 ≤ S_max := prod_primes_pos_umgl hPs_pr
  have hSmax_sf : Squarefree S_max := squarefree_prod_primes_umgl hPs_pr
  set Cset : Finset ℕ := oddSmoothCoverFinset B_k
  have hcov := odd_ge_seven_smooth_dvd_finite_cover B_k
  have hexT : ∀ m ∈ Cset, ∃ T : Finset (ℕ × ℕ),
      ∀ (n : ℕ) (P : OddPerfectParams n),
        m ∣ (P.α + 1) / 2 → P.s ∣ S_max → (P.p, P.α) ∈ T := fun m hm ↦ by
    obtain ⟨hm_odd, hm7⟩ := hcov.1 m hm
    set f := (m - 1) / 2
    have h2f1 : 2 * f + 1 = m := by rcases hm_odd with ⟨u, hu⟩; omega
    obtain ⟨_, _, hS⟩ := hEuler f (by omega)
    obtain ⟨T, _, hT_mem⟩ := hS S_max hSmax_pos hSmax_sf
    exact ⟨T, fun n P hdvd hs ↦ hT_mem n P (h2f1.symm ▸ hdvd) (Or.inl hs)⟩
  let Tfun : ℕ → Finset (ℕ × ℕ) := fun m ↦
    if h : m ∈ Cset then Classical.choose (hexT m h) else ∅
  let T_all : Finset (ℕ × ℕ) := Cset.biUnion Tfun
  let N_bound : ℕ := ∑ pa ∈ T_all, (pa.1 ^ pa.2) ^ 3
  refine (Set.finite_Iio_nat N_bound).subset ?_
  rintro n ⟨_, _, P, hm_lt, hα13, hs_sm, hk_sm⟩
  have hs_dvd : P.s ∣ S_max := by
    rw [← Nat.prod_primeFactors_of_squarefree P.hs_squarefree]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr_pr.two_le, hs_sm r hr_pr (Nat.dvd_of_mem_primeFactors hr)⟩, hr_pr⟩
  have hk_odd : Odd ((P.α + 1) / 2) := Nat.odd_iff.mpr (by have := P.hα4; omega)
  obtain ⟨m, hm_C, hm_dvd⟩ := hcov.2 ((P.α + 1) / 2) hk_odd (by omega) hk_sm
  have hpa_mem : (P.p, P.α) ∈ T_all := by
    refine Finset.mem_biUnion.mpr ⟨m, hm_C, ?_⟩
    dsimp only [Tfun]; rw [dite_eq_left hm_C]
    exact Classical.choose_spec (hexT m hm_C) n P hm_dvd hs_dvd
  have hn_lt : n < (P.p ^ P.α) ^ 3 := by
    have hm2_lt : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
    calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2_lt (pow_pos P.hp_prime.pos P.α)
      _ = (P.p ^ P.α) ^ 3 := by ring
  exact lt_of_lt_of_le hn_lt
    (Finset.single_le_sum (f := fun pa : ℕ × ℕ ↦ (pa.1 ^ pa.2) ^ 3) (fun _ _ ↦ Nat.zero_le _) hpa_mem)

/-! ### Section 4 — First Exploitation of `ExplicitGRHLittlewoodClassNumberStmt` -/

private theorem log_log_four_mul_add_sixteen_bounds {d : ℕ} (hd3 : 3 ≤ d) :
    1 < Real.log ((4 * d + 16 : ℕ) : ℝ) ∧
    0 < Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) ∧
    Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) ≤ Real.log (10 * (d : ℝ)) := by
  have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have h4d_ge28 : (28 : ℝ) ≤ ((4 * d + 16 : ℕ) : ℝ) := by push_cast; linarith
  have h4d_pos : (0 : ℝ) < ((4 * d + 16 : ℕ) : ℝ) := by linarith
  have hexp_lt : Real.exp 1 < ((4 * d + 16 : ℕ) : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h4d_ge28
  have hlog_gt1 : 1 < Real.log ((4 * d + 16 : ℕ) : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hloglog_pos : 0 < Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) := Real.log_pos hlog_gt1
  have h4d_le10d : ((4 * d + 16 : ℕ) : ℝ) ≤ 10 * (d : ℝ) := by push_cast; linarith
  have hle : Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) ≤ Real.log (10 * (d : ℝ)) := by
    calc Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ))
        ≤ Real.log ((4 * d + 16 : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ Real.log ((4 * d + 16 : ℕ) : ℝ) := by linarith
      _ ≤ Real.log (10 * (d : ℝ)) := Real.log_le_log h4d_pos h4d_le10d
  exact ⟨hlog_gt1, hloglog_pos, hle⟩

private theorem log_le_inv_rpow_umgl {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    Real.log u ≤ (2 / δ) * u ^ (δ / 2) := by
  have ha_pos : 0 < δ / 2 := half_pos hδ
  have h1 : (δ / 2) * Real.log u ≤ u ^ (δ / 2) := by
    rw [← Real.log_rpow hu (δ / 2)]
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (δ / 2))
    linarith
  have h2 : Real.log u ≤ u ^ (δ / 2) / (δ / 2) := (le_div_iff₀' ha_pos).mpr h1
  calc Real.log u ≤ u ^ (δ / 2) / (δ / 2) := h2
    _ = (2 / δ) * u ^ (δ / 2) := by ring

private theorem littlewood_near_quad_step {C x δ : ℝ} {d : ℕ}
    (hC : 0 < C) (hδ : 0 < δ) (hd3 : 3 ≤ d) (hx0 : 0 ≤ x)
    (hx : x ≤ C * Real.sqrt (d : ℝ) * Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ))) :
    x ^ 2 ≤ ((C * (2 / δ)) ^ 2 * (10 : ℝ) ^ δ) * (d : ℝ) ^ (1 + δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h10d_pos : (0 : ℝ) < 10 * (d : ℝ) := by positivity
  obtain ⟨_, _, hll_le⟩ := log_log_four_mul_add_sixteen_bounds hd3
  have hlog_le : Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) ≤
      (2 / δ) * (10 * (d : ℝ)) ^ (δ / 2) :=
    hll_le.trans (log_le_inv_rpow_umgl h10d_pos hδ)
  have hx_le : x ≤ (C * (2 / δ)) * Real.sqrt (d : ℝ) * (10 * (d : ℝ)) ^ (δ / 2) := by
    calc x ≤ C * Real.sqrt (d : ℝ) * Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) := hx
      _ ≤ C * Real.sqrt (d : ℝ) * ((2 / δ) * (10 * (d : ℝ)) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (C * (2 / δ)) * Real.sqrt (d : ℝ) * (10 * (d : ℝ)) ^ (δ / 2) := by ring
  have hsq : x ^ 2 ≤ ((C * (2 / δ)) * Real.sqrt (d : ℝ) * (10 * (d : ℝ)) ^ (δ / 2)) ^ 2 :=
    pow_le_pow_left₀ hx0 hx_le 2
  have hrpow2 : ((10 * (d : ℝ)) ^ (δ / 2)) ^ 2 = (10 : ℝ) ^ δ * (d : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h10d_pos),
      show (δ / 2) * ((2 : ℕ) : ℝ) = δ by push_cast; ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) (le_of_lt hd_pos)]
  have hdd : (d : ℝ) * (d : ℝ) ^ δ = (d : ℝ) ^ (1 + δ) := by
    rw [Real.rpow_add hd_pos, Real.rpow_one]
  calc x ^ 2 ≤ (C * (2 / δ)) ^ 2 * (Real.sqrt (d : ℝ)) ^ 2 * ((10 * (d : ℝ)) ^ (δ / 2)) ^ 2 := by
        simpa only [mul_pow] using hsq
    _ = (C * (2 / δ)) ^ 2 * (d : ℝ) * ((10 : ℝ) ^ δ * (d : ℝ) ^ δ) := by
        rw [Real.sq_sqrt (le_of_lt hd_pos), hrpow2]
    _ = ((C * (2 / δ)) ^ 2 * (10 : ℝ) ^ δ) * ((d : ℝ) * (d : ℝ) ^ δ) := by ring
    _ = ((C * (2 / δ)) ^ 2 * (10 : ℝ) ^ δ) * (d : ℝ) ^ (1 + δ) := by rw [hdd]

private theorem littlewood_mono_umgl {C : ℝ} {d₀ D : ℕ}
    (hC : 0 < C) (hd3 : 3 ≤ d₀) (hle : d₀ ≤ D) :
    C * Real.sqrt (d₀ : ℝ) * Real.log (Real.log ((4 * d₀ + 16 : ℕ) : ℝ)) ≤
      C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ)) := by
  obtain ⟨hlog1, hll_pos, _⟩ := log_log_four_mul_add_sixteen_bounds hd3
  have h4d_pos : (0 : ℝ) < ((4 * d₀ + 16 : ℕ) : ℝ) := by positivity
  have h4_le : ((4 * d₀ + 16 : ℕ) : ℝ) ≤ ((4 * D + 16 : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * d₀ + 16 ≤ 4 * D + 16 by omega)
  have hlog_le : Real.log ((4 * d₀ + 16 : ℕ) : ℝ) ≤ Real.log ((4 * D + 16 : ℕ) : ℝ) :=
    Real.log_le_log h4d_pos h4_le
  have hll_le : Real.log (Real.log ((4 * d₀ + 16 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ)) :=
    Real.log_le_log (by linarith) hlog_le
  have hsqrt_le : Real.sqrt (d₀ : ℝ) ≤ Real.sqrt (D : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hle)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hC)) hll_le
    (le_of_lt hll_pos) (by positivity)

private theorem littlewood_genus_core_umgl {C : ℝ}
    (hGRH : ∀ (d : ℕ) (hd : 0 < d), 3 ≤ d → Squarefree d →
      (imagQuadClassNumber d hd : ℝ) ≤
        C * Real.sqrt (d : ℝ) * Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)))
    {Q k d₀ w : ℕ} (hQ3 : 3 ≤ Q) (hQ_odd : Odd Q) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hd₀ : 0 < d₀) (hsq₀ : Squarefree d₀) (hne35 : ¬ (Q = 3 ∧ k = 5))
    (heq : Q ^ k = 1 + d₀ * w ^ 2) :
    23 ≤ d₀ ∧
    ((2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * k : ℕ) : ℝ) ≤
      C * Real.sqrt (d₀ : ℝ) * Real.log (Real.log ((4 * d₀ + 16 : ℕ) : ℝ)) := by
  have hmul_dvd :=
    (imagQuad_genus_mul_k_dvd_classNumber_and_growth hQ3 hQ_odd hk_odd hk3 hd₀ hsq₀ hne35 heq).1
  have hd23 : 23 ≤ d₀ := by
    by_contra hlt
    obtain ⟨R, hR⟩ := imagQuad_classNumber_eq_two_pow_of_le_22 hd₀ (by omega)
    have hk_dvd : k ∣ imagQuadClassNumber d₀ hd₀ := dvd_trans (dvd_mul_left k _) hmul_dvd
    rw [hR] at hk_dvd
    have h1 : k ∣ 1 := by
      have hg := Nat.dvd_gcd (dvd_refl k) hk_dvd
      rwa [((Nat.coprime_two_right.mpr hk_odd).pow_right R).gcd_eq_one] at hg
    have := Nat.le_of_dvd Nat.one_pos h1
    omega
  have hle_h : ((2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * k : ℕ) : ℝ) ≤
      (imagQuadClassNumber d₀ hd₀ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (imagQuadClassNumber_pos hd₀) hmul_dvd
  exact ⟨hd23, hle_h.trans (hGRH d₀ hd₀ (by omega) hsq₀)⟩

/-- **Block 4.1 (FIRST-EVER EXPLOITATION OF `ExplicitGRHLittlewoodClassNumberStmt`)**:
under `ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber`, there exists `C > 0` such that:
1. Both Euler (`5 ≤ P.α`, `P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2`, `Squarefree d_A`) and
   Non-Euler (`q ∈ P.m.primeFactors`, `(q, e_q) ≠ (3, 2)`, `q ^ (2 * e_q + 1) = 1 + d_q * w_q ^ 2`,
   `Squarefree d_q`) satisfy `2 ^ (t - 1) * k ≤ C * √d₀ * log log (4 * d₀ + 16)`.
2. Zero-calculus near-quadratic upgrade: `∀ δ > 0, ∃ C_δ > 0`,
   `(2 ^ (t - 1) * k) ^ 2 ≤ C_δ * d₀ ^ (1 + δ)` for both Euler and Non-Euler.
3. 6th-power reduction on exponent bounds (`69 * D ^ 3 → 2 * C * √D * log log (4 * D + 16)`):
   for arbitrary (not necessarily squarefree) `0 < d_A ≤ D` and `0 < d_q ≤ D`,
   `P.α ≤ 2 * C * √D * log log (4 * D + 16)` and
   `2 * v_q(m) + 1 ≤ C * √D * log log (4 * D + 16)`. -/
theorem opn_grh_littlewood_loglog_and_near_quad_growth
    (hGL : ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n d_A w_A : ℕ) (P : OddPerfectParams n),
        5 ≤ P.α → 0 < d_A → Squarefree d_A →
        P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2 →
        let t := (imagQuadRamifiedPrimes d_A).card
        let k := (P.α + 1) / 2
        ((2 ^ (t - 1) * k : ℕ) : ℝ) ≤
          C * Real.sqrt (d_A : ℝ) * Real.log (Real.log ((4 * d_A + 16 : ℕ) : ℝ))) ∧
      (∀ (n q d_q w_q : ℕ) (P : OddPerfectParams n),
        q ∈ P.m.primeFactors → ¬ (q = 3 ∧ P.m.factorization q = 2) →
        0 < d_q → Squarefree d_q →
        q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w_q ^ 2 →
        let t := (imagQuadRamifiedPrimes d_q).card
        let k := 2 * P.m.factorization q + 1
        ((2 ^ (t - 1) * k : ℕ) : ℝ) ≤
          C * Real.sqrt (d_q : ℝ) * Real.log (Real.log ((4 * d_q + 16 : ℕ) : ℝ))) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C_δ : ℝ, 0 < C_δ ∧
        (∀ (n d_A w_A : ℕ) (P : OddPerfectParams n),
          5 ≤ P.α → 0 < d_A → Squarefree d_A →
          P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2 →
          let t := (imagQuadRamifiedPrimes d_A).card
          let k := (P.α + 1) / 2
          ((2 ^ (t - 1) * k : ℕ) : ℝ) ^ 2 ≤ C_δ * (d_A : ℝ) ^ (1 + δ)) ∧
        (∀ (n q d_q w_q : ℕ) (P : OddPerfectParams n),
          q ∈ P.m.primeFactors → ¬ (q = 3 ∧ P.m.factorization q = 2) →
          0 < d_q → Squarefree d_q →
          q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w_q ^ 2 →
          let t := (imagQuadRamifiedPrimes d_q).card
          let k := 2 * P.m.factorization q + 1
          ((2 ^ (t - 1) * k : ℕ) : ℝ) ^ 2 ≤ C_δ * (d_q : ℝ) ^ (1 + δ))) ∧
      (∀ (n D d_A w_A : ℕ) (P : OddPerfectParams n),
        5 ≤ P.α → 0 < d_A → d_A ≤ D →
        P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2 →
        (P.α : ℝ) ≤
          2 * C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))) ∧
      (∀ (n D q d_q w_q : ℕ) (P : OddPerfectParams n),
        q ∈ P.m.primeFactors → ¬ (q = 3 ∧ P.m.factorization q = 2) →
        0 < d_q → d_q ≤ D →
        q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w_q ^ 2 →
        ((2 * P.m.factorization q + 1 : ℕ) : ℝ) ≤
          C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ)) ∧
        ((2 * P.m.factorization q : ℕ) : ℝ) ≤
          2 * C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))) := by
  obtain ⟨C, hC_pos, hGRH⟩ := hGL
  have hEulerCore : ∀ (n d_A w_A : ℕ) (P : OddPerfectParams n),
      5 ≤ P.α → 0 < d_A → Squarefree d_A →
      P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2 →
      23 ≤ d_A ∧
      ((2 ^ ((imagQuadRamifiedPrimes d_A).card - 1) * ((P.α + 1) / 2) : ℕ) : ℝ) ≤
        C * Real.sqrt (d_A : ℝ) * Real.log (Real.log ((4 * d_A + 16 : ℕ) : ℝ)) := by
    intro n d_A w_A P hα5 hd_A hsq heq
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    have hk_odd : Odd ((P.α + 1) / 2) := Nat.odd_iff.mpr (by have := P.hα4; omega)
    exact littlewood_genus_core_umgl hGRH (by omega) hp_odd hk_odd (by omega) hd_A hsq
      (fun ⟨h1, _⟩ ↦ by omega) heq
  have hNonEulerCore : ∀ (n q d_q w_q : ℕ) (P : OddPerfectParams n),
      q ∈ P.m.primeFactors → ¬ (q = 3 ∧ P.m.factorization q = 2) →
      0 < d_q → Squarefree d_q →
      q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w_q ^ 2 →
      23 ≤ d_q ∧
      ((2 ^ ((imagQuadRamifiedPrimes d_q).card - 1) * (2 * P.m.factorization q + 1) : ℕ) : ℝ) ≤
        C * Real.sqrt (d_q : ℝ) * Real.log (Real.log ((4 * d_q + 16 : ℕ) : ℝ)) := by
    intro n q d_q w_q P hq hne32 hd_q hsq heq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := (Nat.even_or_odd q).resolve_left fun h ↦ by
      rcases Nat.dvd_of_mem_primeFactors hq with ⟨u, hu⟩
      exact (Nat.not_even_iff_odd.mpr (odd_m_of_params_umgl P)) (hu ▸ h.mul_right u)
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨u, rfl⟩; omega
    have he1 : 1 ≤ P.m.factorization q :=
      hq_pr.factorization_pos_of_dvd (m_pos_umgl P).ne' (Nat.dvd_of_mem_primeFactors hq)
    exact littlewood_genus_core_umgl hGRH hq3 hq_odd ⟨P.m.factorization q, rfl⟩ (by omega)
      hd_q hsq (fun ⟨h1, h2⟩ ↦ hne32 ⟨h1, by omega⟩) heq
  refine ⟨C, hC_pos,
    fun n d_A w_A P hα5 hd_A hsq heq ↦ (hEulerCore n d_A w_A P hα5 hd_A hsq heq).2,
    fun n q d_q w_q P hq hne32 hd_q hsq heq ↦ (hNonEulerCore n q d_q w_q P hq hne32 hd_q hsq heq).2,
    fun δ hδ ↦ ⟨(C * (2 / δ)) ^ 2 * (10 : ℝ) ^ δ, by positivity,
      fun n d_A w_A P hα5 hd_A hsq heq ↦ by
        obtain ⟨hd23, hb⟩ := hEulerCore n d_A w_A P hα5 hd_A hsq heq
        exact littlewood_near_quad_step hC_pos hδ (by omega) (Nat.cast_nonneg _) hb,
      fun n q d_q w_q P hq hne32 hd_q hsq heq ↦ by
        obtain ⟨hd23, hb⟩ := hNonEulerCore n q d_q w_q P hq hne32 hd_q hsq heq
        exact littlewood_near_quad_step hC_pos hδ (by omega) (Nat.cast_nonneg _) hb⟩,
    ?_, ?_⟩
  · intro n D d_A w_A P hα5 hd_A hd_D heq
    obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd_A
    have hd_eq : d_A = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
    have hd₀_le : d₀ ≤ D := le_trans (by rw [hd_eq]; exact Nat.le_mul_of_pos_right d₀ (pow_pos hf 2)) hd_D
    obtain ⟨hd23, hb⟩ := hEulerCore n d₀ (f * w_A) P hα5 hd₀ hsq₀ (by rw [heq, hd_eq]; ring)
    have hα_le_2k : (P.α : ℝ) ≤
        2 * ((2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * ((P.α + 1) / 2) : ℕ) : ℝ) := by
      have h1 : P.α ≤ 2 * (2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * ((P.α + 1) / 2)) := by
        have hpow1 : 1 ≤ 2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) :=
          Nat.one_le_pow _ 2 (by decide)
        have h2k : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
        nlinarith
      exact_mod_cast h1
    calc (P.α : ℝ)
        ≤ 2 * ((2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * ((P.α + 1) / 2) : ℕ) : ℝ) := hα_le_2k
      _ ≤ 2 * (C * Real.sqrt (d₀ : ℝ) * Real.log (Real.log ((4 * d₀ + 16 : ℕ) : ℝ))) := by linarith
      _ ≤ 2 * (C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (littlewood_mono_umgl hC_pos (by omega) hd₀_le) (by norm_num)
      _ = 2 * C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ)) := by ring
  · intro n D q d_q w_q P hq hne32 hd_q hd_D heq
    obtain ⟨d₀, f, hd₀, hf, hmul, hsq₀⟩ := Nat.sq_mul_squarefree_of_pos hd_q
    have hd_eq : d_q = d₀ * f ^ 2 := by rw [← hmul, mul_comm]
    have hd₀_le : d₀ ≤ D := le_trans (by rw [hd_eq]; exact Nat.le_mul_of_pos_right d₀ (pow_pos hf 2)) hd_D
    obtain ⟨hd23, hb⟩ := hNonEulerCore n q d₀ (f * w_q) P hq hne32 hd₀ hsq₀ (by rw [heq, hd_eq]; ring)
    have hk_le : ((2 * P.m.factorization q + 1 : ℕ) : ℝ) ≤
        ((2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) * (2 * P.m.factorization q + 1) : ℕ) : ℝ) := by
      have hpow1 : 1 ≤ 2 ^ ((imagQuadRamifiedPrimes d₀).card - 1) := Nat.one_le_pow _ 2 (by decide)
      exact_mod_cast Nat.le_mul_of_pos_left (2 * P.m.factorization q + 1) hpow1
    have hb1 : ((2 * P.m.factorization q + 1 : ℕ) : ℝ) ≤
        C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ)) :=
      hk_le.trans (hb.trans (littlewood_mono_umgl hC_pos (by omega) hd₀_le))
    have hnn : 0 ≤ C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ)) :=
      le_trans (Nat.cast_nonneg _) hb1
    have hb2 : ((2 * P.m.factorization q : ℕ) : ℝ) ≤
        2 * C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ)) := by
      have hlt : ((2 * P.m.factorization q : ℕ) : ℝ) ≤ ((2 * P.m.factorization q + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      linarith
    exact ⟨hb1, hb2⟩

/-- **Block 4.2 (Coupled GRH Littlewood + Uniform Mordell OPN Finiteness)**:
under `ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber` and
`UniformMordellHyperellipticTwistStmt` (ZERO `abc`, `JRB`, `Poly`), for every `K D M : ℕ`,
the set of OPNs with `ω(P.index) ≤ K`, at most `M` primes `q ∣ m` having `v_q(m) ≤ 2`, and
bounded squarefree imaginary-quadratic discriminant `d_q ≤ D` for all `q ∣ m` with `3 ≤ v_q(m)`
is **finite** (with `P.α` completely unbounded). -/
theorem opn_grh_littlewood_uniform_mordell_coupled_finiteness
    (hGL : ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber)
    (hUM : UniformMordellHyperellipticTwistStmt) (K D M : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      omega P.index ≤ K ∧
      (P.m.primeFactors.filter (fun q ↦ P.m.factorization q ≤ 2)).card ≤ M ∧
      ∀ q ∈ P.m.primeFactors, 3 ≤ P.m.factorization q →
        ∃ d_q w_q : ℕ, 0 < d_q ∧ Squarefree d_q ∧ d_q ≤ D ∧
          q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w_q ^ 2}.Finite := by
  obtain ⟨C, _, _, _, _, _, hNonEulerD⟩ := opn_grh_littlewood_loglog_and_near_quad_growth hGL
  set B : ℕ := max ⌈C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))⌉₊ 5
  refine (opn_smooth_exp_and_bounded_exp_finiteness_of_uniform_mordell hUM K B M).1.subset ?_
  rintro n ⟨hodd, hperf, P, hωK, hM, hdD⟩
  refine ⟨hodd, hperf, P, hωK, hM, fun q hq ℓ _ hℓ_dvd ↦ ?_⟩
  by_cases hle2 : P.m.factorization q ≤ 2
  · exact le_trans (Nat.le_of_dvd (by omega) hℓ_dvd) (le_trans (by omega : 2 * P.m.factorization q + 1 ≤ 5) (le_max_right _ _))
  · obtain ⟨d_q, w_q, hd_q, _, hd_le, heq⟩ := hdD q hq (by omega)
    have hbound := (hNonEulerD n D q d_q w_q P hq (by omega) hd_q hd_le heq).1
    have hceil : ((2 * P.m.factorization q + 1 : ℕ) : ℝ) ≤
        (⌈C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))⌉₊ : ℝ) :=
      hbound.trans (Nat.le_ceil _)
    have hnat : 2 * P.m.factorization q + 1 ≤
        ⌈C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))⌉₊ := by
      exact_mod_cast hceil
    exact le_trans (Nat.le_of_dvd (by omega) hℓ_dvd) (hnat.trans (le_max_left _ _))

/-! ### Section 5 — Anti-Spoof & Concrete Curve / Littlewood Witness Filter -/

/-- **Block 5 (Anti-spoof & concrete `m = 9` curve / Littlewood sharpness filter)**:
certifies:
1. Descartes's spoof (`IsSpoofPerfect descartesSpoof`, composite Euler base `22021`, and zero
   primes in `m = 3003` with `3 ≤ v_q(m)`, confirming the necessity of the `M`-bound on `v_q ≤ 2`).
2. Voight's signed spoof (`P = -127`, `(-127 : ℤ) + 1 < 0`).
3. Concrete `m = 9` (`f = 4`) curve witnesses: `9 ∈ oddSmoothCoverFinset 5`,
   `σ 1 (3 ^ 8) = 13 * 757` (both prime), and `∑ j ∈ Finset.range 9, 27 ^ j ∣ σ 1 (3 ^ 26)`.
4. Imaginary-quadratic sharpness witnesses: `3 ^ 3 = 1 + 26 * 1 ^ 2` (`6 ∣ h(-26)`) and
   `5 ^ 3 = 1 + 31 * 2 ^ 2` (`3 ∣ h(-31)`). -/
theorem descartes_voight_uniform_mordell_littlewood_filter :
    (IsSpoofPerfect descartesSpoof ∧ (22021, 1) ∈ descartesSpoof ∧ ¬ Nat.Prime 22021 ∧
      ((3003 : ℕ).primeFactors.filter (fun q ↦ 3 ≤ (3003 : ℕ).factorization q) = ∅)) ∧
    ((1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      (-127 : ℤ) + 1 < 0 ∧ Nat.Prime 127) ∧
    (9 ∈ oddSmoothCoverFinset 5 ∧ σ 1 (3 ^ 8) = 13 * 757 ∧ Nat.Prime 13 ∧ Nat.Prime 757 ∧
      (∑ j ∈ Finset.range 9, 27 ^ j) ∣ σ 1 (3 ^ 26)) ∧
    (3 ^ 3 = 1 + 26 * 1 ^ 2 ∧ 6 ∣ imagQuadClassNumber 26 (by decide) ∧
      5 ^ 3 = 1 + 31 * 2 ^ 2 ∧ 3 ∣ imagQuadClassNumber 31 (by decide)) := by
  have h3003_sf : Squarefree (3003 : ℕ) := by
    rw [show (3003 : ℕ) = 3 * (7 * (11 * 13)) by norm_num]
    exact Nat.squarefree_mul_iff.mpr ⟨by decide, (by norm_num : Nat.Prime 3).squarefree,
      Nat.squarefree_mul_iff.mpr ⟨by decide, (by norm_num : Nat.Prime 7).squarefree,
        Nat.squarefree_mul_iff.mpr ⟨by decide, (by norm_num : Nat.Prime 11).squarefree,
          (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩
  have h3003_empty :
      (3003 : ℕ).primeFactors.filter (fun q ↦ 3 ≤ (3003 : ℕ).factorization q) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq3 : 3 ≤ (3003 : ℕ).factorization q := (Finset.mem_filter.mp hq).2
    have hq2 : q ^ 2 ∣ 3003 :=
      (hq_pr.pow_dvd_iff_le_factorization (by decide)).mpr (by omega)
    rw [sq] at hq2
    exact hq_pr.not_isUnit (h3003_sf q hq2)
  have hσ38 : σ 1 (3 ^ 8) = 13 * 757 := by
    rw [sigma_one_prime_pow Nat.prime_three]
    norm_num [Finset.sum_range_succ]
  have h27_dvd : (∑ j ∈ Finset.range 9, 27 ^ j) ∣ σ 1 (3 ^ 26) := by
    have h := (geom_sum_factor_dvd_sigma_of_dvd_succ (q := 3) (e := 13) (f := 4)
      Nat.prime_three (by decide) (by decide) (by decide)).2
    simpa only [show 2 * 4 + 1 = 9 by decide, show (2 * 13 + 1) / 9 = 3 by decide,
      show 3 ^ 3 = 27 by decide, show 2 * 13 = 26 by decide] using h
  obtain ⟨hvoight, _, h127, _, _⟩ := voight_spoof
  have hsq26 : Squarefree 26 :=
    Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, (by norm_num : Nat.Prime 13).squarefree⟩
  have h6_26 : 6 ∣ imagQuadClassNumber 26 (by decide) :=
    ((imagQuad_genus_mul_k_dvd_classNumber_and_growth (Q := 3) (k := 3) (d₀ := 26) (w := 1)
      (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩ (by decide) (by decide) hsq26 (by decide) (by decide)).2.2.2
      (by decide)).1
  have h3_31 : 3 ∣ imagQuadClassNumber 31 (by decide) :=
    (imagQuad_exact_order_and_k_dvd_classNumber (Q := 5) (k := 3) (d := 31) (w := 2)
      (by decide) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)).2.1
  exact ⟨⟨descartesSpoof_isSpoofPerfect, by decide, fun hp ↦ by
      rcases hp.eq_one_or_self_of_dvd 19 ⟨1159, by norm_num⟩ with h | h <;> omega, h3003_empty⟩,
    ⟨hvoight, by omega, h127⟩,
    ⟨by unfold oddSmoothCoverFinset; exact Finset.mem_union_left _ (by decide),
      hσ38, by norm_num, by norm_num, h27_dvd⟩,
    ⟨by decide, h6_26, by decide, h3_31⟩⟩

end Strategy.Proofs
