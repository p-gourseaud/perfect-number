module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
import Assumptions.Proofs.Euler
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.LockCHirzebruchTruncatedVojta
import Strategy.Proofs.LockCJointRadical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deep Hirzebruch Collapse at `e₀ = 2` (Powerful & Cube-Powerful `g`, Lock C `ω(d) = 3`)

1. **Block 1**: `IsPowerful` (`rad(m)² ∣ m`), `IsCubePowerful` (`rad(m)³ ∣ m`), radical
   cancellation, and `hirzebruch_e0_two_excess_bound`.
2. **Block 2**: Universal all-`k` (`k ≥ 3`) closure of powerful `g` when `q₀ ∤ P.s`.
3. **Block 3**: Zero-`JRB`/zero-`Poly` cube-powerful kill (3A) and uniform `c ≥ 3` prime-power
   closure in `ω(d) = 3` via `(2/3)^(2 - 4/c) ≥ 4/9` (3B) — BOTH valid even when `q₀ ∣ P.s`.
4. **Block 4**: Unified `ω(d) = 3` master synthesis (`3 ≤ e₀ ≤ E₀`, `e₀ = 2` powerful/`q₀ ∤ P.s`,
   and all `e₀ = 2` cube-powerful `g`) plus Descartes/Voight/powerful anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Exact `e₀ = 2` Excess-Factorization Identity & Radical Cancellation -/

/-- A natural number `m` is **powerful** (`2`-full) if `(radical m) ^ 2 ∣ m`. -/
@[expose] def IsPowerful (m : ℕ) : Prop := (radical m) ^ 2 ∣ m

/-- A natural number `m` is **cube-powerful** (`3`-full) if `(radical m) ^ 3 ∣ m`. -/
@[expose] def IsCubePowerful (m : ℕ) : Prop := (radical m) ^ 3 ∣ m

private theorem radical_pos_dc (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_pow_dvd_iff_dc {m k : ℕ} :
    (radical m) ^ k ∣ m ↔ ∀ r : ℕ, r.Prime → r ∣ m → r ^ k ∣ m := by
  by_cases hm : m = 0
  · subst hm; simp only [dvd_zero, implies_true]
  refine ⟨fun h r hr hrdvd ↦ dvd_trans
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, hrdvd, hm⟩)) k) h,
    fun h ↦ ?_⟩
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization, radical, ← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ pow_dvd_pow p ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact (hpr.pow_dvd_iff_le_factorization hm).mp (h p hpr (Nat.dvd_of_mem_primeFactors hp))

theorem isPowerful_iff_forall_prime_sq_dvd {m : ℕ} : IsPowerful m ↔ ∀ r : ℕ, r.Prime → r ∣ m → r ^ 2 ∣ m :=
  radical_pow_dvd_iff_dc

theorem isCubePowerful_iff_forall_prime_cube_dvd {m : ℕ} : IsCubePowerful m ↔ ∀ r : ℕ, r.Prime → r ∣ m → r ^ 3 ∣ m :=
  radical_pow_dvd_iff_dc

theorem isPowerful_of_isCubePowerful {m : ℕ} (h : IsCubePowerful m) : IsPowerful m :=
  dvd_trans (pow_dvd_pow (radical m) (by decide : 2 ≤ 3)) h

theorem radical_prime_pow {r c : ℕ} (hr : r.Prime) (hc : 1 ≤ c) : radical (r ^ c) = r := by
  have hpf : (r ^ c).primeFactors = {r} := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_singleton, ne_eq, pow_eq_zero_iff',
      hr.ne_zero, false_and, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, hdvd⟩ ↦ (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hdvd),
      fun h ↦ by rw [h]; exact ⟨hr, dvd_pow_self r (by omega)⟩⟩
  unfold radical; rw [hpf, Finset.prod_singleton]

theorem isPowerful_prime_pow {r c : ℕ} (hr : r.Prime) (hc : 2 ≤ c) : IsPowerful (r ^ c) := by
  unfold IsPowerful; rw [radical_prime_pow hr (by omega)]; exact pow_dvd_pow r hc

theorem isCubePowerful_prime_pow {r c : ℕ} (hr : r.Prime) (hc : 3 ≤ c) : IsCubePowerful (r ^ c) := by
  unfold IsCubePowerful; rw [radical_prime_pow hr (by omega)]; exact pow_dvd_pow r hc

/-- Cancelling `(radical g) ^ 2` from `A * g ≤ B * (radical g) ^ 2` when `IsPowerful g`. -/
theorem radical_sq_dvd_imp_cancel {A B : ℝ} {g : ℕ} (hA : 0 ≤ A) (hg : 0 < g)
    (hpow : IsPowerful g) (h : A * (g : ℝ) ≤ B * (radical g : ℝ) ^ 2) : A ≤ B :=
  le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.le_of_dvd hg hpow : (radical g : ℝ) ^ 2 ≤ (g : ℝ)) hA).trans h)
    (pow_pos (by exact_mod_cast radical_pos_dc g) 2)

/-- Cancelling `(radical g) ^ 2` when `IsCubePowerful g`, retaining `radical g` on the LHS. -/
theorem radical_cube_dvd_imp_cancel {A B : ℝ} {g : ℕ} (hA : 0 ≤ A) (hg : 0 < g)
    (hcube : IsCubePowerful g) (h : A * (g : ℝ) ≤ B * (radical g : ℝ) ^ 2) :
    A * (radical g : ℝ) ≤ B :=
  le_of_mul_le_mul_right (
    calc (A * (radical g : ℝ)) * (radical g : ℝ) ^ 2 = A * (radical g : ℝ) ^ 3 := by ring
      _ ≤ A * (g : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_dvd hg hcube) hA
      _ ≤ B * (radical g : ℝ) ^ 2 := h) (pow_pos (by exact_mod_cast radical_pos_dc g) 2)

/-! ### Private Arithmetic Helpers -/

private theorem m_pos_dc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
private theorem index_pos_dc {n : ℕ} (P : OddPerfectParams n) : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem not_two_dvd_s_dc {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) : ¬ (2 ∣ P.s) := fun ⟨t, ht⟩ ↦ by
  have h1 := P.hsigma_p
  rw [hα, pow_one, sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h1
  have h4 : P.p + 1 = 4 * (t * P.v ^ 2) := by rw [h1, ht]; ring
  have := P.hp4; omega

private theorem squarefree_le_of_prime_dvd_dc {a M : ℕ} (ha : 0 < a) (hsq : Squarefree a)
    (hM : 0 < M) (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : a ≤ M := by
  have hrad_dvd : radical M ∣ M := by
    have h1 := (radical_pow_dvd_iff_dc (m := M) (k := 1)).mpr fun _ _ hd ↦ by simpa only [pow_one] using hd
    simpa only [pow_one] using h1
  have ha_dvd_rad : a ∣ radical a := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha.ne']
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
    have hfac : a.factorization r ≤ 1 := by
      by_contra hgt; exact (Nat.prime_of_mem_primeFactors hr).not_isUnit (hsq r
        (by rw [← sq]; exact dvd_trans (pow_dvd_pow r (by omega)) (Nat.ordProj_dvd a r)))
    simpa only [pow_one] using pow_dvd_pow r hfac
  exact Nat.le_of_dvd hM (dvd_trans ha_dvd_rad (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
    fun r hr ↦ Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩) hrad_dvd))

private theorem sigma_prime_pow_pos_dc {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) :=
  sigma_one_prime_pow hq a ▸ Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem p_le_two_q4_dc {q p : ℕ} (hq : q.Prime) (hp_dvd : p ∣ σ 1 (q ^ 4)) : p ≤ 2 * q ^ 4 := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq 4; have hq2 := hq.two_le
  exact (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_dc hq 4) hp_dvd)
    (Nat.lt_of_mul_lt_mul_left (a := q - 1) (calc (q - 1) * σ 1 (q ^ 4) < q ^ (4 + 1) := by omega
      _ = q * q ^ 4 := pow_succ' q 4
      _ ≤ ((q - 1) * 2) * q ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ 4) := by ring))).le

private theorem prime_mem_m_dc {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  exact Nat.mem_primeFactors.mpr ⟨hqp, hqp.dvd_of_dvd_pow (n := 2) (dvd_trans
    (Nat.dvd_of_mem_primeFactors hq)
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩), (m_pos_dc P).ne'⟩

private theorem g_props_e0_two_dc {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1)
    {q₀ : ℕ} (hq₀_m : q₀ ∈ P.m.primeFactors) (he2 : P.m.factorization q₀ = 2)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ 4)) :
    let g := σ 1 (q₀ ^ 4) / P.p
    0 < g ∧ g ∣ P.index ∧ g ∣ P.m ^ 2 ∧ ¬ (q₀ ∣ g) := by
  intro g; have hq₀ := Nat.prime_of_mem_primeFactors hq₀_m
  have hgp : g * P.p = σ 1 (q₀ ^ 4) := Nat.div_mul_cancel hp_dvd
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    rw [hg0, zero_mul] at hgp; exact (sigma_prime_pow_pos_dc hq₀ 4).ne' hgp.symm
  have hfact : (P.m ^ 2).factorization q₀ = 4 := by
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, he2]
  have hσ_dvd : σ 1 (q₀ ^ 4) ∣ P.p * P.index := by
    have hdvd_m2 : q₀ ^ 4 ∣ P.m ^ 2 := hfact ▸ Nat.ordProj_dvd (P.m ^ 2) q₀
    have hσ_eq : P.p * P.index = σ 1 (P.m ^ 2) := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα, pow_one]; ring
    rw [hσ_eq, ← Nat.mul_div_cancel' hdvd_m2, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (hfact ▸ (Nat.coprime_ordCompl hq₀ (pow_ne_zero 2 (m_pos_dc P).ne')).pow_left _)]
    exact dvd_mul_right _ _
  have hg_idx : g ∣ P.index := by
    rw [← hgp] at hσ_dvd; rcases hσ_dvd with ⟨t, ht⟩
    exact ⟨t, Nat.mul_left_cancel P.hp_prime.pos (by linarith)⟩
  exact ⟨hg_pos, hg_idx, dvd_trans hg_idx
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩,
    fun hd ↦ hq₀.not_dvd_one ((coprime_prime_sigma_one_prime_pow hq₀ 4).gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl (hgp ▸ dvd_mul_of_dvd_left hd P.p))⟩

/-- **Exact `e₀ = 2` Excess-Factorization Identity** under `TruncatedVojtaSigmaSurfaceStmt`. -/
theorem hirzebruch_e0_two_excess_bound (hTV : TruncatedVojtaSigmaSurfaceStmt) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) →
        let g := σ 1 (q₀ ^ 4) / P.p
        (q₀ : ℝ) ^ (2 - 2 * ε) * (g : ℝ) ≤ (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) ∧
        (IsPowerful g → (q₀ : ℝ) ^ (2 - 2 * ε) ≤ (8 * C ^ 2) * (P.s : ℝ)) ∧
        (IsCubePowerful g → (q₀ : ℝ) ^ (2 - 2 * ε) * (radical g : ℝ) ≤ (8 * C ^ 2) * (P.s : ℝ)) := by
  obtain ⟨C, hC, hmaster⟩ := hirzebruch_vojta_opn_master_ineq hTV 2 (by decide) hε
  refine ⟨C, hC, fun n P q₀ hα hq₀_m he2 hp_dvd ↦ ?_⟩; intro g
  have hbase : (q₀ : ℝ) ^ (2 - 2 * ε) * (g : ℝ) ≤ (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) := by
    have hexp : ((2 * (2 : ℕ) : ℝ) - 2 - 2 * ε) = 2 - 2 * ε := by push_cast; ring
    simpa only [hexp] using (hmaster n P q₀ hα hq₀_m he2 hp_dvd).2.2
  have hg_pos : 0 < g := (g_props_e0_two_dc P hα hq₀_m he2 hp_dvd).1
  have hre : (q₀ : ℝ) ^ (2 - 2 * ε) * (g : ℝ) ≤ ((8 * C ^ 2) * (P.s : ℝ)) * (radical g : ℝ) ^ 2 := by linarith
  exact ⟨hbase,
    fun hpow ↦ radical_sq_dvd_imp_cancel (Real.rpow_nonneg (Nat.cast_nonneg _) _) hg_pos hpow hre,
    fun hcube ↦ radical_cube_dvd_imp_cancel (Real.rpow_nonneg (Nat.cast_nonneg _) _) hg_pos hcube hre⟩

/-! ### Block 2 — Universal All-`k` (`k ≥ 3`) Closure of Powerful `g` when `q₀ ∤ P.s` -/

private abbrev JRB2Bound (k : ℕ) (Poly : MvPolynomial (Fin k) ℚ) (M₁ : ℝ) : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
    Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
    P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) → e i₀ ≤ 2 → (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 4) ≤ (B : ℝ) →
    MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
    (B : ℝ) ≤ M₁ ∧ (q i₀ : ℝ) ≤ M₁ ∧ (radical P.index : ℝ) ≤ M₁ ^ 2 ∧ (P.p : ℝ) ≤ 2 * M₁ ^ (2 * 2)

private abbrev E2Bound (C ε : ℝ) : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
    P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) →
    let g := σ 1 (q₀ ^ 4) / P.p
    (q₀ : ℝ) ^ (2 - 2 * ε) * (g : ℝ) ≤ (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) ∧
    (IsPowerful g → (q₀ : ℝ) ^ (2 - 2 * ε) ≤ (8 * C ^ 2) * (P.s : ℝ)) ∧
    (IsCubePowerful g → (q₀ : ℝ) ^ (2 - 2 * ε) * (radical g : ℝ) ≤ (8 * C ^ 2) * (P.s : ℝ))

private theorem s_le_B_of_not_dvd_s_dc {k n : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ)
    (i₀ : Fin k) (hq_img : Finset.image q Finset.univ = P.index.primeFactors) (hndvd : ¬ (q i₀ ∣ P.s)) :
    P.s ≤ ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) := by
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  refine squarefree_le_of_prime_dvd_dc P.hs_pos P.hs_squarefree
    (Finset.prod_pos fun j _ ↦ pow_pos (Nat.prime_of_mem_primeFactors (hq_mem j)).pos _) fun r hr hrs ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hq_img.symm ▸ Nat.mem_primeFactors.mpr
    ⟨hr, dvd_trans hrs (dvd_mul_right P.s (P.u ^ 2)), (index_pos_dc P).ne'⟩)
  have hjne : j ≠ i₀ := fun h ↦ hndvd (h ▸ hrs)
  refine dvd_trans (Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩))
    (Finset.prod_dvd_prod_of_dvd _ _ fun l _ ↦ ?_)
  have hm := prime_mem_m_dc P (hq_mem l)
  have hne : P.m.factorization (q l) ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  simpa only [pow_one] using pow_dvd_pow (q l) (by omega : 1 ≤ 2 * P.m.factorization (q l) - 1)

private theorem close_e0_two_of_q32_dc {k n : ℕ} {Poly : MvPolynomial (Fin k) ℚ} {M₁ K : ℝ}
    (hM₁ : 1 ≤ M₁) (hK1 : 1 ≤ K) (hJRB : JRB2Bound k Poly M₁) (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k) (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (he2 : P.m.factorization (q i₀) = 2) (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ 4))
    (hne : MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))) Poly ≠ 0)
    (hq32 : (q i₀ : ℝ) ^ ((3 : ℝ) / 2) ≤
      K * ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) : ℕ) : ℝ)) :
    let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1)
    let M : ℝ := max M₁ (K ^ 8)
    (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧ (P.p : ℝ) ≤ 2 * M ^ 4 := by
  intro B M
  have hM₁_le : M₁ ≤ M := le_max_left _ _; have hK8_le : K ^ 8 ≤ M := le_max_right _ _
  by_cases hexcess : (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 4) ≤ (B : ℝ)
  · obtain ⟨hB, hq0, hrad, hp⟩ := hJRB n P q i₀ hq_inj hq_img
      (by dsimp only; rw [he2]; exact hp_dvd) (by dsimp only; omega) hexcess hne
    exact ⟨hB.trans hM₁_le, hq0.trans hM₁_le, hrad.trans (pow_le_pow_left₀ (by linarith) hM₁_le 2),
      hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM₁_le 4) (by norm_num))⟩
  · have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
    have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
    have hq1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_prime i₀).one_le
    have hq : (0 : ℝ) < (q i₀ : ℝ) := by linarith
    have hB_lt : (B : ℝ) < (q i₀ : ℝ) ^ ((5 : ℝ) / 4) := by rwa [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, ← not_le]
    have hq14 : (q i₀ : ℝ) ^ ((1 : ℝ) / 4) ≤ K := le_of_mul_le_mul_right
      ((show (q i₀ : ℝ) ^ ((3 : ℝ) / 2) = (q i₀ : ℝ) ^ ((1 : ℝ) / 4) * (q i₀ : ℝ) ^ ((5 : ℝ) / 4) by
          rw [← Real.rpow_add hq]; congr 1; norm_num) ▸
        hq32.trans (mul_le_mul_of_nonneg_left hB_lt.le (by linarith))) (Real.rpow_pos_of_pos hq _)
    have hq0_K4 : (q i₀ : ℝ) ≤ K ^ 4 := by
      have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) hq14 4
      rw [← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul hq.le,
        show (1 : ℝ) / 4 * (4 : ℕ) = 1 by push_cast; ring, Real.rpow_one] at h4; exact h4
    have hq0_M : (q i₀ : ℝ) ≤ M := (hq0_K4.trans (pow_le_pow_right₀ hK1 (by decide))).trans hK8_le
    have hB_M : (B : ℝ) ≤ M := by
      have hB2 : (B : ℝ) ≤ (q i₀ : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]; exact hB_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
      exact (hB2.trans ((pow_le_pow_left₀ hq.le hq0_K4 2).trans (by ring_nf; exact le_rfl))).trans hK8_le
    have hrad_nat : radical P.index ≤ q i₀ * B := by
      rw [show radical P.index = ∏ i : Fin k, q i by
        unfold radical; rw [← hq_img, Finset.prod_image (fun _ _ _ _ hab ↦ hq_inj hab)],
        ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
      refine Nat.mul_le_mul_left (q i₀) (Finset.prod_le_prod fun j _ ↦ ?_)
      have hm := prime_mem_m_dc P (hq_mem j)
      have hne' : P.m.factorization (q j) ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      simpa only [pow_one] using Nat.pow_le_pow_right (hq_prime j).pos (by omega : 1 ≤ 2 * P.m.factorization (q j) - 1)
    exact ⟨hB_M, hq0_M, (by exact_mod_cast hrad_nat : (radical P.index : ℝ) ≤ (q i₀ : ℝ) * (B : ℝ)).trans
        ((mul_le_mul hq0_M hB_M (Nat.cast_nonneg _) (by linarith)).trans (sq M).symm.le),
      (by exact_mod_cast p_le_two_q4_dc (hq_prime i₀) hp_dvd : (P.p : ℝ) ≤ 2 * (q i₀ : ℝ) ^ 4).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq0_M 4) (by norm_num))⟩

private theorem e0_two_powerful_not_dvd_s_q32_dc {k n : ℕ} {C ε : ℝ} (hε : ε ≤ 1 / 4)
    (hE2 : E2Bound C ε) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k)
    (hα : P.α = 1) (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (he2 : P.m.factorization (q i₀) = 2) (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ 4))
    (hndvd : ¬ (q i₀ ∣ P.s)) (hpow : IsPowerful (σ 1 ((q i₀) ^ 4) / P.p)) :
    (q i₀ : ℝ) ^ ((3 : ℝ) / 2) ≤ (8 * C ^ 2) *
      ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) : ℕ) : ℝ) := by
  have hq_mem : q i₀ ∈ P.index.primeFactors := hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i₀)
  have hq1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq_mem).one_le
  exact ((Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)).trans
    ((hE2 n P (q i₀) hα (prime_mem_m_dc P hq_mem) he2 hp_dvd).2.1 hpow)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast s_le_B_of_not_dvd_s_dc P q i₀ hq_img hndvd) (by positivity))

/-- **Universal All-`k` Closure of Powerful `g` at `e₀ = 2` (`¬ q i₀ ∣ P.s`)**. -/
theorem lock_c_e0_two_powerful_g_not_dvd_s_closed_all_k
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (hJ : JointRadicalBoundStmt) (k : ℕ) (_hk : 3 ≤ k) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        e i₀ = 2 → P.p ∣ σ 1 ((q i₀) ^ 4) → ¬ (q i₀ ∣ P.s) → IsPowerful (σ 1 ((q i₀) ^ 4) / P.p) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧ (P.p : ℝ) ≤ 2 * M ^ 4 := by
  obtain ⟨C, _, hE2⟩ := hirzebruch_e0_two_excess_bound hTV (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Poly, M₁, hPoly_ne, hM₁, hJRB⟩ :=
    lock_c_d_joint_radical_bounded_of_excess hJ k 2 (by norm_num : (0 : ℝ) < 1 / 4)
  let K : ℝ := max 1 (8 * C ^ 2)
  refine ⟨Poly, max M₁ (K ^ 8), hPoly_ne, le_trans hM₁ (le_max_left _ _),
    fun n P q i₀ hα hq_inj hq_img he2 hp_dvd hndvd hpow hne ↦
      close_e0_two_of_q32_dc hM₁ (le_max_left 1 _) hJRB P q i₀ hq_inj hq_img he2 hp_dvd hne
        ((e0_two_powerful_not_dvd_s_q32_dc le_rfl hE2 P q i₀ hα hq_img he2 hp_dvd hndvd hpow).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (8 * C ^ 2)) (Nat.cast_nonneg _)))⟩

/-! ### Block 3 — Direct Zero-`JRB` Zero-`Poly` Kills & Uniform `c ≥ 3` Prime-Power Closure -/

/-- **Theorem 3A — Direct Zero-`JRB`, Zero-`Poly` Cube-Powerful Kill** (works EVEN IF `q₀ ∣ P.s`). -/
theorem hirzebruch_e0_two_full_cube_powerful_direct_zero_poly_kill
    (hTV : TruncatedVojtaSigmaSurfaceStmt) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) →
        let g := σ 1 (q₀ ^ 4) / P.p
        IsCubePowerful g → (∀ r : ℕ, r.Prime → r ∣ P.s → r ≠ q₀ → r ∣ g) →
        (¬ (q₀ ∣ P.s) → (q₀ : ℝ) ^ (2 - 2 * ε) ≤ 8 * C ^ 2) ∧
        (q₀ ∣ P.s → (q₀ : ℝ) ^ (1 - 2 * ε) ≤ 8 * C ^ 2) := by
  obtain ⟨C, hC, hE2⟩ := hirzebruch_e0_two_excess_bound hTV hε
  refine ⟨C, hC, fun n P q₀ hα hq₀_m he2 hp_dvd hcube hcover ↦ ?_⟩
  let g := σ 1 (q₀ ^ 4) / P.p; have hq₀ := Nat.prime_of_mem_primeFactors hq₀_m
  have hg_pos : 0 < g := (g_props_e0_two_dc P hα hq₀_m he2 hp_dvd).1
  have hrad_pos : (0 : ℝ) < (radical g : ℝ) := by exact_mod_cast radical_pos_dc g
  have hmain := (hE2 n P q₀ hα hq₀_m he2 hp_dvd).2.2 hcube
  have hr_rad : ∀ r : ℕ, r.Prime → r ∣ P.s → r ≠ q₀ → r ∣ radical g := fun r hr hrs hne ↦
    Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, hcover r hr hrs hne, hg_pos.ne'⟩)
  refine ⟨fun hndvd ↦ le_of_mul_le_mul_right (hmain.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (squarefree_le_of_prime_dvd_dc P.hs_pos P.hs_squarefree (radical_pos_dc g)
      fun r hr hrs ↦ hr_rad r hr hrs fun h ↦ hndvd (h ▸ hrs))) (by positivity))) hrad_pos, fun hdvd ↦ ?_⟩
  have hs_div_ndvd : ¬ (q₀ ∣ P.s / q₀) := fun h ↦ hq₀.not_isUnit
    (P.hs_squarefree q₀ (by rw [← Nat.mul_div_cancel' hdvd]; exact mul_dvd_mul_left _ h))
  have hs_le : (P.s : ℝ) ≤ (q₀ : ℝ) * (radical g : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd ▸ Nat.mul_le_mul_left q₀
      (squarefree_le_of_prime_dvd_dc (Nat.div_pos (Nat.le_of_dvd P.hs_pos hdvd) hq₀.pos)
        (P.hs_squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd)) (radical_pos_dc g)
        fun r hr hrdiv ↦ hr_rad r hr (dvd_trans hrdiv (Nat.div_dvd_of_dvd hdvd))
          fun h ↦ hs_div_ndvd (h ▸ hrdiv)))
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hpow_eq : (q₀ : ℝ) ^ (2 - 2 * ε) = (q₀ : ℝ) ^ (1 - 2 * ε) * (q₀ : ℝ) := by
    rw [show 2 - 2 * ε = (1 - 2 * ε) + 1 by ring, Real.rpow_add hq₀_pos, Real.rpow_one]
  exact le_of_mul_le_mul_right (calc (q₀ : ℝ) ^ (1 - 2 * ε) * ((q₀ : ℝ) * (radical g : ℝ))
      = (q₀ : ℝ) ^ (2 - 2 * ε) * (radical g : ℝ) := by rw [hpow_eq]; ring
    _ ≤ (8 * C ^ 2) * (P.s : ℝ) := hmain
    _ ≤ (8 * C ^ 2) * ((q₀ : ℝ) * (radical g : ℝ)) := mul_le_mul_of_nonneg_left hs_le (by positivity))
    (mul_pos hq₀_pos hrad_pos)

private theorem fin3_erase_eq_pair_dc (i₀ i₁ : Fin 3) (h10 : i₁ ≠ i₀) :
    ∃ i₂ : Fin 3, i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧ Finset.univ.erase i₀ = {i₁, i₂} := by
  have hcard : ((Finset.univ.erase i₀).erase i₁).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp hcard
  have hmem : i₂ ∈ (Finset.univ.erase i₀).erase i₁ := hi₂ ▸ Finset.mem_singleton_self i₂
  exact ⟨i₂, (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1, (Finset.mem_erase.mp hmem).1,
    by rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i₁⟩), hi₂]⟩

private theorem rpow_prime_power_cube_uniform_dc {c : ℕ} (hc : 3 ≤ c)
    {K₀ q₀ r q₂ B : ℝ} (hK₀ : 0 < K₀) (hq₀1 : 1 ≤ q₀) (hr : 0 < r) (hB : 0 < B)
    (h1 : q₀ ^ ((11 : ℝ) / 6) * r ^ c ≤ K₀ * r ^ 2 * (q₀ * r * q₂))
    (h2 : q₂ * r ^ (c - 1) ≤ B) (h3 : 2 * q₀ ≤ 3 * r ^ c) :
    (4 / 9 : ℝ) * q₀ ^ ((3 : ℝ) / 2) ≤ K₀ * B := by
  have hq₀ : 0 < q₀ := by linarith
  have hrc : r ^ c = r ^ 3 * r ^ (c - 3) := by rw [← pow_add, Nat.add_sub_of_le hc]
  have hq116 : q₀ ^ ((11 : ℝ) / 6) = q₀ * q₀ ^ ((5 : ℝ) / 6) := by
    rw [show (11 : ℝ) / 6 = 1 + 5 / 6 by norm_num, Real.rpow_add hq₀, Real.rpow_one]
  have hstep1 : q₀ ^ ((5 : ℝ) / 6) * r ^ (c - 3) ≤ K₀ * q₂ := le_of_mul_le_mul_left
    (calc (q₀ * r ^ 3) * (q₀ ^ ((5 : ℝ) / 6) * r ^ (c - 3)) = q₀ ^ ((11 : ℝ) / 6) * r ^ c := by rw [hq116, hrc]; ring
      _ ≤ (q₀ * r ^ 3) * (K₀ * q₂) := by linarith) (by positivity)
  have hstep2 : q₀ ^ ((5 : ℝ) / 6) * r ^ (2 * c - 4) ≤ K₀ * B := by
    have hpow : r ^ (2 * c - 4) = r ^ (c - 3) * r ^ (c - 1) := by rw [← pow_add]; congr 1; omega
    have h1' := mul_le_mul_of_nonneg_right hstep1 (pow_nonneg hr.le (c - 1))
    have h2' := mul_le_mul_of_nonneg_left h2 hK₀.le
    rw [hpow]; linarith
  have hcoeff : (4 / 9 : ℝ) ^ c ≤ (2 / 3 : ℝ) ^ (2 * c - 4) := by
    rw [show (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hexp : (q₀ ^ ((3 : ℝ) / 2)) ^ c ≤ (q₀ ^ ((5 : ℝ) / 6)) ^ c * q₀ ^ (2 * c - 4) := by
    rw [← Real.rpow_natCast (_ ^ _) c, ← Real.rpow_mul hq₀.le, ← Real.rpow_natCast (_ ^ _) c,
      ← Real.rpow_mul hq₀.le, ← Real.rpow_natCast q₀ (2 * c - 4), ← Real.rpow_add hq₀]
    refine Real.rpow_le_rpow_of_exponent_le hq₀1 ?_
    have hc_r : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  exact le_of_pow_le_pow_left₀ (by omega : c ≠ 0) (by positivity) (
    calc ((4 / 9 : ℝ) * q₀ ^ ((3 : ℝ) / 2)) ^ c = (4 / 9 : ℝ) ^ c * (q₀ ^ ((3 : ℝ) / 2)) ^ c := mul_pow _ _ c
      _ ≤ (2 / 3 : ℝ) ^ (2 * c - 4) * ((q₀ ^ ((5 : ℝ) / 6)) ^ c * q₀ ^ (2 * c - 4)) :=
          mul_le_mul hcoeff hexp (by positivity) (by positivity)
      _ = (q₀ ^ ((5 : ℝ) / 6)) ^ c * ((2 / 3 : ℝ) * q₀) ^ (2 * c - 4) := by rw [mul_pow]; ring
      _ ≤ (q₀ ^ ((5 : ℝ) / 6)) ^ c * (r ^ c) ^ (2 * c - 4) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith : (2 / 3 : ℝ) * q₀ ≤ r ^ c) _) (by positivity)
      _ = (q₀ ^ ((5 : ℝ) / 6) * r ^ (2 * c - 4)) ^ c := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c]
      _ ≤ (K₀ * B) ^ c := pow_le_pow_left₀ (by positivity) hstep2 c)

private theorem e0_two_prime_power_cube_q32_dc {C : ℝ} (hC : 0 < C) (hE2 : E2Bound C ((1 : ℝ) / 12))
    {n : ℕ} (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3) (hα : P.α = 1)
    (hq_inj : Function.Injective q) (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (he2 : P.m.factorization (q i₀) = 2) (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ 4))
    (hrc : ∃ r c : ℕ, r.Prime ∧ 3 ≤ c ∧ σ 1 ((q i₀) ^ 4) / P.p = r ^ c) :
    (q i₀ : ℝ) ^ ((3 : ℝ) / 2) ≤ (18 * C ^ 2) *
      ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * P.m.factorization (q j) - 1) : ℕ) : ℝ) := by
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hq0_m : q i₀ ∈ P.m.primeFactors := prime_mem_m_dc P (hq_mem i₀)
  obtain ⟨r, c, hr, hc, hgeq⟩ := hrc
  by_cases hqs : q i₀ ∣ P.s
  · obtain ⟨_, hg_idx, hg_m2, hq0_ndvd_g⟩ := g_props_e0_two_dc P hα hq0_m he2 hp_dvd
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hq_img.symm ▸ Nat.mem_primeFactors.mpr
      ⟨hr, dvd_trans (dvd_pow_self r (by omega)) (hgeq ▸ hg_idx), (index_pos_dc P).ne'⟩)
    obtain ⟨i₂, _, h21, herase⟩ := fin3_erase_eq_pair_dc i₀ i₁
      (fun h ↦ hq0_ndvd_g (by rw [hgeq, h]; exact dvd_pow_self (q i₀) (by omega)))
    have hc_le : c ≤ 2 * e i₁ := by
      have hfac : (P.m ^ 2).factorization (q i₁) = 2 * e i₁ := by
        rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact hfac ▸ (hr.pow_dvd_iff_le_factorization (pow_ne_zero 2 (m_pos_dc P).ne')).mp (hgeq ▸ hg_m2)
    have hq2_rc1_le_B : q i₂ * (q i₁) ^ (c - 1) ≤ B := by
      have hm := prime_mem_m_dc P (hq_mem i₂)
      have hne : e i₂ ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [show B = (q i₁) ^ (2 * e i₁ - 1) * (q i₂) ^ (2 * e i₂ - 1) by
        dsimp only [B]; rw [herase, Finset.prod_pair h21.symm], mul_comm (q i₂)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hr.pos (by omega))
        (by simpa only [pow_one] using Nat.pow_le_pow_right (hq_prime i₂).pos (by omega : 1 ≤ 2 * e i₂ - 1))
    have hs_le : P.s ≤ q i₀ * q i₁ * q i₂ := by
      rw [← show radical P.index = q i₀ * q i₁ * q i₂ by
        unfold radical; rw [← hq_img, Finset.prod_image (fun _ _ _ _ hab ↦ hq_inj hab),
          ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀), herase, Finset.prod_pair h21.symm, mul_assoc]]
      exact squarefree_le_of_prime_dvd_dc P.hs_pos P.hs_squarefree (radical_pos_dc P.index) fun p hp hps ↦
        Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hps (dvd_mul_right P.s (P.u ^ 2)), (index_pos_dc P).ne'⟩)
    have hbase := (hE2 n P (q i₀) hα hq0_m he2 hp_dvd).1
    rw [show (2 : ℝ) - 2 * (1 / 12) = 11 / 6 by norm_num, hgeq, radical_prime_pow hr (by omega)] at hbase
    have h1 : (q i₀ : ℝ) ^ ((11 : ℝ) / 6) * (q i₁ : ℝ) ^ c ≤
        (8 * C ^ 2) * (q i₁ : ℝ) ^ 2 * ((q i₀ : ℝ) * (q i₁ : ℝ) * (q i₂ : ℝ)) :=
      (by simpa only [Nat.cast_pow] using hbase :
        (q i₀ : ℝ) ^ ((11 : ℝ) / 6) * (q i₁ : ℝ) ^ c ≤ (8 * C ^ 2) * (q i₁ : ℝ) ^ 2 * (P.s : ℝ)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hs_le) (by positivity))
    have hcong := (q0_dvd_g_add_one_and_two_mul_le_three_mul_g P hα (hq_prime i₀) hqs (e₀ := 2) hp_dvd).2.2.2
    rw [hgeq] at hcong
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast Finset.prod_pos (s := Finset.univ.erase i₀) fun j _ ↦ pow_pos (hq_prime j).pos _
    linarith [rpow_prime_power_cube_uniform_dc hc (by positivity : 0 < 8 * C ^ 2)
      (by exact_mod_cast (hq_prime i₀).one_le) (by exact_mod_cast hr.pos) hB_pos h1
      (by exact_mod_cast hq2_rc1_le_B) (by exact_mod_cast hcong)]
  · exact (e0_two_powerful_not_dvd_s_q32_dc (by norm_num) hE2 P q i₀ hα hq_img he2 hp_dvd hqs
      (hgeq.symm ▸ isPowerful_prime_pow hr (by omega))).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))

/-- **Theorem 3B — Uniform `c ≥ 3` Prime-Power Closure in `ω(d) = 3` (EVEN IF `q₀ ∣ P.s`)**. -/
theorem lock_c_e0_two_prime_power_cube_closed_even_if_q0_dvd_s
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        e i₀ = 2 → P.p ∣ σ 1 ((q i₀) ^ 4) →
        (∃ r c : ℕ, r.Prime ∧ 3 ≤ c ∧ σ 1 ((q i₀) ^ 4) / P.p = r ^ c) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧ (P.p : ℝ) ≤ 2 * M ^ 4 := by
  obtain ⟨C, hC, hE2⟩ := hirzebruch_e0_two_excess_bound hTV (by norm_num : (0 : ℝ) < 1 / 12)
  obtain ⟨Poly, M₁, hPoly_ne, hM₁, hJRB⟩ :=
    lock_c_d_joint_radical_bounded_of_excess hJ 3 2 (by norm_num : (0 : ℝ) < 1 / 4)
  let K : ℝ := max 1 (18 * C ^ 2)
  refine ⟨Poly, max M₁ (K ^ 8), hPoly_ne, le_trans hM₁ (le_max_left _ _),
    fun n P q i₀ hα hq_inj hq_img he2 hp_dvd hrc hne ↦
      close_e0_two_of_q32_dc hM₁ (le_max_left 1 _) hJRB P q i₀ hq_inj hq_img he2 hp_dvd hne
        ((e0_two_prime_power_cube_q32_dc hC hE2 P q i₀ hα hq_inj hq_img he2 hp_dvd hrc).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (18 * C ^ 2)) (Nat.cast_nonneg _)))⟩

/-! ### Block 4 — Unified Lock C `ω(d) = 3` Master Synthesis & Anti-Spoof Filter -/

private theorem cube_powerful_omega_three_trichotomy_dc {n : ℕ} (P : OddPerfectParams n)
    (hα : P.α = 1) (q : Fin 3 → ℕ) (i₀ : Fin 3)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (he2 : P.m.factorization (q i₀) = 2) (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ 4))
    (hqs : q i₀ ∣ P.s) (hcube : IsCubePowerful (σ 1 ((q i₀) ^ 4) / P.p)) :
    let g := σ 1 ((q i₀) ^ 4) / P.p
    (∀ r : ℕ, r.Prime → r ∣ P.s → r ≠ q i₀ → r ∣ g) ∨ (∃ r c : ℕ, r.Prime ∧ 3 ≤ c ∧ g = r ^ c) := by
  intro g
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  obtain ⟨(hg_pos : 0 < g), (hg_idx : g ∣ P.index), _, (hq0_ndvd_g : ¬ (q i₀ ∣ g))⟩ :=
    g_props_e0_two_dc P hα (prime_mem_m_dc P (hq_mem i₀)) he2 hp_dvd
  let i₁ : Fin 3 := ⟨(i₀.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i₂, _, _, herase⟩ := fin3_erase_eq_pair_dc i₀ i₁
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp only [i₁] at hv; omega)
  have hmem_pair : ∀ r : ℕ, r.Prime → r ∣ P.index → r ≠ q i₀ → r = q i₁ ∨ r = q i₂ := fun r hr hr_idx hrne ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hq_img.symm ▸ Nat.mem_primeFactors.mpr ⟨hr, hr_idx, (index_pos_dc P).ne'⟩)
    rcases Finset.mem_insert.mp (herase ▸ Finset.mem_erase.mpr ⟨fun h ↦ hrne (congrArg q h), Finset.mem_univ j⟩) with rfl | hj2
    · exact Or.inl rfl
    · exact Or.inr (congrArg q (Finset.mem_singleton.mp hj2))
  have hsingle : ∀ a : Fin 3, q a ∣ g → (∀ r : ℕ, r.Prime → r ∣ g → r = q a) →
      ∃ r c : ℕ, r.Prime ∧ 3 ≤ c ∧ g = r ^ c := fun a ha hall ↦ by
    have hpf : g.primeFactors = {q a} := by
      ext r; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
      exact ⟨fun ⟨hr, hrg, _⟩ ↦ hall r hr hrg, fun h ↦ by rw [h]; exact ⟨hq_prime a, ha, hg_pos.ne'⟩⟩
    refine ⟨q a, g.factorization (q a), hq_prime a, ((hq_prime a).pow_dvd_iff_le_factorization hg_pos.ne').mp
      (isCubePowerful_iff_forall_prime_cube_dvd.mp hcube (q a) (hq_prime a) ha), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hg_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton]
  by_cases h1 : q i₁ ∣ g <;> by_cases h2 : q i₂ ∣ g
  · exact Or.inl fun r hr hrs hrne ↦ by
      rcases hmem_pair r hr (dvd_trans hrs (dvd_mul_right P.s (P.u ^ 2))) hrne with rfl | rfl <;> assumption
  · exact Or.inr (hsingle i₁ h1 fun r hr hrg ↦ (hmem_pair r hr (dvd_trans hrg hg_idx)
      fun h ↦ hq0_ndvd_g (h ▸ hrg)).resolve_right fun h ↦ h2 (h ▸ hrg))
  · exact Or.inr (hsingle i₂ h2 fun r hr hrg ↦ (hmem_pair r hr (dvd_trans hrg hg_idx)
      fun h ↦ hq0_ndvd_g (h ▸ hrg)).resolve_left fun h ↦ h1 (h ▸ hrg))
  · exfalso
    have hg1 : g = 1 := by
      have hpf : g.primeFactors = ∅ := by
        ext r; simp only [Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
        intro hr hrg _; rcases hmem_pair r hr (dvd_trans hrg hg_idx) (fun h ↦ hq0_ndvd_g (h ▸ hrg)) with rfl | rfl
        · exact h1 hrg
        · exact h2 hrg
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hg_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_empty]
    have hq0_dvd2 : q i₀ ∣ 2 := by
      simpa only [show σ 1 ((q i₀) ^ 4) / P.p = 1 from hg1] using
        (q0_dvd_g_add_one_and_two_mul_le_three_mul_g P hα (hq_prime i₀) hqs (e₀ := 2) hp_dvd).2.1
    exact not_two_dvd_s_dc P hα ((Nat.prime_dvd_prime_iff_eq (hq_prime i₀) Nat.prime_two).mp hq0_dvd2 ▸ hqs)

/-- **Unified Lock C `ω(d) = 3` Hirzebruch + `JRB` Master Theorem**:
closes (1) `3 ≤ e i₀ ≤ E₀`, (2) `e i₀ = 2 ∧ ¬ q i₀ ∣ P.s ∧ IsPowerful g`, and
(3) ALL `e i₀ = 2 ∧ IsCubePowerful g` (both `q i₀ ∤ P.s` and `q i₀ ∣ P.s`). -/
theorem lock_c_omega_three_hirzebruch_e0_two_and_ge_three_master
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (hJ : JointRadicalBoundStmt) (E₀ : ℕ) (hE₀ : 3 ≤ E₀) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        let g : ℕ := σ 1 ((q i₀) ^ (2 * e i₀)) / P.p
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        ((3 ≤ e i₀ ∧ e i₀ ≤ E₀) ∨ (e i₀ = 2 ∧ ¬ (q i₀ ∣ P.s) ∧ IsPowerful g) ∨
          (e i₀ = 2 ∧ IsCubePowerful g)) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧ (P.p : ℝ) ≤ 2 * M ^ (2 * E₀) := by
  obtain ⟨Poly₁, M₁, hPoly₁, hM₁, hge3⟩ := lock_c_hirzebruch_vojta_closes_e0_ge_three_all_k hTV hJ 3 E₀ le_rfl hE₀
  obtain ⟨Poly₂, M₂, hPoly₂, hM₂, hJRB₂⟩ := lock_c_d_joint_radical_bounded_of_excess hJ 3 2 (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C, hC, hE2⟩ := hirzebruch_e0_two_excess_bound hTV (by norm_num : (0 : ℝ) < 1 / 12)
  obtain ⟨C₀, _, h3A⟩ := hirzebruch_e0_two_full_cube_powerful_direct_zero_poly_kill hTV (by norm_num : (0 : ℝ) < 1 / 4)
  let K : ℝ := max (max 1 (18 * C ^ 2)) ((8 * C₀ ^ 2) ^ 4)
  let M₂' : ℝ := max M₂ (K ^ 8); let M : ℝ := max M₁ M₂'
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₁_le : M₁ ≤ M := le_max_left _ _; have hM₂'_le : M₂' ≤ M := le_max_right _ _
  refine ⟨Poly₁ * Poly₂, M, mul_ne_zero hPoly₁ hPoly₂, le_trans hM₁ hM₁_le, fun n P q i₀ hα hq_inj hq_img hp_dvd hregime hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  rw [map_mul] at hne
  rcases hregime with ⟨he3, heE⟩ | he2_branch
  · obtain ⟨hB, hq0, hrad, hp⟩ := hge3 n P q i₀ hα hq_inj hq_img he3 heE hp_dvd (left_ne_zero_of_mul hne)
    exact ⟨hB.trans hM₁_le, hq0.trans hM₁_le, hrad.trans (pow_le_pow_left₀ (by linarith) hM₁_le 2),
      hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM₁_le (2 * E₀)) (by norm_num))⟩
  · have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
    have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
    have h8K : 8 * C ^ 2 ≤ K := (by nlinarith : 8 * C ^ 2 ≤ 18 * C ^ 2).trans ((le_max_right 1 _).trans (le_max_left _ _))
    have ⟨he2, hp4, hq32⟩ : e i₀ = 2 ∧ P.p ∣ σ 1 ((q i₀) ^ 4) ∧ (q i₀ : ℝ) ^ ((3 : ℝ) / 2) ≤ K * (B : ℝ) := by
      rcases he2_branch with ⟨he2, hndvd, hpow⟩ | ⟨he2, hcube⟩
      · have hp4 : P.p ∣ σ 1 ((q i₀) ^ 4) := by simpa only [he2] using hp_dvd
        exact ⟨he2, hp4, (e0_two_powerful_not_dvd_s_q32_dc (by norm_num) hE2 P q i₀ hα hq_img he2 hp4
          hndvd (by simpa only [he2] using hpow)).trans (mul_le_mul_of_nonneg_right h8K (Nat.cast_nonneg _))⟩
      · have hp4 : P.p ∣ σ 1 ((q i₀) ^ 4) := by simpa only [he2] using hp_dvd
        have hcube4 : IsCubePowerful (σ 1 ((q i₀) ^ 4) / P.p) := by simpa only [he2] using hcube
        refine ⟨he2, hp4, ?_⟩
        by_cases hqs : q i₀ ∣ P.s
        · rcases cube_powerful_omega_three_trichotomy_dc P hα q i₀ hq_img he2 hp4 hqs hcube4 with hcover | hrc
          · have hhalf : (q i₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ 8 * C₀ ^ 2 := by
              simpa only [show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num] using
                (h3A n P (q i₀) hα (prime_mem_m_dc P (hq_mem i₀)) he2 hp4 hcube4 hcover).2 hqs
            have hq1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_prime i₀).one_le
            have h4 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hhalf 4
            rw [← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul (by linarith), show (1 : ℝ) / 2 * (4 : ℕ) = 2 by push_cast; ring] at h4
            have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Finset.prod_pos (s := Finset.univ.erase i₀) fun j _ ↦ pow_pos (hq_prime j).pos _
            exact ((Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)).trans h4).trans
              ((mul_one _).symm.le.trans (mul_le_mul (le_max_right _ _) hB_ge1 (by norm_num) (by linarith)))
          · exact (e0_two_prime_power_cube_q32_dc hC hE2 P q i₀ hα hq_inj hq_img he2 hp4 hrc).trans
              (mul_le_mul_of_nonneg_right ((le_max_right 1 _).trans (le_max_left _ _)) (Nat.cast_nonneg _))
        · exact (e0_two_powerful_not_dvd_s_q32_dc (by norm_num) hE2 P q i₀ hα hq_img he2 hp4 hqs
            (isPowerful_of_isCubePowerful hcube4)).trans (mul_le_mul_of_nonneg_right h8K (Nat.cast_nonneg _))
    obtain ⟨hB, hq0, hrad, hp⟩ := close_e0_two_of_q32_dc hM₂ hK1 hJRB₂ P q i₀ hq_inj hq_img he2 hp4 (right_ne_zero_of_mul hne) hq32
    have hM₂'_pos : 0 ≤ M₂' := by linarith [le_trans hM₂ (le_max_left M₂ (K ^ 8))]
    exact ⟨hB.trans hM₂'_le, hq0.trans hM₂'_le, hrad.trans (pow_le_pow_left₀ hM₂'_pos hM₂'_le 2),
      hp.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hM₂'_pos hM₂'_le 4).trans
        (pow_le_pow_right₀ (le_trans hM₁ hM₁_le) (by omega : 4 ≤ 2 * E₀))) (by norm_num))⟩

/-- **Anti-Spoof & Powerful/Cube-Powerful Filter** (Descartes `e₀ = 1`, Voight `-127 + 1 < 0`,
`IsPowerful (5 ^ 2)`, `IsCubePowerful (5 ^ 3)`, `¬ IsPowerful 15`). -/
theorem descartes_and_voight_e0_two_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) = 2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    IsPowerful (5 ^ 2) ∧ IsCubePowerful (5 ^ 3) ∧ ¬ IsPowerful 15 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := descartes_and_voight_hirzebruch_filter
  refine ⟨h1, h2, h3, h4, h5, h6, isPowerful_prime_pow (by norm_num : Nat.Prime 5) le_rfl,
    isCubePowerful_prime_pow (by norm_num : Nat.Prime 5) le_rfl, fun h15 ↦ ?_⟩
  have h9 : 3 ^ 2 ∣ 15 := isPowerful_iff_forall_prime_sq_dvd.mp h15 3 (by norm_num) (by norm_num)
  norm_num at h9

end Strategy.Proofs
