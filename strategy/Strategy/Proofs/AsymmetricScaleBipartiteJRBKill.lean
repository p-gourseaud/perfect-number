module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Assumptions.Helpers
public import Assumptions.ExternalConjectures

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pillar 4B — Asymmetric-Scale Bipartite `σ`-Graph Kill under `JointRadicalBoundStmt`

Formalizes exact shared-prime radical compression for alternating paths and cycles in bipartite
`σ`-subgraphs, unconditional existence of alternating chains or cycles under bipartite minimum
degree `≥ 2`, the uniform asymmetric-scale kill under `Assumptions.JointRadicalBoundStmt`
(including the explicit `k ≤ 3` kill of `(e_A = 1, e_B = 2)` `(4, 2)`-biregular subgraphs),
and the iso-scalar `(6, 10)` Wall-1 frontier together with Descartes's anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-- Optimal alternating-chain rank `m = b / (a - b) + 2` ensuring `(m - 1) * a > m * b`
whenever `b < a` (equals `3` definitionally at `a = 2, b = 1`). -/
@[expose] def asymmetricChainRank (a b : ℕ) : ℕ :=
  b / (a - b) + 2

/-! ### Block 1 — Exact Shared-Prime Radical Compression (Pure `ℕ`) -/

private theorem geom_sum_mul_pred_add_one (r : ℕ) (hr : 1 ≤ r) :
    ∀ N : ℕ, 1 + (r - 1) * ∑ j ∈ Finset.range N, r ^ j = r ^ N
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero]
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, geom_sum_mul_pred_add_one r hr N,
      pow_succ', show r ^ N + (r - 1) * r ^ N = (1 + (r - 1)) * r ^ N by ring,
      Nat.add_sub_of_le hr]

private theorem nat_prod_dvd_of_pairwise_coprime_as {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ S, f i ∣ M) : (∏ i ∈ S, f i) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    refine (Nat.Coprime.prod_right fun i hi ↦ hcop a (Finset.mem_insert_self a S) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a S))
      (ih (fun i hi j hj ↦ hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))

private theorem radical_dvd_self_as (n : ℕ) : radical n ∣ n :=
  nat_prod_dvd_of_pairwise_coprime_as n.primeFactors id n
    (fun _ hp _ hq hpq ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
    (fun _ hp ↦ Nat.dvd_of_mem_primeFactors hp)

private theorem radical_dvd_of_prime_dvd_as {a M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ a → p ∣ M) : radical a ∣ M :=
  (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hM.ne'⟩).trans
    (radical_dvd_self_as M)

/-- For any prime `r` and exponent `e`, the triple `a = 1`, `b = (r - 1) * σ 1 (r ^ (2 * e))`,
`c = r ^ (2 * e + 1)` is positive, primitive, and satisfies `a + b = c`. -/
theorem sigma_triple_valid {r : ℕ} (hr : r.Prime) (e : ℕ) :
    0 < (1 : ℕ) ∧ 0 < (r - 1) * σ 1 (r ^ (2 * e)) ∧
    1 + (r - 1) * σ 1 (r ^ (2 * e)) = r ^ (2 * e + 1) ∧
    Nat.Coprime 1 ((r - 1) * σ 1 (r ^ (2 * e))) := by
  have hr2 : 2 ≤ r := hr.two_le
  have hσ_pos : 0 < σ 1 (r ^ (2 * e)) := by
    rw [sigma_one_apply_prime_pow hr]
    have h0 := Finset.single_le_sum (f := fun j ↦ r ^ j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 0 < 2 * e + 1))
    simp only [pow_zero] at h0; exact Nat.lt_of_lt_of_le Nat.zero_lt_one h0
  exact ⟨Nat.one_pos, Nat.mul_pos (by omega) hσ_pos,
    by rw [sigma_one_apply_prime_pow hr]; exact geom_sum_mul_pred_add_one r hr.one_le (2 * e + 1),
    Nat.coprime_one_left _⟩

/-- **Shared-Factor Radical Compression Gem**: if `0 < M` and `Q ^ 2 ∣ M`, then every prime
dividing `M = Q * (Q * T)` divides `Q * T`, hence `radical M * Q ≤ M`. -/
theorem radical_mul_le_of_sq_dvd {M Q : ℕ} (hM : 0 < M) (hsq : Q ^ 2 ∣ M) :
    radical M * Q ≤ M := by
  obtain ⟨T, hT⟩ := hsq
  have hQT_pos : 0 < Q * T :=
    Nat.pos_of_mul_pos_left (show 0 < Q * (Q * T) by rw [← mul_assoc, ← sq, ← hT]; exact hM)
  have hdvd : radical M ∣ Q * T := radical_dvd_of_prime_dvd_as hQT_pos fun p hp hpM ↦ by
    rw [hT] at hpM
    rcases hp.dvd_mul.mp hpM with hpQ2 | hpT
    · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpQ2) T
    · exact dvd_mul_of_dvd_right hpT Q
  calc
    radical M * Q ≤ (Q * T) * Q := Nat.mul_le_mul_right Q (Nat.le_of_dvd hQT_pos hdvd)
    _ = M := by rw [hT]; ring

/-- If `q : Fin s → ℕ` is an injective tuple of primes and every `q j` divides at least two
distinct entries of `b : Fin m → ℕ`, then `(∏ j, q j) ^ 2 ∣ ∏ i, b i`. -/
theorem shared_primes_sq_dvd_prod {m s : ℕ} (b : Fin m → ℕ) (q : Fin s → ℕ)
    (hq_inj : Function.Injective q) (hq_prime : ∀ j, (q j).Prime)
    (hshared : ∀ j, ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ q j ∣ b i₁ ∧ q j ∣ b i₂) :
    (∏ j : Fin s, q j) ^ 2 ∣ ∏ i : Fin m, b i := by
  rw [← Finset.prod_pow]
  refine nat_prod_dvd_of_pairwise_coprime_as Finset.univ (fun j ↦ (q j) ^ 2) _
    (fun j₁ _ j₂ _ hne ↦
      ((Nat.coprime_primes (hq_prime j₁) (hq_prime j₂)).mpr (fun h ↦ hne (hq_inj h))).pow 2 2)
    fun j _ ↦ ?_
  obtain ⟨i₁, i₂, hne, hd₁, hd₂⟩ := hshared j
  have hi₂ : i₂ ∈ (Finset.univ : Finset (Fin m)).erase i₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  refine (by rw [sq]; exact mul_dvd_mul hd₁ hd₂ : q j ^ 2 ∣ b i₁ * b i₂).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase _ b hi₂, ← mul_assoc]
  exact dvd_mul_right _ _

/-- **Shared-Prime Radical Compression (strict inequality for `0 < m`)**:
`rad(∏ i, 1 * b i * c i) * (∏ j, q j) < (∏ i, r i) * (∏ i, c i)` where
`b i = (r i - 1) * σ 1 ((r i) ^ (2 * e i))` and `c i = (r i) ^ (2 * e i + 1)`. -/
theorem radical_prod_mul_shared_lt {m s : ℕ} (hm : 0 < m)
    (r e : Fin m → ℕ) (hr : ∀ i, (r i).Prime)
    (q : Fin s → ℕ) (hq_inj : Function.Injective q) (hq_prime : ∀ j, (q j).Prime)
    (hshared : ∀ j, ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
      q j ∣ (r i₁ - 1) * σ 1 ((r i₁) ^ (2 * e i₁)) ∧
      q j ∣ (r i₂ - 1) * σ 1 ((r i₂) ^ (2 * e i₂))) :
    let b : Fin m → ℕ := fun i ↦ (r i - 1) * σ 1 ((r i) ^ (2 * e i))
    let c : Fin m → ℕ := fun i ↦ (r i) ^ (2 * e i + 1)
    radical (∏ i : Fin m, 1 * b i * c i) * (∏ j : Fin s, q j) <
      (∏ i : Fin m, r i) * (∏ i : Fin m, c i) := by
  intro b c
  let R := ∏ i : Fin m, r i; let B := ∏ i : Fin m, b i
  let C := ∏ i : Fin m, c i; let Q := ∏ j : Fin s, q j
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ (hr i).pos
  have hb_pos : ∀ i, 0 < b i := fun i ↦ (sigma_triple_valid (hr i) (e i)).2.1
  have hB_pos : 0 < B := Finset.prod_pos fun i _ ↦ hb_pos i
  have hradB_pos : 0 < radical B :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_le : radical (∏ i : Fin m, 1 * b i * c i) ≤ R * radical B := by
    refine Nat.le_of_dvd (Nat.mul_pos hR_pos hradB_pos)
      (radical_dvd_of_prime_dvd_as (Nat.mul_pos hR_pos hradB_pos) fun p hp hpM ↦ ?_)
    rw [show (∏ i : Fin m, 1 * b i * c i) = B * C by
      simp only [one_mul, Finset.prod_mul_distrib, B, C]] at hpM
    rcases hp.dvd_mul.mp hpM with hpB | hpC
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x ↦ x)
        (Nat.mem_primeFactors.mpr ⟨hp, hpB, hB_pos.ne'⟩)) R
    · obtain ⟨i, _, hpi⟩ := hp.prime.exists_mem_finset_dvd hpC
      exact dvd_mul_of_dvd_left
        ((hp.dvd_of_dvd_pow hpi).trans (Finset.dvd_prod_of_mem r (Finset.mem_univ i))) _
  have hcomp : radical B * Q ≤ B :=
    radical_mul_le_of_sq_dvd hB_pos (shared_primes_sq_dvd_prod b q hq_inj hq_prime hshared)
  have hB_lt_C : B < C := by
    let i₀ : Fin m := ⟨0, hm⟩
    have hbi₀ : b i₀ < c i₀ := by
      have h := (sigma_triple_valid (hr i₀) (e i₀)).2.2.1; change 1 + b i₀ = c i₀ at h; omega
    calc
      B = b i₀ * ∏ j ∈ Finset.univ.erase i₀, b j :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i₀)).symm
      _ < c i₀ * ∏ j ∈ Finset.univ.erase i₀, b j :=
        Nat.mul_lt_mul_of_pos_right hbi₀ (Finset.prod_pos fun j _ ↦ hb_pos j)
      _ ≤ c i₀ * ∏ j ∈ Finset.univ.erase i₀, c j := Nat.mul_le_mul_left _
        (Finset.prod_le_prod fun j _ ↦ by
          have h := (sigma_triple_valid (hr j) (e j)).2.2.1; change 1 + b j = c j at h; omega)
      _ = C := Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀)
  calc
    radical (∏ i : Fin m, 1 * b i * c i) * Q
        ≤ (R * radical B) * Q := Nat.mul_le_mul_right Q hrad_le
    _ = R * (radical B * Q) := by ring
    _ ≤ R * B := Nat.mul_le_mul_left R hcomp
    _ < R * C := Nat.mul_lt_mul_of_pos_left hB_lt_C hR_pos

/-- Non-strict specialization of `radical_prod_mul_shared_lt` when shared primes divide the
`σ`-factors directly (`q j ∣ σ 1 ((r i) ^ (2 * e i))`). -/
theorem radical_prod_mul_shared_le {m s : ℕ} (hm : 0 < m)
    (r e : Fin m → ℕ) (hr : ∀ i, (r i).Prime)
    (q : Fin s → ℕ) (hq_inj : Function.Injective q) (hq_prime : ∀ j, (q j).Prime)
    (hshared : ∀ j, ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
      q j ∣ σ 1 ((r i₁) ^ (2 * e i₁)) ∧ q j ∣ σ 1 ((r i₂) ^ (2 * e i₂))) :
    let b : Fin m → ℕ := fun i ↦ (r i - 1) * σ 1 ((r i) ^ (2 * e i))
    let c : Fin m → ℕ := fun i ↦ (r i) ^ (2 * e i + 1)
    radical (∏ i : Fin m, 1 * b i * c i) * (∏ j : Fin s, q j) ≤
      (∏ i : Fin m, r i) * (∏ i : Fin m, c i) :=
  le_of_lt (radical_prod_mul_shared_lt hm r e hr q hq_inj hq_prime fun j ↦ by
    obtain ⟨i₁, i₂, hne, hd₁, hd₂⟩ := hshared j
    exact ⟨i₁, i₂, hne, dvd_mul_of_dvd_right hd₁ _, dvd_mul_of_dvd_right hd₂ _⟩)

/-! ### Block 2 — Unconditional Existence of a Bipartite Alternating Path or Cycle -/

private theorem exists_mem_ne_as {S : Finset ℕ} (hcard : 2 ≤ S.card) (y : ℕ) :
    ∃ z ∈ S, z ≠ y := by
  by_contra h; push Not at h
  have hle := Finset.card_le_card (fun z hz ↦ Finset.mem_singleton.mpr (h z hz) : S ⊆ {y})
  simp only [Finset.card_singleton] at hle; omega

private abbrev AltCycle (A B : Finset ℕ) (E : ℕ → ℕ → Prop) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (_hk2 : 2 ≤ k) (_hkm : k ≤ m) (r q : Fin k → ℕ),
    Function.Injective r ∧ Function.Injective q ∧ (∀ i, r i ∈ B) ∧ (∀ j, q j ∈ A) ∧
    ∀ j : Fin k, E (r j) (q j) ∧ E (r ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) (q j)

private abbrev AltPath (A B : Finset ℕ) (E : ℕ → ℕ → Prop) (t : ℕ) : Prop :=
  ∃ (r : Fin t → ℕ) (q : Fin (t - 1) → ℕ),
    Function.Injective r ∧ Function.Injective q ∧ (∀ i, r i ∈ B) ∧ (∀ j, q j ∈ A) ∧
    ∀ j : Fin (t - 1), E (r ⟨j.1, by omega⟩) (q j) ∧ E (r ⟨j.1 + 1, by omega⟩) (q j)

private theorem cycle_from_path_suffix {A B : Finset ℕ} {E : ℕ → ℕ → Prop} {t off k : ℕ}
    {r : Fin t → ℕ} {q : Fin (t - 1) → ℕ} {qClose : ℕ}
    (hk2 : 2 ≤ k) (hoff : off + k = t)
    (hr_inj : Function.Injective r) (hq_inj : Function.Injective q)
    (hrB : ∀ i, r i ∈ B) (hqA : ∀ j, q j ∈ A) (hqCloseA : qClose ∈ A)
    (hedges : ∀ j : Fin (t - 1),
      E (r ⟨j.1, by have := j.isLt; omega⟩) (q j) ∧
      E (r ⟨j.1 + 1, by have := j.isLt; omega⟩) (q j))
    (hEend : E (r ⟨t - 1, by omega⟩) qClose) (hEstart : E (r ⟨off, by omega⟩) qClose)
    (hfresh : ∀ j : Fin k, (_hj : j.1 + 1 < k) → q ⟨off + j.1, by omega⟩ ≠ qClose) :
    AltCycle A B E (t + 1) := by
  let r' : Fin k → ℕ := fun i ↦ r ⟨off + i.1, by omega⟩
  let q' : Fin k → ℕ := fun j ↦ if h : j.1 + 1 < k then q ⟨off + j.1, by omega⟩ else qClose
  refine ⟨k, hk2, by omega, r', q', ?_, ?_, fun _ ↦ hrB _,
    fun j ↦ by dsimp only [q']; split_ifs <;> first | exact hqA _ | exact hqCloseA, ?_⟩
  · intro i₁ i₂ h; have heq := congrArg Fin.val (hr_inj h); dsimp only at heq; exact Fin.ext (by omega)
  · intro j₁ j₂ h; dsimp only [q'] at h
    by_cases h₁ : j₁.1 + 1 < k <;> by_cases h₂ : j₂.1 + 1 < k <;>
      simp only [h₁, h₂, ↓reduceDIte] at h
    · have heq := congrArg Fin.val (hq_inj h); dsimp only at heq; exact Fin.ext (by omega)
    · exact absurd h (hfresh j₁ h₁)
    · exact absurd h.symm (hfresh j₂ h₂)
    · exact Fin.ext (by omega)
  · intro j; dsimp only [r', q']
    by_cases hj : j.1 + 1 < k
    · simp only [hj, ↓reduceDIte]
      have hmod : (j.1 + 1) % k = j.1 + 1 := Nat.mod_eq_of_lt hj
      have he := hedges ⟨off + j.1, by omega⟩
      refine ⟨he.1, ?_⟩; convert he.2 using 2; exact Fin.ext (by dsimp only; omega)
    · simp only [hj, ↓reduceDIte]
      have hmod : (j.1 + 1) % k = 0 := by rw [show j.1 + 1 = k by omega, Nat.mod_self]
      refine ⟨by convert hEend using 1; exact congrArg r (Fin.ext (by dsimp only; omega)),
        by convert hEstart using 1; exact congrArg r (Fin.ext (by dsimp only; rw [hmod, add_zero]))⟩

private theorem append_fresh_inj {n : ℕ} {f : Fin n → ℕ} {v : ℕ}
    (hf : Function.Injective f) (hfresh : ∀ i, f i ≠ v) :
    Function.Injective (fun i : Fin (n + 1) ↦ if h : i.1 < n then f ⟨i.1, h⟩ else v) := by
  intro i₁ i₂ h
  by_cases h₁ : i₁.1 < n <;> by_cases h₂ : i₂.1 < n <;> simp only [h₁, h₂, ↓reduceDIte] at h
  · have heq := congrArg Fin.val (hf h); dsimp only at heq; exact Fin.ext (by omega)
  · exact absurd h (hfresh ⟨i₁.1, h₁⟩)
  · exact absurd h.symm (hfresh ⟨i₂.1, h₂⟩)
  · exact Fin.ext (by omega)

private theorem exists_bipartite_cycle_or_path_aux
    (A B : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E] (hBne : B.Nonempty)
    (hdegB : ∀ r ∈ B, 2 ≤ (A.filter (E r)).card)
    (hdegA : ∀ q ∈ A, 2 ≤ (B.filter (fun r ↦ E r q)).card) :
    ∀ t : ℕ, 1 ≤ t → AltCycle A B E t ∨ AltPath A B E t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0; right; obtain ⟨r₀, hr₀⟩ := hBne
      exact ⟨fun _ ↦ r₀, Fin.elim0, fun i₁ i₂ _ ↦ Fin.ext (by omega), fun j ↦ Fin.elim0 j,
        fun _ ↦ hr₀, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    · rcases ih (by omega) with ⟨k, hk2, hkt, r, q, hr_inj, hq_inj, hrB, hqA, hedges⟩ |
        ⟨r, q, hr_inj, hq_inj, hrB, hqA, hedges⟩
      · exact Or.inl ⟨k, hk2, by omega, r, q, hr_inj, hq_inj, hrB, hqA, hedges⟩
      · let x : ℕ := r ⟨t - 1, by omega⟩
        have hxB : x ∈ B := hrB ⟨t - 1, by omega⟩
        have hq_new : ∃ qn ∈ A, E x qn ∧ (∀ ht2 : 2 ≤ t, qn ≠ q ⟨t - 2, by omega⟩) := by
          by_cases ht2 : 2 ≤ t
          · obtain ⟨qn, hm, hne⟩ := exists_mem_ne_as (hdegB x hxB) (q ⟨t - 2, by omega⟩)
            rw [Finset.mem_filter] at hm; exact ⟨qn, hm.1, hm.2, fun _ ↦ hne⟩
          · obtain ⟨qn, hm, _⟩ := exists_mem_ne_as (hdegB x hxB) 0
            rw [Finset.mem_filter] at hm; exact ⟨qn, hm.1, hm.2, fun h ↦ absurd h ht2⟩
        obtain ⟨qn, hqnA, hExq, hqn_prev⟩ := hq_new
        by_cases hq_hit : ∃ a : Fin (t - 1), q a = qn
        · -- Case 1A: `qn = q a` closes cycle `r_{a+1}, ..., r_{t-1}` of length `k = t - 1 - a ≥ 2`.
          left; obtain ⟨a, ha_eq⟩ := hq_hit
          have ha_isLt : a.1 < t - 1 := a.isLt
          have ht2 : 2 ≤ t := by omega
          have ha_lt : a.1 < t - 2 := by
            by_contra hge
            exact hqn_prev ht2 (by rw [← ha_eq, (Fin.ext (by dsimp only; omega) : a = ⟨t - 2, _⟩)])
          refine cycle_from_path_suffix (off := a.1 + 1) (k := t - 1 - a.1) (qClose := q a)
            (by omega) (by omega) hr_inj hq_inj hrB hqA (hqA a) hedges (ha_eq ▸ hExq)
            (hedges a).2 fun j hj heq ↦ ?_
          have hval := congrArg Fin.val (hq_inj heq); dsimp only at hval; omega
        · -- Case 1B: `qn` is fresh; pick neighbor `rn ∈ B` of `qn` distinct from `x`.
          push Not at hq_hit
          obtain ⟨rn, hrn_mem, hrn_ne⟩ := exists_mem_ne_as (hdegA qn hqnA) x
          rw [Finset.mem_filter] at hrn_mem; obtain ⟨hrnB, hErq⟩ := hrn_mem
          by_cases hr_hit : ∃ a : Fin t, r a = rn
          · -- Case 2A: `rn = r a` closes cycle `r_a, ..., r_{t-1}` of length `k = t - a ≥ 2`.
            left; obtain ⟨a, ha_eq⟩ := hr_hit
            have ha_isLt : a.1 < t := a.isLt
            have ha_lt : a.1 < t - 1 := by
              by_contra hge
              exact hrn_ne (by
                dsimp only [x]; rw [← ha_eq, (Fin.ext (by dsimp only; omega) : a = ⟨t - 1, _⟩)])
            exact cycle_from_path_suffix (off := a.1) (k := t - a.1) (qClose := qn)
              (by omega) (by omega) hr_inj hq_inj hrB hqA hqnA hedges hExq
              (ha_eq.symm ▸ hErq) fun j hj ↦ hq_hit ⟨a.1 + j.1, by omega⟩
          · -- Case 2B: `rn` is also fresh; extend the simple alternating path to `t + 1`.
            right; push Not at hr_hit
            let r' : Fin (t + 1) → ℕ := fun i ↦ if h : i.1 < t then r ⟨i.1, h⟩ else rn
            let q' : Fin t → ℕ := fun j ↦ if h : j.1 < t - 1 then q ⟨j.1, h⟩ else qn
            refine ⟨r', q', append_fresh_inj hr_inj hr_hit, ?_,
              fun i ↦ by dsimp only [r']; split_ifs <;> first | exact hrB _ | exact hrnB,
              fun j ↦ by dsimp only [q']; split_ifs <;> first | exact hqA _ | exact hqnA, ?_⟩
            · intro j₁ j₂ h; dsimp only [q'] at h
              by_cases h₁ : j₁.1 < t - 1 <;> by_cases h₂ : j₂.1 < t - 1 <;>
                simp only [h₁, h₂, ↓reduceDIte] at h
              · have heq := congrArg Fin.val (hq_inj h); dsimp only at heq; exact Fin.ext (by omega)
              · exact absurd h (hq_hit ⟨j₁.1, h₁⟩)
              · exact absurd h.symm (hq_hit ⟨j₂.1, h₂⟩)
              · exact Fin.ext (by omega)
            · intro j; dsimp only [r', q']
              by_cases hj : j.1 < t - 1
              · simp only [hj, show j.1 < t by omega, show j.1 + 1 < t by omega, ↓reduceDIte]
                exact hedges ⟨j.1, hj⟩
              · simp only [hj, show j.1 < t by omega, show ¬ (j.1 + 1 < t) by omega, ↓reduceDIte]
                exact ⟨by convert hExq using 1; exact congrArg r (Fin.ext (by dsimp only; omega)),
                  hErq⟩

/-- **Unconditional Alternating Path / Cycle Dichotomy**:
in any finite bipartite graph between `B` (`B.Nonempty`) and `A` with minimum degree `≥ 2` on
both sides, for every `m ≥ 2` there exists either a simple alternating cycle (`2 ≤ k ≤ m`),
or a simple alternating path with `m` distinct `B`-vertices and `m - 1` distinct `A`-vertices. -/
theorem exists_bipartite_alternating_chain_or_cycle
    (A B : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E]
    (m : ℕ) (hm : 2 ≤ m) (hBne : B.Nonempty)
    (hdegB : ∀ r ∈ B, 2 ≤ (A.filter (E r)).card)
    (hdegA : ∀ q ∈ A, 2 ≤ (B.filter (fun r ↦ E r q)).card) :
    (∃ (k : ℕ) (_hk2 : 2 ≤ k) (_hkm : k ≤ m) (r q : Fin k → ℕ),
      Function.Injective r ∧ Function.Injective q ∧ (∀ i, r i ∈ B) ∧ (∀ j, q j ∈ A) ∧
      ∀ j : Fin k, E (r j) (q j) ∧ E (r ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) (q j)) ∨
    (∃ (r : Fin m → ℕ) (q : Fin (m - 1) → ℕ),
      Function.Injective r ∧ Function.Injective q ∧ (∀ i, r i ∈ B) ∧ (∀ j, q j ∈ A) ∧
      ∀ j : Fin (m - 1), E (r ⟨j.1, by omega⟩) (q j) ∧ E (r ⟨j.1 + 1, by omega⟩) (q j)) :=
  exists_bipartite_cycle_or_path_aux A B E hBne hdegB hdegA m (by omega)

/-! ### Block 3 — Asymmetric-Scale Bipartite Kill under `JointRadicalBoundStmt` -/

private theorem asymmetricChainRank_excess {a b : ℕ} (hba : b < a) :
    asymmetricChainRank a b * b < (asymmetricChainRank a b - 1) * a := by
  unfold asymmetricChainRank
  set d := a - b
  have hd : 0 < d := by omega
  have hdiv : b < d * (b / d + 1) := by
    have hmod := Nat.mod_lt b hd; have hdm := Nat.div_add_mod b d; nlinarith
  have hab : b + d = a := by omega
  rw [Nat.add_sub_cancel (b / d + 1) 1]
  calc
    (b / d + 2) * b = (b / d + 1) * b + b := by ring
    _ < (b / d + 1) * b + d * (b / d + 1) := Nat.add_lt_add_left hdiv _
    _ = (b / d + 1) * (b + d) := by ring
    _ = (b / d + 1) * a := by rw [hab]

private theorem scale_prod_pow_le_as {k s a b : ℕ} (r : Fin k → ℕ) (q : Fin s → ℕ)
    (hscale : ∀ i j, (r i) ^ a ≤ (q j) ^ b) :
    (∏ i : Fin k, r i) ^ (s * a) ≤ (∏ j : Fin s, q j) ^ (k * b) := by
  calc
    (∏ i : Fin k, r i) ^ (s * a) = ∏ i : Fin k, (r i) ^ (s * a) := by rw [Finset.prod_pow]
    _ = ∏ i : Fin k, ∏ _j : Fin s, (r i) ^ a := Finset.prod_congr rfl fun i _ ↦ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    _ ≤ ∏ i : Fin k, ∏ j : Fin s, (q j) ^ b :=
        Finset.prod_le_prod fun i _ ↦ Finset.prod_le_prod fun j _ ↦ hscale i j
    _ = ∏ j : Fin s, ∏ _i : Fin k, (q j) ^ b := Finset.prod_comm
    _ = ∏ j : Fin s, (q j) ^ (k * b) := Finset.prod_congr rfl fun j _ ↦ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    _ = (∏ j : Fin s, q j) ^ (k * b) := by rw [Finset.prod_pow]

/-- **Single-Rank Asymmetric JRB Engine**:
for fixed rank `k ≥ 2`, threshold `s₀`, exponent cap `E_B ≥ 1`, and `1 ≤ b`, `k * b < s₀ * a`,
`JointRadicalBoundStmt` yields `P ≠ 0` (`Fin k`) and `C > 0` bounding `∏ i, (r i : ℝ) ≤ C ^ (2 * k * b)`
for every prime tuple `r : Fin k → ℕ` (`e i ≤ E_B`) with `s ≥ s₀` shared primes `q : Fin s → ℕ`
satisfying `(r i) ^ a ≤ (q j) ^ b` off `P = 0`. -/
theorem asymmetric_bipartite_single_rank_jrb_bound (hJ : JointRadicalBoundStmt)
    (k s₀ E_B a b : ℕ) (hk : 2 ≤ k) (hEB : 1 ≤ E_B) (hb : 1 ≤ b) (hexcess : k * b < s₀ * a) :
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (s : ℕ), s₀ ≤ s →
        ∀ (r e : Fin k → ℕ) (q : Fin s → ℕ),
          (∀ i, (r i).Prime) → (∀ i, e i ≤ E_B) →
          Function.Injective q → (∀ j, (q j).Prime) →
          (∀ j, ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧
            q j ∣ σ 1 ((r i₁) ^ (2 * e i₁)) ∧ q j ∣ σ 1 ((r i₂) ^ (2 * e i₂))) →
          (∀ i j, (r i) ^ a ≤ (q j) ^ b) →
          MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (2 * e i + 1))) P ≠ 0 →
          (∏ i : Fin k, (r i : ℝ)) ≤ C ^ (2 * k * b) := by
  let Δ := s₀ * a - k * b; have hΔ : 1 ≤ Δ := by omega
  let D := k * b * (2 * E_B + 1); let η : ℝ := (Δ : ℝ) / (2 * (D : ℝ))
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) hb) (by omega)
  have hη_pos : 0 < η := div_pos (Nat.cast_pos.mpr hΔ) (by positivity)
  obtain ⟨P, C, hP_ne, hC_pos, hbound⟩ := hJ k η hη_pos
  refine ⟨P, C, hP_ne, hC_pos, fun s hs r e q hr he hq_inj hq_prime hshared hscale hne ↦ ?_⟩
  let a' : Fin k → ℕ := fun _ ↦ 1
  let b' : Fin k → ℕ := fun i ↦ (r i - 1) * σ 1 ((r i) ^ (2 * e i))
  let c' : Fin k → ℕ := fun i ↦ (r i) ^ (2 * e i + 1)
  let R := ∏ i : Fin k, r i; let Q := ∏ j : Fin s, q j; let Cprod := ∏ i : Fin k, c' i
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ (hr i).pos
  have hR_rpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hCprod_rpos : (0 : ℝ) < (Cprod : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ pow_pos (hr i).pos _)
  have hjrb : (Cprod : ℝ) ^ (1 - η) ≤ C * (radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) := by
    simpa only [Cprod, Nat.cast_prod] using hbound a' b' c'
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).1)
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).2.1)
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).2.2.1)
      (fun i ↦ (sigma_triple_valid (hr i) (e i)).2.2.2)
      (by simpa only [a', c', Nat.cast_one, Nat.cast_pow] using hne)
  have hcomp_r : (radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) * (Q : ℝ) ≤
      (R : ℝ) * (Cprod : ℝ) := by
    exact_mod_cast radical_prod_mul_shared_le (by omega) r e hr q hq_inj hq_prime hshared
  have hQ_le_Cprod : (Q : ℝ) ≤ C * (R : ℝ) * (Cprod : ℝ) ^ η :=
    le_of_mul_le_mul_left (calc
      (Cprod : ℝ) ^ (1 - η) * (Q : ℝ)
          ≤ C * ((radical (∏ i : Fin k, a' i * b' i * c' i) : ℝ) * (Q : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hjrb (Nat.cast_nonneg Q); linarith
      _ ≤ C * ((R : ℝ) * (Cprod : ℝ)) := mul_le_mul_of_nonneg_left hcomp_r hC_pos.le
      _ = (Cprod : ℝ) ^ (1 - η) * (C * (R : ℝ) * (Cprod : ℝ) ^ η) := by
            conv_lhs => rw [← Real.rpow_one (Cprod : ℝ), ← sub_add_cancel (1 : ℝ) η,
              Real.rpow_add hCprod_rpos]
            ring) (Real.rpow_pos_of_pos hCprod_rpos (1 - η))
  have hCprod_le : (Cprod : ℝ) ≤ (R : ℝ) ^ (2 * E_B + 1) := by
    exact_mod_cast (show Cprod ≤ R ^ (2 * E_B + 1) by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_right (hr i).pos (by have := he i; omega))
  have hQ_le_R : (Q : ℝ) ≤ C * (R : ℝ) * (R : ℝ) ^ (((2 * E_B + 1 : ℕ) : ℝ) * η) :=
    hQ_le_Cprod.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (Nat.cast_nonneg Cprod) hCprod_le hη_pos.le).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)])) (by positivity))
  have hexp_half : ((2 * E_B + 1 : ℕ) : ℝ) * η * ((k * b : ℕ) : ℝ) = (Δ : ℝ) / 2 := by
    have h1 : ((k * b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) hb).ne'
    have h2 : ((2 * E_B + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [η, D]; push_cast; field_simp [h1, h2]
  have hpow_le : (R : ℝ) ^ (s₀ * a) ≤ C ^ (k * b) * (R : ℝ) ^ (k * b) * (R : ℝ) ^ ((Δ : ℝ) / 2) :=
    (show (R : ℝ) ^ (s₀ * a) ≤ (Q : ℝ) ^ (k * b) by
      exact_mod_cast (Nat.pow_le_pow_right hR_pos (Nat.mul_le_mul_right a hs)).trans
        (scale_prod_pow_le_as r q hscale)).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le_R (k * b)).trans_eq (by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _),
          ← Real.rpow_mul (Nat.cast_nonneg R), hexp_half]))
  have hhalf_le : (R : ℝ) ^ ((Δ : ℝ) / 2) ≤ C ^ (k * b) := by
    have hsplit : (R : ℝ) ^ (s₀ * a) =
        ((R : ℝ) ^ (k * b) * (R : ℝ) ^ ((Δ : ℝ) / 2)) * (R : ℝ) ^ ((Δ : ℝ) / 2) := by
      rw [show s₀ * a = k * b + Δ by omega, pow_add, mul_assoc,
        ← Real.rpow_add hR_rpos, add_halves, Real.rpow_natCast]
    exact le_of_mul_le_mul_left (by rw [← hsplit]; linarith) (by positivity)
  have hR_le : (R : ℝ) ≤ C ^ (2 * k * b) := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg R) _) hhalf_le 2
    rw [← Real.rpow_natCast ((R : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg R),
      show ((Δ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (Δ : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← pow_mul, show k * b * 2 = 2 * k * b by ring] at hsq
    exact (le_self_pow₀ (by exact_mod_cast hR_pos) (Nat.one_le_iff_ne_zero.mp hΔ)).trans hsq
  simpa only [R, Nat.cast_prod] using hR_le

/-- **General Asymmetric-Scale Bipartite `σ`-Graph Kill (`JointRadicalBoundStmt`)**:
for any `E_B ≥ 1` and `1 ≤ b < a`, let `m = asymmetricChainRank a b`. There exist `M > 0` and
nonzero polynomials `P k : MvPolynomial (Fin k) ℚ` (`2 ≤ k ≤ m`) such that every bipartite
`σ`-subgraph between prime sets `A, B` (`B.Nonempty`, `e r ≤ E_B`, minimum bipartite degree `≥ 2`,
and `∀ r ∈ B, ∀ q ∈ A, r ^ a ≤ q ^ b`) either lands on `P k = 0` or has `∃ r ∈ B, (r : ℝ) ≤ M`. -/
theorem asymmetric_bipartite_sigma_chain_bounded_of_jrb (hJ : JointRadicalBoundStmt)
    (E_B a b : ℕ) (hEB : 1 ≤ E_B) (hb : 1 ≤ b) (hba : b < a) :
    let m : ℕ := asymmetricChainRank a b
    ∃ (M : ℝ) (P : ∀ k : ℕ, 2 ≤ k → k ≤ m → MvPolynomial (Fin k) ℚ),
      0 < M ∧ (∀ k hk2 hkm, P k hk2 hkm ≠ 0) ∧
      ∀ (A B : Finset ℕ) (e : ℕ → ℕ),
        B.Nonempty → (∀ q ∈ A, q.Prime) → (∀ r ∈ B, r.Prime) → (∀ r ∈ B, e r ≤ E_B) →
        (∀ r ∈ B, 2 ≤ (A.filter (fun q ↦ q ∣ σ 1 (r ^ (2 * e r)))).card) →
        (∀ q ∈ A, 2 ≤ (B.filter (fun r ↦ q ∣ σ 1 (r ^ (2 * e r)))).card) →
        (∀ r ∈ B, ∀ q ∈ A, r ^ a ≤ q ^ b) →
        (∃ (k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) (r : Fin k → ℕ),
          Function.Injective r ∧ (∀ i, r i ∈ B) ∧
          MvPolynomial.aeval
            (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (2 * e (r i) + 1))) (P k hk2 hkm) = 0) ∨
        (∃ r ∈ B, (r : ℝ) ≤ M) := by
  intro m
  have hm2 : 2 ≤ m := Nat.le_add_left 2 (b / (a - b))
  let sMin : ℕ → ℕ := fun k ↦ if k = m then m - 1 else k
  have hsMin_ex : ∀ k, 2 ≤ k → k ≤ m → k * b < sMin k * a := fun k hk2 _ ↦ by
    dsimp only [sMin]; split_ifs with hk_eq
    · subst hk_eq; exact asymmetricChainRank_excess hba
    · exact Nat.mul_lt_mul_of_pos_left hba (by omega)
  let hex := fun (k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) ↦
    asymmetric_bipartite_single_rank_jrb_bound hJ k (sMin k) E_B a b hk2 hEB hb (hsMin_ex k hk2 hkm)
  let P := fun k hk2 hkm ↦ (hex k hk2 hkm).choose
  let C := fun k hk2 hkm ↦ (hex k hk2 hkm).choose_spec.choose
  let Bnd : ℕ → ℝ := fun k ↦ if h : 2 ≤ k ∧ k ≤ m then (C k h.1 h.2) ^ (2 * k * b) else 0
  let M : ℝ := 1 + ∑ k ∈ Finset.Icc 2 m, Bnd k
  have hBnd_nn : ∀ k, 0 ≤ Bnd k := fun k ↦ by
    dsimp only [Bnd]; split_ifs with h
    · exact pow_nonneg (hex k h.1 h.2).choose_spec.choose_spec.2.1.le _
    · exact le_rfl
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ hBnd_nn k)
  have hBnd_le_M : ∀ k (hk2 : 2 ≤ k) (hkm : k ≤ m), (C k hk2 hkm) ^ (2 * k * b) ≤ M := fun k hk2 hkm ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ hBnd_nn j) (Finset.mem_Icc.mpr ⟨hk2, hkm⟩)
    rw [show Bnd k = (C k hk2 hkm) ^ (2 * k * b) by
      dsimp only [Bnd]; simp only [hk2, hkm, and_self, ↓reduceDIte]] at hle
    dsimp only [M]; linarith
  refine ⟨M, P, hM_pos, fun k hk2 hkm ↦ (hex k hk2 hkm).choose_spec.choose_spec.1,
    fun A B e hBne hAp hBp heB hdegB hdegA hscale ↦ ?_⟩
  let E : ℕ → ℕ → Prop := fun r q ↦ q ∣ σ 1 (r ^ (2 * e r))
  have hclose : ∀ (k s : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m), sMin k ≤ s →
      ∀ (r : Fin k → ℕ) (q : Fin s → ℕ), Function.Injective r → Function.Injective q →
        (∀ i, r i ∈ B) → (∀ j, q j ∈ A) →
        (∀ j, ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ E (r i₁) (q j) ∧ E (r i₂) (q j)) →
        (∃ (k' : ℕ) (hk2' : 2 ≤ k') (hkm' : k' ≤ m) (r' : Fin k' → ℕ), Function.Injective r' ∧
          (∀ i, r' i ∈ B) ∧ MvPolynomial.aeval
            (fun i ↦ (1 : ℚ) / ((r' i : ℚ) ^ (2 * e (r' i) + 1))) (P k' hk2' hkm') = 0) ∨
        (∃ r0 ∈ B, (r0 : ℝ) ≤ M) := by
    intro k s hk2 hkm hs r q hr_inj hq_inj hrB hqA hsh
    by_cases hzero : MvPolynomial.aeval
        (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (2 * e (r i) + 1))) (P k hk2 hkm) = 0
    · exact Or.inl ⟨k, hk2, hkm, r, hr_inj, hrB, hzero⟩
    · right
      have hprod_le := (hex k hk2 hkm).choose_spec.choose_spec.2.2 s hs r (fun i ↦ e (r i)) q
        (fun i ↦ hBp (r i) (hrB i)) (fun i ↦ heB (r i) (hrB i)) hq_inj (fun j ↦ hAp (q j) (hqA j))
        hsh (fun i j ↦ hscale (r i) (hrB i) (q j) (hqA j)) hzero
      have hri₀_r : (r ⟨0, by omega⟩ : ℝ) ≤ ∏ i : Fin k, (r i : ℝ) := by
        simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
          (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (hBp (r i) (hrB i)).pos)
            (Finset.dvd_prod_of_mem r (Finset.mem_univ ⟨0, by omega⟩)))
      exact ⟨r ⟨0, by omega⟩, hrB _, hri₀_r.trans (hprod_le.trans (hBnd_le_M k hk2 hkm))⟩
  rcases exists_bipartite_alternating_chain_or_cycle A B E m hm2 hBne hdegB hdegA with
    ⟨k, hk2, hkm, r, q, hr_inj, hq_inj, hrB, hqA, hedges⟩ |
    ⟨r, q, hr_inj, hq_inj, hrB, hqA, hedges⟩
  · refine hclose k k hk2 hkm (by dsimp only [sMin]; split_ifs <;> omega)
      r q hr_inj hq_inj hrB hqA fun j ↦
        ⟨j, ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, ?_, (hedges j).1, (hedges j).2⟩
    intro heq; have hval := congrArg Fin.val heq; dsimp only at hval
    by_cases hlt : j.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show j.1 + 1 = k by omega, Nat.mod_self] at hval; omega
  · refine hclose m (m - 1) hm2 le_rfl (by dsimp only [sMin]; simp only [↓reduceIte, le_rfl])
      r q hr_inj hq_inj hrB hqA fun j ↦
        ⟨⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩, ?_, (hedges j).1, (hedges j).2⟩
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

/-- **OPN Headline Theorem (`JointRadicalBoundStmt`)**:
for any `E_B ≥ 1` and strict scale asymmetry `1 ≤ b < a` (`m = asymmetricChainRank a b`),
there exist `M > 0` and nonzero `P k : MvPolynomial (Fin k) ℚ` (`2 ≤ k ≤ m`) such that for every
OPN `n` and disjoint `A, B ⊆ n.primeFactors` (`B.Nonempty`) with even `B`-exponents `≤ 2 * E_B`,
bipartite `σ`-degree `≥ 2`, and `∀ r ∈ B, ∀ q ∈ A, r ^ a ≤ q ^ b`, either an injective `k`-tuple
in `B` lies on `P k = 0` or `∃ r ∈ B, (r : ℝ) ≤ M`. -/
theorem opn_asymmetric_bipartite_sigma_subgraph_bounded_of_jrb (hJ : JointRadicalBoundStmt)
    (E_B a b : ℕ) (hEB : 1 ≤ E_B) (hb : 1 ≤ b) (hba : b < a) :
    let m : ℕ := asymmetricChainRank a b
    ∃ (M : ℝ) (P : ∀ k : ℕ, 2 ≤ k → k ≤ m → MvPolynomial (Fin k) ℚ),
      0 < M ∧ (∀ k hk2 hkm, P k hk2 hkm ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (A B : Finset ℕ), Disjoint A B → B.Nonempty →
          A ⊆ n.primeFactors → B ⊆ n.primeFactors →
          (∀ r ∈ B, 1 ≤ n.factorization r / 2 ∧ n.factorization r / 2 ≤ E_B ∧
            Even (n.factorization r)) →
          (∀ r ∈ B, 2 ≤ (A.filter (fun q ↦ q ∣ σ 1 (r ^ n.factorization r))).card) →
          (∀ q ∈ A, 2 ≤ (B.filter (fun r ↦ q ∣ σ 1 (r ^ n.factorization r))).card) →
          (∀ r ∈ B, ∀ q ∈ A, r ^ a ≤ q ^ b) →
          (∃ (k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) (r : Fin k → ℕ),
            Function.Injective r ∧ (∀ i, r i ∈ B) ∧
            MvPolynomial.aeval
              (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (n.factorization (r i) + 1))) (P k hk2 hkm) = 0) ∨
          (∃ r ∈ B, (r : ℝ) ≤ M) := by
  intro m
  obtain ⟨M, P, hM_pos, hP_ne, hmain⟩ :=
    asymmetric_bipartite_sigma_chain_bounded_of_jrb hJ E_B a b hEB hb hba
  refine ⟨M, P, hM_pos, hP_ne,
    fun n _hodd _hperf A B _hdisj hBne hAsub hBsub hBe hdegB hdegA hscale ↦ ?_⟩
  let e : ℕ → ℕ := fun r ↦ n.factorization r / 2
  have he_eq : ∀ r ∈ B, 2 * e r = n.factorization r := fun r hr ↦ by
    obtain ⟨t, ht⟩ := (hBe r hr).2.2; dsimp only [e]; omega
  rcases hmain A B e hBne (fun q hq ↦ Nat.prime_of_mem_primeFactors (hAsub hq))
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hBsub hr)) (fun r hr ↦ (hBe r hr).2.1)
      (fun r hr ↦ by simpa only [he_eq r hr] using hdegB r hr)
      (fun q hq ↦ by rw [Finset.filter_congr fun r hr ↦ by rw [he_eq r hr]]; exact hdegA q hq)
      hscale with ⟨k, hk2, hkm, r, hr_inj, hrB, hzero⟩ | hbdd
  · exact Or.inl ⟨k, hk2, hkm, r, hr_inj, hrB, by
      rw [← hzero]; congr 2; funext i; rw [he_eq (r i) (hrB i)]⟩
  · exact Or.inr hbdd

/-- **Explicit `(e_A = 1, e_B = 2)` `(4, 2)`-Biregular Corollary (`E_B = 2, a = 2, b = 1, m = 3`)**:
under `JointRadicalBoundStmt`, two nonzero polynomials `P₂ ∈ ℚ[X₀, X₁]`, `P₃ ∈ ℚ[X₀, X₁, X₂]`
and `M > 0` kill every large-scale asymmetric bipartite `σ`-subgraph with `B`-exponents `2` or `4`
and `∀ r ∈ B, ∀ q ∈ A, r ^ 2 ≤ q`. -/
theorem opn_biregular_four_two_chain_bounded_of_jrb (hJ : JointRadicalBoundStmt) :
    ∃ (M : ℝ) (P₂ : MvPolynomial (Fin 2) ℚ) (P₃ : MvPolynomial (Fin 3) ℚ),
      0 < M ∧ P₂ ≠ 0 ∧ P₃ ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (A B : Finset ℕ), Disjoint A B → B.Nonempty →
          A ⊆ n.primeFactors → B ⊆ n.primeFactors →
          (∀ r ∈ B, 1 ≤ n.factorization r / 2 ∧ n.factorization r / 2 ≤ 2 ∧
            Even (n.factorization r)) →
          (∀ r ∈ B, 2 ≤ (A.filter (fun q ↦ q ∣ σ 1 (r ^ n.factorization r))).card) →
          (∀ q ∈ A, 2 ≤ (B.filter (fun r ↦ q ∣ σ 1 (r ^ n.factorization r))).card) →
          (∀ r ∈ B, ∀ q ∈ A, r ^ 2 ≤ q) →
          (∃ r : Fin 2 → ℕ, Function.Injective r ∧ (∀ i, r i ∈ B) ∧ MvPolynomial.aeval
            (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (n.factorization (r i) + 1))) P₂ = 0) ∨
          (∃ r : Fin 3 → ℕ, Function.Injective r ∧ (∀ i, r i ∈ B) ∧ MvPolynomial.aeval
            (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (n.factorization (r i) + 1))) P₃ = 0) ∨
          (∃ r ∈ B, (r : ℝ) ≤ M) := by
  obtain ⟨M, P, hM_pos, hP_ne, hmain⟩ :=
    opn_asymmetric_bipartite_sigma_subgraph_bounded_of_jrb hJ 2 2 1 (by decide) (by decide) (by decide)
  have hm3 : asymmetricChainRank 2 1 = 3 := by decide
  refine ⟨M, P 2 (by decide) (by omega), P 3 (by decide) (by omega), hM_pos, hP_ne 2 _ _, hP_ne 3 _ _,
    fun n hodd hperf A B hdisj hBne hAsub hBsub hBe hdegB hdegA hscale ↦ ?_⟩
  rcases hmain n hodd hperf A B hdisj hBne hAsub hBsub hBe hdegB hdegA
      (fun r hr q hq ↦ by simpa only [pow_one] using hscale r hr q hq) with
    ⟨k, hk2, hkm, r, hr_inj, hrB, hzero⟩ | hbdd
  · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · exact Or.inl ⟨r, hr_inj, hrB, hzero⟩
    · exact Or.inr (Or.inl ⟨r, hr_inj, hrB, hzero⟩)
  · exact Or.inr (Or.inr hbdd)

/-! ### Block 4 — Canonical Wall-1 Iso-Scalar `(6, 10)` Frontier & Anti-Spoof Certificate -/

/-- **Canonical Wall-1 Frontier & Anti-Spoof Certificate**:
iso-scalar (`a ≤ b`) Ramanujan biregular expanders evade Block 3 at every rank (`(m - 1) * a < m * b`,
`k * a ≤ k * b`), concrete `(6, 10)` witness primes `29` (`L_A = 7`) and `397` (`L_B = 11`) satisfy
`29 ∣ σ 1 (397 ^ 6)`, and Descartes's spoof is spoof-perfect with composite `22021`. -/
theorem wall1_isoscalar_frontier_and_descartes_filter :
    (∀ a b m : ℕ, 1 ≤ b → a ≤ b → 2 ≤ m → (m - 1) * a < m * b) ∧
    (∀ a b k : ℕ, a ≤ b → k * a ≤ k * b) ∧
    (Nat.Prime 29 ∧ 29 % 56 = 29 ∧ 29 % 4 = 1 ∧ 29 % 8 = 5 ∧ 7 ∣ 29 - 1) ∧
    (Nat.Prime 397 ∧ 397 % 88 = 45 ∧ 45 % 88 = 45 ∧ 45 % 4 = 1 ∧ 45 % 8 = 5 ∧
      11 ∣ 397 - 1 ∧ 29 ∣ σ 1 (397 ^ 6)) ∧
    (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021) := by
  have h29 : Nat.Prime 29 := by norm_num
  have h397 : Nat.Prime 397 := by norm_num
  have hdvd : 29 ∣ σ 1 (397 ^ 6) := by
    rw [sigma_one_apply_prime_pow h397]; norm_num [Finset.sum_range_succ]
  refine ⟨fun a b m hb hab hm ↦ ?_, fun a b k hab ↦ Nat.mul_le_mul_left k hab,
    ⟨h29, by decide, by decide, by decide, by decide⟩,
    ⟨h397, by decide, by decide, by decide, by decide, by decide, hdvd⟩,
    ⟨descartesSpoof_isSpoofPerfect, by norm_num⟩⟩
  have h1 : (m - 1) * a ≤ (m - 1) * b := Nat.mul_le_mul_left (m - 1) hab
  have h2 : (m - 1) * b + b = m * b := by rw [← Nat.succ_mul, show (m - 1).succ = m by omega]
  omega

end Strategy.Proofs
