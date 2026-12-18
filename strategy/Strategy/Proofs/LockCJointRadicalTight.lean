module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCJointRadical
public import Strategy.Proofs.LockCOmegaGeThreeTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

/-!
# Percées Verrou C & Verrou B via `JointRadicalBoundStmt` + `T12`

Formalisation intégrale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`,
zéro `instance` [`IMP-06`]) des **3 percées majeures** du Lot 3 exploitant `JointRadicalBoundStmt`
(`LockCJointRadical`) et le lemme maître universel `T12.3` (`alpha_one_universal_two_eq_abc_elim_g`) :

1. **Bloc 1 — Percée 3A (`5 ≤ P.α ∧ ω(d) = k` sous `JointRadicalBoundStmt` SEUL, `η = 1 / 12`)** :
   - `lock_c_alpha_ge_five_d_joint_radical_le` : système `(k + 1)` équations `{p} ∪ d.primeFactors`,
     produit `P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2` et radical joint
     `≤ P.p ^ 2 * P.v * (radical P.index) ^ 2` ;
   - `lock_c_alpha_ge_five_d_joint_radical_bound` : sans même `EffectiveABC` et indépendamment de
     `ω(v)` et `ω(m)`, borne `(P.p ^ P.α) ^ (1 / 5) * B_d ^ (3 / 4) ≤ C`, `P.p ^ P.α ≤ M ^ 5`,
     `radical P.index ≤ M ^ 2` et (par Nielsen) `n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈M ^ 5⌉₊ + 1)))` ;
   - `lock_c_alpha_ge_five_bounded_omega_d_bound` : borne uniforme `B_J` sur tout `5 ≤ P.α ∧ ω(d) ≤ K_d`
     hors une famille finie d'hypersurfaces propres `Poly k ≠ 0` (ferme à la fois Verrou B et
     `hResC_alpha_ge5_tight` pour tout `ω(d) ≤ K_d`).
2. **Bloc 2 — Percée 3B (`T12.3 + LockCJointRadical` : tout `k ≥ 2`, tout `5 ≤ e₀`, tout `q₀`, tout `g`)** :
   - `lock_c_any_k_e0_ge_five_effective_abc_and_joint_radical` (`ε = η = 1 / 48`) : UN SEUL polynôme
     `Poly ≠ 0` (`Fin k`, indépendant de `e₀`), borne `q₀ ^ (2 e₀ + 1) < M ^ 270`, `q₀ < M ^ 25`,
     `B < M ^ 35`, `radical P.index < M ^ 60`, et borne uniforme sur `n` ;
   - `lock_c_any_k_e0_four_all_ej_ge_two_and_e0_three_all_ej_ge_three` : extensions `e₀ = 4`
     (`∀ j ≠ i₀, 2 ≤ e_j`, `ε = η = 1 / 24`, marge `61 / 192`, `rad(d) < M₂₄ ^ 32`) et `e₀ = 3`
     (`∀ j ≠ i₀, 3 ≤ e_j`, `ε = η = 1 / 96`, marge `1789 / 15360`, `rad(d) < M₉₆ ^ 67`).
3. **Bloc 3 — Percée 3C (`100 %` de `P.α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max` hors UN SEUL `Poly ≠ 0`)** :
   - `lock_c_omega_three_q_mid_e_max_one_excess_or_nl` : pour `q₁ < q₀ < q₃` et `e₃ = 1`, prouve
     sans aucune exception soit Nagell–Ljunggren (`rad(d) < K (1 / 24) ^ 18`), soit `q₀ ^ 3 < B ^ 2`
     (i.e. `(q₀ : ℝ) ^ (3 / 2) < (B : ℝ)`) ;
   - `lock_c_omega_three_non_max_complete_of_effective_abc_and_joint_radical` : combine `T12.1`,
     Percée 3B et `lock_c_d_joint_radical_bounded_of_excess` (`E₀ = 4, δ = 1 / 2`) via le produit
     `Poly := Poly₁ * Poly₂ ≠ 0` dans l'anneau intègre `MvPolynomial (Fin 3) ℚ`.
4. **Bloc 4 — Filtre anti-*spoof* & témoins (`100 % ℕ`)** : `descartesSpoof_and_joint_radical_tight_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_jrt`) -/

private theorem m_pos_jrt {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_jrt {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem index_dvd_m_sq_jrt {n : ℕ} (P : OddPerfectParams n) : P.index ∣ P.m ^ 2 := by
  dsimp only [OddPerfectParams.index, OddPerfectParams.m]
  exact ⟨P.s * P.v ^ 2, by ring⟩

private theorem prime_mem_m_of_mem_index_jrt {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_d : q ∣ P.index := Nat.dvd_of_mem_primeFactors hq
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans hq_d (index_dvd_m_sq_jrt P))
  have hmem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_jrt P).ne'⟩
  have h1 : 1 ≤ P.m.factorization q :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_jrt P).ne').mp hq_m
  exact ⟨hmem, h1⟩

private theorem odd_of_dvd_odd_jrt {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_jrt {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (index_dvd_m_sq_jrt P) _
  exact odd_of_dvd_odd_jrt hodd hd_dvd_n

private theorem radical_pos_jrt (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem radical_dvd_self_jrt {m : ℕ} (hm : m ≠ 0) : radical m ∣ m := by
  unfold radical
  calc
    ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, p ^ 1 := by simp
    _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      have hne : m.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      exact pow_dvd_pow p (by omega)
    _ = m := Nat.prod_factorization_pow_eq_self hm

private theorem radical_le_of_prime_dvd_jrt {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  exact Nat.le_of_dvd hM (dvd_trans hdvd (radical_dvd_self_jrt hM.ne'))

private theorem sigma_prime_pow_pos_jrt {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_lt_two_mul_pow_jrt {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) < 2 * q ^ a := by
  have h1 : 1 + (q - 1) * σ 1 (q ^ a) = q ^ (a + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq a
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : (q - 1) * σ 1 (q ^ a) < (q - 1) * (2 * q ^ a) := by
    have hq_le : q ≤ (q - 1) * 2 := by omega
    calc
      (q - 1) * σ 1 (q ^ a) < q ^ (a + 1) := by omega
      _ = q * q ^ a := pow_succ' q a
      _ ≤ ((q - 1) * 2) * q ^ a := Nat.mul_le_mul_right _ hq_le
      _ = (q - 1) * (2 * q ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_prime_pow_dvd_sigma_m_sq_jrt {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm_ne : P.m ≠ 0 := (m_pos_jrt P).ne'
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hfact : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
    rw [Nat.factorization_pow]; simp
  have hsplit : P.m ^ 2 =
      q ^ (2 * P.m.factorization q) * ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    have hdvd : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
      rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
    exact (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (q ^ (2 * P.m.factorization q))
      ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    rw [← hfact]; exact (Nat.coprime_ordCompl hq_p hm2_ne).pow_left _
  have hσ_mul : σ 1 (P.m ^ 2) =
      σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    conv_lhs => rw [hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m]; ring
  rw [← hσ_eq, hσ_mul]
  exact dvd_mul_right _ _

private theorem sigma_other_prime_dvd_index_jrt {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm_ne : P.m ≠ 0 := (m_pos_jrt P).ne'
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  set a₀ := 2 * P.m.factorization q₀
  set a := 2 * P.m.factorization q
  have hfact₀ : (P.m ^ 2).factorization q₀ = a₀ := by rw [Nat.factorization_pow]; simp [a₀]
  have hfact : (P.m ^ 2).factorization q = a := by rw [Nat.factorization_pow]; simp [a]
  have hdvd₀ : q₀ ^ a₀ ∣ P.m ^ 2 := by rw [← hfact₀]; exact Nat.ordProj_dvd (P.m ^ 2) q₀
  have hdvd : q ^ a ∣ P.m ^ 2 := by rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hcop_qq₀ : Nat.Coprime (q₀ ^ a₀) (q ^ a) :=
    ((Nat.coprime_primes hq₀_p hq_p).mpr hne.symm).pow _ _
  have hprod_dvd : q₀ ^ a₀ * q ^ a ∣ P.m ^ 2 := hcop_qq₀.mul_dvd_of_dvd_of_dvd hdvd₀ hdvd
  set rest := (P.m ^ 2) / (q₀ ^ a₀ * q ^ a)
  have hsplit : P.m ^ 2 = (q₀ ^ a₀ * q ^ a) * rest := (Nat.mul_div_cancel' hprod_dvd).symm
  have hcop_rest : Nat.Coprime (q₀ ^ a₀ * q ^ a) rest := by
    have hcop0 : Nat.Coprime q₀ rest := by
      refine hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have hpow_dvd : q₀ ^ (a₀ + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]
        rcases hd with ⟨t, ht⟩
        exact ⟨q ^ a * t, by rw [ht]; ring⟩
      have hle := (hq₀_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    have hcopq : Nat.Coprime q rest := by
      refine hq_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have hpow_dvd : q ^ (a + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]
        rcases hd with ⟨t, ht⟩
        exact ⟨q₀ ^ a₀ * t, by rw [ht]; ring⟩
      have hle := (hq_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    exact (hcop0.pow_left a₀).mul_left (hcopq.pow_left a)
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ a₀) * σ 1 (q ^ a) * σ 1 rest := by
    conv_lhs => rw [hsplit]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_rest,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qq₀]
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  rcases hp_dvd with ⟨k₀, hk₀⟩
  have hmul_eq : P.p * (k₀ * σ 1 (q ^ a) * σ 1 rest) = P.p * P.index := by
    rw [← hσ_eq, hσ_mul, hk₀]; ring
  have hdvd_d : k₀ * σ 1 (q ^ a) * σ 1 rest = P.index :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul_eq
  exact ⟨k₀ * σ 1 rest, by rw [← hdvd_d]; ring⟩

private theorem prime_dvd_prod_iff_exists_jrt {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem rpow_to_nat_lt_jrt {n : ℕ} {B : ℝ} (hle : (n : ℝ) ≤ B) : n < ⌈B⌉₊ + 1 := by
  have hceil : (n : ℝ) ≤ (⌈B⌉₊ : ℝ) := hle.trans (Nat.le_ceil B)
  have hnat : n ≤ ⌈B⌉₊ := Nat.cast_le.mp hceil
  omega

private theorem bound_n_of_rad_bound_jrt
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B_fin := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
    (le_max_right _ _)
    (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _)
    (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    n hodd hperf P hrad
  exact lt_of_le_of_lt hle (Nat.lt_succ_self _)

/-! ### Bloc 1 — Percée 3A : Fermeture 100 % de `5 ≤ P.α ∧ ω(d) = k` sous `JointRadicalBoundStmt` SEUL -/

/-- **[Bloc 1 — Thm 1 : Radical joint `(k + 1)` équations `{p} ∪ d.primeFactors` (`5 ≤ P.α`)]** :
Pour toute énumération bijective `q : Fin k → ℕ` de `P.index.primeFactors`, le système de `k + 1`
triplets `(1, (p - 1) σ(p^α), p^(α+1))` et `(1, (q_i - 1) σ(q_i^(2e_i)), q_i^(2e_i+1))` vérifie :
1. tous les triplets sont primitifs (`a_j + b_j = c_j`, `Coprime a_j b_j`) ;
2. `∏ c_j = P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2` où `B_d = ∏ q_i ^ (2e_i - 1)` ;
3. `radical P.index ≤ B_d` ;
4. `radical (∏ a_j b_j c_j) ≤ P.p ^ 2 * P.v * (radical P.index) ^ 2` (totalement indépendant de `ω(v)` !). -/
theorem lock_c_alpha_ge_five_d_joint_radical_le {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ)
    (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors) :
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B_d : ℕ := ∏ i : Fin k, (q i) ^ (2 * e i - 1)
    let a : Fin (k + 1) → ℕ := fun _ ↦ 1
    let b : Fin (k + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
      (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
    let c : Fin (k + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
    (∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j)) ∧
    ∏ j : Fin (k + 1), c j = P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2 ∧
    radical P.index ≤ B_d ∧
    radical (∏ j : Fin (k + 1), a j * b j * c j) ≤ P.p ^ 2 * P.v * (radical P.index) ^ 2 := by
  intro e B_d a b c
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrt P (hq_mem i)).2
  have htriplets : ∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j) := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, b, c, Fin.cases_zero]
      have hp2 := P.hp_prime.two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrt P.hp_prime P.α),
        one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α, Nat.coprime_one_left _⟩
    · simp only [a, b, c, Fin.cases_succ]
      have hq2 := (hq_p i).two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_prime_pow_pos_jrt (hq_p i) _),
        one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
  have hprod_q : ∏ i : Fin k, q i = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
  have hprod_c : ∏ j : Fin (k + 1), c j = P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2 := by
    rw [Fin.prod_univ_succ]
    change P.p ^ (P.α + 1) * ∏ i : Fin k, (q i) ^ (2 * e i + 1) = _
    have hrest : ∏ i : Fin k, (q i) ^ (2 * e i + 1) = B_d * (radical P.index) ^ 2 := by
      calc
        ∏ i : Fin k, (q i) ^ (2 * e i + 1)
            = ∏ i : Fin k, ((q i) ^ (2 * e i - 1) * (q i) ^ 2) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← pow_add]; congr 1; have := he_pos i; omega
        _ = B_d * (∏ i : Fin k, (q i) ^ 2) := Finset.prod_mul_distrib
        _ = B_d * (∏ i : Fin k, q i) ^ 2 := by rw [Finset.prod_pow]
        _ = B_d * (radical P.index) ^ 2 := by rw [hprod_q]
    rw [hrest, mul_assoc]
  have hrad_le_Bd : radical P.index ≤ B_d := by
    rw [← hprod_q]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have := he_pos i
    calc
      q i = (q i) ^ 1 := (pow_one _).symm
      _ ≤ (q i) ^ (2 * e i - 1) := Nat.pow_le_pow_right (hq_p i).pos (by omega)
  set M := P.p * (P.p - 1) * P.v * radical P.index * ∏ i : Fin k, (q i - 1)
  have hM_pos : 0 < M := by
    have hp2 := P.hp_prime.two_le
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega)) P.hv_pos)
      (radical_pos_jrt P.index)) ?_
    exact Finset.prod_pos fun i _ ↦ by have := (hq_p i).two_le; omega
  have hrad_le_M : radical (∏ j : Fin (k + 1), a j * b j * c j) ≤ M := by
    refine radical_le_of_prime_dvd_jrt hM_pos fun r hr hrdvd ↦ ?_
    obtain ⟨j, -, hr_j⟩ := (prime_dvd_prod_iff_exists_jrt Finset.univ _ hr).mp hrdvd
    have hrd_to_rad : r ∣ P.index → r ∣ radical P.index := fun hd ↦ by
      unfold radical
      exact Finset.dvd_prod_of_mem (fun t ↦ t)
        (Nat.mem_primeFactors.mpr ⟨hr, hd, (index_pos_jrt P).ne'⟩)
    refine Fin.cases ?_ (fun i ↦ ?_) j hr_j
    · intro hr0
      change r ∣ 1 * ((P.p - 1) * σ 1 (P.p ^ P.α)) * P.p ^ (P.α + 1) at hr0
      rw [one_mul] at hr0
      rcases hr.dvd_mul.mp hr0 with hr_b0 | hr_c0
      · rcases hr.dvd_mul.mp hr_b0 with hr_pred | hr_sig
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hr_pred _) _) _) _
        · rw [P.hsigma_p] at hr_sig
          rcases hr.dvd_mul.mp hr_sig with hr_2s | hr_v2
          · rcases hr.dvd_mul.mp hr_2s with hr_2 | hr_s
            · have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_2
              have h2_pred : 2 ∣ P.p - 1 := by have := P.hp4; omega
              rw [hr_eq2]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right h2_pred _) _) _) _
            · have hs_dvd_d : P.s ∣ P.index := ⟨P.u ^ 2, rfl⟩
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrd_to_rad (dvd_trans hr_s hs_dvd_d)) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (hr.dvd_of_dvd_pow hr_v2) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hr_c0) _) _) _) _
    · intro hri
      change r ∣ 1 * ((q i - 1) * σ 1 ((q i) ^ (2 * e i))) * (q i) ^ (2 * e i + 1) at hri
      rw [one_mul] at hri
      rcases hr.dvd_mul.mp hri with hr_bi | hr_ci
      · rcases hr.dvd_mul.mp hr_bi with hr_pred | hr_sig
        · have hpred_dvd : (q i - 1) ∣ ∏ t : Fin k, (q t - 1) :=
            Finset.dvd_prod_of_mem (fun t ↦ q t - 1) (Finset.mem_univ i)
          exact dvd_mul_of_dvd_right (dvd_trans hr_pred hpred_dvd) _
        · have hsig_dvd := sigma_prime_pow_dvd_sigma_m_sq_jrt P
            (prime_mem_m_of_mem_index_jrt P (hq_mem i)).1
          rcases hr.dvd_mul.mp (dvd_trans hr_sig hsig_dvd) with hr_pα | hr_d
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hr_pα) _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrd_to_rad hr_d) _) _
      · have hr_qi : r ∣ q i := hr.dvd_of_dvd_pow hr_ci
        have hqi_d : q i ∣ P.index := Nat.dvd_of_mem_primeFactors (hq_mem i)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrd_to_rad (dvd_trans hr_qi hqi_d)) _) _
  have hM_le : M ≤ P.p ^ 2 * P.v * (radical P.index) ^ 2 := by
    have hpred_le : ∏ i : Fin k, (q i - 1) ≤ radical P.index := by
      rw [← hprod_q]
      exact Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
    dsimp only [M]
    calc
      P.p * (P.p - 1) * P.v * radical P.index * ∏ i : Fin k, (q i - 1)
          ≤ P.p * P.p * P.v * radical P.index * radical P.index := by
            refine Nat.mul_le_mul ?_ hpred_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.sub_le P.p 1)))
      _ = P.p ^ 2 * P.v * (radical P.index) ^ 2 := by ring
  exact ⟨htriplets, hprod_c, hrad_le_Bd, hrad_le_M.trans hM_le⟩

/-- **[Bloc 1 — Thm 2 : Percée 3A — Fermeture 100 % de `5 ≤ P.α ∧ ω(d) = k` sous `JointRadicalBoundStmt` SEUL]** :
À `η = 1 / 12` (**sans `EffectiveABC`**, 100 % indépendant de `ω(v)` et `ω(m)` !), pour tout `k : ℕ`,
il existe `Poly ≠ 0` (`Fin (k + 1)`) et `C > 0` tels que tout nombre parfait impair à `5 ≤ P.α` et
`ω(d) = k` hors de `Poly = 0` vérifie :
- `(P.p ^ P.α : ℝ) ^ (1 / 5) * (radical P.index : ℝ) ^ (3 / 4) ≤ C` ;
- `(P.p ^ P.α : ℝ) ≤ (max C 1) ^ 5` et `(radical P.index : ℝ) ≤ (max C 1) ^ 2` ;
- via le pont de Nielsen : `n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈(max C 1) ^ 5⌉₊ + 1)))`. -/
theorem lock_c_alpha_ge_five_d_joint_radical_bound (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin (k + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ),
        5 ≤ P.α →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let z : Fin (k + 1) → ℚ :=
          Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
        MvPolynomial.aeval z Poly ≠ 0 →
        ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤ C ∧
        ((P.p ^ P.α : ℕ) : ℝ) ≤ (max C 1) ^ 5 ∧
        (radical P.index : ℝ) ≤ (max C 1) ^ 2 ∧
        n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈(max C 1) ^ 5⌉₊ + 1))) := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (k + 1) (1 / 12 : ℝ) (by norm_num)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q hα5 hq_inj hq_img hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  let B_d : ℕ := ∏ i : Fin k, (q i) ^ (2 * e i - 1)
  let z : Fin (k + 1) → ℚ :=
    Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
      (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
  obtain ⟨htriplets, hprod_c, hrad_le_Bd, hrad_le⟩ :=
    lock_c_alpha_ge_five_d_joint_radical_le P q hq_inj hq_img
  let a : Fin (k + 1) → ℕ := fun _ ↦ 1
  let b : Fin (k + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ P.α))
    (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (k + 1) → ℕ := Fin.cases (P.p ^ (P.α + 1)) (fun i ↦ (q i) ^ (2 * e i + 1))
  have hz_eq : (fun j : Fin (k + 1) ↦ (a j : ℚ) / (c j : ℚ)) = z := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [a, c, z, Fin.cases_zero, Nat.cast_one, Nat.cast_pow]
    · simp only [a, c, z, Fin.cases_succ, Nat.cast_one, Nat.cast_pow]
  have hmain := hbound a b c (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2) (by rwa [hz_eq])
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by linarith
  have hrad_ge1 : (1 : ℝ) ≤ (radical P.index : ℝ) := by exact_mod_cast radical_pos_jrt P.index
  have hrad_pos : (0 : ℝ) < (radical P.index : ℝ) := by linarith
  have hBd_ge_rad : (radical P.index : ℝ) ≤ (B_d : ℝ) := by exact_mod_cast hrad_le_Bd
  have hBd_pos : (0 : ℝ) < (B_d : ℝ) := lt_of_lt_of_le hrad_pos hBd_ge_rad
  have hv_le_p : (P.v : ℝ) ≤ (P.p : ℝ) ^ ((P.α : ℝ) / 2) := by
    have hv2_lt : P.v ^ 2 < P.p ^ P.α := by
      have h1 : 2 * P.s * P.v ^ 2 < 2 * P.p ^ P.α := by
        rw [← P.hsigma_p]; exact sigma_prime_pow_lt_two_mul_pow_jrt P.hp_prime P.α
      have hs1 := P.hs_pos
      nlinarith
    have hv2_r : ((P.v : ℝ) ^ 2) ≤ (P.p : ℝ) ^ P.α := by exact_mod_cast le_of_lt hv2_lt
    have hsqrt := Real.rpow_le_rpow (sq_nonneg _) hv2_r (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (P.v : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (P.p : ℝ) P.α, ← Real.rpow_mul hp_pos.le, mul_one_div] at hsqrt
    exact hsqrt
  have hpivot :
      ((P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) ≤
        C * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2 := by
    have hlhs : (∏ j : Fin (k + 1), (c j : ℝ)) =
        (P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2 := by
      have hc_cast : ((∏ j : Fin (k + 1), c j : ℕ) : ℝ) =
          ((P.p ^ (P.α + 1) * B_d * (radical P.index) ^ 2 : ℕ) : ℝ) := by rw [hprod_c]
      simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using hc_cast
    have hrhs : (radical (∏ j : Fin (k + 1), a j * b j * c j) : ℝ) ≤
        (P.p : ℝ) ^ 2 * (P.v : ℝ) * (radical P.index : ℝ) ^ 2 := by
      have hcast : ((radical (∏ j : Fin (k + 1), a j * b j * c j) : ℕ) : ℝ) ≤
          ((P.p ^ 2 * P.v * (radical P.index) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hrad_le
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hrhs2 : (P.p : ℝ) ^ 2 * (P.v : ℝ) * (radical P.index : ℝ) ^ 2 ≤
        (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2 := by
      rw [Real.rpow_add hp_pos, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_le_p (sq_nonneg _)) (sq_nonneg _)
    have hexp : (1 : ℝ) - 1 / 12 = 11 / 12 := by norm_num
    rw [← hlhs, ← hexp]
    calc
      (∏ j : Fin (k + 1), (c j : ℝ)) ^ (1 - (1 : ℝ) / 12)
          ≤ C * (radical (∏ j : Fin (k + 1), a j * b j * c j) : ℝ) := hmain
      _ ≤ C * ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hrhs.trans hrhs2) hC_pos.le
      _ = C * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2 := by ring
  -- Minoration du membre de gauche : `((p^α)^(1/5) * rad(d)^(3/4)) * (p^(2 + α/2) * rad(d)^2) ≤ LHS`
  have hLHS_ge :
      (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4)) *
          ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) ≤
        ((P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) := by
    have hα_r : (5 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα5
    have hp_part : ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) ≤
        ((P.p : ℝ) ^ (P.α + 1)) ^ ((11 : ℝ) / 12) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (P.p : ℝ) P.α, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_add hp_pos, ← Real.rpow_natCast (P.p : ℝ) (P.α + 1), ← Real.rpow_mul hp_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
      push_cast; linarith
    have hrad_part : (radical P.index : ℝ) ^ ((3 : ℝ) / 4) * (radical P.index : ℝ) ^ 2 ≤
        ((B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) := by
      rw [Real.mul_rpow hBd_pos.le (sq_nonneg _), ← Real.rpow_natCast (radical P.index : ℝ) 2,
        ← Real.rpow_mul hrad_pos.le, ← Real.rpow_add hrad_pos]
      have h1 : (radical P.index : ℝ) ^ ((11 : ℝ) / 12) ≤ (B_d : ℝ) ^ ((11 : ℝ) / 12) :=
        Real.rpow_le_rpow hrad_pos.le hBd_ge_rad (by norm_num)
      calc
        (radical P.index : ℝ) ^ ((3 : ℝ) / 4 + ((2 : ℕ) : ℝ))
            = (radical P.index : ℝ) ^ ((11 : ℝ) / 12) *
                (radical P.index : ℝ) ^ (((2 : ℕ) : ℝ) * ((11 : ℝ) / 12)) := by
                  rw [← Real.rpow_add hrad_pos]; congr 1; push_cast; ring
        _ ≤ (B_d : ℝ) ^ ((11 : ℝ) / 12) *
              (radical P.index : ℝ) ^ (((2 : ℕ) : ℝ) * ((11 : ℝ) / 12)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hrad_pos.le _)
    calc
      (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4)) *
            ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2)
          = (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (P.p : ℝ) ^ (2 + (P.α : ℝ) / 2)) *
              ((radical P.index : ℝ) ^ ((3 : ℝ) / 4) * (radical P.index : ℝ) ^ 2) := by ring
      _ ≤ ((P.p : ℝ) ^ (P.α + 1)) ^ ((11 : ℝ) / 12) *
            ((B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) :=
          mul_le_mul hp_part hrad_part (by positivity) (by positivity)
      _ = ((P.p : ℝ) ^ (P.α + 1) * ((B_d : ℝ) * (radical P.index : ℝ) ^ 2)) ^ ((11 : ℝ) / 12) :=
          (Real.mul_rpow (pow_nonneg hp_pos.le _) (mul_nonneg hBd_pos.le (sq_nonneg _))).symm
      _ = ((P.p : ℝ) ^ (P.α + 1) * (B_d : ℝ) * (radical P.index : ℝ) ^ 2) ^ ((11 : ℝ) / 12) := by
          ring_nf
  have hprod_le_C :
      ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤ C := by
    have hmul :
        (((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4)) *
            ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) ≤
          C * ((P.p : ℝ) ^ (2 + (P.α : ℝ) / 2) * (radical P.index : ℝ) ^ 2) := by
      have := hLHS_ge.trans hpivot
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  set M : ℝ := max C 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right C 1
  have hCM : C ≤ M := le_max_left C 1
  have hpα_ge1 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_pow P.α P.p P.hp_prime.pos)
  have hpα_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ M ^ 5 := by
    have hrad_34 : (1 : ℝ) ≤ (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow hrad_ge1 (by norm_num)
    have h1 : ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) ≤ M := by
      have h1' : ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) ≤
          ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
        le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hrad_34
      exact (h1'.trans hprod_le_C).trans hCM
    have h5 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h1 5
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 5) * ((5 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h5
    exact h5
  have hrad_le_M2 : (radical P.index : ℝ) ≤ M ^ 2 := by
    have hpα_15 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.one_le_rpow hpα_ge1 (by norm_num)
    have h1 : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) ≤ M := by
      have hhalf : (radical P.index : ℝ) ^ ((1 : ℝ) / 2) ≤ (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hrad_ge1 (by norm_num)
      have h2 : (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤
          ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hrad_pos.le _) hpα_15
      exact ((hhalf.trans h2).trans hprod_le_C).trans hCM
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hrad_pos.le _) h1 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrad_pos.le,
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    exact hsq
  have hn_lt : n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈M ^ 5⌉₊ + 1))) := by
    have hω_eq : omega P.index = k := by
      unfold omega
      rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
    have hpα_nat : P.p ^ P.α < ⌈M ^ 5⌉₊ + 1 := rpow_to_nat_lt_jrt hpα_le
    exact ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2
      k (⌈M ^ 5⌉₊ + 1) hω_eq.le hpα_nat).2
  exact ⟨hprod_le_C, hpα_le, hrad_le_M2, hn_lt⟩

/-- **[Bloc 1 — Thm 3 : Enveloppe uniforme sur tout `5 ≤ P.α ∧ ω(d) ≤ K_d` (`JointRadicalBoundStmt` seul)]** :
Pour tout plafond `K_d : ℕ`, il existe une famille de polynômes non nuls `Poly k ∈ ℚ[X₀,…,X_k]`
et une unique borne `B_J : ℕ` majorant **100 % des nombres parfaits impairs à `5 ≤ P.α` et
`omega P.index ≤ K_d`** (y compris Verrou B et `hResC_alpha_ge5_tight` !), hors `Poly k = 0`. -/
theorem lock_c_alpha_ge_five_bounded_omega_d_bound (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ) (B_J : ℕ),
      (∀ k, Poly k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
        5 ≤ P.α → k ≤ K_d →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let z : Fin (k + 1) → ℚ :=
          Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))
        MvPolynomial.aeval z (Poly k) ≠ 0 →
        n < B_J := by
  classical
  let Poly : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ :=
    fun k ↦ (lock_c_alpha_ge_five_d_joint_radical_bound hJ k).choose
  let C : ℕ → ℝ := fun k ↦ (lock_c_alpha_ge_five_d_joint_radical_bound hJ k).choose_spec.choose
  have hspec : ∀ k, Poly k ≠ 0 ∧ 0 < C k ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ),
        5 ≤ P.α → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1)))) (Poly k) ≠ 0 →
        ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 : ℝ) / 5) * (radical P.index : ℝ) ^ ((3 : ℝ) / 4) ≤ C k ∧
        ((P.p ^ P.α : ℕ) : ℝ) ≤ (max (C k) 1) ^ 5 ∧
        (radical P.index : ℝ) ≤ (max (C k) 1) ^ 2 ∧
        n < 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈(max (C k) 1) ^ 5⌉₊ + 1))) :=
    fun k ↦ (lock_c_alpha_ge_five_d_joint_radical_bound hJ k).choose_spec.choose_spec
  let fB : ℕ → ℕ := fun k ↦ 2 ^ (4 ^ (1 + k + Nat.log 9 (⌈(max (C k) 1) ^ 5⌉₊ + 1)))
  set B_J : ℕ := (Finset.range (K_d + 1)).sup fB
  refine ⟨Poly, B_J, fun k ↦ (hspec k).1, fun n hodd hperf P k q hα5 hk hq_inj hq_img hne ↦ ?_⟩
  have hlt := ((hspec k).2.2 n hodd hperf P q hα5 hq_inj hq_img hne).2.2.2
  have hmem : k ∈ Finset.range (K_d + 1) := Finset.mem_range.mpr (by omega)
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fB) hmem)

/-! ### Bloc 2 — Percée 3B : Couplage `T12.3 + LockCJointRadical` (tout `k ≥ 2`, tout `5 ≤ e₀`, tout `g`) -/

/-- **[Bloc 2 — Thm 4 : Percée 3B (`T12.3 + JointRadicalBound`, tout `k`, tout `5 ≤ e₀`, tout `q₀`, tout `g`)]** :
À `ε = η = 1 / 48`, pour tout `k : ℕ`, il existe **UN SEUL** polynôme `Poly ≠ 0` (`Fin k`, indépendant
de `e₀` et de `g`) et des bornes `M ≥ 1`, `B_fin : ℕ` tels que pour tout nombre parfait impair à
`P.α = 1`, `ω(d) = k`, **tout** `i₀ : Fin k` avec `P.p ∣ σ 1 (q_{i₀} ^ (2 e_{i₀}))`, **`5 ≤ e_{i₀}`**
et **tout `g ≥ 1`**, hors de `Poly = 0` :
- `(q_{i₀} : ℝ) ^ (2 e_{i₀} + 1) < M ^ 270`, `(q_{i₀} : ℝ) < M ^ 25`, `(B : ℝ) < M ^ 35` ;
- `(radical P.index : ℝ) < M ^ 60` et `n < B_fin`. -/
theorem lock_c_any_k_e0_ge_five_effective_abc_and_joint_radical
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        5 ≤ e i₀ →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (q i₀ : ℝ) ^ (2 * e i₀ + 1) < M ^ 270 ∧
        (q i₀ : ℝ) < M ^ 25 ∧
        (B : ℝ) < M ^ 35 ∧
        (radical P.index : ℝ) < M ^ 60 ∧
        n < B_fin := by
  set ε : ℝ := 1 / 48
  have hε : 0 < ε := by norm_num
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hExp⟩ := lock_c_d_joint_radical_exponent_bound hJ k hε
  set M : ℝ := max (max (K ε) (2 * C)) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < M := by linarith
  have hKM : K ε ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2CM : 2 * C ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_jrt K hABC (⌈M ^ 60⌉₊)
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he5 hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrt P (hq_mem i)).2
  have hq₀_m : q i₀ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_jrt P (hq_mem i₀)).1
  have hq₀_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_p i₀).one_le
  have hq₀_pos : (0 : ℝ) < (q i₀ : ℝ) := by linarith
  have hB_pos_nat : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos_nat
  have hprod_q : ∏ i : Fin k, q i = radical P.index := (lock_c_d_joint_radical_le P q hq_inj hq_img).2
  set R' : ℕ := radical P.index / q i₀
  have hq0_dvd_rad : q i₀ ∣ radical P.index := by
    unfold radical; exact Finset.dvd_prod_of_mem (fun x ↦ x) (hq_mem i₀)
  have hR'_eq : R' = ∏ j ∈ Finset.univ.erase i₀, q j := by
    have hsplit : radical P.index = q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j := by
      rw [← hprod_q]; exact (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
    exact Nat.eq_of_mul_eq_mul_left (hq_p i₀).pos (by
      rw [Nat.mul_div_cancel' hq0_dvd_rad, hsplit])
  have hR'_le_B : R' ≤ B := by
    rw [hR'_eq]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have := he_pos j
    calc
      q j = (q j) ^ 1 := (pow_one _).symm
      _ ≤ (q j) ^ (2 * e j - 1) := Nat.pow_le_pow_right (hq_p j).pos (by omega)
  have hR'_rle_B : (R' : ℝ) ≤ (B : ℝ) := by exact_mod_cast hR'_le_B
  -- Étape 1 : `T12.3` universel à `ε = 1 / 48`
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 (q i₀) hq₀_m hp_dvd ε hε
  dsimp only at hu
  have hK3_le : K ε ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (hABC ε hε).1.le hKM 3
  have hR'_rpow : (R' : ℝ) ^ (3 + 3 * ε) ≤ (B : ℝ) ^ (3 + 3 * ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hR'_rle_B (by positivity)
  have hu1 : (q i₀ : ℝ) ^ (4 * e i₀ + 2) <
      M ^ 3 * (B : ℝ) ^ (3 + 3 * ε) *
        (q i₀ : ℝ) ^ (((2 * e i₀ + 7 : ℕ) : ℝ) + ((4 * e i₀ + 8 : ℕ) : ℝ) * ε) :=
    lt_of_lt_of_le hu (mul_le_mul_of_nonneg_right
      (mul_le_mul hK3_le hR'_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
      (Real.rpow_nonneg hq₀_pos.le _))
  -- Division par `q₀ ^ ((2 e₀ + 7) + (4 e₀ + 8) ε)`
  set α_exp : ℝ := ((4 * e i₀ + 2 : ℕ) : ℝ) - (((2 * e i₀ + 7 : ℕ) : ℝ) + ((4 * e i₀ + 8 : ℕ) : ℝ) * ε)
  have hu2 : (q i₀ : ℝ) ^ α_exp < M ^ 3 * (B : ℝ) ^ (3 + 3 * ε) := by
    have hsplit : (q i₀ : ℝ) ^ (4 * e i₀ + 2) =
        (q i₀ : ℝ) ^ α_exp *
          (q i₀ : ℝ) ^ (((2 * e i₀ + 7 : ℕ) : ℝ) + ((4 * e i₀ + 8 : ℕ) : ℝ) * ε) := by
      rw [← Real.rpow_add hq₀_pos, ← Real.rpow_natCast (q i₀ : ℝ) (4 * e i₀ + 2)]
      congr 1; dsimp only [α_exp]; ring
    rw [hsplit] at hu1
    exact lt_of_mul_lt_mul_right hu1 (Real.rpow_pos_of_pos hq₀_pos _).le
  -- Étape 2 : `LockCJointRadical` à `η = 1 / 48`
  have helim := lock_c_d_joint_radical_eliminating_p P q hq_mem i₀ hε hC_pos hp_dvd
    (hExp n P q hq_inj hq_img hne)
  have helim_M : (B : ℝ) ^ (1 - 3 * ε) ≤
      M * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * ε) :=
    helim.trans (mul_le_mul_of_nonneg_right h2CM (Real.rpow_nonneg hq₀_pos.le _))
  -- Étape 3 : élévation de `hu2` à la puissance `1 - 3 * ε = 15 / 16 > 0` et substitution de `helim_M`
  have h1m3 : (0 : ℝ) < 1 - 3 * ε := by dsimp only [ε]; norm_num
  have h3p3 : (0 : ℝ) < 3 + 3 * ε := by dsimp only [ε]; norm_num
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hu2 h1m3
  rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
    ← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hB_pos.le,
    mul_comm (3 + 3 * ε) (1 - 3 * ε), Real.rpow_mul hB_pos.le] at hpow
  have hB_sub := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) helim_M h3p3.le
  rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hq₀_pos.le _), ← Real.rpow_mul hq₀_pos.le] at hB_sub
  have hcomb : (q i₀ : ℝ) ^ (α_exp * (1 - 3 * ε)) <
      M ^ (((3 : ℕ) : ℝ) * (1 - 3 * ε) + (3 + 3 * ε)) *
        (q i₀ : ℝ) ^ ((1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * ε) * (3 + 3 * ε)) := by
    have h1 := lt_of_lt_of_le hpow (mul_le_mul_of_nonneg_left hB_sub (by positivity))
    rw [← mul_assoc, ← Real.rpow_add hM_pos] at h1
    exact h1
  -- Marge exacte : `((2 e₀ + 1) / 30) + RHS_q ≤ α_exp * (1 - 3 ε)` pour `5 ≤ e₀`
  have hnet_ge : ((2 * e i₀ + 1 : ℕ) : ℝ) / 30 +
      (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * ε) * (3 + 3 * ε) ≤ α_exp * (1 - 3 * ε) := by
    have he5_r : (5 : ℝ) ≤ (e i₀ : ℝ) := by exact_mod_cast he5
    dsimp only [α_exp, ε]
    push_cast
    linarith
  have hM_exp : M ^ (((3 : ℕ) : ℝ) * (1 - 3 * ε) + (3 + 3 * ε)) ≤ M ^ 9 := by
    rw [← Real.rpow_natCast M 9]
    refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
    dsimp only [ε]; push_cast; norm_num
  have hq_marg : (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) / 30) < M ^ 9 := by
    have hL : (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) / 30) *
          (q i₀ : ℝ) ^ ((1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * ε) * (3 + 3 * ε)) ≤
        (q i₀ : ℝ) ^ (α_exp * (1 - 3 * ε)) := by
      rw [← Real.rpow_add hq₀_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hnet_ge
    have hR := lt_of_lt_of_le (lt_of_le_of_lt hL hcomb)
      (mul_le_mul_of_nonneg_right hM_exp (Real.rpow_nonneg hq₀_pos.le _))
    exact lt_of_mul_lt_mul_right hR (Real.rpow_pos_of_pos hq₀_pos _).le
  -- Déductions propres : `q₀^(2e₀+1) < M^270`, `q₀ < M^25`, `B < M^35`, `rad(d) < M^60`
  have hq_pow_lt : (q i₀ : ℝ) ^ (2 * e i₀ + 1) < M ^ 270 := by
    have h30 := pow_lt_pow_left₀ hq_marg (Real.rpow_nonneg hq₀_pos.le _) (by decide : 30 ≠ 0)
    rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul hq₀_pos.le,
      show (((2 * e i₀ + 1 : ℕ) : ℝ) / 30) * ((30 : ℕ) : ℝ) = ((2 * e i₀ + 1 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_natCast, ← pow_mul] at h30
    exact h30
  have hq₀_lt : (q i₀ : ℝ) < M ^ 25 := by
    have he5' : 5 ≤ e i₀ := he5
    have h11 : (q i₀ : ℝ) ^ 11 ≤ (q i₀ : ℝ) ^ (2 * e i₀ + 1) :=
      pow_le_pow_right₀ hq₀_ge1 (by omega)
    have hlt11 : (q i₀ : ℝ) ^ 11 < M ^ 275 :=
      lt_of_lt_of_le (lt_of_le_of_lt h11 hq_pow_lt) (pow_le_pow_right₀ hM1 (by decide : 270 ≤ 275))
    have h275 : M ^ 275 = (M ^ 25) ^ 11 := by ring
    rw [h275] at hlt11
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge 11) hlt11
  have hB_lt : (B : ℝ) < M ^ 35 := by
    have hq_eps : (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * ε) < M ^ 6 := by
      have h1 := Real.rpow_lt_rpow (pow_nonneg hq₀_pos.le _) hq_pow_lt hε
      rw [← Real.rpow_natCast (q i₀ : ℝ) (2 * e i₀ + 1), ← Real.rpow_mul hq₀_pos.le,
        ← Real.rpow_natCast M 270, ← Real.rpow_mul hM_pos.le] at h1
      refine lt_of_lt_of_le h1 ?_
      rw [← Real.rpow_natCast M 6]
      refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
      dsimp only [ε]; push_cast; norm_num
    have hB15 : (B : ℝ) ^ (1 - 3 * ε) < M ^ 32 := by
      have hsplit_q : (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * ε) =
          (q i₀ : ℝ) * (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * ε) := by
        rw [Real.rpow_add hq₀_pos, Real.rpow_one]
      rw [hsplit_q] at helim_M
      have hmul : M * ((q i₀ : ℝ) * (q i₀ : ℝ) ^ (((2 * e i₀ + 1 : ℕ) : ℝ) * ε)) <
          M * (M ^ 25 * M ^ 6) :=
        mul_lt_mul_of_pos_left (mul_lt_mul'' hq₀_lt hq_eps hq₀_pos.le (by positivity)) hM_pos
      have hM32 : M * (M ^ 25 * M ^ 6) = M ^ 32 := by ring
      rw [hM32] at hmul
      exact lt_of_le_of_lt helim_M hmul
    have hinv := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) hB15 (inv_pos.mpr h1m3)
    rw [← Real.rpow_mul hB_pos.le, mul_inv_cancel₀ h1m3.ne', Real.rpow_one,
      ← Real.rpow_natCast M 32, ← Real.rpow_mul hM_pos.le] at hinv
    refine lt_of_lt_of_le hinv ?_
    rw [← Real.rpow_natCast M 35]
    refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
    dsimp only [ε]; push_cast; norm_num
  have hrad_lt : (radical P.index : ℝ) < M ^ 60 := by
    have hrad_nat : radical P.index ≤ q i₀ * B := by
      rw [← Nat.mul_div_cancel' hq0_dvd_rad]
      exact Nat.mul_le_mul_left _ hR'_le_B
    have hrad_r : (radical P.index : ℝ) ≤ (q i₀ : ℝ) * (B : ℝ) := by exact_mod_cast hrad_nat
    have hmul : (q i₀ : ℝ) * (B : ℝ) < M ^ 25 * M ^ 35 :=
      mul_lt_mul'' hq₀_lt hB_lt hq₀_pos.le hB_pos.le
    have h60 : M ^ 25 * M ^ 35 = M ^ 60 := by ring
    rw [h60] at hmul
    exact lt_of_le_of_lt hrad_r hmul
  have hn_lt : n < B_fin := by
    have hrad_le_ceil : radical P.index ≤ ⌈M ^ 60⌉₊ :=
      Nat.cast_le.mp (hrad_lt.le.trans (Nat.le_ceil _))
    exact hB_fin n hodd hperf P hrad_le_ceil
  exact ⟨hq_pow_lt, hq₀_lt, hB_lt, hrad_lt, hn_lt⟩

/-- **[Bloc 2 — Thm 5 : Extensions 3B aux petits exposants (`e₀ = 4` si `∀ j ≠ i₀, 2 ≤ e_j` ; `e₀ = 3` si `∀ j ≠ i₀, 3 ≤ e_j`)]** :
Couplage `T12.3 + JointRadicalBound` pour tout `k : ℕ`, tout `q₀` et tout `g ≥ 1` :
1. `e₀ = 4 ∧ (∀ j ≠ i₀, 2 ≤ e_j)` à `ε = η = 1 / 24` (marge `61 / 192`) :
   `q₀ < M₂₄ ^ 12`, `B < M₂₄ ^ 20`, `radical P.index < M₂₄ ^ 32` ;
2. `e₀ = 3 ∧ (∀ j ≠ i₀, 3 ≤ e_j)` à `ε = η = 1 / 96` (marge `1789 / 15360`) :
   `q₀ < M₉₆ ^ 31`, `B < M₉₆ ^ 36`, `radical P.index < M₉₆ ^ 67`. -/
theorem lock_c_any_k_e0_four_all_ej_ge_two_and_e0_three_all_ej_ge_three
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) :
    (∃ (Poly₄ : MvPolynomial (Fin k) ℚ) (M₂₄ : ℝ), Poly₄ ≠ 0 ∧ 1 ≤ M₂₄ ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        e i₀ = 4 → (∀ j : Fin k, j ≠ i₀ → 2 ≤ e j) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly₄ ≠ 0 →
        (q i₀ : ℝ) < M₂₄ ^ 12 ∧ (B : ℝ) < M₂₄ ^ 20 ∧ (radical P.index : ℝ) < M₂₄ ^ 32) ∧
    (∃ (Poly₃ : MvPolynomial (Fin k) ℚ) (M₉₆ : ℝ), Poly₃ ≠ 0 ∧ 1 ≤ M₉₆ ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        e i₀ = 3 → (∀ j : Fin k, j ≠ i₀ → 3 ≤ e j) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly₃ ≠ 0 →
        (q i₀ : ℝ) < M₉₆ ^ 31 ∧ (B : ℝ) < M₉₆ ^ 36 ∧ (radical P.index : ℝ) < M₉₆ ^ 67) := by
  constructor
  · -- Partie 1 : `e₀ = 4`, `∀ j ≠ i₀, 2 ≤ e j`, `ε = η = 1 / 24`
    set ε : ℝ := 1 / 24
    have hε : 0 < ε := by norm_num
    obtain ⟨Poly, C, hPoly_ne, hC_pos, hExp⟩ := lock_c_d_joint_radical_exponent_bound hJ k hε
    set M : ℝ := max (max (K ε) (2 * C)) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hM_pos : (0 : ℝ) < M := by linarith
    have hKM : K ε ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2CM : 2 * C ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨Poly, M, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he4 hej2 hne ↦ ?_⟩
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
    have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
      rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
    have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
    have hq₀_m : q i₀ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_jrt P (hq_mem i₀)).1
    have hq₀_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_p i₀).one_le
    have hq₀_pos : (0 : ℝ) < (q i₀ : ℝ) := by linarith
    have hB_pos_nat : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos_nat
    have hprod_q : ∏ i : Fin k, q i = radical P.index := (lock_c_d_joint_radical_le P q hq_inj hq_img).2
    set R' : ℕ := radical P.index / q i₀
    have hq0_dvd_rad : q i₀ ∣ radical P.index := by
      unfold radical; exact Finset.dvd_prod_of_mem (fun x ↦ x) (hq_mem i₀)
    have hR'_eq : R' = ∏ j ∈ Finset.univ.erase i₀, q j := by
      have hsplit : radical P.index = q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j := by
        rw [← hprod_q]; exact (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
      exact Nat.eq_of_mul_eq_mul_left (hq_p i₀).pos (by
        rw [Nat.mul_div_cancel' hq0_dvd_rad, hsplit])
    have hR'3_le_B : R' ^ 3 ≤ B := by
      rw [hR'_eq, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have h2 : 2 ≤ e j := hej2 j (Finset.ne_of_mem_erase hj)
      exact Nat.pow_le_pow_right (hq_p j).pos (by omega)
    have hR'_le_B : R' ≤ B := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) R') hR'3_le_B
    have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 (q i₀) hq₀_m hp_dvd ε hε
    dsimp only at hu
    have he4' : P.m.factorization (q i₀) = 4 := he4
    rw [he4'] at hu
    have hR'_pow : (R' : ℝ) ^ (3 + 3 * ε) ≤ (B : ℝ) ^ (1 + ε) := by
      have h3 : (R' : ℝ) ^ (3 + 3 * ε) = ((R' ^ 3 : ℕ) : ℝ) ^ (1 + ε) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (R' : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      rw [h3]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hR'3_le_B) (by positivity)
    have hu1 : (q i₀ : ℝ) ^ (18 : ℕ) <
        M ^ 3 * (B : ℝ) ^ (1 + ε) * (q i₀ : ℝ) ^ (16 : ℝ) := by
      have hK3 : K ε ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (hABC ε hε).1.le hKM 3
      have hexp16 : ((2 * 4 + 7 : ℕ) : ℝ) + ((4 * 4 + 8 : ℕ) : ℝ) * ε = 16 := by
        dsimp only [ε]; push_cast; norm_num
      rw [hexp16] at hu
      exact lt_of_lt_of_le hu (mul_le_mul_of_nonneg_right
        (mul_le_mul hK3 hR'_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        (Real.rpow_nonneg hq₀_pos.le _))
    have hu2 : (q i₀ : ℝ) ^ (2 : ℝ) < M ^ 3 * (B : ℝ) ^ (1 + ε) := by
      have hsp : (q i₀ : ℝ) ^ (18 : ℕ) = (q i₀ : ℝ) ^ (2 : ℝ) * (q i₀ : ℝ) ^ (16 : ℝ) := by
        rw [← Real.rpow_add hq₀_pos, ← Real.rpow_natCast (q i₀ : ℝ) 18]; norm_num
      rw [hsp] at hu1
      exact lt_of_mul_lt_mul_right hu1 (Real.rpow_pos_of_pos hq₀_pos _).le
    have helim := lock_c_d_joint_radical_eliminating_p P q hq_mem i₀ hε hC_pos hp_dvd
      (hExp n P q hq_inj hq_img hne)
    dsimp only at helim
    have helim_M : (B : ℝ) ^ ((7 : ℝ) / 8) ≤ M * (q i₀ : ℝ) ^ ((11 : ℝ) / 8) := by
      have h1 : 1 - 3 * ε = 7 / 8 := by dsimp only [ε]; norm_num
      have h2 : 1 + ((2 * P.m.factorization (q i₀) + 1 : ℕ) : ℝ) * ε = 11 / 8 := by
        rw [he4']; dsimp only [ε]; push_cast; norm_num
      rw [h1, h2] at helim
      exact helim.trans (mul_le_mul_of_nonneg_right h2CM (Real.rpow_nonneg hq₀_pos.le _))
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hu2 (by norm_num : (0 : ℝ) < 7 / 8)
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hB_pos.le,
      mul_comm (1 + ε) (7 / 8 : ℝ), Real.rpow_mul hB_pos.le] at hpow
    have hB_sub := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) helim_M (by positivity : (0 : ℝ) ≤ 1 + ε)
    rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hq₀_pos.le _), ← Real.rpow_mul hq₀_pos.le] at hB_sub
    have hcomb := lt_of_lt_of_le hpow (mul_le_mul_of_nonneg_left hB_sub (by positivity))
    rw [← mul_assoc, ← Real.rpow_add hM_pos] at hcomb
    have hq_marg : (q i₀ : ℝ) ^ ((61 : ℝ) / 192) < M ^ ((11 : ℝ) / 3) := by
      have hL : (q i₀ : ℝ) ^ ((2 : ℝ) * (7 / 8)) =
          (q i₀ : ℝ) ^ ((61 : ℝ) / 192) * (q i₀ : ℝ) ^ (((11 : ℝ) / 8) * (1 + ε)) := by
        rw [← Real.rpow_add hq₀_pos]; congr 1; dsimp only [ε]; norm_num
      have hM_eq : ((3 : ℕ) : ℝ) * (7 / 8 : ℝ) + (1 + ε) = 11 / 3 := by
        dsimp only [ε]; push_cast; norm_num
      rw [hL, hM_eq] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hq₀_pos _).le
    have hq₀_lt : (q i₀ : ℝ) < M ^ 12 := by
      have hinv := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq_marg
        (by norm_num : (0 : ℝ) < 192 / 61)
      rw [← Real.rpow_mul hq₀_pos.le, show ((61 : ℝ) / 192) * (192 / 61) = 1 by norm_num,
        Real.rpow_one, ← Real.rpow_mul hM_pos.le] at hinv
      refine lt_of_lt_of_le hinv ?_
      rw [← Real.rpow_natCast M 12]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hB_lt : (B : ℝ) < M ^ 20 := by
      have h1 : (q i₀ : ℝ) ^ ((11 : ℝ) / 8) < M ^ ((33 : ℝ) / 2) := by
        have := Real.rpow_lt_rpow hq₀_pos.le hq₀_lt (by norm_num : (0 : ℝ) < 11 / 8)
        rw [← Real.rpow_natCast M 12, ← Real.rpow_mul hM_pos.le] at this
        simpa only [show ((12 : ℕ) : ℝ) * (11 / 8 : ℝ) = 33 / 2 by norm_num] using this
      have hB78 : (B : ℝ) ^ ((7 : ℝ) / 8) < M ^ ((35 : ℝ) / 2) := by
        have hmul := lt_of_le_of_lt helim_M (mul_lt_mul_of_pos_left h1 hM_pos)
        have h35 : M * M ^ ((33 : ℝ) / 2) = M ^ ((35 : ℝ) / 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one M]
          rw [← Real.rpow_add hM_pos]; norm_num
        rwa [h35] at hmul
      have hinv := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) hB78
        (by norm_num : (0 : ℝ) < 8 / 7)
      rw [← Real.rpow_mul hB_pos.le, show ((7 : ℝ) / 8) * (8 / 7) = 1 by norm_num,
        Real.rpow_one, ← Real.rpow_mul hM_pos.le,
        show ((35 : ℝ) / 2) * (8 / 7) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hinv
      exact hinv
    have hrad_lt : (radical P.index : ℝ) < M ^ 32 := by
      have hrad_nat : radical P.index ≤ q i₀ * B := by
        rw [← Nat.mul_div_cancel' hq0_dvd_rad]
        exact Nat.mul_le_mul_left _ hR'_le_B
      have hmul : (q i₀ : ℝ) * (B : ℝ) < M ^ 12 * M ^ 20 :=
        mul_lt_mul'' hq₀_lt hB_lt hq₀_pos.le hB_pos.le
      have h32 : M ^ 12 * M ^ 20 = M ^ 32 := by ring
      rw [h32] at hmul
      exact lt_of_le_of_lt (by exact_mod_cast hrad_nat) hmul
    exact ⟨hq₀_lt, hB_lt, hrad_lt⟩
  · -- Partie 2 : `e₀ = 3`, `∀ j ≠ i₀, 3 ≤ e j`, `ε = η = 1 / 96`
    set ε : ℝ := 1 / 96
    have hε : 0 < ε := by norm_num
    obtain ⟨Poly, C, hPoly_ne, hC_pos, hExp⟩ := lock_c_d_joint_radical_exponent_bound hJ k hε
    set M : ℝ := max (max (K ε) (2 * C)) 1
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have hM_pos : (0 : ℝ) < M := by linarith
    have hKM : K ε ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2CM : 2 * C ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨Poly, M, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he3 hej3 hne ↦ ?_⟩
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
    have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
      rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
    have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
    have hq₀_m : q i₀ ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_jrt P (hq_mem i₀)).1
    have hq₀_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_p i₀).one_le
    have hq₀_pos : (0 : ℝ) < (q i₀ : ℝ) := by linarith
    have hB_pos_nat : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_p j).pos _
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos_nat
    have hprod_q : ∏ i : Fin k, q i = radical P.index := (lock_c_d_joint_radical_le P q hq_inj hq_img).2
    set R' : ℕ := radical P.index / q i₀
    have hq0_dvd_rad : q i₀ ∣ radical P.index := by
      unfold radical; exact Finset.dvd_prod_of_mem (fun x ↦ x) (hq_mem i₀)
    have hR'_eq : R' = ∏ j ∈ Finset.univ.erase i₀, q j := by
      have hsplit : radical P.index = q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j := by
        rw [← hprod_q]; exact (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
      exact Nat.eq_of_mul_eq_mul_left (hq_p i₀).pos (by
        rw [Nat.mul_div_cancel' hq0_dvd_rad, hsplit])
    have hR'5_le_B : R' ^ 5 ≤ B := by
      rw [hR'_eq, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have h3 : 3 ≤ e j := hej3 j (Finset.ne_of_mem_erase hj)
      exact Nat.pow_le_pow_right (hq_p j).pos (by omega)
    have hR'_le_B : R' ≤ B := le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) R') hR'5_le_B
    have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 (q i₀) hq₀_m hp_dvd ε hε
    dsimp only at hu
    have he3' : P.m.factorization (q i₀) = 3 := he3
    rw [he3'] at hu
    have hR'_pow : (R' : ℝ) ^ (3 + 3 * ε) ≤ (B : ℝ) ^ ((97 : ℝ) / 160) := by
      have h5 : (R' : ℝ) ^ (3 + 3 * ε) = ((R' ^ 5 : ℕ) : ℝ) ^ ((97 : ℝ) / 160) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (R' : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; dsimp only [ε]; push_cast; norm_num
      rw [h5]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hR'5_le_B) (by norm_num)
    have hu1 : (q i₀ : ℝ) ^ (14 : ℕ) <
        M ^ 3 * (B : ℝ) ^ ((97 : ℝ) / 160) * (q i₀ : ℝ) ^ ((317 : ℝ) / 24) := by
      have hK3 : K ε ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (hABC ε hε).1.le hKM 3
      have hexp : ((2 * 3 + 7 : ℕ) : ℝ) + ((4 * 3 + 8 : ℕ) : ℝ) * ε = 317 / 24 := by
        dsimp only [ε]; push_cast; norm_num
      rw [hexp] at hu
      exact lt_of_lt_of_le hu (mul_le_mul_of_nonneg_right
        (mul_le_mul hK3 hR'_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        (Real.rpow_nonneg hq₀_pos.le _))
    have hu2 : (q i₀ : ℝ) ^ ((19 : ℝ) / 24) < M ^ 3 * (B : ℝ) ^ ((97 : ℝ) / 160) := by
      have hsp : (q i₀ : ℝ) ^ (14 : ℕ) = (q i₀ : ℝ) ^ ((19 : ℝ) / 24) * (q i₀ : ℝ) ^ ((317 : ℝ) / 24) := by
        rw [← Real.rpow_add hq₀_pos, ← Real.rpow_natCast (q i₀ : ℝ) 14]; norm_num
      rw [hsp] at hu1
      exact lt_of_mul_lt_mul_right hu1 (Real.rpow_pos_of_pos hq₀_pos _).le
    have helim := lock_c_d_joint_radical_eliminating_p P q hq_mem i₀ hε hC_pos hp_dvd
      (hExp n P q hq_inj hq_img hne)
    dsimp only at helim
    have helim_M : (B : ℝ) ^ ((31 : ℝ) / 32) ≤ M * (q i₀ : ℝ) ^ ((103 : ℝ) / 96) := by
      have h1 : 1 - 3 * ε = 31 / 32 := by dsimp only [ε]; norm_num
      have h2 : 1 + ((2 * P.m.factorization (q i₀) + 1 : ℕ) : ℝ) * ε = 103 / 96 := by
        rw [he3']; dsimp only [ε]; push_cast; norm_num
      rw [h1, h2] at helim
      exact helim.trans (mul_le_mul_of_nonneg_right h2CM (Real.rpow_nonneg hq₀_pos.le _))
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hu2 (by norm_num : (0 : ℝ) < 31 / 32)
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hB_pos.le,
      mul_comm ((97 : ℝ) / 160) (31 / 32 : ℝ), Real.rpow_mul hB_pos.le] at hpow
    have hB_sub := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) helim_M (by norm_num : (0 : ℝ) ≤ 97 / 160)
    rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hq₀_pos.le _), ← Real.rpow_mul hq₀_pos.le] at hB_sub
    have hcomb := lt_of_lt_of_le hpow (mul_le_mul_of_nonneg_left hB_sub (by positivity))
    rw [← mul_assoc, ← Real.rpow_add hM_pos] at hcomb
    have hq_marg : (q i₀ : ℝ) ^ ((1789 : ℝ) / 15360) < M ^ ((281 : ℝ) / 80) := by
      have hL : (q i₀ : ℝ) ^ (((19 : ℝ) / 24) * (31 / 32)) =
          (q i₀ : ℝ) ^ ((1789 : ℝ) / 15360) * (q i₀ : ℝ) ^ (((103 : ℝ) / 96) * (97 / 160)) := by
        rw [← Real.rpow_add hq₀_pos]; norm_num
      have hM_eq : ((3 : ℕ) : ℝ) * (31 / 32 : ℝ) + 97 / 160 = 281 / 80 := by push_cast; norm_num
      rw [hL, hM_eq] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hq₀_pos _).le
    have hq₀_lt : (q i₀ : ℝ) < M ^ 31 := by
      have hinv := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq_marg
        (by norm_num : (0 : ℝ) < 15360 / 1789)
      rw [← Real.rpow_mul hq₀_pos.le, show ((1789 : ℝ) / 15360) * (15360 / 1789) = 1 by norm_num,
        Real.rpow_one, ← Real.rpow_mul hM_pos.le] at hinv
      refine lt_of_lt_of_le hinv ?_
      rw [← Real.rpow_natCast M 31]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hB_lt : (B : ℝ) < M ^ 36 := by
      have h1 : (q i₀ : ℝ) ^ ((103 : ℝ) / 96) < M ^ ((3193 : ℝ) / 96) := by
        have := Real.rpow_lt_rpow hq₀_pos.le hq₀_lt (by norm_num : (0 : ℝ) < 103 / 96)
        rw [← Real.rpow_natCast M 31, ← Real.rpow_mul hM_pos.le] at this
        simpa only [show ((31 : ℕ) : ℝ) * (103 / 96 : ℝ) = 3193 / 96 by norm_num] using this
      have hB31 : (B : ℝ) ^ ((31 : ℝ) / 32) < M ^ ((3289 : ℝ) / 96) := by
        have hmul := lt_of_le_of_lt helim_M (mul_lt_mul_of_pos_left h1 hM_pos)
        have h3289 : M * M ^ ((3193 : ℝ) / 96) = M ^ ((3289 : ℝ) / 96) := by
          conv_lhs => arg 1; rw [← Real.rpow_one M]
          rw [← Real.rpow_add hM_pos]; norm_num
        rwa [h3289] at hmul
      have hinv := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) hB31
        (by norm_num : (0 : ℝ) < 32 / 31)
      rw [← Real.rpow_mul hB_pos.le, show ((31 : ℝ) / 32) * (32 / 31) = 1 by norm_num,
        Real.rpow_one, ← Real.rpow_mul hM_pos.le] at hinv
      refine lt_of_lt_of_le hinv ?_
      rw [← Real.rpow_natCast M 36]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hrad_lt : (radical P.index : ℝ) < M ^ 67 := by
      have hrad_nat : radical P.index ≤ q i₀ * B := by
        rw [← Nat.mul_div_cancel' hq0_dvd_rad]
        exact Nat.mul_le_mul_left _ hR'_le_B
      have hmul : (q i₀ : ℝ) * (B : ℝ) < M ^ 31 * M ^ 36 :=
        mul_lt_mul'' hq₀_lt hB_lt hq₀_pos.le hB_pos.le
      have h67 : M ^ 31 * M ^ 36 = M ^ 67 := by ring
      rw [h67] at hmul
      exact lt_of_le_of_lt (by exact_mod_cast hrad_nat) hmul
    exact ⟨hq₀_lt, hB_lt, hrad_lt⟩

/-! ### Bloc 3 — Percée 3C : Fermeture 100 % de `P.α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max` hors UN SEUL `Poly ≠ 0` -/

/-- **[Bloc 3 — Thm 6 : Dichotomie sans exception pour `q₀ = q_mid`, `e₃ = 1` (`ω(d) = 3`)]** :
Pour `P.α = 1`, `P.index.primeFactors = {q₁, q₀, q₃}` (`q₁ < q₀ < q₃`), `P.p ∣ σ 1 (q₀ ^ (2 e₀))`
et `P.m.factorization q₃ = 1`, en posant `e₁ := P.m.factorization q₁` et `B := q₁ ^ (2 e₁ - 1) * q₃` :
soit on tombe dans le cas Nagell–Ljunggren (`(radical P.index : ℝ) < K (1 / 24) ^ 18`),
soit **`q₀ ^ 3 < B ^ 2`** (donc `(q₀ : ℝ) ^ ((3 : ℝ) / 2) < (B : ℝ)`), sans aucune exception
pour `e₁ = 1` ni pour `2 ≤ e₁` ! -/
theorem lock_c_omega_three_q_mid_e_max_one_excess_or_nl
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (hodd : Odd n) (_hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₁ q₀ q₃ : ℕ)
    (hq₁₀ : q₁ < q₀) (hq₀₃ : q₀ < q₃)
    (hpf_d : P.index.primeFactors = {q₁, q₀, q₃})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he₃ : P.m.factorization q₃ = 1) :
    let e₁ := P.m.factorization q₁
    let B := q₁ ^ (2 * e₁ - 1) * q₃
    (radical P.index : ℝ) < K (1 / 24) ^ 18 ∨
    (q₀ ^ 3 < B ^ 2 ∧ (q₀ : ℝ) ^ ((3 : ℝ) / 2) < (B : ℝ)) := by
  intro e₁ B
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₀_d : q₀ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hd_odd : Odd P.index := index_odd_jrt hodd P
  have hq₁_o : Odd q₁ := odd_of_dvd_odd_jrt hd_odd (Nat.dvd_of_mem_primeFactors hq₁_d)
  have hq₀_o : Odd q₀ := odd_of_dvd_odd_jrt hd_odd (Nat.dvd_of_mem_primeFactors hq₀_d)
  have hq₃_o : Odd q₃ := odd_of_dvd_odd_jrt hd_odd (Nat.dvd_of_mem_primeFactors hq₃_d)
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_o; omega
  have hq₃_ge3 : 3 ≤ q₃ := by omega
  obtain ⟨hq₁_m, he₁_pos⟩ := prime_mem_m_of_mem_index_jrt P hq₁_d
  obtain ⟨hq₃_m, _⟩ := prime_mem_m_of_mem_index_jrt P hq₃_d
  have hrad_eq : radical P.index = q₁ * q₀ * q₃ := by
    unfold radical
    rw [hpf_d, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton, mul_assoc]
  have hsq_to_rpow : q₀ ^ 3 < B ^ 2 → (q₀ : ℝ) ^ ((3 : ℝ) / 2) < (B : ℝ) := by
    intro hlt
    have hr : ((q₀ : ℝ) ^ 3) < ((B : ℝ) ^ 2) := by exact_mod_cast hlt
    have hsqrt := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg _) 3) hr (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.rpow_natCast (q₀ : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast (B : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 : ℝ) / 2 by norm_num,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hsqrt
    exact hsqrt
  -- `σ 1 (q₁ ^ (2 e₁)) ∣ P.index` et `σ 1 (q₃ ^ 2) ∣ P.index`
  have hσ₁_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    sigma_other_prime_dvd_index_jrt P hα1 hq₀ hq₁_m (by omega) hp_dvd
  have hσ₃_dvd : σ 1 (q₃ ^ 2) ∣ P.index := by
    have h := sigma_other_prime_dvd_index_jrt P hα1 hq₀ hq₃_m (by omega) hp_dvd
    rwa [he₃, mul_one] at h
  -- Auxiliaire : factorisation d'un diviseur `S ∣ P.index` premier à `q`
  have hfac_two : ∀ {S r₁ r₂ : ℕ}, 0 < S → r₁.Prime → r₂.Prime → r₁ ≠ r₂ →
      (∀ r ∈ S.primeFactors, r = r₁ ∨ r = r₂) →
      S = r₁ ^ (S.factorization r₁) * r₂ ^ (S.factorization r₂) := by
    intro S r₁ r₂ hS0 hr₁ hr₂ hne hsub
    have hprod := (Nat.prod_factorization_pow_eq_self hS0.ne').symm
    change S = ∏ r ∈ S.factorization.support, r ^ S.factorization r at hprod
    rw [Nat.support_factorization] at hprod
    have hsub' : S.primeFactors ⊆ {r₁, r₂} := fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hsub r hr
    have hbig : ∏ r ∈ S.primeFactors, r ^ S.factorization r =
        ∏ r ∈ ({r₁, r₂} : Finset ℕ), r ^ S.factorization r := by
      refine Finset.prod_subset hsub' fun r _ hr_not ↦ ?_
      have h0 : S.factorization r = 0 := by
        by_contra hne0
        exact hr_not (Nat.support_factorization S ▸ Finsupp.mem_support_iff.mpr hne0)
      rw [h0, pow_zero]
    conv_lhs =>
      rw [hprod, hbig, Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hne),
        Finset.prod_singleton]
  have hσ₁_gt1 : 1 < σ 1 (q₁ ^ (2 * e₁)) := by
    have h1 : q₁ ^ (2 * e₁) < σ 1 (q₁ ^ (2 * e₁)) := by
      rw [sigma_one_prime_pow hq₁_p, Finset.sum_range_succ]
      have hpos : 0 < ∑ i ∈ Finset.range (2 * e₁), q₁ ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos hq₁_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
      omega
    have : 1 ≤ q₁ ^ (2 * e₁) := Nat.one_le_pow _ _ hq₁_p.pos
    omega
  have hσ₁_cop : ¬ q₁ ∣ σ 1 (q₁ ^ (2 * e₁)) := by
    intro hd
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    have hq_pow : q₁ ∣ q₁ ^ (2 * e₁ + 1) := dvd_pow_self q₁ (by omega)
    have hq_mul : q₁ ∣ (q₁ - 1) * σ 1 (q₁ ^ (2 * e₁)) := dvd_mul_of_dvd_right hd _
    have hq_1 : q₁ ∣ 1 := (Nat.dvd_add_left hq_mul).mp (h1.symm ▸ hq_pow)
    exact hq₁_p.not_dvd_one hq_1
  have hσ₁_pf : ∀ r ∈ (σ 1 (q₁ ^ (2 * e₁))).primeFactors, r = q₀ ∨ r = q₃ := by
    intro r hr
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₁_dvd, (index_pos_jrt P).ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | h0 | h3
    · exact absurd hr_σ hσ₁_cop
    · exact Or.inl h0
    · exact Or.inr h3
  -- Branche 1 (`2 ≤ e₁`) : preuve directe 100 % `ℕ`, zéro exception !
  by_cases he₁2 : 2 ≤ e₁
  · right
    obtain ⟨r, hr_pf⟩ := Finset.nonempty_of_ne_empty
      (Nat.nonempty_primeFactors.mpr hσ₁_gt1).ne_empty
    have hr_ge_q₀ : q₀ ≤ r := by
      rcases hσ₁_pf r hr_pf with rfl | rfl <;> omega
    have hq₀_lt_2p : q₀ < 2 * q₁ ^ (2 * e₁) :=
      lt_of_le_of_lt (le_trans hr_ge_q₀ (Nat.le_of_dvd (sigma_prime_pow_pos_jrt hq₁_p _)
        (Nat.dvd_of_mem_primeFactors hr_pf))) (sigma_prime_pow_lt_two_mul_pow_jrt hq₁_p (2 * e₁))
    have hq₀_lt_A2 : q₀ < (q₁ ^ (2 * e₁ - 1)) ^ 2 := by
      have h9 : 2 < q₁ ^ (2 * e₁ - 2) := by
        calc
          2 < 3 ^ 2 := by decide
          _ ≤ q₁ ^ 2 := Nat.pow_le_pow_left hq₁_ge3 2
          _ ≤ q₁ ^ (2 * e₁ - 2) := Nat.pow_le_pow_right hq₁_p.pos (by omega)
      have hmul : 2 * q₁ ^ (2 * e₁) < q₁ ^ (2 * e₁ - 2) * q₁ ^ (2 * e₁) :=
        Nat.mul_lt_mul_of_pos_right h9 (pow_pos hq₁_p.pos _)
      have heq : q₁ ^ (2 * e₁ - 2) * q₁ ^ (2 * e₁) = (q₁ ^ (2 * e₁ - 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      exact lt_trans hq₀_lt_2p (heq ▸ hmul)
    have hq₀3_lt : q₀ ^ 3 < B ^ 2 := by
      have hsq : q₀ ^ 2 < q₃ ^ 2 := Nat.pow_lt_pow_left hq₀₃ (by decide)
      calc
        q₀ ^ 3 = q₀ * q₀ ^ 2 := by ring
        _ < (q₁ ^ (2 * e₁ - 1)) ^ 2 * q₃ ^ 2 := Nat.mul_lt_mul_of_lt_of_lt hq₀_lt_A2 hsq
        _ = B ^ 2 := by dsimp only [B]; ring
    exact ⟨hq₀3_lt, hsq_to_rpow hq₀3_lt⟩
  · -- Branche 2 (`e₁ = 1`) : `B = q₁ * q₃`
    have he₁1 : e₁ = 1 := by omega
    have hB_eq : B = q₁ * q₃ := by dsimp only [B]; rw [he₁1]; simp
    have hσ₁_eq_val : σ 1 (q₁ ^ 2) = q₁ ^ 2 + q₁ + 1 := by
      rw [sigma_one_prime_pow hq₁_p]; simp [Finset.sum_range_succ]; ring
    have hσ₃_eq_val : σ 1 (q₃ ^ 2) = q₃ ^ 2 + q₃ + 1 := by
      rw [sigma_one_prime_pow hq₃_p]; simp [Finset.sum_range_succ]; ring
    have hσ₃_cop : ¬ q₃ ∣ σ 1 (q₃ ^ 2) := by
      intro hd
      have h1 := one_add_pred_mul_sigma_one_prime_pow hq₃_p 2
      have hq_1 : q₃ ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hd _)).mp
        (h1.symm ▸ dvd_pow_self q₃ (by decide))
      exact hq₃_p.not_dvd_one hq_1
    have hσ₃_pf : ∀ r ∈ (σ 1 (q₃ ^ 2)).primeFactors, r = q₁ ∨ r = q₀ := by
      intro r hr
      have hr_p := Nat.prime_of_mem_primeFactors hr
      have hr_σ := Nat.dvd_of_mem_primeFactors hr
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_σ hσ₃_dvd, (index_pos_jrt P).ne'⟩
      rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with h1 | h0 | rfl
      · exact Or.inl h1
      · exact Or.inr h0
      · exact absurd hr_σ hσ₃_cop
    set a₁ := (σ 1 (q₃ ^ 2)).factorization q₁
    set a₀ := (σ 1 (q₃ ^ 2)).factorization q₀
    have hS₃_fac : σ 1 (q₃ ^ 2) = q₁ ^ a₁ * q₀ ^ a₀ :=
      hfac_two (sigma_prime_pow_pos_jrt hq₃_p 2) hq₁_p hq₀_p (by omega) hσ₃_pf
    -- Nagell–Ljunggren si `a₀ = 0` ou `a₁ = 0`
    have hNL_concl : ∀ {r a : ℕ}, r.Prime → r < q₃ → σ 1 (q₃ ^ 2) = r ^ a →
        (radical P.index : ℝ) < K (1 / 24) ^ 18 := by
      intro r a hr hr_lt hσ_pow
      have ha3 : 3 ≤ a := by
        by_contra hlt
        have ha2 : a ≤ 2 := by omega
        have hr2 : r ^ a ≤ r ^ 2 := Nat.pow_le_pow_right hr.pos ha2
        have hlt2 : r ^ 2 < q₃ ^ 2 := Nat.pow_lt_pow_left hr_lt (by decide)
        rw [hσ₃_eq_val] at hσ_pow
        omega
      have hnl := ((alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC).2.2
        q₃ r 1 a hq₃_p hq₃_o hr (le_refl 1) ha3 (by simpa using hσ_pow)).2.1
      rw [mul_one] at hnl
      have hrad_lt_q4 : radical P.index < (q₃ ^ 2) ^ 2 := by
        rw [hrad_eq]
        have h1 : q₁ * q₀ < q₃ * q₃ := Nat.mul_lt_mul'' (lt_trans hq₁₀ hq₀₃) hq₀₃
        calc
          q₁ * q₀ * q₃ < (q₃ * q₃) * q₃ := Nat.mul_lt_mul_of_pos_right h1 hq₃_p.pos
          _ ≤ (q₃ * q₃) * (q₃ * q₃) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right q₃ hq₃_p.pos)
          _ = (q₃ ^ 2) ^ 2 := by ring
      have hsq := pow_lt_pow_left₀ hnl (sq_nonneg _) (by decide : 2 ≠ 0)
      rw [show (K (1 / 24) ^ 9) ^ 2 = K (1 / 24) ^ 18 by ring] at hsq
      exact lt_trans (by exact_mod_cast hrad_lt_q4) hsq
    by_cases ha₀0 : a₀ = 0
    · left; rw [ha₀0, pow_zero, mul_one] at hS₃_fac
      exact hNL_concl hq₁_p (lt_trans hq₁₀ hq₀₃) hS₃_fac
    · by_cases ha₁0 : a₁ = 0
      · left; rw [ha₁0, pow_zero, one_mul] at hS₃_fac
        exact hNL_concl hq₀_p hq₀₃ hS₃_fac
      · -- `1 ≤ a₁` et `1 ≤ a₀` : preuve 100 % `ℕ` de `q₀ ^ 3 < B ^ 2` !
        right
        set c₀ := (σ 1 (q₁ ^ 2)).factorization q₀
        set c₃ := (σ 1 (q₁ ^ 2)).factorization q₃
        have hS₁_fac : q₁ ^ 2 + q₁ + 1 = q₀ ^ c₀ * q₃ ^ c₃ := by
          rw [← hσ₁_eq_val]
          exact hfac_two (sigma_prime_pow_pos_jrt hq₁_p 2) hq₀_p hq₃_p (by omega)
            (by simpa [he₁1] using hσ₁_pf)
        have hq₀3_lt : q₀ ^ 3 < B ^ 2 := by
          rw [hB_eq]
          by_cases hc₃0 : c₃ = 0
          · -- `q₁ ^ 2 + q₁ + 1 = q₀ ^ c₀` → force `c₀ = 1`, `q₀ = q₁ ^ 2 + q₁ + 1`
            rw [hc₃0, pow_zero, mul_one] at hS₁_fac
            have hc₀1 : c₀ = 1 := by
              by_contra hne1
              rcases (by omega : c₀ = 0 ∨ 2 ≤ c₀) with hc0 | hc2
              · rw [hc0, pow_zero] at hS₁_fac; nlinarith
              · have hge2 : q₀ ^ 2 ≤ q₀ ^ c₀ := Nat.pow_le_pow_right hq₀_p.pos hc2
                have hgt : q₁ ^ 2 + q₁ + 1 < q₀ ^ 2 := by nlinarith
                omega
            have hq₀_eq : q₀ = q₁ ^ 2 + q₁ + 1 := by rw [hc₀1, pow_one] at hS₁_fac; exact hS₁_fac.symm
            have hS₃_val : q₃ ^ 2 + q₃ + 1 = q₁ ^ a₁ * q₀ ^ a₀ := hσ₃_eq_val ▸ hS₃_fac
            have h2q₃2 : q₃ ^ 2 + q₃ + 1 < 2 * q₃ ^ 2 := by nlinarith
            by_cases ha₀2 : 2 ≤ a₀
            · -- `q₁ * q₀ ^ 2 ≤ q₃ ^ 2 + q₃ + 1 < 2 * q₃ ^ 2`
              have hlow : q₁ * q₀ ^ 2 < 2 * q₃ ^ 2 := by
                calc
                  q₁ * q₀ ^ 2 ≤ q₁ ^ a₁ * q₀ ^ a₀ :=
                    Nat.mul_le_mul (Nat.le_self_pow ha₁0 q₁) (Nat.pow_le_pow_right hq₀_p.pos ha₀2)
                  _ = q₃ ^ 2 + q₃ + 1 := hS₃_val.symm
                  _ < 2 * q₃ ^ 2 := h2q₃2
              by_cases hq₁5 : 5 ≤ q₁
              · have h2q₀ : 2 * q₀ ≤ q₁ ^ 3 := by
                  rw [hq₀_eq]
                  have hq2 : q₁ ^ 2 * 5 ≤ q₁ ^ 3 := by
                    calc
                      q₁ ^ 2 * 5 ≤ q₁ ^ 2 * q₁ := Nat.mul_le_mul_left _ hq₁5
                      _ = q₁ ^ 3 := by ring
                  have hq1_le : 2 * q₁ + 2 ≤ 3 * q₁ ^ 2 := by
                    have : q₁ ≤ q₁ ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q₁
                    have : 2 ≤ q₁ ^ 2 := by nlinarith
                    omega
                  omega
                have h2B2 : 2 * q₀ ^ 3 < 2 * (q₁ * q₃) ^ 2 := by
                  calc
                    2 * q₀ ^ 3 = (2 * q₀) * q₀ ^ 2 := by ring
                    _ ≤ q₁ ^ 3 * q₀ ^ 2 := Nat.mul_le_mul_right _ h2q₀
                    _ = q₁ ^ 2 * (q₁ * q₀ ^ 2) := by ring
                    _ < q₁ ^ 2 * (2 * q₃ ^ 2) := Nat.mul_lt_mul_of_pos_left hlow (pow_pos hq₁_p.pos 2)
                    _ = 2 * (q₁ * q₃) ^ 2 := by ring
                omega
              · have hq₁3 : q₁ = 3 := by have := Nat.odd_iff.mp hq₁_o; omega
                have hq₀13 : q₀ = 13 := by rw [hq₀_eq, hq₁3]; norm_num
                have h507 : 507 ≤ q₃ ^ 2 + q₃ + 1 := by
                  calc
                    507 = 3 * 13 ^ 2 := by norm_num
                    _ = q₁ * q₀ ^ 2 := by rw [hq₁3, hq₀13]
                    _ ≤ q₁ ^ a₁ * q₀ ^ a₀ :=
                      Nat.mul_le_mul (Nat.le_self_pow ha₁0 q₁) (Nat.pow_le_pow_right hq₀_p.pos ha₀2)
                    _ = q₃ ^ 2 + q₃ + 1 := hS₃_val.symm
                have hq₃22 : 22 ≤ q₃ := by
                  by_contra hlt; have : q₃ ≤ 21 := by omega
                  have : q₃ ^ 2 ≤ 21 ^ 2 := Nat.pow_le_pow_left this 2
                  omega
                rw [hq₁3, hq₀13]
                have hsq : (3 * 22) ^ 2 ≤ (3 * q₃) ^ 2 :=
                  Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hq₃22) 2
                omega
            · -- `a₀ = 1` → `q₁ ^ 2 < q₀ < q₁ ^ a₁` → `3 ≤ a₁`
              have ha₀1 : a₀ = 1 := by omega
              rw [ha₀1, pow_one] at hS₃_val
              have ha₁3 : 3 ≤ a₁ := by
                by_contra hlt
                have ha2 : a₁ ≤ 2 := by omega
                have h1 : q₁ ^ a₁ ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.pos ha2
                have h2 : q₁ ^ 2 < q₀ := by rw [hq₀_eq]; omega
                have h3 : q₁ ^ a₁ * q₀ < q₀ ^ 2 := by
                  rw [sq]
                  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hq₀_p.pos
                have h4 : q₀ ^ 2 < q₃ ^ 2 := Nat.pow_lt_pow_left hq₀₃ (by decide)
                omega
              have hlow : q₁ ^ 3 * q₀ < 2 * q₃ ^ 2 := by
                calc
                  q₁ ^ 3 * q₀ ≤ q₁ ^ a₁ * q₀ :=
                    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq₁_p.pos ha₁3)
                  _ = q₃ ^ 2 + q₃ + 1 := hS₃_val.symm
                  _ < 2 * q₃ ^ 2 := h2q₃2
              by_cases hq₁5 : 5 ≤ q₁
              · have h2q₀2 : 2 * q₀ ^ 2 ≤ q₁ ^ 5 := by
                  rw [hq₀_eq]
                  have hexp : 2 * (q₁ ^ 2 + q₁ + 1) ^ 2 =
                      2 * q₁ ^ 4 + 4 * q₁ ^ 3 + 6 * q₁ ^ 2 + 4 * q₁ + 2 := by ring
                  have h45 : 5 * q₁ ^ 4 ≤ q₁ ^ 5 := by
                    calc
                      5 * q₁ ^ 4 ≤ q₁ * q₁ ^ 4 := Nat.mul_le_mul_right _ hq₁5
                      _ = q₁ ^ 5 := by ring
                  have h34 : 5 * q₁ ^ 3 ≤ q₁ ^ 4 := by
                    calc
                      5 * q₁ ^ 3 ≤ q₁ * q₁ ^ 3 := Nat.mul_le_mul_right _ hq₁5
                      _ = q₁ ^ 4 := by ring
                  have h23 : 5 * q₁ ^ 2 ≤ q₁ ^ 3 := by
                    calc
                      5 * q₁ ^ 2 ≤ q₁ * q₁ ^ 2 := Nat.mul_le_mul_right _ hq₁5
                      _ = q₁ ^ 3 := by ring
                  have h12 : 5 * q₁ ≤ q₁ ^ 2 := by
                    calc
                      5 * q₁ ≤ q₁ * q₁ := Nat.mul_le_mul_right _ hq₁5
                      _ = q₁ ^ 2 := (sq q₁).symm
                  rw [hexp]; omega
                have h2B2 : 2 * q₀ ^ 3 < 2 * (q₁ * q₃) ^ 2 := by
                  calc
                    2 * q₀ ^ 3 = (2 * q₀ ^ 2) * q₀ := by ring
                    _ ≤ q₁ ^ 5 * q₀ := Nat.mul_le_mul_right _ h2q₀2
                    _ = q₁ ^ 2 * (q₁ ^ 3 * q₀) := by ring
                    _ < q₁ ^ 2 * (2 * q₃ ^ 2) := Nat.mul_lt_mul_of_pos_left hlow (pow_pos hq₁_p.pos 2)
                    _ = 2 * (q₁ * q₃) ^ 2 := by ring
                omega
              · have hq₁3 : q₁ = 3 := by have := Nat.odd_iff.mp hq₁_o; omega
                have hq₀13 : q₀ = 13 := by rw [hq₀_eq, hq₁3]; norm_num
                have h351 : 351 ≤ q₃ ^ 2 + q₃ + 1 := by
                  calc
                    351 = 3 ^ 3 * 13 := by norm_num
                    _ = q₁ ^ 3 * q₀ := by rw [hq₁3, hq₀13]
                    _ ≤ q₁ ^ a₁ * q₀ :=
                      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq₁_p.pos ha₁3)
                    _ = q₃ ^ 2 + q₃ + 1 := hS₃_val.symm
                have hq₃19 : 19 ≤ q₃ := by
                  by_contra hlt; have : q₃ ≤ 18 := by omega
                  have : q₃ ^ 2 ≤ 18 ^ 2 := Nat.pow_le_pow_left this 2
                  omega
                rw [hq₁3, hq₀13]
                have hsq : (3 * 19) ^ 2 ≤ (3 * q₃) ^ 2 :=
                  Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hq₃19) 2
                omega
          · -- `1 ≤ c₃` → force `c₀ = 0, c₃ = 1, q₃ = q₁ ^ 2 + q₁ + 1` → `q₁ ∣ 3` → `q₁ = 3, q₃ = 13` !
            have hc₀0 : c₀ = 0 := by
              by_contra hne0
              have hge : q₀ * q₃ ≤ q₀ ^ c₀ * q₃ ^ c₃ :=
                Nat.mul_le_mul (Nat.le_self_pow hne0 q₀) (Nat.le_self_pow hc₃0 q₃)
              have hgt : q₁ ^ 2 + q₁ + 1 < q₀ * q₃ := by
                have h1 : q₁ + 1 ≤ q₀ := by omega
                have h2 : q₁ + 2 ≤ q₃ := by omega
                have hmul := Nat.mul_le_mul h1 h2
                nlinarith
              omega
            have hc₃1 : c₃ = 1 := by
              by_contra hne1
              have hc2 : 2 ≤ c₃ := by omega
              have hge : q₃ ^ 2 ≤ q₀ ^ c₀ * q₃ ^ c₃ := by
                rw [hc₀0, pow_zero, one_mul]; exact Nat.pow_le_pow_right hq₃_p.pos hc2
              have hgt : q₁ ^ 2 + q₁ + 1 < q₃ ^ 2 := by
                have h1 : (q₁ + 1) ^ 2 ≤ q₃ ^ 2 := Nat.pow_le_pow_left (by omega) 2
                nlinarith
              omega
            have hq₃_eq : q₃ = q₁ ^ 2 + q₁ + 1 := by
              rw [hc₀0, hc₃1, pow_zero, one_mul, pow_one] at hS₁_fac; exact hS₁_fac.symm
            have hq₁_dvd_S₃ : q₁ ∣ q₃ ^ 2 + q₃ + 1 := by
              rw [← hσ₃_eq_val, hS₃_fac]
              exact dvd_mul_of_dvd_left (dvd_pow_self q₁ ha₁0) _
            have hq₁_dvd_3 : q₁ ∣ 3 := by
              have hident : q₃ ^ 2 + q₃ + 1 = q₁ * ((q₁ + 1) * (q₁ ^ 2 + q₁ + 3)) + 3 := by
                rw [hq₃_eq]; ring
              rw [hident] at hq₁_dvd_S₃
              exact (Nat.dvd_add_right (dvd_mul_right q₁ _)).mp hq₁_dvd_S₃
            have hq₁3 : q₁ = 3 := (Nat.prime_dvd_prime_iff_eq hq₁_p Nat.prime_three).mp hq₁_dvd_3
            have hq₃13 : q₃ = 13 := by rw [hq₃_eq, hq₁3]; norm_num
            have hq₀11 : q₀ ≤ 11 := by have := Nat.odd_iff.mp hq₀_o; omega
            rw [hq₁3, hq₃13]
            have hcube : q₀ ^ 3 ≤ 11 ^ 3 := Nat.pow_le_pow_left hq₀11 3
            omega
        exact ⟨hq₀3_lt, hsq_to_rpow hq₀3_lt⟩

/-- **[Bloc 3 — Thm 7 : Percée 3C — Fermeture 100 % de `P.α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max` hors UN SEUL `Poly ≠ 0`]** :
Sous `JointRadicalBoundStmt` + `EffectiveABCConjectureStmt K`, il existe **UN SEUL** polynôme non nul
`Poly : MvPolynomial (Fin 3) ℚ` et des bornes `R_3C, B_3C : ℕ` tels que **100 % des nombres parfaits
impairs** à `P.α = 1`, `ω(d) = 3`, `q₀ < q_max` (pour tout `e₀, e₁, e₂, e₃ ≥ 1`, tout `g ≥ 1`,
tout `ω(v)`) échappant à `Poly = 0` vérifient `radical P.index ≤ R_3C ∧ n < B_3C` ! -/
theorem lock_c_omega_three_non_max_complete_of_effective_abc_and_joint_radical
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (R_3C B_3C : ℕ), Poly ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        (∃ j : Fin 3, q i₀ < q j) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        radical P.index ≤ R_3C ∧ n < B_3C := by
  obtain ⟨Poly₁, M₁, _, hPoly₁_ne, hM₁1, h3B⟩ :=
    lock_c_any_k_e0_ge_five_effective_abc_and_joint_radical hJ K hABC 3
  obtain ⟨Poly₂, M₂, hPoly₂_ne, hM₂1, hExc⟩ :=
    lock_c_d_joint_radical_bounded_of_excess hJ 3 4 (by norm_num : (0 : ℝ) < 1 / 2)
  set Poly : MvPolynomial (Fin 3) ℚ := Poly₁ * Poly₂
  have hPoly_ne : Poly ≠ 0 := mul_ne_zero hPoly₁_ne hPoly₂_ne
  set M₀ : ℝ := max (K (1 / 24)) 1
  have hM₀1 : (1 : ℝ) ≤ M₀ := le_max_right _ _
  have hKM₀ : K (1 / 24) ≤ M₀ := le_max_left _ _
  set R_real : ℝ := max (max (M₀ ^ 18) (M₁ ^ 60)) (M₂ ^ 2)
  set R_3C : ℕ := ⌈R_real⌉₊
  obtain ⟨B_3C, hB_3C⟩ := bound_n_of_rad_bound_jrt K hABC R_3C
  refine ⟨Poly, R_3C, B_3C, hPoly_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hnotmax hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  let z : Fin 3 → ℚ := fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))
  have hne12 : MvPolynomial.aeval z Poly₁ ≠ 0 ∧ MvPolynomial.aeval z Poly₂ ≠ 0 := by
    have hmul : MvPolynomial.aeval z Poly = MvPolynomial.aeval z Poly₁ * MvPolynomial.aeval z Poly₂ :=
      map_mul (MvPolynomial.aeval z) Poly₁ Poly₂
    rw [hmul] at hne
    exact mul_ne_zero_iff.mp hne
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_jrt P (hq_mem i)).2
  have hω3 : omega P.index = 3 := by
    unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  -- Trouver l'indice maximal `j_max` et le 3e indice `j_oth`
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ q ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨j_gt, hj_gt⟩ := hnotmax
  have hq0_lt_max : q i₀ < q j_max := lt_of_lt_of_le hj_gt (hj_max j_gt (Finset.mem_univ j_gt))
  have hj_max_ne : j_max ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl _ hq0_lt_max
  have hrad_r_le : (radical P.index : ℝ) ≤ R_real := by
    by_cases hem2 : 2 ≤ e j_max
    · -- Branche 1 : `T12.1` (`EffectiveABC` seul)
      have hqm_max : ∀ r ∈ P.index.primeFactors, r ≤ q j_max := by
        intro r hr
        rw [← hq_img] at hr
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
        exact hj_max j (Finset.mem_univ j)
      have hem2' : 2 ≤ P.m.factorization (q j_max) := hem2
      have ht12 := (alpha_one_non_max_prime_large_exp_effective_abc K hABC n 3 hodd hperf P hα1
        (by decide) hω3 (q i₀) (prime_mem_m_of_mem_index_jrt P (hq_mem i₀)).1 hp_dvd
        (q j_max) (hq_mem j_max) hqm_max (by omega) (by omega)).2 rfl
      have hq5 := ht12.1
      have hrad_lt_q3 : radical P.index < (q j_max) ^ 3 := by
        have hprod_q := (lock_c_d_joint_radical_le P q hq_inj hq_img).2
        rw [← hprod_q, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
        have hcard : (Finset.univ.erase i₀).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        have hrest_le : ∏ j ∈ Finset.univ.erase i₀, q j ≤ (q j_max) ^ 2 := by
          calc
            ∏ j ∈ Finset.univ.erase i₀, q j
                ≤ ∏ _j ∈ Finset.univ.erase i₀, q j_max :=
                  Finset.prod_le_prod fun j _ ↦ hj_max j (Finset.mem_univ j)
            _ = (q j_max) ^ 2 := by rw [Finset.prod_const, hcard]
        calc
          q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j
              < q j_max * (q j_max) ^ 2 :=
                Nat.mul_lt_mul_of_lt_of_le' hq0_lt_max hrest_le
                  (Finset.prod_pos fun j _ ↦ (hq_p j).pos)
          _ = (q j_max) ^ 3 := by ring
      have hrad5 : ((radical P.index : ℝ)) ^ 5 < (M₀ ^ 18) ^ 5 := by
        have h1 : (radical P.index : ℝ) ^ 5 < ((q j_max : ℝ) ^ 5) ^ 3 := by
          have hr : (radical P.index : ℝ) < (q j_max : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q3
          have h5 := pow_lt_pow_left₀ hr (Nat.cast_nonneg _) (by decide : 5 ≠ 0)
          rwa [← pow_mul, mul_comm 3 5, pow_mul] at h5
        have h2 : ((q j_max : ℝ) ^ 5) ^ 3 < (K (1 / 24) ^ 6) ^ 3 :=
          pow_lt_pow_left₀ hq5 (by positivity) (by decide : 3 ≠ 0)
        have h3 : (K (1 / 24) ^ 6) ^ 3 ≤ M₀ ^ 18 := by
          rw [← pow_mul]; exact pow_le_pow_left₀ (hABC (1 / 24) (by norm_num)).1.le hKM₀ 18
        have h4 : M₀ ^ 18 ≤ (M₀ ^ 18) ^ 5 := by
          simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hM₀1) (by decide : 1 ≤ 5)
        exact lt_of_lt_of_le (lt_trans h1 h2) (h3.trans h4)
      have hrad_le_M0 : (radical P.index : ℝ) ≤ M₀ ^ 18 := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hgt.le 5) hrad5
      exact le_trans hrad_le_M0 (le_trans (le_max_left _ _) (le_max_left _ _))
    · -- `e j_max = 1`
      have hem1 : e j_max = 1 := by have := he_pos j_max; omega
      by_cases he05 : 5 ≤ e i₀
      · -- Branche 2 : Percée 3B (`Poly₁ ≠ 0`)
        have h := (h3B n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he05 hne12.1).2.2.2.1
        exact le_trans h.le (le_trans (le_max_right _ _) (le_max_left _ _))
      · -- Branche 3 : `e i₀ ≤ 4`, `e j_max = 1`
        have he04 : e i₀ ≤ 4 := by omega
        -- Trouver le 3e indice `j_oth`
        have hcard_rem : ((Finset.univ.erase i₀).erase j_max).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_max_ne, Finset.mem_univ j_max⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        obtain ⟨j_oth, hj_oth_eq⟩ := Finset.card_eq_one.mp hcard_rem
        have hj_oth_mem : j_oth ∈ (Finset.univ.erase i₀).erase j_max := by rw [hj_oth_eq]; simp
        have hj_oth_ne_max : j_oth ≠ j_max := Finset.ne_of_mem_erase hj_oth_mem
        have hj_oth_ne_0 : j_oth ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj_oth_mem)
        have herase_eq : Finset.univ.erase i₀ = {j_oth, j_max} := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hj
            by_cases hjm : j = j_max
            · exact Or.inr hjm
            · have : j ∈ ({j_oth} : Finset (Fin 3)) := by
                rw [← hj_oth_eq]
                exact Finset.mem_erase.mpr ⟨hjm, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
              exact Or.inl (Finset.mem_singleton.mp this)
          · rintro (rfl | rfl)
            · exact hj_oth_ne_0
            · exact hj_max_ne
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        have hB_eq : B = (q j_oth) ^ (2 * e j_oth - 1) * q j_max := by
          dsimp only [B]
          rw [herase_eq, Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hj_oth_ne_max),
            Finset.prod_singleton, hem1]
          simp
        rcases lt_or_gt_of_ne (fun h ↦ hj_oth_ne_0 (hq_inj h)) with hoth_lt | h0_lt_oth
        · -- `q j_oth < q i₀ < q j_max` : `q₀ = q_mid`, appliquer Thm 6 !
          have hpf_eq : P.index.primeFactors = {q j_oth, q i₀, q j_max} := by
            rw [← hq_img]
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨j, rfl⟩
              by_cases hj0 : j = i₀
              · exact Or.inr (Or.inl (congrArg q hj0))
              · have : j ∈ ({j_oth, j_max} : Finset (Fin 3)) := by
                  rw [← herase_eq]; exact Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
                rcases Finset.mem_insert.mp this with rfl | hjm
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (congrArg q (Finset.mem_singleton.mp hjm)))
            · rintro (rfl | rfl | rfl)
              · exact ⟨j_oth, rfl⟩
              · exact ⟨i₀, rfl⟩
              · exact ⟨j_max, rfl⟩
          rcases lock_c_omega_three_q_mid_e_max_one_excess_or_nl K hABC n hodd hperf P hα1
            (q j_oth) (q i₀) (q j_max) hoth_lt hq0_lt_max hpf_eq
            (prime_mem_m_of_mem_index_jrt P (hq_mem i₀)).1 hp_dvd hem1 with hnl | ⟨_, hexcess⟩
          · have hM0_18 : K (1 / 24) ^ 18 ≤ M₀ ^ 18 :=
              pow_le_pow_left₀ (hABC (1 / 24) (by norm_num)).1.le hKM₀ 18
            exact le_trans (hnl.le.trans hM0_18) (le_trans (le_max_left _ _) (le_max_left _ _))
          · have hexcess' : (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (B : ℝ) := by
              rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hB_eq]
              exact hexcess.le
            have h2 := (hExc n P q i₀ hq_inj hq_img hp_dvd he04 hexcess' hne12.2).2.2.1
            exact le_trans h2 (le_max_right _ _)
        · -- `q i₀ < q j_oth` et `q i₀ < q j_max` : `q₀ = q_min`, `q₀^2 ≤ B` !
          have hq0_sq_le_B : (q i₀) ^ 2 ≤ B := by
            rw [hB_eq]
            have h1 : q i₀ ≤ (q j_oth) ^ (2 * e j_oth - 1) := by
              have := he_pos j_oth
              exact le_trans h0_lt_oth.le (by
                simpa only [pow_one] using Nat.pow_le_pow_right (hq_p j_oth).pos (by omega : 1 ≤ 2 * e j_oth - 1))
            calc
              (q i₀) ^ 2 = q i₀ * q i₀ := sq _
              _ ≤ (q j_oth) ^ (2 * e j_oth - 1) * q j_max := Nat.mul_le_mul h1 hq0_lt_max.le
          have hexcess : (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (B : ℝ) := by
            have hq₀_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_p i₀).one_le
            calc
              (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ (q i₀ : ℝ) ^ ((2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by norm_num)
              _ = ((q i₀ ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
              _ ≤ (B : ℝ) := by exact_mod_cast hq0_sq_le_B
          have h2 := (hExc n P q i₀ hq_inj hq_img hp_dvd he04 hexcess hne12.2).2.2.1
          exact le_trans h2 (le_max_right _ _)
  have hrad_le_R3C : radical P.index ≤ R_3C := Nat.cast_le.mp (hrad_r_le.trans (Nat.le_ceil _))
  exact ⟨hrad_le_R3C, hB_3C n hodd hperf P hrad_le_R3C⟩

/-! ### Bloc 4 — Filtre anti-*spoof* & témoins (`100 % ℕ`) -/

/-- Certification symbolique anti-*spoof* (`descartesSpoof`) et des témoins exacts des Percées 3A–3C :
1. `descartesSpoof` (`198585576189 = 22021 * 3003^2`, `¬ Prime 22021`) ;
2. Témoins critiques de la Percée 3C (`q₁ = 3, q₀ = 13, q₃ ≥ 19 ⟹ (3 * 19)² > 13³` ; `q₁ = 5, q₀ = 31 ⟹ 2 * 31² ≤ 5⁵`) ;
3. Vérification des marges rationnelles de 3B (`e₀ = 5` à `1/48`, `e₀ = 4` à `1/24`, `e₀ = 3` à `1/96`). -/
theorem descartesSpoof_and_joint_radical_tight_filter :
    (198585576189 = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
    (18 ^ 2 + 18 + 1 < 27 * 13 ∧ 13 ^ 3 < (3 * 19) ^ 2 ∧ 2 * 31 ^ 2 ≤ 5 ^ 5) ∧
    (36924 * 5 > 184398 ∧ (2 * 5 + 1) * 768 < 30 * (1282 * 5 - 6121)) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  intro hprime
  have h19 : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
  rcases hprime.eq_one_or_self_of_dvd 19 h19 with h | h <;> omega

end Strategy.Proofs
