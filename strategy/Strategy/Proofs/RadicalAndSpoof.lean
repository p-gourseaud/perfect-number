module

public import Mathlib.Data.Nat.Totient
public import Assumptions.Proofs.Sylvester
public import Strategy.RadicalAndSpoofTrack
public import Strategy.Proofs.CyclotomicAndGraph
import Mathlib.Tactic.NormNum.Prime

/-!
# Preuves de l'Axe 4 (`Strategy.RadicalAndSpoofTrack`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) :
1. `omega_and_radical_eq_of_params` et `radical_bounds_of_steuerwald` : structure exacte de
   `omega n` et `radical n`, et renforcement par le théorème de Steuerwald (`3 * rad(m) ≤ m`,
   `9 * rad(n) ^ 2 ≤ p ^ 2 * m ^ 2`, `9 * p ^ (α - 1) * rad(n) ^ 2 ≤ p * n`) ;
2. `abundancy_radical_totient_bound` : inégalité fondamentale `2 * (radical n).totient < radical n` ;
3. `seven_le_omega_of_not_three_dvd` (`¬ (3 ∣ n) → 7 ≤ omega n`) et `four_le_omega` (`4 ≤ omega n`),
   inconditionnels (couplant abondance sur `rad(n)`, `sylvester_not_dvd_105` et l'Axe 3) ;
4. `no_odd_perfect_below_3185325` (`instance : GoalNoOddPerfectBelow 3185325`), borne inférieure
   inconditionnelle purement algébrique (zéro recherche exhaustive) ;
5. `radical_cube_le_eight_mul_iff` et `luca_pomerance_forces_large_m` : seuil exact de Verrou D
   (`rad(n) ^ 3 ≤ 8 * n`) et couplage avec `LucaPomeranceRadicalStmt` ;
6. `nielsen_ochem_rao_seven_le_omega` & `no_odd_perfect_of_omega_le_six_of_nielsen_ochem_rao` :
   couplage de la fenêtre globale `NielsenUpperBoundStmt` + `OchemRaoLowerBoundStmt` ;
7. `spoof_radical_le_formal`, `spoof_radical_lt_formal_of_not_squarefree_base`, et
   `descartesSpoof_true_radical_eq_and_not_perfect` (`radical = 3480477`, `¬ Nat.Perfect`) :
   critère anti-*spoof* généralisé et séparation exacte du *spoof* de Descartes.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-- Pour tout `m ≠ 0`, `radical m ∣ m` et `0 < radical m`. -/
theorem radical_dvd_self {m : ℕ} (hm0 : m ≠ 0) : radical m ∣ m ∧ 0 < radical m := by
  have hdvd : radical m ∣ m := by
    unfold radical
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
    have hne : m.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq
    exact dvd_pow_self q hne
  have hpos : 0 < radical m := by
    unfold radical
    exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
  exact ⟨hdvd, hpos⟩

/-- **[Axe 4 — Théorème 1a (Décomposition exacte de `omega n` et `radical n`)]** :
Pour toute paramétrisation canonique `P : OddPerfectParams n`,
`n.primeFactors = insert P.p P.m.primeFactors`, `omega n = omega P.m + 1` et
`radical n = P.p * radical P.m`. -/
theorem omega_and_radical_eq_of_params (n : ℕ) (P : OddPerfectParams n) :
    n.primeFactors = insert P.p P.m.primeFactors ∧
    P.p ∉ P.m.primeFactors ∧
    omega n = omega P.m + 1 ∧
    radical n = P.p * radical P.m := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hα0 : P.α ≠ 0 := by have := P.hα4; omega
  have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.primeFactors_mul hpα0 hm20, Nat.primeFactors_prime_pow hα0 P.hp_prime,
      Nat.primeFactors_pow P.m (by decide), Finset.singleton_union]
  have hp_not_mem : P.p ∉ P.m.primeFactors := by
    intro hp_mem
    have hp_dvd_m : P.p ∣ P.m := Nat.dvd_of_mem_primeFactors hp_mem
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)
  have homega : omega n = omega P.m + 1 := by
    unfold omega
    rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
  have hrad : radical n = P.p * radical P.m := by
    unfold radical
    rw [hpf, Finset.prod_insert hp_not_mem]
  exact ⟨hpf, hp_not_mem, homega, hrad⟩

/-- **[Axe 4 — Théorème 1b (Renforcement de Luca–Pomerance par Steuerwald)]** :
Pour tout nombre parfait impair `n` et toute paramétrisation `P : OddPerfectParams n` :
- `3 * radical P.m ≤ P.m` ;
- `9 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2` ;
- `9 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n`. -/
theorem radical_bounds_of_steuerwald (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    3 * radical P.m ≤ P.m ∧
    9 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 ∧
    9 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hex_sq : ∃ q₀ ∈ P.m.primeFactors, 2 ≤ P.m.factorization q₀ := by
    by_contra hno
    apply no_odd_perfect_squarefree_m n hodd hperf P
    intro q hq
    by_contra hgt
    exact hno ⟨q, hq, by omega⟩
  obtain ⟨q₀, hq₀_mem, hq₀_ge2⟩ := hex_sq
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := by
    have hqdvd : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_mem) (by decide)) _
    rcases Nat.even_or_odd q₀ with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
    · exact hod
  have hq₀_ge3 : 3 ≤ q₀ := by
    have := hq₀_prime.two_le
    have := Nat.odd_iff.mp hq₀_odd
    omega
  have hq₀_rad_dvd : q₀ * radical P.m ∣ P.m := by
    unfold radical
    rw [← Finset.mul_prod_erase P.m.primeFactors (fun p ↦ p) hq₀_mem]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q ^ P.m.factorization q) hq₀_mem]
    rw [← mul_assoc]
    refine mul_dvd_mul ?_ ?_
    · rw [← sq]
      exact Nat.pow_dvd_pow q₀ hq₀_ge2
    · refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
      have hq_in : q ∈ P.m.primeFactors := Finset.mem_of_mem_erase hq
      have hne : P.m.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hq_in
      exact dvd_pow_self q hne
  have h3rad : 3 * radical P.m ≤ P.m :=
    le_trans (Nat.mul_le_mul_right _ hq₀_ge3) (Nat.le_of_dvd hm_pos hq₀_rad_dvd)
  have hrad_eq : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have h9sq : 9 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 := by
    have hsq : (3 * radical P.m) ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left h3rad 2
    calc
      9 * (radical n) ^ 2 = P.p ^ 2 * (3 * radical P.m) ^ 2 := by rw [hrad_eq]; ring
      _ ≤ P.p ^ 2 * P.m ^ 2 := Nat.mul_le_mul_left _ hsq
  have hLP_sharp : 9 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hpα : P.p ^ (P.α - 1) * P.p ^ 2 = P.p * P.p ^ P.α := by
      have hpow : P.p ^ (P.α - 1) * P.p = P.p ^ P.α := by
        rw [← pow_succ, Nat.sub_add_cancel hα1]
      calc
        P.p ^ (P.α - 1) * P.p ^ 2 = (P.p ^ (P.α - 1) * P.p) * P.p := by ring
        _ = P.p ^ P.α * P.p := by rw [hpow]
        _ = P.p * P.p ^ P.α := by ring
    calc
      9 * P.p ^ (P.α - 1) * (radical n) ^ 2
        = P.p ^ (P.α - 1) * (9 * (radical n) ^ 2) := by ring
      _ ≤ P.p ^ (P.α - 1) * (P.p ^ 2 * P.m ^ 2) := Nat.mul_le_mul_left _ h9sq
      _ = (P.p ^ (P.α - 1) * P.p ^ 2) * P.m ^ 2 := by ring
      _ = P.p * (P.p ^ P.α * P.m ^ 2) := by rw [hpα]; ring
      _ = P.p * n := congrArg (P.p * ·) P.hn_eq.symm
  exact ⟨h3rad, h9sq, hLP_sharp⟩

private theorem prod_lt_prod_nat_of_nonempty' {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hs : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs' : s.Nonempty
    · exact Nat.mul_lt_mul_of_lt_of_lt hfa
        (ih hs' fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
      simpa using hfa

/-- Pour tout entier `n`, `(radical n).totient = ∏ q ∈ n.primeFactors, (q - 1)`. -/
theorem totient_radical_eq_prod_sub_one (n : ℕ) :
    (radical n).totient = ∏ q ∈ n.primeFactors, (q - 1) := by
  unfold radical
  have hprimes : ∀ q ∈ n.primeFactors, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  revert hprimes
  induction n.primeFactors using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert a s ha ih =>
    intro hprimes
    have ha_prime : a.Prime := hprimes a (Finset.mem_insert_self a s)
    have hs_primes : ∀ q ∈ s, q.Prime := fun q hq ↦ hprimes q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      exact (Nat.coprime_primes ha_prime (hs_primes q hq)).mpr (fun heq ↦ ha (heq ▸ hq))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime ha_prime, ih hs_primes]

/-- **[Axe 4 — Théorème 2 (Inégalité d'abondance sur le radical, inconditionnelle)]** :
Pour tout nombre parfait `n` (pair ou impair), `2 * (radical n).totient < radical n`,
c'est-à-dire `2 * ∏ q ∈ n.primeFactors, (q - 1) < ∏ q ∈ n.primeFactors, q`. -/
theorem abundancy_radical_totient_bound (n : ℕ) (hperf : Nat.Perfect n) :
    2 * (radical n).totient < radical n ∧
    2 * ∏ q ∈ n.primeFactors, (q - 1) < ∏ q ∈ n.primeFactors, q := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hn_gt1 : 1 < n := by
    by_contra hle
    have h1 : n = 1 := by omega
    rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp at hσ
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn_gt1
  have hprod_lt :
      ∏ q ∈ n.primeFactors, ((q - 1) * σ 1 (q ^ n.factorization q)) <
        ∏ q ∈ n.primeFactors, (q * q ^ n.factorization q) := by
    refine prod_lt_prod_nat_of_nonempty' n.primeFactors _ _ hne fun q hq ↦ ?_
    exact pred_mul_sigma_one_prime_pow_lt (Nat.prime_of_mem_primeFactors hq) (n.factorization q)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hn_prod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  rw [hσ_eq, hn_prod] at hprod_lt
  have hmul : (2 * ∏ q ∈ n.primeFactors, (q - 1)) * n < (∏ q ∈ n.primeFactors, q) * n := by
    calc
      (2 * ∏ q ∈ n.primeFactors, (q - 1)) * n
        = (∏ q ∈ n.primeFactors, (q - 1)) * (2 * n) := by ring
      _ < (∏ q ∈ n.primeFactors, q) * n := hprod_lt
  have hmain : 2 * ∏ q ∈ n.primeFactors, (q - 1) < ∏ q ∈ n.primeFactors, q :=
    Nat.lt_of_mul_lt_mul_right hmul
  have hrad : 2 * (radical n).totient < radical n := by
    rw [totient_radical_eq_prod_sub_one]
    exact hmain
  exact ⟨hrad, hmain⟩

private theorem prod_sub_one_le_prod : ∀ (l : List ℕ), (l.map (· - 1)).prod ≤ l.prod
  | [] => by simp
  | b :: t => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le b 1) (prod_sub_one_le_prod t)

private theorem prod_abundancy_mono : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length ≤ l₂.length),
    (∀ i (h : i < l₁.length), l₂[i]'(lt_of_lt_of_le h hlen) ≤ l₁[i]) →
    (∀ x ∈ l₂, 2 ≤ x) →
    l₁.prod * (l₂.map (· - 1)).prod ≤ (l₁.map (· - 1)).prod * l₂.prod
  | [], l₂, _, _, _ => by
    simp only [List.prod_nil, List.map_nil, one_mul]
    exact prod_sub_one_le_prod l₂
  | _ :: _, [], hlen, _, _ => by
    simp at hlen
  | a :: t₁, b :: t₂, hlen, hle, hb2 => by
    have hlen' : t₁.length ≤ t₂.length := by
      simp only [List.length_cons] at hlen
      omega
    have hb_ge2 : 2 ≤ b := hb2 b List.mem_cons_self
    have hba : b ≤ a := by
      have h0 := hle 0 (by simp)
      simpa using h0
    have hstep : a * (b - 1) ≤ (a - 1) * b := by
      have ha1 : a * (b - 1) + a = a * b := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ b)
        calc
          a * (b - 1) + a = a * (b - 1 + 1) := by ring
          _ = a * b := by rw [this]
      have hb1 : (a - 1) * b + b = a * b := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ a)
        calc
          (a - 1) * b + b = (a - 1 + 1) * b := by ring
          _ = a * b := by rw [this]
      omega
    have hih := prod_abundancy_mono t₁ t₂ hlen'
      (fun i hi ↦ by
        have h' := hle (i + 1) (by simp [hi])
        simpa using h')
      (fun x hx ↦ hb2 x (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, List.prod_cons]
    calc
      a * t₁.prod * ((b - 1) * (t₂.map (· - 1)).prod)
        = (a * (b - 1)) * (t₁.prod * (t₂.map (· - 1)).prod) := by ring
      _ ≤ ((a - 1) * b) * ((t₁.map (· - 1)).prod * t₂.prod) := Nat.mul_le_mul hstep hih
      _ = (a - 1) * (t₁.map (· - 1)).prod * (b * t₂.prod) := by ring

private theorem finset_prod_eq_sort_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ((S.sort (· ≤ ·)).map f).prod := by
  have hperm : (S.sort (· ≤ ·)).Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
  rw [(hperm.map f).prod_eq, Finset.prod_eq_multiset_prod]
  have hcoe : (S.toList : Multiset ℕ) = S.val := Finset.coe_toList S
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]

private theorem pairwise_lt_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem prime_ge_5_of_gt_3 {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  by_contra hlt
  have h4 : p = 4 := by omega
  subst h4
  exact absurd hp (by norm_num)

private theorem prime_ge_7_of_gt_5 {p : ℕ} (hp : p.Prime) (h : 5 < p) : 7 ≤ p := by
  by_contra hlt
  have h6 : p = 6 := by omega
  subst h6
  exact absurd hp (by norm_num)

private theorem prime_ge_11_of_gt_7 {p : ℕ} (hp : p.Prime) (h : 7 < p) : 11 ≤ p := by
  by_contra hlt
  have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by norm_num)

private theorem prime_ge_13_of_gt_11 {p : ℕ} (hp : p.Prime) (h : 11 < p) : 13 ≤ p := by
  by_contra hlt
  have h12 : p = 12 := by omega
  subst h12
  exact absurd hp (by norm_num)

private theorem prime_ge_17_of_gt_13 {p : ℕ} (hp : p.Prime) (h : 13 < p) : 17 ≤ p := by
  by_contra hlt
  have hcases : p = 14 ∨ p = 15 ∨ p = 16 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by norm_num)

private theorem prime_ge_19_of_gt_17 {p : ℕ} (hp : p.Prime) (h : 17 < p) : 19 ≤ p := by
  by_contra hlt
  have h18 : p = 18 := by omega
  subst h18
  exact absurd hp (by norm_num)

/-- **[Axe 4 — Théorème 3a (Minoration de `ω(n)` lorsque `3 ∤ n`, inconditionnelle)]** :
Tout nombre parfait impair non divisible par `3` possède au moins `7` facteurs premiers distincts. -/
theorem seven_le_omega_of_not_three_dvd (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h3 : ¬ (3 ∣ n)) : 7 ≤ omega n := by
  by_contra hlt
  have hle6 : omega n ≤ 6 := by omega
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = omega n := Finset.length_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort n.primeFactors
  have hL_prime : ∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 5 ≤ L[i] := by
    intro i hi
    have hmem : L[i] ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hp : L[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : L[i] ∣ n := Nat.dvd_of_mem_primeFactors hmem
    have hodd_i : Odd L[i] := by
      rcases Nat.even_or_odd L[i] with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hdvd))
      · exact hod
    have hne3 : L[i] ≠ 3 := fun heq ↦ h3 (heq ▸ hdvd)
    have hge5 : 5 ≤ L[i] := by
      have := hp.two_le
      have := Nat.odd_iff.mp hodd_i
      omega
    exact ⟨hp, hodd_i, hge5⟩
  have hlen_le6 : L.length ≤ ([5, 7, 11, 13, 17, 19] : List ℕ).length := by
    simp only [List.length_cons, List.length_nil]
    omega
  have hmono : L.prod * (([5, 7, 11, 13, 17, 19] : List ℕ).map (· - 1)).prod ≤
      (L.map (· - 1)).prod * ([5, 7, 11, 13, 17, 19] : List ℕ).prod := by
    refine prod_abundancy_mono L [5, 7, 11, 13, 17, 19] hlen_le6 ?_
      (by intro x hx; simp at hx; omega)
    intro i hi
    have hlt_ij : ∀ j k (hj : j < L.length) (hk : k < L.length), j < k → L[j] < L[k] :=
      List.pairwise_iff_getElem.mp hL_lt
    rcases i with _ | _ | _ | _ | _ | _ | i
    · exact (hL_prime 0 hi).2.2
    · have h0 := (hL_prime 0 (by omega)).2.2
      have h01 := hlt_ij 0 1 (by omega) hi (by omega)
      exact prime_ge_7_of_gt_5 (hL_prime 1 hi).1 (lt_of_le_of_lt h0 h01)
    · have h0 := (hL_prime 0 (by omega)).2.2
      have h1 := prime_ge_7_of_gt_5 (hL_prime 1 (by omega)).1
        (lt_of_le_of_lt h0 (hlt_ij 0 1 (by omega) (by omega) (by omega)))
      have h12 := hlt_ij 1 2 (by omega) hi (by omega)
      exact prime_ge_11_of_gt_7 (hL_prime 2 hi).1 (lt_of_le_of_lt h1 h12)
    · have h0 := (hL_prime 0 (by omega)).2.2
      have h1 := prime_ge_7_of_gt_5 (hL_prime 1 (by omega)).1
        (lt_of_le_of_lt h0 (hlt_ij 0 1 (by omega) (by omega) (by omega)))
      have h2 := prime_ge_11_of_gt_7 (hL_prime 2 (by omega)).1
        (lt_of_le_of_lt h1 (hlt_ij 1 2 (by omega) (by omega) (by omega)))
      have h23 := hlt_ij 2 3 (by omega) hi (by omega)
      exact prime_ge_13_of_gt_11 (hL_prime 3 hi).1 (lt_of_le_of_lt h2 h23)
    · have h0 := (hL_prime 0 (by omega)).2.2
      have h1 := prime_ge_7_of_gt_5 (hL_prime 1 (by omega)).1
        (lt_of_le_of_lt h0 (hlt_ij 0 1 (by omega) (by omega) (by omega)))
      have h2 := prime_ge_11_of_gt_7 (hL_prime 2 (by omega)).1
        (lt_of_le_of_lt h1 (hlt_ij 1 2 (by omega) (by omega) (by omega)))
      have h3' := prime_ge_13_of_gt_11 (hL_prime 3 (by omega)).1
        (lt_of_le_of_lt h2 (hlt_ij 2 3 (by omega) (by omega) (by omega)))
      have h34 := hlt_ij 3 4 (by omega) hi (by omega)
      exact prime_ge_17_of_gt_13 (hL_prime 4 hi).1 (lt_of_le_of_lt h3' h34)
    · have h0 := (hL_prime 0 (by omega)).2.2
      have h1 := prime_ge_7_of_gt_5 (hL_prime 1 (by omega)).1
        (lt_of_le_of_lt h0 (hlt_ij 0 1 (by omega) (by omega) (by omega)))
      have h2 := prime_ge_11_of_gt_7 (hL_prime 2 (by omega)).1
        (lt_of_le_of_lt h1 (hlt_ij 1 2 (by omega) (by omega) (by omega)))
      have h3' := prime_ge_13_of_gt_11 (hL_prime 3 (by omega)).1
        (lt_of_le_of_lt h2 (hlt_ij 2 3 (by omega) (by omega) (by omega)))
      have h4 := prime_ge_17_of_gt_13 (hL_prime 4 (by omega)).1
        (lt_of_le_of_lt h3' (hlt_ij 3 4 (by omega) (by omega) (by omega)))
      have h45 := hlt_ij 4 5 (by omega) hi (by omega)
      exact prime_ge_19_of_gt_17 (hL_prime 5 hi).1 (lt_of_le_of_lt h4 h45)
    · omega
  have hab := (abundancy_radical_totient_bound n hperf).2
  have hL_prod : ∏ q ∈ n.primeFactors, q = L.prod := by
    simpa using finset_prod_eq_sort_prod n.primeFactors id
  have hL_pred : ∏ q ∈ n.primeFactors, (q - 1) = (L.map (· - 1)).prod :=
    finset_prod_eq_sort_prod n.primeFactors (· - 1)
  rw [hL_prod, hL_pred] at hab
  have hB_prod : ([5, 7, 11, 13, 17, 19] : List ℕ).prod = 1616615 := by decide
  have hB_pred : (([5, 7, 11, 13, 17, 19] : List ℕ).map (· - 1)).prod = 829440 := by decide
  rw [hB_prod, hB_pred] at hmono
  have hpred_pos : 0 < (L.map (· - 1)).prod := by
    rw [← hL_pred]
    exact Finset.prod_pos fun q hq ↦ by
      have := (Nat.prime_of_mem_primeFactors hq).two_le
      omega
  nlinarith

/-- **[Axe 4 — Théorème 3b (Minoration inconditionnelle `4 ≤ ω(n)`)]** :
Tout nombre parfait impair possède au moins `4` facteurs premiers distincts (couplant
`abundancy_radical_totient_bound`, `sylvester_not_dvd_105` et l'Axe 3
`cyclotomic_graph_edge_of_dvd_succ`). -/
theorem four_le_omega (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) : 4 ≤ omega n := by
  by_contra hlt
  have h3_dvd : 3 ∣ n := by
    by_contra h3
    have := seven_le_omega_of_not_three_dvd n hodd hperf h3
    omega
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = omega n := Finset.length_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort n.primeFactors
  have hab := (abundancy_radical_totient_bound n hperf).2
  have hL_prod : ∏ q ∈ n.primeFactors, q = L.prod := by
    simpa using finset_prod_eq_sort_prod n.primeFactors id
  have hL_pred : ∏ q ∈ n.primeFactors, (q - 1) = (L.map (· - 1)).prod :=
    finset_prod_eq_sort_prod n.primeFactors (· - 1)
  rw [hL_prod, hL_pred] at hab
  have hL_mem : ∀ x ∈ L, x.Prime ∧ Odd x ∧ 3 ≤ x := by
    intro x hx
    have hmem : x ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hx
    have hp : x.Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : x ∣ n := Nat.dvd_of_mem_primeFactors hmem
    have hodd_x : Odd x := by
      rcases Nat.even_or_odd x with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hdvd))
      · exact hod
    have := hp.two_le
    have := Nat.odd_iff.mp hodd_x
    exact ⟨hp, hodd_x, by omega⟩
  by_cases hle2 : omega n ≤ 2
  · have hlen_le2 : L.length ≤ ([3, 5] : List ℕ).length := by
      simp only [List.length_cons, List.length_nil]
      omega
    have hmono := prod_abundancy_mono L [3, 5] hlen_le2
      (fun i hi ↦ by
        rcases i with _ | _ | i
        · exact (hL_mem L[0] (List.getElem_mem hi)).2.2
        · have h0 := (hL_mem L[0] (List.getElem_mem (by omega))).2.2
          have h1 := hL_mem L[1] (List.getElem_mem hi)
          have h01 : L[0] < L[1] := (List.pairwise_iff_getElem.mp hL_lt) 0 1 (by omega) hi (by omega)
          exact prime_ge_5_of_gt_3 h1.1 (lt_of_le_of_lt h0 h01)
        · omega)
      (by intro x hx; simp at hx; omega)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmono
    have hpred_pos : 0 < (L.map (· - 1)).prod := by
      rw [← hL_pred]
      exact Finset.prod_pos fun q hq ↦ by
        have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
    nlinarith
  · have hlen3 : L.length = 3 := by omega
    rcases hL_eq : L with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩⟩
    · simp [hL_eq] at hlen3
    · simp [hL_eq] at hlen3
    · simp [hL_eq] at hlen3
    · rw [hL_eq] at hL_lt hab
      have h12 : q₁ < q₂ := (List.pairwise_cons.mp hL_lt).1 q₂ (by simp)
      have h23 : q₂ < q₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_lt).2).1 q₃ (by simp)
      have hq₁ := hL_mem q₁ (by rw [hL_eq]; simp)
      have hq₂ := hL_mem q₂ (by rw [hL_eq]; simp)
      have hq₃ := hL_mem q₃ (by rw [hL_eq]; simp)
      have hpf_eq : n.primeFactors = {q₁, q₂, q₃} := by
        ext x
        rw [← Finset.mem_sort (· ≤ ·), show n.primeFactors.sort (· ≤ ·) = L from rfl, hL_eq]
        simp
      have h3_in : 3 ∈ ({q₁, q₂, q₃} : Finset ℕ) := by
        rw [← hpf_eq]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hperf.2.ne'⟩
      have hq₁_eq3 : q₁ = 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3_in
        omega
      subst hq₁_eq3
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hab
      have hq₂_ge5 : 5 ≤ q₂ := prime_ge_5_of_gt_3 hq₂.1 h12
      have hq₂_eq5 : q₂ = 5 := by
        by_contra hne5
        have hq₂_ge7 : 7 ≤ q₂ := prime_ge_7_of_gt_5 hq₂.1 (by omega)
        have hq₃_ge11 : 11 ≤ q₃ := prime_ge_11_of_gt_7 hq₃.1 (by omega)
        have hmono := prod_abundancy_mono [3, q₂, q₃] [3, 7, 11] (by simp)
          (fun i hi ↦ by
            rcases i with _ | _ | _ | i
            · exact le_rfl
            · exact hq₂_ge7
            · exact hq₃_ge11
            · simp at hi; omega)
          (by intro x hx; simp at hx; omega)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmono
        nlinarith
      subst hq₂_eq5
      have hq₃_ne7 : q₃ ≠ 7 := by
        intro h7
        subst h7
        have h5_dvd : 5 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf_eq]; simp)
        have h7_dvd : 7 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hpf_eq]; simp)
        have h15_dvd : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd h5_dvd
        have h105_dvd : 105 ∣ n :=
          (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd h7_dvd
        exact sylvester_not_dvd_105 n hodd hperf h105_dvd
      have hq₃_lt17 : q₃ < 17 := by
        by_contra hge17
        have hmono := prod_abundancy_mono [3, 5, q₃] [3, 5, 17] (by simp)
          (fun i hi ↦ by
            rcases i with _ | _ | _ | i
            · exact le_rfl
            · exact le_rfl
            · exact Nat.le_of_not_lt hge17
            · simp at hi; omega)
          (by intro x hx; simp at hx; omega)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmono
        nlinarith
      have hq₃_cases : q₃ = 11 ∨ q₃ = 13 := by
        have hq₃_ge7 : 7 ≤ q₃ := prime_ge_7_of_gt_5 hq₃.1 h23
        have hq₃_ge11 : 11 ≤ q₃ := prime_ge_11_of_gt_7 hq₃.1 (by omega)
        have hcases : q₃ = 11 ∨ q₃ = 12 ∨ q₃ = 13 ∨ q₃ = 14 ∨ q₃ = 15 ∨ q₃ = 16 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hq₃.1 (by norm_num)
        · exact Or.inr rfl
        · exact absurd hq₃.1 (by norm_num)
        · exact absurd hq₃.1 (by norm_num)
        · exact absurd hq₃.1 (by norm_num)
      obtain ⟨P⟩ := canonical_decomposition n hodd hperf
      have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
      have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
      have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
      have heven_of_ne_p : ∀ q ∈ n.primeFactors, q ≠ P.p →
          3 ≤ n.factorization q + 1 ∧ Odd (n.factorization q + 1) := by
        intro q hq_mem hq_nep
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hfact_p0 : (P.p ^ P.α).factorization q = 0 := by
          have hp_q0 : P.p.factorization q = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            right; left
            intro hd
            exact hq_nep ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hd)
          rw [Nat.factorization_pow, smul_apply, hp_q0, smul_zero]
        have hfact_n : n.factorization q = 2 * P.m.factorization q := by
          conv_lhs => rw [P.hn_eq]
          rw [Nat.factorization_mul hpα0 hm20, add_apply, hfact_p0, zero_add, Nat.factorization_pow]
          simp
        have hne0 : n.factorization q ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hq_mem
        exact ⟨by omega, ⟨P.m.factorization q, by omega⟩⟩
      have hno_mod_35 : ∀ d : ℕ, 3 ≤ d → Odd d → ∀ r : ℕ, (r = 3 ∨ r = 5) → r % d ≠ 1 := by
        intro d hd3 hd_odd r hr hmod
        rcases hr with rfl | rfl
        · by_cases h3d : d = 3
          · subst h3d; omega
          · rw [Nat.mod_eq_of_lt (by omega : 3 < d)] at hmod; omega
        · by_cases h5d : d ≤ 5
          · have hcases : d = 3 ∨ d = 5 := by have := Nat.odd_iff.mp hd_odd; omega
            rcases hcases with rfl | rfl <;> omega
          · rw [Nat.mod_eq_of_lt (by omega : 5 < d)] at hmod; omega
      rcases hq₃_cases with rfl | rfl
      · have h11_mem : 11 ∈ n.primeFactors := by rw [hpf_eq]; simp
        have h11_nep : 11 ≠ P.p := by have := P.hp4; omega
        obtain ⟨hd3, hd_odd⟩ := heven_of_ne_p 11 h11_mem h11_nep
        obtain ⟨r, hr_ne11, hedge, hr_mod⟩ :=
          cyclotomic_graph_edge_of_dvd_succ n 11 (n.factorization 11 + 1) hodd hperf h11_mem hd3
            dvd_rfl
        have hr_in : r ∈ ({3, 5, 11} : Finset ℕ) := by rw [← hpf_eq]; exact hedge.2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
        have hr_35 : r = 3 ∨ r = 5 := by omega
        exact hno_mod_35 (n.factorization 11 + 1) hd3 hd_odd r hr_35 hr_mod
      · have hp_mem : P.p ∈ ({3, 5, 13} : Finset ℕ) := by
          rw [← hpf_eq]
          have hp_dvd : P.p ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
          exact Nat.mem_primeFactors.mpr ⟨P.hp_prime, hp_dvd, hperf.2.ne'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
        have hp_5_or_13 : P.p = 5 ∨ P.p = 13 := by have := P.hp4; omega
        rcases hp_5_or_13 with hp5 | hp13
        · have h13_mem : 13 ∈ n.primeFactors := by rw [hpf_eq]; simp
          obtain ⟨hd3, hd_odd⟩ := heven_of_ne_p 13 h13_mem (by omega)
          obtain ⟨r, hr_ne13, hedge, hr_mod⟩ :=
            cyclotomic_graph_edge_of_dvd_succ n 13 (n.factorization 13 + 1) hodd hperf h13_mem hd3
              dvd_rfl
          have hr_in : r ∈ ({3, 5, 13} : Finset ℕ) := by rw [← hpf_eq]; exact hedge.2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
          have hr_35 : r = 3 ∨ r = 5 := by omega
          exact hno_mod_35 (n.factorization 13 + 1) hd3 hd_odd r hr_35 hr_mod
        · have h5_mem : 5 ∈ n.primeFactors := by rw [hpf_eq]; simp
          obtain ⟨hd3, hd_odd⟩ := heven_of_ne_p 5 h5_mem (by omega)
          obtain ⟨r, hr_ne5, hedge, hr_mod⟩ :=
            cyclotomic_graph_edge_of_dvd_succ n 5 (n.factorization 5 + 1) hodd hperf h5_mem hd3
              dvd_rfl
          have hr_in : r ∈ ({3, 5, 13} : Finset ℕ) := by rw [← hpf_eq]; exact hedge.2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
          have hr_eq13 : r = 13 := by
            rcases hr_in with rfl | rfl | rfl
            · exact absurd hr_mod (hno_mod_35 _ hd3 hd_odd 3 (Or.inl rfl))
            · exact absurd rfl hr_ne5
            · rfl
          rw [hr_eq13] at hr_mod
          have hd_eq3 : n.factorization 5 + 1 = 3 := by
            set d := n.factorization 5 + 1
            by_cases hd13 : d ≤ 13
            · have := Nat.odd_iff.mp hd_odd
              have hcases : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 13 := by omega
              rcases hcases with hd | hd | hd | hd | hd | hd
              · exact hd
              · rw [hd] at hr_mod; omega
              · rw [hd] at hr_mod; omega
              · rw [hd] at hr_mod; omega
              · rw [hd] at hr_mod; omega
              · rw [hd] at hr_mod; omega
            · rw [Nat.mod_eq_of_lt (by omega : 13 < d)] at hr_mod; omega
          have hfact5 : n.factorization 5 = 2 := by omega
          have h31_dvd : 31 ∣ σ 1 (5 ^ n.factorization 5) := by
            rw [hfact5, sigma_one_prime_pow (by norm_num : Nat.Prime 5)]
            decide
          have h31_edge := graph_closure n 5 31 hodd hperf h5_mem (by norm_num) (by decide) h31_dvd
          have h31_in : 31 ∈ ({3, 5, 13} : Finset ℕ) := by rw [← hpf_eq]; exact h31_edge.2.1
          simp at h31_in
    · simp [hL_eq] at hlen3

/-- **[Axe 4 — Théorème 4 (Jalon Niveau 1 — Borne inférieure inconditionnelle)]** :
Tout nombre parfait impair vérifie `3185325 ≤ n`, d'où `GoalNoOddPerfectBelowStmt 3185325`
par voie purement algébrique (zéro recherche exhaustive). -/
theorem no_odd_perfect_below_3185325 : GoalNoOddPerfectBelowStmt 3185325 := by
  intro n hlt hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have homega4 : 4 ≤ omega n := four_le_omega n hodd hperf
  have homega_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hm_card3 : 3 ≤ P.m.primeFactors.card := by
    change 3 ≤ omega P.m
    omega
  have h3rad : 3 * radical P.m ≤ P.m := (radical_bounds_of_steuerwald n hodd hperf P).1
  set Lm : List ℕ := P.m.primeFactors.sort (· ≤ ·)
  have hLm_len : 3 ≤ Lm.length := by rw [Finset.length_sort]; exact hm_card3
  have hLm_lt : Lm.Pairwise (· < ·) := pairwise_lt_sort P.m.primeFactors
  have hLm_prime : ∀ i (hi : i < Lm.length), Lm[i].Prime ∧ Odd Lm[i] ∧ 3 ≤ Lm[i] ∧ Lm[i] ∣ n := by
    intro i hi
    have hmem : Lm[i] ∈ P.m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hp : Lm[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd_m : Lm[i] ∣ P.m := Nat.dvd_of_mem_primeFactors hmem
    have hdvd_n : Lm[i] ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hdvd_m (by decide)) _
    have hodd_i : Odd Lm[i] := by
      rcases Nat.even_or_odd Lm[i] with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hdvd_n))
      · exact hod
    have := hp.two_le
    have := Nat.odd_iff.mp hodd_i
    exact ⟨hp, hodd_i, by omega, hdvd_n⟩
  set a := Lm[0]'(by omega)
  set b := Lm[1]'(by omega)
  set c := Lm[2]'(by omega)
  have hab : a < b := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
  have hbc : b < c := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
  have ha_info := hLm_prime 0 (by omega)
  have hb_info := hLm_prime 1 (by omega)
  have hc_info := hLm_prime 2 (by omega)
  have habc_le_rad : a * b * c ≤ radical P.m := by
    unfold radical
    have hsub : ({a, b, c} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hprod_eq : ∏ q ∈ ({a, b, c} : Finset ℕ), q = a * b * c := by
      rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega), mul_assoc]
    rw [← hprod_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
  have hn_ge : P.p * (3 * (a * b * c)) ^ 2 ≤ n := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hp_le : P.p ≤ P.p ^ P.α := by
      calc
        P.p = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα1
    have hm_ge : 3 * (a * b * c) ≤ P.m := le_trans (Nat.mul_le_mul_left 3 habc_le_rad) h3rad
    have hm2_ge : (3 * (a * b * c)) ^ 2 ≤ P.m ^ 2 := Nat.pow_le_pow_left hm_ge 2
    calc
      P.p * (3 * (a * b * c)) ^ 2 ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul hp_le hm2_ge
      _ = n := P.hn_eq.symm
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_ge13_of_ne5 : P.p ≠ 5 → 13 ≤ P.p := by
    intro hne5
    by_contra hlt13
    have := P.hp4
    have hcases : P.p = 1 ∨ P.p = 5 ∨ P.p = 9 := by omega
    rcases hcases with h1 | h5 | h9
    · exact P.hp_prime.ne_one h1
    · exact hne5 h5
    · exact absurd (h9 ▸ P.hp_prime) (by norm_num)
  have hge_bound : 3185325 ≤ n := by
    by_cases h3 : 3 ∣ n
    · by_cases h5 : 5 ∣ n
      · have h7 : ¬ (7 ∣ n) := by
          intro h7_dvd
          have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
          have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_dvd
          exact sylvester_not_dvd_105 n hodd hperf h105
        have ha_ge3 : 3 ≤ a := ha_info.2.2.1
        by_cases hp_eq5 : P.p = 5
        · have hb_ne5 : b ≠ 5 := by
            intro hb5
            have h5m : 5 ∈ P.m.primeFactors := by
              rw [← hb5]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
            have hp_not := (omega_and_radical_eq_of_params n P).2.1
            rw [hp_eq5] at hp_not
            exact hp_not h5m
          have hb_ne7 : b ≠ 7 := fun hb7 ↦ h7 (hb7 ▸ hb_info.2.2.2)
          have hb_ge11 : 11 ≤ b := by
            have hb5 : 5 ≤ b := prime_ge_5_of_gt_3 hb_info.1 (by omega)
            have hb7 : 7 ≤ b := prime_ge_7_of_gt_5 hb_info.1 (by omega)
            exact prime_ge_11_of_gt_7 hb_info.1 (by omega)
          have hc_ge13 : 13 ≤ c := prime_ge_13_of_gt_11 hc_info.1 (by omega)
          have hprod : 3 * 11 * 13 ≤ a * b * c :=
            Nat.mul_le_mul (Nat.mul_le_mul ha_ge3 hb_ge11) hc_ge13
          have hsq : (3 * (3 * 11 * 13)) ^ 2 ≤ (3 * (a * b * c)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
          have : 5 * (3 * (3 * 11 * 13)) ^ 2 ≤ P.p * (3 * (a * b * c)) ^ 2 :=
            Nat.mul_le_mul hp5 hsq
          omega
        · have hp13 : 13 ≤ P.p := hp_ge13_of_ne5 hp_eq5
          have hb_ge5 : 5 ≤ b := prime_ge_5_of_gt_3 hb_info.1 (by omega)
          have hc_ne7 : c ≠ 7 := fun hc7 ↦ h7 (hc7 ▸ hc_info.2.2.2)
          have hc_ge11 : 11 ≤ c := by
            have hc7 : 7 ≤ c := prime_ge_7_of_gt_5 hc_info.1 (by omega)
            exact prime_ge_11_of_gt_7 hc_info.1 (by omega)
          have hprod : 3 * 5 * 11 ≤ a * b * c :=
            Nat.mul_le_mul (Nat.mul_le_mul ha_ge3 hb_ge5) hc_ge11
          have hsq : (3 * (3 * 5 * 11)) ^ 2 ≤ (3 * (a * b * c)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
          have : 13 * (3 * (3 * 5 * 11)) ^ 2 ≤ P.p * (3 * (a * b * c)) ^ 2 :=
            Nat.mul_le_mul hp13 hsq
          omega
      · have hp13 : 13 ≤ P.p := hp_ge13_of_ne5 fun hp5 ↦ h5 (by
          rw [← hp5]
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _)
        have ha_ge3 : 3 ≤ a := ha_info.2.2.1
        have hb_ne5 : b ≠ 5 := fun hb5 ↦ h5 (hb5 ▸ hb_info.2.2.2)
        have hb_ge7 : 7 ≤ b := by
          have hb5 : 5 ≤ b := prime_ge_5_of_gt_3 hb_info.1 (by omega)
          exact prime_ge_7_of_gt_5 hb_info.1 (by omega)
        have hc_ge11 : 11 ≤ c := prime_ge_11_of_gt_7 hc_info.1 (by omega)
        have hprod : 3 * 7 * 11 ≤ a * b * c :=
          Nat.mul_le_mul (Nat.mul_le_mul ha_ge3 hb_ge7) hc_ge11
        have hsq : (3 * (3 * 7 * 11)) ^ 2 ≤ (3 * (a * b * c)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
        have : 13 * (3 * (3 * 7 * 11)) ^ 2 ≤ P.p * (3 * (a * b * c)) ^ 2 :=
          Nat.mul_le_mul hp13 hsq
        omega
    · have ha_ne3 : a ≠ 3 := fun ha3 ↦ h3 (ha3 ▸ ha_info.2.2.2)
      have ha_ge5 : 5 ≤ a := prime_ge_5_of_gt_3 ha_info.1 (by omega)
      have hb_ge7 : 7 ≤ b := prime_ge_7_of_gt_5 hb_info.1 (by omega)
      have hc_ge11 : 11 ≤ c := prime_ge_11_of_gt_7 hc_info.1 (by omega)
      have hprod : 5 * 7 * 11 ≤ a * b * c :=
        Nat.mul_le_mul (Nat.mul_le_mul ha_ge5 hb_ge7) hc_ge11
      have hsq : (3 * (5 * 7 * 11)) ^ 2 ≤ (3 * (a * b * c)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hprod) 2
      have : 5 * (3 * (5 * 7 * 11)) ^ 2 ≤ P.p * (3 * (a * b * c)) ^ 2 :=
        Nat.mul_le_mul hp5 hsq
      omega
  omega

instance : GoalNoOddPerfectBelow 3185325 := ⟨no_odd_perfect_below_3185325⟩

/-- **[Axe 4 — Théorème 5a (Seuil exact de Verrou D `rad(n) ^ 3 ≤ 8 * n`)]** :
Pour toute paramétrisation `P : OddPerfectParams n`, en notant `k := P.m / radical P.m`,
on a l'équivalence exacte :
`(radical n) ^ 3 ≤ 8 * n ↔ P.p ^ 3 * P.m ≤ 8 * P.p ^ P.α * k ^ 3`.
En particulier, si `P.p ^ 3 * P.m ≤ 216 * P.p ^ P.α`, alors `(radical n) ^ 3 ≤ 8 * n`. -/
theorem radical_cube_le_eight_mul_iff (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    ((radical n) ^ 3 ≤ 8 * n ↔ P.p ^ 3 * P.m ≤ 8 * P.p ^ P.α * (P.m / radical P.m) ^ 3) ∧
    (P.p ^ 3 * P.m ≤ 216 * P.p ^ P.α → (radical n) ^ 3 ≤ 8 * n) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set k : ℕ := P.m / radical P.m
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have h3rad : 3 * radical P.m ≤ P.m := (radical_bounds_of_steuerwald n hodd hperf P).1
  have hk_ge3 : 3 ≤ k := by
    have : 3 * radical P.m ≤ k * radical P.m := by rw [hm_eq]; exact h3rad
    exact Nat.le_of_mul_le_mul_right this hrad_pos
  have hk_pos : 0 < k := by omega
  have hiff : (radical n) ^ 3 ≤ 8 * n ↔ P.p ^ 3 * P.m ≤ 8 * P.p ^ P.α * k ^ 3 := by
    have hfactor : (radical n) ^ 3 * k = (P.p ^ 3 * P.m) * (radical P.m) ^ 2 := by
      calc
        (radical n) ^ 3 * k = P.p ^ 3 * (k * radical P.m) * (radical P.m) ^ 2 := by
          rw [hrad_n]; ring
        _ = (P.p ^ 3 * P.m) * (radical P.m) ^ 2 := by rw [hm_eq]
    have hfactorR : (8 * n) * k = (8 * P.p ^ P.α * k ^ 3) * (radical P.m) ^ 2 := by
      calc
        (8 * n) * k = 8 * (P.p ^ P.α * P.m ^ 2) * k := by
          have := P.hn_eq; exact congrArg (fun x ↦ 8 * x * k) this
        _ = 8 * (P.p ^ P.α * (k * radical P.m) ^ 2) * k := by rw [hm_eq]
        _ = (8 * P.p ^ P.α * k ^ 3) * (radical P.m) ^ 2 := by ring
    have hrad2_pos : 0 < (radical P.m) ^ 2 := pow_pos hrad_pos 2
    constructor
    · intro hle
      have h1 : (P.p ^ 3 * P.m) * (radical P.m) ^ 2 ≤ (8 * P.p ^ P.α * k ^ 3) * (radical P.m) ^ 2 := by
        rw [← hfactor, ← hfactorR]
        exact Nat.mul_le_mul_right k hle
      exact Nat.le_of_mul_le_mul_right h1 hrad2_pos
    · intro hle
      have h1 : (radical n) ^ 3 * k ≤ (8 * n) * k := by
        rw [hfactor, hfactorR]
        exact Nat.mul_le_mul_right _ hle
      exact Nat.le_of_mul_le_mul_right h1 hk_pos
  refine ⟨hiff, fun hsmall ↦ ?_⟩
  rw [hiff]
  have hk3 : 27 ≤ k ^ 3 := by
    calc
      27 = 3 ^ 3 := by decide
      _ ≤ k ^ 3 := Nat.pow_le_pow_left hk_ge3 3
  calc
    P.p ^ 3 * P.m ≤ 216 * P.p ^ P.α := hsmall
    _ = 8 * P.p ^ P.α * 27 := by ring
    _ ≤ 8 * P.p ^ P.α * k ^ 3 := Nat.mul_le_mul_left _ hk3

/-- **[Axe 4 — Théorème 5b (Couplage Luca–Pomerance + Steuerwald)]** :
Sous `LucaPomeranceRadicalStmt`, pour tout nombre parfait impair assez grand (`n ≥ N₀`),
on a `216 * P.p ^ P.α < P.p ^ 3 * P.m` (et pour `5 ≤ P.α`, `216 * P.p ^ (P.α - 3) < P.m`). -/
theorem luca_pomerance_forces_large_m (hLP : LucaPomeranceRadicalStmt) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      216 * P.p ^ P.α < P.p ^ 3 * P.m ∧ (5 ≤ P.α → 216 * P.p ^ (P.α - 3) < P.m) := by
  obtain ⟨N₀, hN₀⟩ := hLP
  refine ⟨N₀, fun n hn hodd hperf P ↦ ?_⟩
  have hrad_gt : 8 * n < (radical n) ^ 3 := hN₀ n hn hodd hperf
  have h1 : 216 * P.p ^ P.α < P.p ^ 3 * P.m := by
    by_contra hle
    have hrad_le := (radical_cube_le_eight_mul_iff n hodd hperf P).2 (Nat.le_of_not_lt hle)
    omega
  refine ⟨h1, fun hα5 ↦ ?_⟩
  have hpow : P.p ^ P.α = P.p ^ 3 * P.p ^ (P.α - 3) := by
    rw [← pow_add, show 3 + (P.α - 3) = P.α by omega]
  have hmul : P.p ^ 3 * (216 * P.p ^ (P.α - 3)) < P.p ^ 3 * P.m := by
    calc
      P.p ^ 3 * (216 * P.p ^ (P.α - 3)) = 216 * (P.p ^ 3 * P.p ^ (P.α - 3)) := by ring
      _ = 216 * P.p ^ P.α := by rw [← hpow]
      _ < P.p ^ 3 * P.m := h1
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem two_pow_le_lt_ten_pow {m k : ℕ} (hmk : m ≤ 3 * k) (hk : k ≠ 0) : 2 ^ m < 10 ^ k := by
  calc
    2 ^ m ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right Nat.zero_lt_two hmk
    _ = (2 ^ 3) ^ k := pow_mul 2 3 k
    _ < 10 ^ k := Nat.pow_lt_pow_left (by decide : 2 ^ 3 < 10) hk

/-- **[Axe 4 — Théorème 6a (Couplage fenêtre globale Nielsen 2003 + Ochem–Rao 2012)]** :
`NielsenUpperBoundStmt` (`n < 2 ^ (4 ^ ω(n))`) et `OchemRaoLowerBoundStmt` (`10 ^ 1500 < n`)
entraînent directement `7 ≤ omega n`. -/
theorem nielsen_ochem_rao_seven_le_omega
    (hNielsen : NielsenUpperBoundStmt) (hOR : OchemRaoLowerBoundStmt) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → 7 ≤ omega n := by
  intro n hodd hperf
  by_contra hlt
  have hle6 : omega n ≤ 6 := by omega
  have h1 : 10 ^ 1500 < n := (hOR n hodd hperf).1
  have h2 : n < 2 ^ (4 ^ omega n) := hNielsen n hodd hperf
  have h3 : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ 6) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.pow_le_pow_right (by decide : 0 < 4) hle6)
  have h4 : 2 ^ (4 ^ 6) < 10 ^ 1500 :=
    two_pow_le_lt_ten_pow (by decide : 4 ^ 6 ≤ 3 * 1500) (by decide)
  have hcontra : n < n :=
    calc
      n < 2 ^ (4 ^ omega n) := h2
      _ ≤ 2 ^ (4 ^ 6) := h3
      _ < 10 ^ 1500 := h4
      _ < n := h1
  exact lt_irrefl n hcontra

/-- **[Axe 4 — Théorème 6b]** Même une borne uniforme `ω(n) ≤ 6` (`GoalGlobalOmegaUpperBoundStmt 6`)
entre déjà en contradiction directe avec `NielsenUpperBoundStmt` + `OchemRaoLowerBoundStmt`. -/
theorem no_odd_perfect_of_omega_le_six_of_nielsen_ochem_rao
    (hNielsen : NielsenUpperBoundStmt) (hOR : OchemRaoLowerBoundStmt)
    (hUpper : GoalGlobalOmegaUpperBoundStmt 6) :
    ∀ n : ℕ, Odd n → ¬ Nat.Perfect n := by
  intro n hodd hperf
  have hge := nielsen_ochem_rao_seven_le_omega hNielsen hOR n hodd hperf
  have hle := hUpper n hodd hperf
  omega

/-- Sous-multiplicativité de `radical` : pour `a ≠ 0` et `b ≠ 0`,
`radical (a * b) ≤ radical a * radical b`. -/
theorem radical_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ≤ radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have hinter_pos : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).one_le
  have h := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
  calc
    ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      = (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * 1 := (mul_one _).symm
    _ ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
        Nat.mul_le_mul_left _ hinter_pos
    _ = (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := h

/-- Pour tout `a` et tout `e : ℕ`, `radical (a ^ e) ≤ radical a`. -/
theorem radical_pow_le {a : ℕ} (e : ℕ) : radical (a ^ e) ≤ radical a := by
  unfold radical
  rcases eq_or_ne e 0 with rfl | he
  · simp only [pow_zero, Nat.primeFactors_one, Finset.prod_empty]
    exact Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).one_le
  · rw [Nat.primeFactors_pow a he]

private theorem prime_dvd_finset_prod_exists' {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

/-- Pour tout `a ≠ 0` qui n'est pas sans facteur carré, `radical a < a`. -/
theorem radical_lt_self_of_not_squarefree {a : ℕ} (ha : a ≠ 0) (hnsf : ¬ Squarefree a) :
    radical a < a := by
  have hle : radical a ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (radical_dvd_self ha).1
  refine lt_of_le_of_ne hle fun heq ↦ hnsf ?_
  rw [Nat.squarefree_iff_factorization_le_one ha]
  intro q
  by_cases hq : q.Prime
  · by_cases hq_mem : q ∈ a.primeFactors
    · have hnot_sq : ¬ (q ^ 2 ∣ radical a) := by
        unfold radical
        rw [← Finset.mul_prod_erase a.primeFactors (fun p ↦ p) hq_mem, sq]
        intro hdvd
        have hq_dvd_rest : q ∣ ∏ p ∈ a.primeFactors.erase q, p :=
          (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
        obtain ⟨p, hp_mem, hqp⟩ :=
          prime_dvd_finset_prod_exists' (a.primeFactors.erase q) (fun p ↦ p) hq hq_dvd_rest
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
        have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
        exact (Finset.mem_erase.mp hp_mem).1 hpeq.symm
      rw [heq] at hnot_sq
      by_contra hgt
      have hge2 : 2 ≤ a.factorization q := by omega
      exact hnot_sq ((hq.pow_dvd_iff_le_factorization ha).mpr hge2)
    · have : a.factorization q = 0 := by
        by_contra hne
        exact hq_mem (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime a hq]
    omega

private theorem spoofValue_natAbs_ne_zero (F : SpoofFactorization) (hnz : ∀ x ∈ F, x.1 ≠ 0) :
    (spoofValue F).natAbs ≠ 0 := by
  induction F with
  | nil => simp [spoofValue]
  | cons y ys ih =>
    have hy0 : y.1 ≠ 0 := hnz y List.mem_cons_self
    have hys : (spoofValue ys).natAbs ≠ 0 :=
      ih fun x hx ↦ hnz x (List.mem_cons_of_mem y hx)
    simp only [spoofValue, List.map_cons, List.prod_cons, Int.natAbs_mul, Int.natAbs_pow]
    exact mul_ne_zero (pow_ne_zero y.2 (Int.natAbs_ne_zero.mpr hy0)) hys

/-- **[Axe 4 — Théorème 7a (Critère anti-*spoof* généralisé)]** :
Pour toute factorisation formelle `F : SpoofFactorization` à bases non nulles,
`radical (spoofValue F).natAbs ≤ spoofFormalBaseProduct F`. -/
theorem spoof_radical_le_formal (F : SpoofFactorization) (hnz : ∀ x ∈ F, x.1 ≠ 0) :
    radical (spoofValue F).natAbs ≤ spoofFormalBaseProduct F := by
  induction F with
  | nil =>
    simp [spoofValue, spoofFormalBaseProduct, radical]
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩
    have hb0 : b ≠ 0 := hnz (b, e) List.mem_cons_self
    have htl_nz : ∀ x ∈ tl, x.1 ≠ 0 := fun x hx ↦ hnz x (List.mem_cons_of_mem _ hx)
    have hval_tl_ne0 : (spoofValue tl).natAbs ≠ 0 := spoofValue_natAbs_ne_zero tl htl_nz
    have hb_nat0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
    have hval_cons : (spoofValue ((b, e) :: tl)).natAbs = b.natAbs ^ e * (spoofValue tl).natAbs := by
      simp [spoofValue, Int.natAbs_mul, Int.natAbs_pow]
    have hform_cons : spoofFormalBaseProduct ((b, e) :: tl) = b.natAbs * spoofFormalBaseProduct tl := by
      simp [spoofFormalBaseProduct]
    rw [hval_cons, hform_cons]
    have h1 := radical_mul_le (pow_ne_zero e hb_nat0) hval_tl_ne0
    have h2 : radical (b.natAbs ^ e) ≤ b.natAbs :=
      le_trans (radical_pow_le e) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb_nat0) (radical_dvd_self hb_nat0).1)
    exact le_trans h1 (Nat.mul_le_mul h2 (ih htl_nz))

/-- Dès qu'une base de `F` n'est pas sans facteur carré (comme `22021 = 19 ^ 2 * 61` dans
`descartesSpoof`), la chute du vrai radical par rapport au produit des bases formelles est
**stricte** : `radical (spoofValue F).natAbs < spoofFormalBaseProduct F`. -/
theorem spoof_radical_lt_formal_of_not_squarefree_base (F : SpoofFactorization)
    (hnz : ∀ x ∈ F, x.1 ≠ 0) (hnsf : ∃ x ∈ F, ¬ Squarefree x.1.natAbs) :
    radical (spoofValue F).natAbs < spoofFormalBaseProduct F := by
  induction F with
  | nil =>
    rcases hnsf with ⟨_, hx, _⟩
    simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩
    have hb0 : b ≠ 0 := hnz (b, e) List.mem_cons_self
    have htl_nz : ∀ x ∈ tl, x.1 ≠ 0 := fun x hx ↦ hnz x (List.mem_cons_of_mem _ hx)
    have hb_nat0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
    have hval_tl_ne0 : (spoofValue tl).natAbs ≠ 0 := spoofValue_natAbs_ne_zero tl htl_nz
    have hform_tl_pos : 0 < spoofFormalBaseProduct tl := by
      have hrad_pos := (radical_dvd_self hval_tl_ne0).2
      exact lt_of_lt_of_le hrad_pos (spoof_radical_le_formal tl htl_nz)
    have hval_cons : (spoofValue ((b, e) :: tl)).natAbs = b.natAbs ^ e * (spoofValue tl).natAbs := by
      simp [spoofValue, Int.natAbs_mul, Int.natAbs_pow]
    have hform_cons : spoofFormalBaseProduct ((b, e) :: tl) = b.natAbs * spoofFormalBaseProduct tl := by
      simp [spoofFormalBaseProduct]
    rw [hval_cons, hform_cons]
    have h1 := radical_mul_le (pow_ne_zero e hb_nat0) hval_tl_ne0
    rcases hnsf with ⟨x, hx_mem, hx_nsf⟩
    rcases List.mem_cons.mp hx_mem with rfl | hx_tl
    · have hstrict : radical (b.natAbs ^ e) < b.natAbs :=
        lt_of_le_of_lt (radical_pow_le e) (radical_lt_self_of_not_squarefree hb_nat0 hx_nsf)
      have htl_le := spoof_radical_le_formal tl htl_nz
      calc
        radical (b.natAbs ^ e * (spoofValue tl).natAbs)
          ≤ radical (b.natAbs ^ e) * radical (spoofValue tl).natAbs := h1
        _ ≤ radical (b.natAbs ^ e) * spoofFormalBaseProduct tl := Nat.mul_le_mul_left _ htl_le
        _ < b.natAbs * spoofFormalBaseProduct tl := Nat.mul_lt_mul_of_pos_right hstrict hform_tl_pos
    · have hstrict_tl : radical (spoofValue tl).natAbs < spoofFormalBaseProduct tl :=
        ih htl_nz ⟨x, hx_tl, hx_nsf⟩
      have hb_le : radical (b.natAbs ^ e) ≤ b.natAbs :=
        le_trans (radical_pow_le e) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb_nat0) (radical_dvd_self hb_nat0).1)
      have hb_pos : 0 < b.natAbs := Nat.pos_of_ne_zero hb_nat0
      calc
        radical (b.natAbs ^ e * (spoofValue tl).natAbs)
          ≤ radical (b.natAbs ^ e) * radical (spoofValue tl).natAbs := h1
        _ ≤ b.natAbs * radical (spoofValue tl).natAbs := Nat.mul_le_mul_right _ hb_le
        _ < b.natAbs * spoofFormalBaseProduct tl := Nat.mul_lt_mul_of_pos_left hstrict_tl hb_pos

private theorem not_perfect_of_coprime_factor {N a b : ℕ} (hN_pos : 0 < N) (hN : N = a * b)
    (hcop : Nat.Coprime a b) (hnot : ¬ (σ 1 a ∣ 2 * N)) : ¬ Nat.Perfect N := by
  intro hperf
  have hσ : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN_pos).mp hperf
  have hmul : σ 1 N = σ 1 a * σ 1 b := by
    rw [hN]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  apply hnot
  rw [← hσ, hmul]
  exact dvd_mul_right (σ 1 a) (σ 1 b)

/-- **[Axe 4 — Théorème 7b (Valeur exacte du radical et non-perfection du *spoof* de Descartes)]** :
Pour `descartesSpoof` (`3² · 7² · 11² · 13² · 22021¹ = 198585576189`) :
- `radical (spoofValue descartesSpoof).natAbs = 3480477` ;
- `¬ Nat.Perfect (spoofValue descartesSpoof).natAbs` (car `19 ^ 2 ‖ 198585576189` introduit
  `σ 1 (19 ^ 2) = 381 = 3 * 127 ∤ 2 * 198585576189`). -/
theorem descartesSpoof_true_radical_eq_and_not_perfect :
    radical (spoofValue descartesSpoof).natAbs = 3480477 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue
    norm_num
  rw [hval]
  constructor
  · have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by norm_num
    have hpf : (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
      apply Finset.Subset.antisymm
      · intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by
          rw [← hfact]
          exact Nat.dvd_of_mem_primeFactors hp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hp_prime.dvd_mul.mp hp_dvd with h | h61
        · rcases hp_prime.dvd_mul.mp h with h | h19
          · rcases hp_prime.dvd_mul.mp h with h | h13
            · rcases hp_prime.dvd_mul.mp h with h | h11
              · rcases hp_prime.dvd_mul.mp h with h3 | h7
                · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp
                    (hp_prime.dvd_of_dvd_pow h3))
                · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp
                    (hp_prime.dvd_of_dvd_pow h7)))
              · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp
                  (hp_prime.dvd_of_dvd_pow h11))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl
                ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp
                  (hp_prime.dvd_of_dvd_pow h13)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp
                (hp_prime.dvd_of_dvd_pow h19))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h61)))))
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, ⟨66195192063, by norm_num⟩, by norm_num⟩
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, ⟨28369368027, by norm_num⟩, by norm_num⟩
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, ⟨18053234199, by norm_num⟩, by norm_num⟩
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, ⟨15275813553, by norm_num⟩, by norm_num⟩
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, ⟨10451872431, by norm_num⟩, by norm_num⟩
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, ⟨3255501249, by norm_num⟩, by norm_num⟩
    unfold radical
    rw [hpf]
    decide
  · have hσ19 : σ 1 (19 ^ 2) = 381 := by
      rw [sigma_one_prime_pow (by norm_num : Nat.Prime 19)]
      simp [sum_range_succ]
    refine not_perfect_of_coprime_factor (a := 19 ^ 2) (b := 550098549)
      (by norm_num) (by norm_num) ?_ ?_
    · exact Nat.Coprime.pow_left 2 ((by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr (by omega))
    · rw [hσ19]
      omega

end Strategy.Proofs
