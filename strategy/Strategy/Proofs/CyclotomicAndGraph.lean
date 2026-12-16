module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.NormNum.Prime
public import Strategy.CyclotomicAndGraphTrack
public import Strategy.Proofs.DrisAndIndex

/-!
# Preuves de l'Axe 3 (`Strategy.CyclotomicAndGraphTrack`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) :
1. `cyclotomic_sigma_factorization` (`GoalCyclotomicSigmaFactorizationStmt`, inconditionnel) ;
2. `graph_closure` (`GoalGraphClosureStmt`, inconditionnel) ;
3. `cyclotomic_prime_dvd_intrinsic_or_mod_eq_one` : caractérisation des diviseurs premiers de
   `Φ_d(q)` (primitifs `r % d = 1` vs unique premier intrinsèque `r = P⁺(d)` sans carré) ;
4. `zsigmondy_primitive_divisor` (`GoalZsigmondyPrimitiveDivisorStmt`, théorème élémentaire de
   Bang–Zsigmondy pour tout premier impair `q` et `3 ≤ d`, inconditionnel) ;
5. `cyclotomic_graph_edge_of_dvd_succ` : fusion des trois jalons de Niveau 1 donnant des arêtes
   primitives `q → r` (`r ≠ q`, `r % d = 1`) dans le graphe dirigé `G(n)` ;
6. `primeFactorGraph_no_self_loop_and_no_sink` & `primeFactorGraph_has_directed_cycle` : `G(n)` est
   sans boucle et sans puits, donc contient un cycle dirigé de longueur `≥ 2` ;
7. `no_odd_perfect_squarefree_m` (**Théorème de Steuerwald, 1937**) : inexistence inconditionnelle
   d'un nombre parfait impair avec `m` sans facteur carré (`∀ q ∈ m.primeFactors, v_q(m) ≤ 1`),
   couplant l'Axe 3 et `index_one_forces_square_sigma_component` (Axe 2) ;
8. Décharge inconditionnelle de `GoalGRHBoundedEvenExponentsImpossible` pour `E = 0` et `E = 1`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-- **[Axe 3 — Théorème 1 (Jalon Niveau 1, inconditionnel)]** Factorisation cyclotomique exacte
de `σ 1 (q ^ e)` dans `ℤ` : `(σ 1 (q ^ e) : ℤ) = ∏_{d ∣ (e + 1), d > 1} Φ_d(q)`. -/
theorem cyclotomic_sigma_factorization : GoalCyclotomicSigmaFactorizationStmt := by
  intro q e hq
  rw [sigma_one_prime_pow hq]
  have hpoly := Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos e) ℤ
  have heval := congrArg (Polynomial.evalRingHom (q : ℤ)) hpoly
  simp only [map_prod, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X] at heval
  rw [heval]
  push_cast
  rfl

instance : GoalCyclotomicSigmaFactorization := ⟨cyclotomic_sigma_factorization⟩

/-- **[Axe 3 — Théorème 2 (Jalon Niveau 1, inconditionnel)]** Fermeture du graphe dirigé `G(n)` :
tout diviseur premier impair `r` de `σ 1 (q ^ n.factorization q)` appartient encore à
`n.primeFactors`. -/
theorem graph_closure : GoalGraphClosureStmt := by
  intro n q r _ hperf hq hr_prime hr_odd hr_dvd
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hsigma : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσq_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← hsigma, sigma_one_eq_prod_primeFactors hn0]
    exact Finset.dvd_prod_of_mem _ hq
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans hr_dvd hσq_dvd
  have hr_dvd_n : r ∣ n := by
    rcases hr_prime.dvd_mul.mp hr_dvd_2n with hr2 | hrn
    · exfalso
      have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).mp hr2
      rw [hr_eq2] at hr_odd
      exact (Nat.not_odd_iff_even.mpr even_two) hr_odd
    · exact hrn
  exact ⟨hq, Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, hn0⟩, hr_dvd⟩

instance : GoalGraphClosure := ⟨graph_closure⟩

private theorem cyclotomic_eval_dvd_geom_sum_of_proper_dvd {q c d : ℕ}
    (hq2 : 2 ≤ q) (hc_pos : 0 < c) (hc_dvd : c ∣ d) (hc_lt : c < d) :
    (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∣
      ∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i := by
  have hd0 : d ≠ 0 := by omega
  have hpoly := Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ hc_dvd hd0
  have heval := congrArg (Polynomial.evalRingHom (q : ℤ)) hpoly
  simp only [map_mul, map_sub, map_pow, map_one, map_prod,
    Polynomial.coe_evalRingHom, Polynomial.eval_X] at heval
  have hgeom : ((q : ℤ) ^ c - 1) * ∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i = (q : ℤ) ^ d - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hc_dvd]
  have hqc_gt1 : 1 < q ^ c := by
    have hq1 : 1 < q := by omega
    calc
      1 < q := hq1
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ c := Nat.pow_le_pow_right (by omega) hc_pos
  have hqc_ne : (q : ℤ) ^ c - 1 ≠ 0 := by
    have : (1 : ℤ) < (q : ℤ) ^ c := by exact_mod_cast hqc_gt1
    omega
  have hprod_eq :
      ∏ x ∈ d.divisors \ c.divisors, (Polynomial.cyclotomic x ℤ).eval (q : ℤ) =
        ∑ i ∈ range (d / c), ((q : ℤ) ^ c) ^ i :=
    mul_left_cancel₀ hqc_ne (heval.trans hgeom.symm)
  rw [← hprod_eq]
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
  refine ⟨⟨dvd_rfl, hd0⟩, ?_⟩
  rintro ⟨hd_dvd_c, _⟩
  have := Nat.le_of_dvd hc_pos hd_dvd_c
  omega

private theorem not_prime_sq_dvd_geom_sum_of_mod_one {r A : ℕ} (hr : r.Prime) (hr_odd : Odd r)
    (hA : A % r = 1) : ¬ ((r : ℤ) ^ 2 ∣ ∑ i ∈ range r, (A : ℤ) ^ i) := by
  set t : ℕ := A / r
  have hA_eq : A = 1 + t * r := by
    have hdiv := Nat.div_add_mod A r
    have hmul : r * t + 1 = A := by simpa [t, hA] using hdiv
    rw [mul_comm] at hmul
    omega
  have hr2_zero : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
    have : ((r ^ 2 : ℕ) : ZMod (r ^ 2)) = 0 := ZMod.natCast_self (r ^ 2)
    simpa [sq] using this
  have hpow : ∀ i : ℕ, (A : ZMod (r ^ 2)) ^ i =
      1 + (i : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (A : ZMod (r ^ 2)) i, ih]
      have hA_z : (A : ZMod (r ^ 2)) = 1 + (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) := by
        rw [hA_eq]
        push_cast
        rfl
      rw [hA_z]
      calc
        (1 + (i : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) *
            (1 + (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)))
          = 1 + ((i : ZMod (r ^ 2)) + 1) * (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) +
              (i : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) ^ 2 *
                ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) := by ring
        _ = 1 + ((i + 1 : ℕ) : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) := by
              rw [hr2_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hsum : (∑ i ∈ range r, (A : ZMod (r ^ 2)) ^ i) = (r : ZMod (r ^ 2)) := by
    simp_rw [hpow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hmul_sum :
        ∑ x ∈ range r, (x : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) =
          ((∑ x ∈ range r, x : ℕ) : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hmul_sum, Finset.sum_range_id]
    have heven : Even (r - 1) := by
      have := Nat.odd_iff.mp hr_odd
      exact Nat.even_iff.mpr (by omega)
    rcases heven with ⟨k, hk⟩
    have hdiv2 : r * (r - 1) / 2 = r * k := by
      have : r * (r - 1) = 2 * (r * k) := by rw [hk]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv2]
    push_cast
    calc
      (r : ZMod (r ^ 2)) + (r : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) *
          (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))
        = (r : ZMod (r ^ 2)) + (k : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) *
            ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) := by ring
      _ = (r : ZMod (r ^ 2)) := by rw [hr2_zero, mul_zero, add_zero]
  intro hdvd
  have hcast_dvd : ((r ^ 2 : ℕ) : ℤ) ∣ ∑ i ∈ range r, (A : ℤ) ^ i := by
    simpa [Nat.cast_pow] using hdvd
  have h0 : ((∑ i ∈ range r, (A : ℤ) ^ i : ℤ) : ZMod (r ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hcast_dvd
  have h0' : (∑ i ∈ range r, (A : ZMod (r ^ 2)) ^ i) = 0 := by
    simpa [Int.cast_sum, Int.cast_pow, Int.cast_natCast] using h0
  rw [hsum] at h0'
  have hr2_dvd_r : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp h0'
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd hr.pos hr2_dvd_r
  have hr2 : 2 ≤ r := hr.two_le
  nlinarith

/-- **[Axe 3 — Théorème 3 (Caractérisation des diviseurs premiers de `Φ_d(q)`)]** :
Pour tout nombre premier impair `q`, tout `3 ≤ d`, et tout nombre premier `r` tel que
`(r : ℤ) ∣ Φ_d(q)`, soit `r` est un diviseur premier primitif (`r % d = 1`), soit `r` est
l'unique plus grand facteur premier de `d` (`r ∣ d` et `∀ p' ∈ d.primeFactors, p' ≤ r`) et
`¬ ((r : ℤ) ^ 2 ∣ Φ_d(q))`. -/
theorem cyclotomic_prime_dvd_intrinsic_or_mod_eq_one {q d r : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hd3 : 3 ≤ d) (hr : r.Prime)
    (hdvd : (r : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) :
    r % d = 1 ∨
      (r ∣ d ∧ (∀ p' ∈ d.primeFactors, p' ≤ r) ∧
        ¬ ((r : ℤ) ^ 2 ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ))) := by
  have : Fact r.Prime := ⟨hr⟩
  have hroot : (Polynomial.cyclotomic d (ZMod r)).IsRoot ((Nat.castRingHom (ZMod r)) q) := by
    rw [Polynomial.IsRoot.def]
    have h0 : (Int.castRingHom (ZMod r)) ((Polynomial.cyclotomic d ℤ).eval (q : ℤ)) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hdvd
    have hev := Polynomial.cyclotomic.eval_apply (q : ℤ) d (Int.castRingHom (ZMod r))
    simpa using hev.trans h0
  set u : (ZMod r)ˣ := ZMod.unitOfCoprime q (Polynomial.coprime_of_root_cyclotomic hroot)
  set k : ℕ := orderOf u
  have hk_dvd_d : k ∣ d := Polynomial.orderOf_root_cyclotomic_dvd hroot
  have hk_dvd_r1 : k ∣ r - 1 := by
    have hord := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units r] at hord
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd_d (by omega)
  have hpow_one : ∀ c : ℕ, k ∣ c → (q : ZMod r) ^ c = 1 := by
    intro c hkc
    have huc : u ^ c = 1 := orderOf_dvd_iff_pow_eq_one.mp hkc
    have hval := congrArg Units.val huc
    simpa [u, ZMod.coe_unitOfCoprime] using hval
  by_cases hkd : k = d
  · left
    rw [hkd] at hk_dvd_r1
    rcases hk_dvd_r1 with ⟨t, ht⟩
    have hr2 : 2 ≤ r := hr.two_le
    have hr_eq : r = d * t + 1 := by omega
    rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
  · right
    set m : ℕ := d / k
    have hkm : k * m = d := Nat.mul_div_cancel' hk_dvd_d
    have hm_ge2 : 2 ≤ m := by
      have hm_ne0 : m ≠ 0 := by
        intro hm0; rw [hm0, mul_zero] at hkm; omega
      have hm_ne1 : m ≠ 1 := by
        intro hm1; rw [hm1, mul_one] at hkm; exact hkd hkm
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hm_ne0) hm_ne1.symm)
    have hp_dvd_m_eq_r : ∀ p₁ : ℕ, p₁.Prime → p₁ ∣ m → p₁ = r := by
      intro p₁ hp₁ hp₁_dvd_m
      set c : ℕ := d / p₁
      have hp₁_dvd_d : p₁ ∣ d := dvd_trans hp₁_dvd_m ⟨k, by rw [← hkm, mul_comm]⟩
      have hcp₁ : c * p₁ = d := Nat.div_mul_cancel hp₁_dvd_d
      have hc_dvd_d : c ∣ d := ⟨p₁, hcp₁.symm⟩
      have hc_pos : 0 < c := by
        by_contra hc0
        have : c = 0 := Nat.eq_zero_of_not_pos hc0
        rw [this, zero_mul] at hcp₁
        omega
      have hc_lt_d : c < d := by
        have hp₁_ge2 : 2 ≤ p₁ := hp₁.two_le
        nlinarith
      have hdc : d / c = p₁ := by
        rw [← hcp₁, Nat.mul_div_right _ hc_pos]
      have hk_dvd_c : k ∣ c := by
        rcases hp₁_dvd_m with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have h1 : (k * w) * p₁ = c * p₁ := by
          calc
            (k * w) * p₁ = k * (p₁ * w) := by ring
            _ = k * m := by rw [← hw]
            _ = d := hkm
            _ = c * p₁ := hcp₁.symm
        exact (Nat.mul_right_cancel hp₁.pos h1).symm
      have hgeom_dvd := cyclotomic_eval_dvd_geom_sum_of_proper_dvd hq.two_le hc_pos hc_dvd_d hc_lt_d
      rw [hdc] at hgeom_dvd
      have hr_dvd_sum : (r : ℤ) ∣ ∑ i ∈ range p₁, ((q : ℤ) ^ c) ^ i := dvd_trans hdvd hgeom_dvd
      have hsum_zero : ((∑ i ∈ range p₁, ((q : ℤ) ^ c) ^ i : ℤ) : ZMod r) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hr_dvd_sum
      have hsum_zmod : (∑ i ∈ range p₁, ((q : ZMod r) ^ c) ^ i) = 0 := by
        simpa [Int.cast_sum, Int.cast_pow, Int.cast_natCast] using hsum_zero
      rw [hpow_one c hk_dvd_c] at hsum_zmod
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_zmod
      have hr_dvd_p1 : r ∣ p₁ := (ZMod.natCast_eq_zero_iff p₁ r).mp hsum_zmod
      exact ((Nat.prime_dvd_prime_iff_eq hr hp₁).mp hr_dvd_p1).symm
    obtain ⟨p₀, hp₀_prime, hp₀_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hr_dvd_m : r ∣ m := by
      have := hp_dvd_m_eq_r p₀ hp₀_prime hp₀_dvd_m
      rwa [this] at hp₀_dvd_m
    have hr_dvd_d : r ∣ d := dvd_trans hr_dvd_m ⟨k, by rw [← hkm, mul_comm]⟩
    have hmax : ∀ p' ∈ d.primeFactors, p' ≤ r := by
      intro p' hp'
      have hp'_prime : p'.Prime := Nat.prime_of_mem_primeFactors hp'
      have hp'_dvd_d : p' ∣ k * m := by
        rw [hkm]
        exact Nat.dvd_of_mem_primeFactors hp'
      rcases hp'_prime.dvd_mul.mp hp'_dvd_d with hp'_k | hp'_m
      · have hr1_pos : 0 < r - 1 := by have := hr.two_le; omega
        have hp'_le_k : p' ≤ k := Nat.le_of_dvd hk_pos hp'_k
        have hk_le_r1 : k ≤ r - 1 := Nat.le_of_dvd hr1_pos hk_dvd_r1
        omega
      · have := hp_dvd_m_eq_r p' hp'_prime hp'_m
        omega
    have hnot_sq : ¬ ((r : ℤ) ^ 2 ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ)) := by
      set c : ℕ := d / r
      have hcr : c * r = d := Nat.div_mul_cancel hr_dvd_d
      have hc_dvd_d : c ∣ d := ⟨r, hcr.symm⟩
      have hc_pos : 0 < c := by
        by_contra hc0
        have : c = 0 := Nat.eq_zero_of_not_pos hc0
        rw [this, zero_mul] at hcr
        omega
      have hc_lt_d : c < d := by
        have hr2 : 2 ≤ r := hr.two_le
        nlinarith
      have hdc : d / c = r := by
        rw [← hcr, Nat.mul_div_right _ hc_pos]
      have hk_dvd_c : k ∣ c := by
        rcases hr_dvd_m with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have h1 : (k * w) * r = c * r := by
          calc
            (k * w) * r = k * (r * w) := by ring
            _ = k * m := by rw [← hw]
            _ = d := hkm
            _ = c * r := hcr.symm
        exact (Nat.mul_right_cancel hr.pos h1).symm
      have hgeom_dvd := cyclotomic_eval_dvd_geom_sum_of_proper_dvd hq.two_le hc_pos hc_dvd_d hc_lt_d
      rw [hdc] at hgeom_dvd
      intro hsq_dvd
      have hsq_sum : (r : ℤ) ^ 2 ∣ ∑ i ∈ range r, ((q ^ c : ℕ) : ℤ) ^ i := by
        have := dvd_trans hsq_dvd hgeom_dvd
        simpa [Nat.cast_pow] using this
      by_cases hr2 : r = 2
      · subst hr2
        have hk1 : k = 1 := by
          have : k ∣ 1 := by simpa using hk_dvd_r1
          exact Nat.eq_one_of_dvd_one this
        have hm_eq_d : m = d := by rw [← hkm, hk1, one_mul]
        have hc_ge2 : 2 ≤ c := by omega
        obtain ⟨p₂, hp₂_prime, hp₂_dvd_c⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
        have hp₂_dvd_m : p₂ ∣ m := by
          rw [hm_eq_d]
          exact dvd_trans hp₂_dvd_c hc_dvd_d
        have hp₂_eq2 : p₂ = 2 := hp_dvd_m_eq_r p₂ hp₂_prime hp₂_dvd_m
        have h2_dvd_c : 2 ∣ c := by rwa [hp₂_eq2] at hp₂_dvd_c
        rcases h2_dvd_c with ⟨c', hc'⟩
        have hqc_odd : Odd (q ^ c') := hq_odd.pow
        rcases hqc_odd with ⟨b, hb⟩
        have hqc_sq : q ^ c = 4 * (b ^ 2 + b) + 1 := by
          rw [hc', mul_comm 2 c', pow_mul, hb]
          ring
        have h4_dvd : (4 : ℤ) ∣ 1 + (q ^ c : ℤ) := by
          have hsum2 : ∑ i ∈ range 2, ((q ^ c : ℕ) : ℤ) ^ i = 1 + (q ^ c : ℤ) := by
            simp [sum_range_succ]
          rw [hsum2] at hsq_sum
          simpa using hsq_sum
        have h4_nat : 4 ∣ 1 + q ^ c := by
          have : ((4 : ℕ) : ℤ) ∣ ((1 + q ^ c : ℕ) : ℤ) := by
            simpa [Nat.cast_add, Nat.cast_one] using h4_dvd
          exact Int.natCast_dvd_natCast.mp this
        rw [hqc_sq] at h4_nat
        omega
      · have hr_odd : Odd r := hr.odd_of_ne_two hr2
        have hqc_zmod : ((q ^ c : ℕ) : ZMod r) = 1 := by
          simpa [Nat.cast_pow] using hpow_one c hk_dvd_c
        have hqc_mod : q ^ c % r = 1 := by
          have h1 : 1 ≤ q ^ c := Nat.one_le_pow c q hq.pos
          have hsub : ((q ^ c - 1 : ℕ) : ZMod r) = 0 := by
            rw [Nat.cast_sub h1, hqc_zmod, Nat.cast_one, sub_self]
          have hdvd_sub : r ∣ q ^ c - 1 := (ZMod.natCast_eq_zero_iff _ r).mp hsub
          rcases hdvd_sub with ⟨w, hw⟩
          have hqc_eq : q ^ c = r * w + 1 := by omega
          rw [hqc_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.one_lt]
        exact not_prime_sq_dvd_geom_sum_of_mod_one hr hr_odd hqc_mod hsq_sum
    exact ⟨hr_dvd_d, hmax, hnot_sq⟩

private theorem le_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      simp only [Nat.add_sub_cancel]
      omega

/-- **[Axe 3 — Théorème 4 (Jalon Niveau 1 — Bang–Zsigmondy, inconditionnel)]** :
Pour tout nombre premier impair `q` et tout `3 ≤ d`, il existe un nombre premier `r` tel que
`(r : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ)` et `r % d = 1`. -/
theorem zsigmondy_primitive_divisor : GoalZsigmondyPrimitiveDivisorStmt := by
  intro q d hq hq_odd hd3
  by_contra hnone
  set M : ℕ := ((Polynomial.cyclotomic d ℤ).eval (q : ℤ)).natAbs
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  have hM_gt : 2 ^ d.totient < M := by
    have hlt := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval (by omega : 1 < d) hq.ne_one
    have hle : 2 ^ d.totient ≤ (q - 1) ^ d.totient := Nat.pow_le_pow_left (by omega) d.totient
    exact lt_of_le_of_lt hle hlt
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM_gt
  have hM_gt1 : 1 < M := by
    have h1 : 1 ≤ 2 ^ d.totient := Nat.one_le_pow d.totient 2 (by decide)
    omega
  have hintr : ∀ r ∈ M.primeFactors,
      r ∣ d ∧ (∀ p' ∈ d.primeFactors, p' ≤ r) ∧ M.factorization r = 1 := by
    intro r hr_mem
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_M : r ∣ M := Nat.dvd_of_mem_primeFactors hr_mem
    have hr_dvd_Z : (r : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ) :=
      Int.natCast_dvd.mpr hr_dvd_M
    have hr_ne1 : r % d ≠ 1 := fun h1 ↦ hnone ⟨r, hr_prime, hr_dvd_Z, h1⟩
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq hq_odd hd3 hr_prime hr_dvd_Z with
      h1 | ⟨hr_dvd_d, hmax, hnot_sq⟩
    · exact absurd h1 hr_ne1
    · have hnot_sq_M : ¬ (r ^ 2 ∣ M) := by
        intro hsqM
        apply hnot_sq
        have : ((r ^ 2 : ℕ) : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ) :=
          Int.natCast_dvd.mpr hsqM
        simpa [Nat.cast_pow] using this
      have hfact_pos : 1 ≤ M.factorization r := by
        have hne : M.factorization r ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hr_mem
        omega
      have hfact_le1 : M.factorization r ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ M.factorization r := by omega
        exact hnot_sq_M ((hr_prime.pow_dvd_iff_le_factorization hM_pos.ne').mpr hge2)
      exact ⟨hr_dvd_d, hmax, by omega⟩
  obtain ⟨r, hr_mem⟩ := Nat.nonempty_primeFactors.mpr hM_gt1
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_info := hintr r hr_mem
  have hpf_eq : M.primeFactors = {r} := by
    ext r'
    simp only [Finset.mem_singleton]
    constructor
    · intro hr'_mem
      have hr'_prime : r'.Prime := Nat.prime_of_mem_primeFactors hr'_mem
      have hr'_info := hintr r' hr'_mem
      have hr_in_d : r ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_info.1, by omega⟩
      have hr'_in_d : r' ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr'_prime, hr'_info.1, by omega⟩
      exact le_antisymm (hr_info.2.1 r' hr'_in_d) (hr'_info.2.1 r hr_in_d)
    · rintro rfl
      exact hr_mem
  have hM_eq_r : M = r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton, hr_info.2.2, pow_one]
  have hr_sub_le_tot : r - 1 ≤ d.totient := by
    have hdvd_tot : r.totient ∣ d.totient := Nat.totient_dvd_of_dvd hr_info.1
    rw [Nat.totient_prime hr_prime] at hdvd_tot
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  have hr_le_pow : r ≤ 2 ^ d.totient :=
    le_trans (le_two_pow_sub_one hr_prime.one_le) (Nat.pow_le_pow_right (by decide) hr_sub_le_tot)
  omega

instance : GoalZsigmondyPrimitiveDivisor := ⟨zsigmondy_primitive_divisor⟩

private theorem odd_of_mem_primeFactors_of_odd {n q : ℕ} (hodd : Odd n) (hq : q ∈ n.primeFactors) :
    Odd q := by
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  rcases Nat.even_or_odd q with hqev | hqod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hqev) hqdvd))
  · exact hqod

/-- **[Axe 3 — Théorème 5 (Fusion des trois jalons de Niveau 1)]** :
Pour tout nombre parfait impair `n`, tout `q ∈ n.primeFactors`, et tout diviseur `d ∣ (v_q(n) + 1)`
avec `3 ≤ d`, il existe un sommet `r ≠ q` relié par une arête `q → r` dans `G(n)` tel que
`r % d = 1`. -/
theorem cyclotomic_graph_edge_of_dvd_succ (n q d : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) (hd3 : 3 ≤ d) (hd_dvd : d ∣ n.factorization q + 1) :
    ∃ r : ℕ, r ≠ q ∧ primeFactorGraphEdge n q r ∧ r % d = 1 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_mem_primeFactors_of_odd hodd hq
  obtain ⟨r, hr_prime, hr_dvd_phi, hr_mod⟩ := zsigmondy_primitive_divisor q d hq_prime hq_odd hd3
  have hr_ne2 : r ≠ 2 := by
    intro h2
    rw [h2, Nat.mod_eq_of_lt (by omega : 2 < d)] at hr_mod
    omega
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have hphi_dvd_sigma :
      (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ n.factorization q) : ℤ) := by
    rw [cyclotomic_sigma_factorization q (n.factorization q) hq_prime]
    refine Finset.dvd_prod_of_mem _ ?_
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨by omega, hd_dvd, Nat.succ_ne_zero _⟩
  have hr_dvd_sigma : r ∣ σ 1 (q ^ n.factorization q) :=
    Int.natCast_dvd_natCast.mp (dvd_trans hr_dvd_phi hphi_dvd_sigma)
  have hedge : primeFactorGraphEdge n q r :=
    graph_closure n q r hodd hperf hq hr_prime hr_odd hr_dvd_sigma
  have hr_ne_q : r ≠ q := by
    intro hreq
    rw [hreq] at hr_dvd_sigma
    have hcop := coprime_prime_sigma_one_prime_pow hq_prime (n.factorization q)
    exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd_sigma)
  exact ⟨r, hr_ne_q, hedge, hr_mod⟩

/-- **[Axe 3 — Théorème 6a (Propriétés structurelles de `G(n)`)]** :
Pour tout nombre parfait impair `n`, le graphe dirigé `G(n)` est **sans boucle** et **sans puits**
(tout facteur premier `q ∈ n.primeFactors` possède au moins un successeur `r ≠ q`). -/
theorem primeFactorGraph_no_self_loop_and_no_sink (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (∀ q : ℕ, ¬ primeFactorGraphEdge n q q) ∧
    (∀ q ∈ n.primeFactors, ∃ r : ℕ, r ≠ q ∧ primeFactorGraphEdge n q r) := by
  have hno_loop : ∀ q : ℕ, ¬ primeFactorGraphEdge n q q := by
    intro q ⟨hq_mem, _, hq_dvd⟩
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hcop := coprime_prime_sigma_one_prime_pow hq_prime (n.factorization q)
    have h1 : q ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hq_dvd
    exact hq_prime.not_dvd_one h1
  refine ⟨hno_loop, ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  intro q hq_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hfact_n : n.factorization q = (P.p ^ P.α).factorization q + 2 * P.m.factorization q := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow]
    simp
  by_cases hqp : q = P.p
  · subst hqp
    have hpm_fact0 : P.m.factorization P.p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hdvd
      exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
    have hfact_p : n.factorization P.p = P.α := by
      rw [hfact_n, hpm_fact0, mul_zero, add_zero, P.hp_prime.factorization_pow]
      simp
    have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hcases with hα1 | hα5
    · set t : ℕ := (P.p + 1) / 2
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      have h2t : P.p + 1 = 2 * t := by have := P.hp4; omega
      have ht_odd : Odd t := by
        have := P.hp4
        exact Nat.odd_iff.mpr (by omega)
      have ht_ge3 : 3 ≤ t := by omega
      obtain ⟨r, hr_prime, hr_dvd_t⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
      have hr_odd : Odd r := by
        rcases Nat.even_or_odd r with hrev | hrod
        · exfalso
          exact (Nat.not_even_iff_odd.mpr ht_odd)
            (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hrev) hr_dvd_t))
        · exact hrod
      have hr_dvd_σp : r ∣ σ 1 (P.p ^ n.factorization P.p) := by
        rw [hfact_p, hα1, pow_one, sigma_one_apply, P.hp_prime.divisors]
        simp only [Finset.sum_pair P.hp_prime.ne_one.symm]
        rw [add_comm, h2t]
        exact dvd_mul_of_dvd_right hr_dvd_t 2
      have hedge := graph_closure n P.p r hodd hperf hq_mem hr_prime hr_odd hr_dvd_σp
      have hr_ne_p : r ≠ P.p := fun heq ↦ hno_loop P.p (heq ▸ hedge)
      exact ⟨r, hr_ne_p, hedge⟩
    · obtain ⟨r, hne, hedge, _⟩ :=
        cyclotomic_graph_edge_of_dvd_succ n P.p (P.α + 1) hodd hperf hq_mem (by omega)
          (by rw [hfact_p])
      exact ⟨r, hne, hedge⟩
  · have hq_dvd_m : q ∣ P.m := by
      have hqdvd : q ∣ P.p ^ P.α * P.m ^ 2 := by
        have := Nat.dvd_of_mem_primeFactors hq_mem
        rwa [P.hn_eq] at this
      rcases hq_prime.dvd_mul.mp hqdvd with hqp_pow | hqm2
      · exfalso
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp (hq_prime.dvd_of_dvd_pow hqp_pow))
      · exact hq_prime.dvd_of_dvd_pow hqm2
    have hq_mem_m : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm_pos.ne'⟩
    have hq_m_pos : 1 ≤ P.m.factorization q := by
      have hne : P.m.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hq_mem_m
      omega
    have hfact_ge2 : 2 ≤ n.factorization q := by omega
    obtain ⟨r, hne, hedge, _⟩ :=
      cyclotomic_graph_edge_of_dvd_succ n q (n.factorization q + 1) hodd hperf hq_mem
        (by omega) dvd_rfl
    exact ⟨r, hne, hedge⟩

/-- **[Axe 3 — Théorème 6b (Existence d'un cycle dirigé dans `G(n)`)]** :
Tout nombre parfait impair `n` possède dans son graphe `G(n)` un cycle dirigé de longueur `k ≥ 2`
(`f k = f 0`, avec `f (i + 1) ≠ f i` et `primeFactorGraphEdge n (f i) (f (i + 1))` pour `i < k`). -/
theorem primeFactorGraph_has_directed_cycle (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    ∃ (k : ℕ) (f : ℕ → ℕ), 2 ≤ k ∧ f k = f 0 ∧
      ∀ i < k, f (i + 1) ≠ f i ∧ primeFactorGraphEdge n (f i) (f (i + 1)) := by
  have hstruct := primeFactorGraph_no_self_loop_and_no_sink n hodd hperf
  have hsink := hstruct.2
  classical
  let step : n.primeFactors → n.primeFactors := fun x ↦
    ⟨Classical.choose (hsink x.1 x.2), (Classical.choose_spec (hsink x.1 x.2)).2.2.1⟩
  have hstep_spec : ∀ x : n.primeFactors,
      (step x).1 ≠ x.1 ∧ primeFactorGraphEdge n x.1 (step x).1 :=
    fun x ↦ Classical.choose_spec (hsink x.1 x.2)
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hp_mem : P.p ∈ n.primeFactors := by
    have hp_dvd : P.p ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have hα_ne0 : P.α ≠ 0 := by have := P.hα4; omega
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p hα_ne0) _
    exact Nat.mem_primeFactors.mpr ⟨P.hp_prime, hp_dvd, hperf.2.ne'⟩
  let x₀ : n.primeFactors := ⟨P.p, hp_mem⟩
  let orbit : ℕ → n.primeFactors := fun t ↦ step^[t] x₀
  let g : Fin (n.primeFactors.card + 1) → n.primeFactors := fun i ↦ orbit i.val
  have hcard : Fintype.card n.primeFactors < Fintype.card (Fin (n.primeFactors.card + 1)) := by
    simp
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hlt_or_gt : a.val < b.val ∨ b.val < a.val :=
    lt_or_gt_of_ne (fun h ↦ hab_ne (Fin.ext h))
  have hex_pair : ∃ i j : ℕ, i < j ∧ orbit i = orbit j := by
    rcases hlt_or_gt with hlt | hgt
    · exact ⟨a.val, b.val, hlt, hab_eq⟩
    · exact ⟨b.val, a.val, hgt, hab_eq.symm⟩
  obtain ⟨i₀, j₀, hij, horb_eq⟩ := hex_pair
  refine ⟨j₀ - i₀, fun t ↦ (orbit (i₀ + t)).1, ?_, ?_, ?_⟩
  · by_contra hk_lt
    have hk1 : j₀ - i₀ = 1 := by omega
    have hj_eq : j₀ = i₀ + 1 := by omega
    have heq1 : (orbit (i₀ + 1)).1 = (orbit i₀).1 := by
      rw [← hj_eq, ← horb_eq]
    have hstep1 : orbit (i₀ + 1) = step (orbit i₀) := Function.iterate_succ_apply' step i₀ x₀
    rw [hstep1] at heq1
    exact (hstep_spec (orbit i₀)).1 heq1
  · dsimp only
    have hadd : i₀ + (j₀ - i₀) = j₀ := by omega
    rw [hadd, add_zero, horb_eq]
  · intro t _
    dsimp only
    have hstep_t : orbit (i₀ + (t + 1)) = step (orbit (i₀ + t)) := by
      rw [← add_assoc]
      exact Function.iterate_succ_apply' step (i₀ + t) x₀
    rw [hstep_t]
    exact hstep_spec (orbit (i₀ + t))

private theorem prime_dvd_one_add_q_add_sq {q r : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hr : r.Prime) (hdvd : r ∣ 1 + q + q ^ 2) : r = 3 ∨ r % 3 = 1 := by
  have hphi3 : (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) = ((1 + q + q ^ 2 : ℕ) : ℤ) := by
    rw [Polynomial.cyclotomic_three]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    push_cast
    ring
  have hr_dvd_Z : (r : ℤ) ∣ (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) := by
    rw [hphi3]
    exact Int.natCast_dvd_natCast.mpr hdvd
  rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq hq_odd (by decide : 3 ≤ 3) hr hr_dvd_Z with
    hmod | ⟨hr_dvd_3, _, _⟩
  · exact Or.inr hmod
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr_dvd_3)

private theorem prime_dvd_finset_prod_exists {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem three_dvd_one_add_q_add_sq_of_mod_one {q : ℕ} (hq3 : q % 3 = 1) :
    3 ∣ 1 + q + q ^ 2 := by
  set k : ℕ := q / 3
  refine ⟨3 * k ^ 2 + 3 * k + 1, ?_⟩
  have hq_eq : q = 3 * k + 1 := by omega
  rw [hq_eq]
  ring

/-- **[Axe 3 — Théorème 7 (Théorème de Steuerwald, 1937 — inconditionnel)]** :
Il n'existe aucun nombre parfait impair `n = p ^ α * m ^ 2` dont la racine `m` soit sans facteur
carré (`∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ 1`).
La preuve couple directement l'Axe 3 (`cyclotomic_sigma_factorization`, `graph_closure`,
congruence sur `Φ_3(q)`) et l'Axe 2 (`index_one_forces_square_sigma_component`). -/
theorem no_odd_perfect_squarefree_m (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n)
    (hm_sf : ∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ 1) : False := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hσ_mul : σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
    rw [P.hsigma_p, P.hsigma_m]
    conv_rhs => rw [P.hn_eq]
    ring
  have hfact_m1 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 1 := by
    intro q hq
    have hle := hm_sf q hq
    have hne : P.m.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq
    omega
  have hσq2 : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (P.m ^ 2).factorization q) = 1 + q + q ^ 2 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hf : (P.m ^ 2).factorization q = 2 := by
      rw [Nat.factorization_pow]
      simp [hfact_m1 q hq]
    rw [hf, sigma_one_prime_pow hq_prime]
    simp [sum_range_succ]
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, (1 + q + q ^ 2) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    exact Finset.prod_congr rfl hσq2
  have hodd_m_prime : ∀ q ∈ P.m.primeFactors, Odd q := by
    intro q hq
    have hqdvd_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
    exact odd_of_mem_primeFactors_of_odd hodd (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, hqdvd_n, hn0⟩)
  have hσm_prime_mod : ∀ r : ℕ, r.Prime → r ∣ σ 1 (P.m ^ 2) → r = 3 ∨ r % 3 = 1 := by
    intro r hr hr_dvd
    rw [hσm_prod] at hr_dvd
    obtain ⟨q, hq_mem, hr_dvd_q⟩ := prime_dvd_finset_prod_exists P.m.primeFactors _ hr hr_dvd
    exact prime_dvd_one_add_q_add_sq (Nat.prime_of_mem_primeFactors hq_mem)
      (hodd_m_prime q hq_mem) hr hr_dvd_q
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  set S₁ : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 3 = 1)
  have hmem_of_dvd_2n : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ∣ 2 * n → r = P.p ∨ r ∈ S₁ := by
    intro r hr hr3 hr_dvd_2n
    have hr_ne2 : r ≠ 2 := by omega
    have hr_dvd_n : r ∣ n := by
      rcases hr.dvd_mul.mp hr_dvd_2n with hr2 | hrn
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
      · exact hrn
    rw [P.hn_eq] at hr_dvd_n
    rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
    · right
      rw [Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, hm0⟩, hr3⟩
  have hstep_m : ∀ q ∈ P.m.primeFactors, ∀ r : ℕ, r.Prime → r % 3 = 1 →
      r ∣ 1 + q + q ^ 2 → r = P.p ∨ r ∈ S₁ := by
    intro q hq r hr hr3 hr_dvd_q
    have hq_dvd_σm : 1 + q + q ^ 2 ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      exact Finset.dvd_prod_of_mem _ hq
    have hr_dvd_2n : r ∣ 2 * n :=
      dvd_trans (dvd_trans hr_dvd_q hq_dvd_σm) ⟨σ 1 (P.p ^ P.α), by rw [← hσ_mul, mul_comm]⟩
    exact hmem_of_dvd_2n r hr hr3 hr_dvd_2n
  have hstep_p : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ∣ P.p + 1 → r ∈ S₁ := by
    intro r hr hr3 hr_dvd_p1
    have hp1_dvd_σp : P.p + 1 ∣ σ 1 (P.p ^ P.α) := by
      have h2_mem : 2 ∈ (P.α + 1).divisors.erase 1 := by
        rw [Finset.mem_erase, Nat.mem_divisors]
        have := P.hα4
        exact ⟨by decide, ⟨(P.α + 1) / 2, by omega⟩, Nat.succ_ne_zero _⟩
      have hphi2 : (Polynomial.cyclotomic 2 ℤ).eval (P.p : ℤ) = ((P.p + 1 : ℕ) : ℤ) := by
        rw [Polynomial.cyclotomic_two]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        push_cast
        rfl
      have hdvd_Z : ((P.p + 1 : ℕ) : ℤ) ∣ (σ 1 (P.p ^ P.α) : ℤ) := by
        rw [← hphi2, cyclotomic_sigma_factorization P.p P.α P.hp_prime]
        exact Finset.dvd_prod_of_mem _ h2_mem
      exact Int.natCast_dvd_natCast.mp hdvd_Z
    have hr_dvd_2n : r ∣ 2 * n :=
      dvd_trans (dvd_trans hr_dvd_p1 hp1_dvd_σp) ⟨σ 1 (P.m ^ 2), hσ_mul.symm⟩
    rcases hmem_of_dvd_2n r hr hr3 hr_dvd_2n with hreq | hmem
    · exfalso
      rw [← hreq] at hr_dvd_p1
      have : r ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hr_dvd_p1
      exact hr.not_dvd_one this
    · exact hmem
  have h3_mem : 3 ∈ P.m.primeFactors := by
    by_contra h3_not_mem
    have h3_not_dvd_m : ¬ (3 ∣ P.m) := fun h3m ↦
      h3_not_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3m, hm0⟩)
    have h3_not_dvd_n : ¬ (3 ∣ n) := by
      intro h3n
      rw [P.hn_eq] at h3n
      rcases Nat.prime_three.dvd_mul.mp h3n with h3p | h3m2
      · exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp
          (Nat.prime_three.dvd_of_dvd_pow h3p)).symm
      · exact h3_not_dvd_m (Nat.prime_three.dvd_of_dvd_pow h3m2)
    have h3_not_dvd_σm : ¬ (3 ∣ σ 1 (P.m ^ 2)) := by
      intro h3σ
      have h3_2n : 3 ∣ 2 * n := dvd_trans h3σ ⟨σ 1 (P.p ^ P.α), by rw [← hσ_mul, mul_comm]⟩
      rcases Nat.prime_three.dvd_mul.mp h3_2n with h32 | h3n
      · omega
      · exact h3_not_dvd_n h3n
    have hS₁_empty : S₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq_S1
      rw [Finset.mem_filter] at hq_S1
      have h3_dvd_q : 3 ∣ 1 + q + q ^ 2 := three_dvd_one_add_q_add_sq_of_mod_one hq_S1.2
      have hq_dvd_σm : 1 + q + q ^ 2 ∣ σ 1 (P.m ^ 2) := by
        rw [hσm_prod]
        exact Finset.dvd_prod_of_mem _ hq_S1.1
      exact h3_not_dvd_σm (dvd_trans h3_dvd_q hq_dvd_σm)
    have hd1 : P.index = 1 := by
      by_contra hd_ne1
      obtain ⟨r, hr_prime, hr_dvd_d⟩ := Nat.exists_prime_and_dvd hd_ne1
      have hr_dvd_gcd : r ∣ Nat.gcd (P.m ^ 2) (σ 1 (P.m ^ 2)) := by
        rw [P.hgcd_eq]
        exact hr_dvd_d
      have hr_dvd_m : r ∣ P.m := hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_gcd (Nat.gcd_dvd_left _ _))
      have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := dvd_trans hr_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hr_mem_m : r ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, hm0⟩
      rcases hσm_prime_mod r hr_prime hr_dvd_σm with rfl | hr3
      · exact h3_not_mem hr_mem_m
      · have hr_in_S1 : r ∈ S₁ := Finset.mem_filter.mpr ⟨hr_mem_m, hr3⟩
        rw [hS₁_empty] at hr_in_S1
        exact Finset.notMem_empty r hr_in_S1
    obtain ⟨_, _, q, hq_mem, _, hq_ge2, _⟩ :=
      index_one_forces_square_sigma_component n hodd P hd1
    have hle1 := hm_sf q hq_mem
    omega
  have hS₁_card : S₁.card ≤ 2 := by
    have hσm_ne0 : σ 1 (P.m ^ 2) ≠ 0 := by
      rw [P.hsigma_m]
      exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos)
        (pow_pos P.hu_pos 2)).ne'
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
        ∑ q ∈ P.m.primeFactors, (1 + q + q ^ 2).factorization 3 := by
      rw [hσm_prod, Nat.factorization_prod_apply (fun q _ ↦ by positivity)]
    have hcard_le_sum : S₁.card ≤ ∑ q ∈ P.m.primeFactors, (1 + q + q ^ 2).factorization 3 := by
      have h1 : S₁.card ≤ ∑ q ∈ S₁, (1 + q + q ^ 2).factorization 3 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have h3_dvd : 3 ∣ 1 + q + q ^ 2 := three_dvd_one_add_q_add_sq_of_mod_one hq.2
        have hne0 : (1 + q + q ^ 2).factorization 3 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨Nat.prime_three, h3_dvd, by positivity⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 := by
      have hdvd : σ 1 (P.m ^ 2) ∣ 2 * n := ⟨σ 1 (P.p ^ P.α), by rw [← hσ_mul, mul_comm]⟩
      exact (Nat.factorization_le_iff_dvd hσm_ne0 (by omega)).mpr hdvd 3
    have h2n_fact3 : (2 * n).factorization 3 = 2 := by
      have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply]
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow]
      have h2_3 : (2 : ℕ).factorization 3 = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left; decide
      have hp_3 : P.p.factorization 3 = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro h3p
        exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p).symm
      have hm_3 : P.m.factorization 3 = 1 := hfact_m1 3 h3_mem
      simp [h2_3, hp_3, hm_3]
    omega
  have h13 : 13 = P.p ∨ 13 ∈ S₁ :=
    hstep_m 3 h3_mem 13 (by norm_num) (by decide) (by decide)
  rcases h13 with hp13 | h13_S1
  · have h7_S1 : 7 ∈ S₁ := hstep_p 7 (by norm_num) (by decide) (by rw [← hp13]; decide)
    have h7_m : 7 ∈ P.m.primeFactors := (Finset.mem_filter.mp h7_S1).1
    have h19 : 19 = P.p ∨ 19 ∈ S₁ := hstep_m 7 h7_m 19 (by norm_num) (by decide) (by decide)
    have h19_S1 : 19 ∈ S₁ := h19.resolve_left (by omega)
    have hS₁_eq : S₁ = {7, 19} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by simpa using hS₁_card)).symm
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h19_m : 19 ∈ P.m.primeFactors := (Finset.mem_filter.mp h19_S1).1
    have h127 := hstep_m 19 h19_m 127 (by norm_num) (by decide) (by decide)
    rw [hS₁_eq] at h127
    simp only [Finset.mem_insert, Finset.mem_singleton] at h127
    omega
  · have h13_m : 13 ∈ P.m.primeFactors := (Finset.mem_filter.mp h13_S1).1
    have h61 := hstep_m 13 h13_m 61 (by norm_num) (by decide) (by decide)
    rcases h61 with hp61 | h61_S1
    · have h31_S1 : 31 ∈ S₁ := hstep_p 31 (by norm_num) (by decide) (by rw [← hp61]; decide)
      have hS₁_eq : S₁ = {13, 31} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by simpa using hS₁_card)).symm
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h31_m : 31 ∈ P.m.primeFactors := (Finset.mem_filter.mp h31_S1).1
      have h331 := hstep_m 31 h31_m 331 (by norm_num) (by decide) (by decide)
      rw [hS₁_eq] at h331
      simp only [Finset.mem_insert, Finset.mem_singleton] at h331
      omega
    · have hS₁_eq : S₁ = {13, 61} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by simpa using hS₁_card)).symm
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h61_m : 61 ∈ P.m.primeFactors := (Finset.mem_filter.mp h61_S1).1
      have h97 := hstep_m 61 h61_m 97 (by norm_num) (by decide) (by decide)
      rw [hS₁_eq] at h97
      simp only [Finset.mem_insert, Finset.mem_singleton] at h97
      have hp97 : 97 = P.p := by omega
      have h7_S1 : 7 ∈ S₁ := hstep_p 7 (by norm_num) (by decide) (by rw [← hp97]; decide)
      rw [hS₁_eq] at h7_S1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h7_S1
      omega

/-- **[Axe 3 — Théorème 8a (Décharge inconditionnelle de `GoalGRHBoundedEvenExponentsImpossible 0`)]** -/
theorem grh_bounded_even_exponents_zero : GoalGRHBoundedEvenExponentsImpossibleStmt 0 := by
  intro _ _ _ n hodd hperf P hm0
  exact no_odd_perfect_squarefree_m n hodd hperf P (fun q hq ↦ le_trans (hm0 q hq) (by decide))

instance : GoalGRHBoundedEvenExponentsImpossible 0 := ⟨grh_bounded_even_exponents_zero⟩

/-- **[Axe 3 — Théorème 8b (Décharge inconditionnelle de `GoalGRHBoundedEvenExponentsImpossible 1`)]** -/
theorem grh_bounded_even_exponents_one : GoalGRHBoundedEvenExponentsImpossibleStmt 1 := by
  intro _ _ _ n hodd hperf P hm1
  exact no_odd_perfect_squarefree_m n hodd hperf P hm1

instance : GoalGRHBoundedEvenExponentsImpossible 1 := ⟨grh_bounded_even_exponents_one⟩

end Strategy.Proofs
