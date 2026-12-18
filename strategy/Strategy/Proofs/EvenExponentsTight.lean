module

public import Strategy.Proofs.EvenExponentsObstructions
public import Strategy.Proofs.EisensteinDescent
public import Strategy.Proofs.OmegaSixBase
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Obstructions serrées sur les exposants pairs (`T13a`)

Démontre intégralement en Lean 4 (**100 % sur `ℕ` / `ℤ` / `ZMod`**, zéro `ℝ`, zéro `sorry`,
zéro `axiom`, zéro `native_decide`, zéro `instance` globale) :

- **Bloc 0** : Moteur de certificats de primalité Pocklington sans facteur carré (`powModFuelK6`)
  certifiant `917087137` et `52379047267` sans `IMP-14`, et auxiliaires `_eet` ;
- **Bloc 1** : `no_odd_perfect_hagis_mcdaniel_cubic` (Hagis–McDaniel cubique complet, 10 feuilles,
  fermant `B2` avec `t5_cubic_eisenstein_descent` et `prime_52379047267_eet`) ;
- **Bloc 2** : Congruences de Kanold (`e_q % 11 = 5 → 11 ∣ n`, `e_q % 13 = 6 → 13 ∣ n`,
  `e_q % 5 = 2 → 5 ∣ n`) ;
- **Bloc 3** : Filtre anti-*spoof* `descartesSpoof_even_exponents_tight_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_eet`) & moteur Pocklington -/

private lemma coprime_list_prod_eet {q : ℕ} :
    ∀ {L : List ℕ}, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => Nat.coprime_one_right q
  | r :: t, h => by
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (coprime_list_prod_eet fun x hx ↦ h x (by simp [hx]))

private lemma dvd_prod_of_nodup_primes_eet {d : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ d) → L.prod ∣ d
  | [], _, _, _ => one_dvd d
  | q :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_dvd : q ∣ d := hdvd q (by simp)
    have ht_dvd : t.prod ∣ d :=
      dvd_prod_of_nodup_primes_eet hnd.2 (fun r hr ↦ hpr r (by simp [hr]))
        (fun r hr ↦ hdvd r (by simp [hr]))
    have hcop : Nat.Coprime q t.prod := coprime_list_prod_eet fun r hr ↦
      (Nat.coprime_primes hq_pr (hpr r (by simp [hr]))).mpr fun h ↦ hnd.1 (h ▸ hr)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma prime_of_pocklington_sqfree_eet {N a : ℕ} {L : List ℕ}
    (hN2 : 2 ≤ N) (hN_lt : N - 1 < 2 ^ 40)
    (hL_nd : L.Nodup) (hL_pr : ∀ q ∈ L, q.Prime)
    (hF_dvd : L.prod ∣ N - 1) (hF_sq : N < L.prod * L.prod)
    (ha_pow : powModFuelK6 40 a (N - 1) N = 1)
    (ha_wit : ∀ q ∈ L,
      let v := powModFuelK6 40 a ((N - 1) / q) N
      0 < v ∧ Nat.gcd (v - 1) N = 1) : N.Prime := by
  have hN_ne1 : N ≠ 1 := by omega
  have hpow_full : a ^ (N - 1) % N = 1 := by
    rw [← powModFuelK6_eq 40 a (N - 1) N hN_lt]
    exact ha_pow
  have hF_dvd_p_sub_one : ∀ p : ℕ, p.Prime → p ∣ N → L.prod ∣ p - 1 := by
    intro p hp hpN
    have : Fact p.Prime := ⟨hp⟩
    have hp_mod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = 1 % p := congrArg (· % p) hpow_full
      rw [Nat.mod_mod_of_dvd _ hpN, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1
    have ha_ne0 : (a : ZMod p) ≠ 0 := by
      intro h0
      have hpow0 : ((a : ZMod p) ^ (N - 1)) = 0 := by
        rw [h0, zero_pow (by omega : N - 1 ≠ 0)]
      have hpow1 : ((a : ZMod p) ^ (N - 1)) = 1 := by
        rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
      exact zero_ne_one (hpow0.symm.trans hpow1)
    set u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne0
    have hu_pow : u ^ (N - 1) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
    have hord_dvd_N1 : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_dvd_p1 : orderOf u ∣ p - 1 := by
      have h1 := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
    refine dvd_trans (dvd_prod_of_nodup_primes_eet hL_nd hL_pr fun q hq ↦ ?_) hord_dvd_p1
    have hq_pr : q.Prime := hL_pr q hq
    have hq_dvd_N1 : q ∣ N - 1 := dvd_trans (List.dvd_prod hq) hF_dvd
    have hq_lt : (N - 1) / q < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
    have hv_eq : powModFuelK6 40 a ((N - 1) / q) N = a ^ ((N - 1) / q) % N :=
      powModFuelK6_eq 40 a ((N - 1) / q) N hq_lt
    obtain ⟨hv_pos, hv_gcd⟩ := ha_wit q hq
    set v : ℕ := powModFuelK6 40 a ((N - 1) / q) N
    have hu_q_ne1 : u ^ ((N - 1) / q) ≠ 1 := by
      intro h1
      have hval : ((a : ZMod p) ^ ((N - 1) / q)) = 1 := by
        have := congrArg Units.val h1
        simpa [u] using this
      have hmod_p : a ^ ((N - 1) / q) % p = 1 := by
        have hcast : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa using hval
        rw [ZMod.natCast_eq_natCast_iff'] at hcast
        rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
      have hv_mod_p : v % p = 1 := by
        have : v % p = (a ^ ((N - 1) / q) % N) % p := congrArg (· % p) hv_eq
        rwa [Nat.mod_mod_of_dvd _ hpN, hmod_p] at this
      have hp_dvd_v1 : p ∣ v - 1 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        have h1 : ((v - 1) + 1) % p = 1 := by rwa [Nat.sub_add_cancel hv_pos]
        rw [Nat.add_mod] at h1
        have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
        rw [h1p] at h1
        by_contra hne
        have hlt : (v - 1) % p < p := Nat.mod_lt _ hp.pos
        have hge : 1 ≤ (v - 1) % p := by omega
        by_cases htop : (v - 1) % p + 1 = p
        · rw [htop, Nat.mod_self] at h1; omega
        · have hlt2 : (v - 1) % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      have hp_dvd_gcd : p ∣ Nat.gcd (v - 1) N := Nat.dvd_gcd hp_dvd_v1 hpN
      rw [hv_gcd] at hp_dvd_gcd
      exact hp.not_dvd_one hp_dvd_gcd
    have hndvd : ¬ (orderOf u ∣ (N - 1) / q) := fun hd ↦ hu_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    by_contra hq_ndvd
    have hcop : Nat.Coprime (orderOf u) q := (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).symm
    have hmul : q * ((N - 1) / q) = N - 1 := Nat.mul_div_cancel' hq_dvd_N1
    exact hndvd (hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hord_dvd_N1))
  have hmin_pr : N.minFac.Prime := Nat.minFac_prime hN_ne1
  have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hF_le : L.prod < N.minFac := by
    have hF_pos : 0 < L.prod := List.prod_pos fun q hq ↦ (hL_pr q hq).pos
    have hd := hF_dvd_p_sub_one N.minFac hmin_pr hmin_dvd
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmin_pr.one_lt) hd
    omega
  refine Nat.prime_def_lt'.mpr ⟨hN2, fun k hk2 hkN hk_dvd ↦ ?_⟩
  rcases hk_dvd with ⟨m, hm⟩
  have hk_ge : N.minFac ≤ k := Nat.minFac_le_of_dvd hk2 ⟨m, hm⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl <;> omega
  have hm_ge : N.minFac ≤ m := Nat.minFac_le_of_dvd hm_ge2 ⟨k, by rw [hm, mul_comm]⟩
  have h1 : L.prod * L.prod < N.minFac * N.minFac := Nat.mul_lt_mul'' hF_le hF_le
  have h2 : N.minFac * N.minFac ≤ k * m := Nat.mul_le_mul hk_ge hm_ge
  omega

private lemma prime_917087137_eet : Nat.Prime 917087137 :=
  prime_of_pocklington_sqfree_eet (a := 5) (L := [7, 31, 331])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

private lemma prime_52379047267_eet : Nat.Prime 52379047267 :=
  prime_of_pocklington_sqfree_eet (a := 2) (L := [61, 97, 523])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

private theorem m_pos_eet {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_m_sq_ne_zero_eet {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos)
    (pow_pos P.hu_pos 2)).ne'

private theorem sigma_mul_eq_two_mul_eet {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_m_sq_dvd_two_mul_eet {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) ∣ 2 * n :=
  ⟨σ 1 (P.p ^ P.α), by rw [← sigma_mul_eq_two_mul_eet P, mul_comm]⟩

private theorem sigma_p_dvd_two_mul_eet {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) ∣ 2 * n :=
  ⟨σ 1 (P.m ^ 2), (sigma_mul_eq_two_mul_eet P).symm⟩

private theorem odd_of_mem_m_primeFactors_eet {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  rcases Nat.even_or_odd q with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
  · exact hod

private theorem prime_dvd_finset_prod_exists_eet {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem factorization_two_mul_n_eq_two_mul_m_eet {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos_eet P).ne'
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have h2_q : (2 : ℕ).factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    right; left
    intro hdvd
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hdvd)
  have hp_q : P.p.factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    right; left
    intro hdvd
    exact hq_nep ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hdvd)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply, h2_q, zero_add]
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, smul_apply, hp_q, smul_zero, zero_add, smul_eq_mul]

private theorem prime_dvd_two_mul_n_mem_or_eq_p_eet {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_eet P).ne'⟩)

private theorem prime_dvd_p_add_one_mem_m_eet {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ P.p + 1) : r ∈ P.m.primeFactors := by
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
    one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans (dvd_trans hdvd hp1_dvd) (sigma_p_dvd_two_mul_eet P)
  rcases prime_dvd_two_mul_n_mem_or_eq_p_eet P hr hr_ne2 hr_dvd_2n with rfl | hmem
  · exfalso
    exact hr.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hdvd)
  · exact hmem

private theorem sigma_m_sq_eq_prod_components_eet {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_eet P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_pos_eet {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_dvd_of_succ_dvd_eet {q a b : ℕ} (hq : q.Prime) (hdvd : a + 1 ∣ b + 1) :
    σ 1 (q ^ a) ∣ σ 1 (q ^ b) := by
  apply Int.natCast_dvd_natCast.mp
  rw [cyclotomic_sigma_factorization q a hq, cyclotomic_sigma_factorization q b hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (Nat.succ_ne_zero b) hdvd))

private theorem contradiction_of_abundancy_le_eet {a b c d : ℕ}
    (hab : 2 * b < a) (hle : c * a ≤ d * b) (hlt : d < 2 * c) : False := by
  have h1 : 2 * c * b < c * a := by
    have : 2 * c * b = c * (2 * b) := by ring
    rw [this]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp at hlt
    · exact Nat.mul_lt_mul_of_pos_left hab hc
  have h2 : d * b ≤ (2 * c) * b := Nat.mul_le_mul_right b (le_of_lt hlt)
  omega

private theorem card_ge_of_list_subset_eet {S : Finset ℕ} {L : List ℕ} {k : ℕ}
    (hlen : L.length = k) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S) : k ≤ S.card := by
  classical
  have hsub' : L.toFinset ⊆ S := fun x hx ↦ hsub x (List.mem_toFinset.mp hx)
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card hsub'

private lemma phi3_eval_eet {q : ℕ} (hq : q.Prime) :
    (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) = ((1 + q + q ^ 2 : ℕ) : ℤ) := by
  have hσ2 : σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
    rw [sigma_one_prime_pow hq 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hcyc := cyclotomic_sigma_factorization q 2 hq
  have hdiv3 : (2 + 1 : ℕ).divisors.erase 1 = {3} := by decide
  rw [hσ2, hdiv3, Finset.prod_singleton] at hcyc
  exact hcyc.symm

private lemma phi3_properties_eet {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    (∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 → r = 3 ∨ r % 3 = 1) ∧
    (3 ∣ 1 + q + q ^ 2 ↔ q % 3 = 1) := by
  have hphi3 := phi3_eval_eet hq
  have hprime_dvd : ∀ r : ℕ, r.Prime → r ∣ 1 + q + q ^ 2 → r = 3 ∨ r % 3 = 1 := by
    intro r hr hr_dvd
    have hr_dvd_Z : (r : ℤ) ∣ (Polynomial.cyclotomic 3 ℤ).eval (q : ℤ) := by
      rw [hphi3]
      exact Int.natCast_dvd_natCast.mpr hr_dvd
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq hq_odd (le_refl 3) hr hr_dvd_Z with
      hmod | ⟨hr_dvd_3, _, _⟩
    · exact Or.inr hmod
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr_dvd_3)
  have h3_iff : 3 ∣ 1 + q + q ^ 2 ↔ q % 3 = 1 := by
    set t : ℕ := q / 3
    set s : ℕ := q % 3
    have hq_eq : q = 3 * t + s := by omega
    have hs_lt : s < 3 := Nat.mod_lt q (by decide)
    have hexpand : 1 + q + q ^ 2 = 3 * (t + 3 * t ^ 2 + 2 * t * s) + (1 + s + s ^ 2) := by
      rw [hq_eq]
      ring
    rw [hexpand, Nat.dvd_add_right (dvd_mul_right 3 _)]
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with hs | hs | hs <;> rw [hs] <;> decide
  exact ⟨hprime_dvd, h3_iff⟩

private lemma phi3_dvd_of_mod_eet {q a r : ℕ} (ha : q % r = a % r)
    (hmod : (1 + a + a ^ 2) % r = 0) : r ∣ 1 + q + q ^ 2 := by
  have hq : q ≡ a [MOD r] := ha
  have hsum : 1 + q + q ^ 2 ≡ 1 + a + a ^ 2 [MOD r] :=
    (Nat.ModEq.rfl.add hq).add (hq.pow 2)
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq] at hsum; rw [hsum, hmod])

private lemma phi_eval_sum_range_eet {ℓ : ℕ} (hℓ : ℓ.Prime) (q : ℕ) :
    (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) = ((∑ i ∈ Finset.range ℓ, q ^ i : ℕ) : ℤ) := by
  have hpoly := Polynomial.prod_cyclotomic_eq_geom_sum hℓ.pos ℤ
  have heval := congrArg (Polynomial.evalRingHom (q : ℤ)) hpoly
  simp only [map_prod, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X] at heval
  have hdiv : ℓ.divisors.erase 1 = {ℓ} := by
    rw [hℓ.divisors, Finset.erase_insert (Finset.notMem_singleton.mpr hℓ.ne_one.symm)]
  rw [hdiv, Finset.prod_singleton] at heval
  rw [heval]
  push_cast
  rfl

private lemma phi_prime_dvd_sigma_of_mod_eet {q e ℓ : ℕ} (hq : q.Prime) (hℓ3 : 3 ≤ ℓ)
    (hdvd : ℓ ∣ 2 * e + 1) :
    (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (2 * e)) : ℤ) := by
  have hmem : ℓ ∈ (2 * e + 1).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdvd, by omega⟩⟩
  rw [cyclotomic_sigma_factorization q (2 * e) hq]
  exact Finset.dvd_prod_of_mem _ hmem

private theorem pairwise_lt_sort_eet (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem list_getD_eq_getElem_eet :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem_eet t i d (Nat.lt_of_succ_lt_succ hi)

private theorem list_map_prod_eq_range_prod_eet (L : List ℕ) (f : ℕ → ℕ) :
    (L.map f).prod = ∏ j ∈ Finset.range L.length, f (L.getD j 1) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, Finset.range_zero,
      Finset.prod_empty]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Finset.prod_range_succ', ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem finset_prod_eq_range_sort_prod_eet (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ∏ j ∈ Finset.range (S.sort (· ≤ ·)).length, f ((S.sort (· ≤ ·)).getD j 1) := by
  have hperm : (S.sort (· ≤ ·)).Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
  rw [← list_map_prod_eq_range_prod_eet, (hperm.map f).prod_eq, Finset.prod_eq_multiset_prod]
  have hcoe : (S.toList : Multiset ℕ) = S.val := Finset.coe_toList S
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]

private theorem prod_ratio_le_pow_of_ge_eet {F : Finset ℕ} {c k : ℕ} (hc : 2 ≤ c)
    (hge : ∀ q ∈ F, c ≤ q) (hcard : F.card ≤ k) :
    (c - 1) ^ k * ∏ q ∈ F, q ≤ c ^ k * ∏ q ∈ F, (q - 1) := by
  have hbase : ∀ (s : Finset ℕ), (∀ q ∈ s, c ≤ q) →
      (c - 1) ^ s.card * ∏ q ∈ s, q ≤ c ^ s.card * ∏ q ∈ s, (q - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, le_refl]
    | insert a s ha ih =>
      intro hs
      have ha_ge : c ≤ a := hs a (Finset.mem_insert_self a s)
      have hs_ge : ∀ q ∈ s, c ≤ q := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      have hstep : (c - 1) * a ≤ c * (a - 1) := by
        set c' : ℕ := c - 1
        set a' : ℕ := a - 1
        have hc_eq : c = c' + 1 := by omega
        have ha_eq : a = a' + 1 := by omega
        rw [hc_eq, ha_eq]
        have h1 : c' * (a' + 1) = c' * a' + c' := by ring
        have h2 : (c' + 1) * a' = c' * a' + a' := by ring
        omega
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
        pow_succ, pow_succ]
      calc
        (c - 1) ^ s.card * (c - 1) * (a * ∏ q ∈ s, q)
          = ((c - 1) * a) * ((c - 1) ^ s.card * ∏ q ∈ s, q) := by ring
        _ ≤ (c * (a - 1)) * (c ^ s.card * ∏ q ∈ s, (q - 1)) :=
            Nat.mul_le_mul hstep (ih hs_ge)
        _ = c ^ s.card * c * ((a - 1) * ∏ q ∈ s, (q - 1)) := by ring
  have hpow : (c - 1) ^ (k - F.card) ≤ c ^ (k - F.card) :=
    Nat.pow_le_pow_left (Nat.sub_le c 1) (k - F.card)
  calc
    (c - 1) ^ k * ∏ q ∈ F, q
      = (c - 1) ^ (k - F.card) * ((c - 1) ^ F.card * ∏ q ∈ F, q) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]
    _ ≤ c ^ (k - F.card) * (c ^ F.card * ∏ q ∈ F, (q - 1)) :=
        Nat.mul_le_mul hpow (hbase F hge)
    _ = c ^ k * ∏ q ∈ F, (q - 1) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]

private lemma exists_prime_dvd_mod_four_eq_three_eet :
    ∀ M : ℕ, Odd M → M % 4 = 3 → ∃ s : ℕ, s.Prime ∧ s ∣ M ∧ s % 4 = 3 := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM_odd hM_mod4
    have hM_ne1 : M ≠ 1 := by omega
    have hM_pos : 0 < M := by omega
    have hs_prime : M.minFac.Prime := Nat.minFac_prime hM_ne1
    have hs_dvd : M.minFac ∣ M := Nat.minFac_dvd M
    have hs_odd : Odd M.minFac := by
      rcases Nat.even_or_odd M.minFac with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hM_odd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hs_dvd))
      · exact hod
    have hs_mod2 : M.minFac % 2 = 1 := Nat.odd_iff.mp hs_odd
    have hs_mod4_cases : M.minFac % 4 = 1 ∨ M.minFac % 4 = 3 := by omega
    rcases hs_mod4_cases with hs1 | hs3
    · set Q : ℕ := M / M.minFac
      have hQ_lt : Q < M := Nat.div_lt_self hM_pos hs_prime.one_lt
      have hM_eq : M.minFac * Q = M := Nat.mul_div_cancel' hs_dvd
      have hQ_odd : Odd Q := by
        rcases Nat.even_or_odd Q with hev | hod
        · exfalso
          exact (Nat.not_even_iff_odd.mpr hM_odd)
            (even_iff_two_dvd.mpr (hM_eq ▸ dvd_mul_of_dvd_right (even_iff_two_dvd.mp hev) _))
        · exact hod
      have hQ_mod4 : Q % 4 = 3 := by
        have hmul : (M.minFac * Q) % 4 = 3 := by rw [hM_eq]; exact hM_mod4
        rw [Nat.mul_mod, hs1, one_mul, Nat.mod_mod] at hmul
        exact hmul
      obtain ⟨s, hs_pr, hs_dvd_Q, hs_mod⟩ := ih Q hQ_lt hQ_odd hQ_mod4
      exact ⟨s, hs_pr, dvd_trans hs_dvd_Q ⟨M.minFac, by rw [mul_comm, hM_eq]⟩, hs_mod⟩
    · exact ⟨M.minFac, hs_prime, hs_dvd, hs3⟩

private lemma sigma_19_6_eq_eet : σ 1 (19 ^ 6) = 701 * 70841 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 19) 6]
  norm_num

private lemma sigma_31_6_eq_eet : σ 1 (31 ^ 6) = 917087137 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 31) 6]
  norm_num

private lemma sigma_61_6_eq_eet : σ 1 (61 ^ 6) = 52379047267 := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 61) 6]
  norm_num

private lemma sigma_97_6_dvd_43_eet : 43 ∣ σ 1 (97 ^ 6) := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 97) 6]
  norm_num

private lemma sigma_127_6_dvd_43_eet : 43 ∣ σ 1 (127 ^ 6) := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 127) 6]
  norm_num

private lemma sigma_331_6_dvd_2180921_eet : 2180921 ∣ σ 1 (331 ^ 6) := by
  rw [sigma_one_prime_pow (by norm_num : Nat.Prime 331) 6]
  norm_num

/-! ### Bloc 1 — Hagis–McDaniel cubique complet (10 feuilles) -/

/-- **[Bloc 1 — Hagis–McDaniel cubique complet]** :
Il n'existe aucun nombre parfait impair `n = p ^ α * m ^ 2` possédant un unique facteur
premier `q₀ ∈ P.m.primeFactors` d'exposant `3` (`m`-factorisation) et tous les autres
d'exposant `1`. -/
theorem no_odd_perfect_hagis_mcdaniel_cubic
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (q₀ : ℕ)
    (hq₀_mem : q₀ ∈ P.m.primeFactors) (hq₀_e : P.m.factorization q₀ = 3)
    (hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) : False := by
  obtain ⟨h3_dvd, _, hq₀_ne7, hq₀_ne13⟩ :=
    hagis_mcdaniel_cubic_three_dvd_and_cases n hodd hperf P hq₀_mem hq₀_e hrest
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h3_mem : 3 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_eet P Nat.prime_three (by decide)
      (dvd_mul_of_dvd_right h3_dvd 2)).resolve_left hp_ne3.symm
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_ne3 : q₀ ≠ 3 := by
    intro h3
    subst h3
    have := (hagis_mcdaniel_cubic_three_dvd_and_cases n hodd hperf P hq₀_mem hq₀_e hrest).2.1
    omega
  have h3_e1 : P.m.factorization 3 = 1 := hrest 3 h3_mem hq₀_ne3.symm
  set S' : Finset ℕ := (P.m.primeFactors.erase q₀).filter (fun q ↦ q % 3 = 1)
  have hS'_card : S'.card ≤ 2 := by
    have hfact_σm : (σ 1 (P.m ^ 2)).factorization 3 =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      rw [sigma_m_sq_eq_prod_components_eet P,
        Nat.factorization_prod_apply fun q hq ↦
          (sigma_prime_pow_pos_eet (Nat.prime_of_mem_primeFactors hq) _).ne']
    have hS'_sub : S' ⊆ P.m.primeFactors :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset q₀ P.m.primeFactors)
    have hcard_le_sum : S'.card ≤
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
      have h1 : S'.card ≤ ∑ q ∈ S', (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
        have hq_mod : q % 3 = 1 := (Finset.mem_filter.mp hq).2
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        have hq_odd : Odd q := odd_of_mem_m_primeFactors_eet hodd P hq_m
        have h3_dvd_σq : 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
          rw [hrest q hq_m hq_ne, mul_one, sigma_one_prime_pow hq_prime 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          exact (phi3_properties_eet hq_prime hq_odd).2.mpr hq_mod
        have hne0 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨Nat.prime_three, h3_dvd_σq, (sigma_prime_pow_pos_eet hq_prime _).ne'⟩
        omega
      exact le_trans h1 (Finset.sum_le_sum_of_subset hS'_sub)
    have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 3 ≤ (2 * n).factorization 3 :=
      (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_eet P) (by have := hperf.2; omega)).mpr
        (sigma_m_sq_dvd_two_mul_eet P) 3
    have h2n_3 : (2 * n).factorization 3 = 2 := by
      rw [factorization_two_mul_n_eq_two_mul_m_eet hperf P Nat.prime_three (by decide) hp_ne3.symm,
        h3_e1]
    omega
  have hstep_S' : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → ∀ r : ℕ, r.Prime → r % 3 = 1 →
      r ∣ 1 + q + q ^ 2 → r = P.p ∨ r = q₀ ∨ r ∈ S' := by
    intro q hq hq_ne r hr hr3 hr_dvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h1 : 1 + q + q ^ 2 = σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [hrest q hq hq_ne, mul_one, sigma_one_prime_pow hq_prime 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_eet P]
      exact Finset.dvd_prod_of_mem _ hq
    have hr_2n : r ∣ 2 * n := dvd_trans (dvd_trans hr_dvd (h1 ▸ h2)) (sigma_m_sq_dvd_two_mul_eet P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p_eet P hr (by omega) hr_2n with rfl | hmem
    · exact Or.inl rfl
    · by_cases hrq : r = q₀
      · exact Or.inr (Or.inl hrq)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrq, hmem⟩, hr3⟩))
  have hstep_mod4 : ∀ q ∈ S', ∀ r : ℕ, r.Prime → r % 3 = 1 → r % 4 = 3 → r ≠ q₀ →
      r ∣ 1 + q + q ^ 2 → r ∈ S' := by
    intro q hq r hr hr3 hr4 hrq hr_dvd
    have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
    have hq_m : q ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
    rcases hstep_S' q hq_m hq_ne r hr hr3 hr_dvd with rfl | rfl | hmem
    · have := P.hp4; omega
    · exact absurd rfl hrq
    · exact hmem
  have hstep_p1 : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ≠ 2 → r ≠ q₀ → r ∣ P.p + 1 → r ∈ S' := by
    intro r hr hr3 hr2 hrq hdvd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hrq, prime_dvd_p_add_one_mem_m_eet P hr hr2 hdvd⟩, hr3⟩
  have hstep_q0_m : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ σ 1 (q₀ ^ 6) →
      r = P.p ∨ r ∈ P.m.primeFactors := by
    intro r hr hr2 hdvd
    have hσq0 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = σ 1 (q₀ ^ 6) := by
      rw [hq₀_e, show 2 * 3 = 6 by rfl]
    have hr_2n : r ∣ 2 * n := by
      have h1 : σ 1 (q₀ ^ 6) ∣ σ 1 (P.m ^ 2) := by
        rw [← hσq0, sigma_m_sq_eq_prod_components_eet P]
        exact Finset.dvd_prod_of_mem _ hq₀_mem
      exact dvd_trans (dvd_trans hdvd h1) (sigma_m_sq_dvd_two_mul_eet P)
    exact prime_dvd_two_mul_n_mem_or_eq_p_eet P hr hr2 hr_2n
  have hstep_q0 : ∀ r : ℕ, r.Prime → r % 3 = 1 → r ≠ q₀ → r ∣ σ 1 (q₀ ^ 6) →
      r = P.p ∨ r ∈ S' := by
    intro r hr hr3 hrq hdvd
    rcases hstep_q0_m r hr (by omega) hdvd with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrq, hmem⟩, hr3⟩)
  have h13_2n : 13 ∣ 2 * n := by
    have hσ3 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 := by
      rw [h3_e1, mul_one, sigma_one_prime_pow Nat.prime_three 2]
      norm_num
    have h1 : 13 ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_eet P]
      exact hσ3 ▸ Finset.dvd_prod_of_mem _ h3_mem
    exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_eet P)
  have h13 : 13 = P.p ∨ 13 ∈ S' := by
    rcases prime_dvd_two_mul_n_mem_or_eq_p_eet P (by norm_num) (by decide) h13_2n with hp_eq | hmem
    · exact Or.inl hp_eq
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq₀_ne13.symm, hmem⟩, by norm_num⟩)
  rcases h13 with hp13 | h13_S'
  · -- Branche A : `13 = P.p` (Feuilles 01–03)
    have h7_S' : 7 ∈ S' :=
      hstep_p1 7 (by norm_num) (by norm_num) (by decide) hq₀_ne7.symm (by rw [← hp13]; norm_num)
    have h7_ne : 7 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h7_S').1).1
    have h7_m : 7 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h7_S').1).2
    have h19 : 19 = q₀ ∨ 19 ∈ S' := by
      rcases hstep_S' 7 h7_m h7_ne 19 (by norm_num) (by norm_num) (by norm_num) with hp_eq | hq | hmem
      · omega
      · exact Or.inl hq
      · exact Or.inr hmem
    rcases h19 with hq₀19 | h19_S'
    · -- Feuille 01 A1 (`13 = P.p`, `q₀ = 19`) : `70841 -> 39103 -> 7561`
      subst hq₀19
      have h70841_m : 70841 ∈ P.m.primeFactors := by
        have h70841_dvd : 70841 ∣ σ 1 (19 ^ 6) := by
          rw [sigma_19_6_eq_eet]
          exact ⟨701, by ring⟩
        rcases hstep_q0_m 70841 (by norm_num) (by decide) h70841_dvd with hp_eq | hmem
        · omega
        · exact hmem
      have h39103_S' : 39103 ∈ S' := by
        rcases hstep_S' 70841 h70841_m (by decide) 39103 (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_eet (by norm_num : 70841 % 39103 = 31738 % 39103) (by norm_num))
          with hp_eq | hq_eq | hmem
        · omega
        · exact absurd hq_eq (by decide)
        · exact hmem
      have h39103_m : 39103 ∈ P.m.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_filter.mp h39103_S').1).2
      have h7561_S' : 7561 ∈ S' := by
        rcases hstep_S' 39103 h39103_m (by decide) 7561 (by norm_num) (by norm_num)
            (phi3_dvd_of_mod_eet (by norm_num : 39103 % 7561 = 1298 % 7561) (by norm_num))
          with hp_eq | hq_eq | hmem
        · omega
        · exact absurd hq_eq (by decide)
        · exact hmem
      have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_eet (L := [7, 39103, 7561]) rfl (by decide) fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      omega
    · have h19_ne : 19 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h19_S').1).1
      have h19_m : 19 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h19_S').1).2
      have h127 : 127 = q₀ ∨ 127 ∈ S' := by
        rcases hstep_S' 19 h19_m h19_ne 127 (by norm_num) (by norm_num) (by norm_num)
          with hp_eq | hq | hmem
        · omega
        · exact Or.inl hq
        · exact Or.inr hmem
      rcases h127 with hq₀127 | h127_S'
      · -- Feuille 02 A2a (`13 = P.p`, `19 ∈ S'`, `q₀ = 127`)
        subst hq₀127
        have h43_S' : 43 ∈ S' := by
          rcases hstep_q0 43 (by norm_num) (by norm_num) (by decide) sigma_127_6_dvd_43_eet
            with hp_eq | hmem
          · omega
          · exact hmem
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_eet (L := [7, 19, 43]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega
      · -- Feuille 03 A2b (`13 = P.p`, `19, 127 ∈ S'`)
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_eet (L := [7, 19, 127]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega
  · -- Branche B : `13 ∈ S'` (Feuilles 04–10)
    have h13_ne : 13 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h13_S').1).1
    have h13_m : 13 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h13_S').1).2
    have h61 : 61 = P.p ∨ 61 = q₀ ∨ 61 ∈ S' :=
      hstep_S' 13 h13_m h13_ne 61 (by norm_num) (by norm_num) (by norm_num)
    rcases h61 with hp61 | hq₀61 | h61_S'
    · -- Branche B1 (`13 ∈ S'`, `61 = P.p`, Feuilles 04–06)
      have h31 : 31 = q₀ ∨ 31 ∈ S' := by
        have h31_m : 31 ∈ P.m.primeFactors :=
          prime_dvd_p_add_one_mem_m_eet P (by norm_num) (by decide) (by rw [← hp61]; norm_num)
        by_cases h31q : 31 = q₀
        · exact Or.inl h31q
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h31q, h31_m⟩, by norm_num⟩)
      rcases h31 with hq₀31 | h31_S'
      · -- Feuille 04 B1a (`13 ∈ S'`, `61 = P.p`, `q₀ = 31`) : Pocklington `917087137`
        subst hq₀31
        have h917_S' : 917087137 ∈ S' := by
          have h917_dvd : 917087137 ∣ σ 1 (31 ^ 6) := by
            rw [sigma_31_6_eq_eet]
          rcases hstep_q0 917087137 prime_917087137_eet (by norm_num) (by decide) h917_dvd
            with hp_eq | hmem
          · rw [← hp61] at hp_eq; exact absurd hp_eq (by decide)
          · exact hmem
        have h43_S' : 43 ∈ S' :=
          hstep_mod4 917087137 h917_S' 43 (by norm_num) (by norm_num) (by norm_num) (by decide)
            (phi3_dvd_of_mod_eet (by norm_num : 917087137 % 43 = 36 % 43) (by norm_num))
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_eet (L := [13, 43, 917087137]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        exact absurd (le_trans h3le hS'_card) (by decide)
      · have h31_ne : 31 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h31_S').1).1
        have h31_m : 31 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h31_S').1).2
        have h331 : 331 = q₀ ∨ 331 ∈ S' := by
          rcases hstep_S' 31 h31_m h31_ne 331 (by norm_num) (by norm_num) (by norm_num)
            with hp_eq | hq | hmem
          · omega
          · exact Or.inl hq
          · exact Or.inr hmem
        rcases h331 with hq₀331 | h331_S'
        · -- Feuille 05 B1b (`13, 31 ∈ S'`, `61 = P.p`, `q₀ = 331`)
          subst hq₀331
          have h2180921_m : 2180921 ∈ P.m.primeFactors := by
            rcases hstep_q0_m 2180921 (by norm_num) (by decide)
                sigma_331_6_dvd_2180921_eet with hp_eq | hmem
            · rw [← hp61] at hp_eq; exact absurd hp_eq (by decide)
            · exact hmem
          have h3217_S' : 3217 ∈ S' := by
            rcases hstep_S' 2180921 h2180921_m (by decide) 3217 (by norm_num) (by norm_num)
                (phi3_dvd_of_mod_eet (by norm_num : 2180921 % 3217 = 3012 % 3217) (by norm_num))
              with hp_eq | hq_eq | hmem
            · rw [← hp61] at hp_eq; exact absurd hp_eq (by decide)
            · exact absurd hq_eq (by decide)
            · exact hmem
          have h3le : 3 ≤ S'.card :=
            card_ge_of_list_subset_eet (L := [13, 31, 3217]) rfl (by decide) fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          exact absurd (le_trans h3le hS'_card) (by decide)
        · -- Feuille 06 B1c (`13, 31, 331 ∈ S'`, `61 = P.p`)
          have h3le : 3 ≤ S'.card :=
            card_ge_of_list_subset_eet (L := [13, 31, 331]) rfl (by decide) fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
          exact absurd (le_trans h3le hS'_card) (by decide)
    · -- Feuille 07 B2 (`13 ∈ S'`, `q₀ = 61`) : Pocklington `52379047267` + `t5_cubic_eisenstein_descent`
      subst hq₀61
      set r : ℕ := 52379047267
      have hr_prime : r.Prime := prime_52379047267_eet
      have hr_mod4 : r % 4 = 3 := by decide
      have hr_S' : r ∈ S' := by
        have hr_dvd : r ∣ σ 1 (61 ^ 6) := by rw [sigma_61_6_eq_eet]
        rcases hstep_q0 r hr_prime (by decide) (by decide) hr_dvd with hp_eq | hmem
        · have := P.hp4; omega
        · exact hmem
      have hr_m : r ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hr_S').1).2
      have hr_e1 : P.m.factorization r = 1 := hrest r hr_m (by decide)
      obtain ⟨hσr_eq, _, ht5⟩ := t5_cubic_eisenstein_descent hr_prime
      obtain ⟨h3_σr, hnot9_σr, hM_mod6, _, _⟩ := ht5 (by decide : r % 3 = 1)
      set M : ℕ := σ 1 (r ^ 2) / 3
      have h3M : 3 * M = σ 1 (r ^ 2) := Nat.mul_div_cancel' h3_σr
      have hM_odd : Odd M := by
        have hM2 : M % 2 = 1 := by omega
        exact Nat.odd_iff.mpr hM2
      have hσr_mod4 : σ 1 (r ^ 2) % 4 = 1 := by
        rw [hσr_eq]
        have hr_eq4 : r = 4 * (r / 4) + 3 := by omega
        have hexp : r ^ 2 + r + 1 = 1 + 4 * (4 * (r / 4) ^ 2 + 7 * (r / 4) + 3) := by
          conv_lhs => rw [hr_eq4]
          ring
        rw [hexp, Nat.add_mul_mod_self_left]
      have hM_mod4 : M % 4 = 3 := by
        have h3M4 : (3 * M) % 4 = 1 := by rw [h3M]; exact hσr_mod4
        omega
      obtain ⟨s, hs_prime, hs_dvd_M, hs_mod4⟩ :=
        exists_prime_dvd_mod_four_eq_three_eet M hM_odd hM_mod4
      have hs_dvd_σr : s ∣ σ 1 (r ^ 2) := dvd_trans hs_dvd_M ⟨3, by rw [← h3M, mul_comm]⟩
      have hs_dvd_phi3 : s ∣ 1 + r + r ^ 2 := by
        have h1 : 1 + r + r ^ 2 = σ 1 (r ^ 2) := by rw [hσr_eq]; ring
        exact h1 ▸ hs_dvd_σr
      have hs_ne3 : s ≠ 3 := by
        intro hs3
        subst hs3
        have : 9 ∣ σ 1 (r ^ 2) := by
          rcases hs_dvd_M with ⟨k, hk⟩
          exact ⟨k, by rw [← h3M, hk]; ring⟩
        exact hnot9_σr this
      have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
      have hs_mod3 : s % 3 = 1 :=
        ((phi3_properties_eet hr_prime hr_odd).1 s hs_prime hs_dvd_phi3).resolve_left hs_ne3
      have hs_S' : s ∈ S' := by
        rcases hstep_S' r hr_m (by decide) s hs_prime hs_mod3 hs_dvd_phi3 with hp_eq | hq_eq | hmem
        · have := P.hp4; omega
        · subst hq_eq; norm_num at hs_mod4
        · exact hmem
      have hs_ne13 : s ≠ 13 := by
        intro h13
        subst h13
        norm_num at hs_mod4
      have hs_ner : s ≠ r := by
        intro hsr
        have hr_dvd_σr : r ∣ σ 1 (r ^ 2) := hsr ▸ hs_dvd_σr
        have hr_dvd_1 : r ∣ 1 := by
          have hsum : r ∣ r ^ 2 + r + 1 := by rw [← hσr_eq]; exact hr_dvd_σr
          have hdiv : r ∣ r * (r + 1) := dvd_mul_right r (r + 1)
          have hsum_eq : r ^ 2 + r + 1 = r * (r + 1) + 1 := by
            clear * -
            ring
          rw [hsum_eq] at hsum
          exact (Nat.dvd_add_right hdiv).mp hsum
        exact hr_prime.not_dvd_one hr_dvd_1
      have hnd : ([13, r, s] : List ℕ).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨by decide, hs_ne13.symm⟩, hs_ner.symm⟩
      have h3le : 3 ≤ S'.card :=
        card_ge_of_list_subset_eet (L := [13, r, s]) rfl hnd fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      exact absurd (le_trans h3le hS'_card) (by decide)
    · -- Branche B3 (`13, 61 ∈ S'`, Feuilles 08–10)
      have h61_ne : 61 ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp h61_S').1).1
      have h61_m : 61 ∈ P.m.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp h61_S').1).2
      have h97 : 97 = P.p ∨ 97 = q₀ ∨ 97 ∈ S' :=
        hstep_S' 61 h61_m h61_ne 97 (by norm_num) (by norm_num) (by norm_num)
      rcases h97 with hp97 | hq₀97 | h97_S'
      · -- Feuille 08 B3a (`13, 61 ∈ S'`, `97 = P.p`)
        have h7_S' : 7 ∈ S' :=
          hstep_p1 7 (by norm_num) (by norm_num) (by decide) hq₀_ne7.symm (by rw [← hp97]; norm_num)
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_eet (L := [7, 13, 61]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega
      · -- Feuille 09 B3b (`13, 61 ∈ S'`, `q₀ = 97`)
        subst hq₀97
        have h43_S' : 43 ∈ S' := by
          rcases hstep_q0 43 (by norm_num) (by norm_num) (by decide) sigma_97_6_dvd_43_eet
            with hp_eq | hmem
          · have := P.hp4; omega
          · exact hmem
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_eet (L := [13, 43, 61]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega
      · -- Feuille 10 B3c (`13, 61, 97 ∈ S'`)
        have h3le : 3 ≤ S'.card :=
          card_ge_of_list_subset_eet (L := [13, 61, 97]) rfl (by decide) fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
        omega

/-! ### Bloc 2 — Congruences de Kanold (`e_q % 11 = 5`, `e_q % 13 = 6`, `e_q % 5 = 2`) -/

private lemma sum_range_strictMono_eet {ℓ a b : ℕ} (hℓ : 2 ≤ ℓ) (hab : a < b) :
    ∑ i ∈ Finset.range ℓ, a ^ i < ∑ i ∈ Finset.range ℓ, b ^ i :=
  Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hab.le i)
    ⟨1, Finset.mem_range.mpr (by omega), by simp [hab]⟩

private lemma sum_range_lt_two_mul_pow_eet {q ℓ : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hℓ : 1 ≤ ℓ) :
    ∑ i ∈ Finset.range ℓ, q ^ i < 2 * q ^ (ℓ - 1) := by
  have hσ : σ 1 (q ^ (ℓ - 1)) = ∑ i ∈ Finset.range ℓ, q ^ i := by
    rw [sigma_one_prime_pow hq (ℓ - 1), Nat.sub_add_cancel hℓ]
  have hpred : (q - 1) * ∑ i ∈ Finset.range ℓ, q ^ i < q * q ^ (ℓ - 1) := by
    rw [← hσ]
    exact pred_mul_sigma_lt_mul_pow_k6 hq (ℓ - 1)
  have hq2 : q < 2 * (q - 1) := by omega
  have hmul : (q - 1) * ∑ i ∈ Finset.range ℓ, q ^ i < (q - 1) * (2 * q ^ (ℓ - 1)) := by
    calc
      (q - 1) * ∑ i ∈ Finset.range ℓ, q ^ i < q * q ^ (ℓ - 1) := hpred
      _ ≤ (2 * (q - 1)) * q ^ (ℓ - 1) := Nat.mul_le_mul_right _ hq2.le
      _ = (q - 1) * (2 * q ^ (ℓ - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma phi_prime_pow_of_all_mod_ell_eet
    {n ℓ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hndvd : ¬ ℓ ∣ n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % ℓ = (ℓ - 1) / 2) :
    P.p % ℓ = 1 ∧
    (∀ q ∈ P.m.primeFactors,
      q ≠ ℓ ∧ q % ℓ ≠ 1 ∧
      1 ≤ (∑ i ∈ Finset.range ℓ, q ^ i).factorization P.p ∧
      ∑ i ∈ Finset.range ℓ, q ^ i =
        P.p ^ (∑ i ∈ Finset.range ℓ, q ^ i).factorization P.p) := by
  have hℓ_odd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  have hℓ_eq : ℓ = 2 * ((ℓ - 1) / 2) + 1 := by
    have := Nat.odd_iff.mp hℓ_odd
    omega
  have hΦ_dvd_2n : ∀ q ∈ P.m.primeFactors, ∑ i ∈ Finset.range ℓ, q ^ i ∣ 2 * n := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    set k : ℕ := P.m.factorization q
    have hmod : k = ℓ * (k / ℓ) + (ℓ - 1) / 2 := by
      rw [← hm q hq]
      exact (Nat.div_add_mod k ℓ).symm
    have hℓ_dvd_exp : ℓ ∣ 2 * k + 1 := by
      refine ⟨2 * (k / ℓ) + 1, ?_⟩
      calc
        2 * k + 1 = 2 * (ℓ * (k / ℓ) + (ℓ - 1) / 2) + 1 := by conv_lhs => rw [hmod]
        _ = ℓ * (2 * (k / ℓ)) + (2 * ((ℓ - 1) / 2) + 1) := by ring
        _ = ℓ * (2 * (k / ℓ)) + ℓ := by rw [← hℓ_eq]
        _ = ℓ * (2 * (k / ℓ) + 1) := by ring
    have hdvd_Z : (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (2 * k)) : ℤ) :=
      phi_prime_dvd_sigma_of_mod_eet hq_prime hℓ3 hℓ_dvd_exp
    rw [phi_eval_sum_range_eet hℓ q] at hdvd_Z
    have h1 : ∑ i ∈ Finset.range ℓ, q ^ i ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
      Int.natCast_dvd_natCast.mp hdvd_Z
    have h2 : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_eet P]
      exact Finset.dvd_prod_of_mem _ hq
    exact dvd_trans (dvd_trans h1 h2) (sigma_m_sq_dvd_two_mul_eet P)
  have hmain : ∀ q ∈ P.m.primeFactors,
      q ≠ ℓ ∧ q % ℓ ≠ 1 ∧
      1 ≤ (∑ i ∈ Finset.range ℓ, q ^ i).factorization P.p ∧
      ∑ i ∈ Finset.range ℓ, q ^ i =
        P.p ^ (∑ i ∈ Finset.range ℓ, q ^ i).factorization P.p ∧
      P.p % ℓ = 1 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := odd_of_mem_m_primeFactors_eet hodd P hq
    have hq_neℓ : q ≠ ℓ := by
      intro heq
      apply hndvd
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (heq ▸ Nat.dvd_of_mem_primeFactors hq) (by decide)) _
    set Φ : ℕ := ∑ i ∈ Finset.range ℓ, q ^ i
    have hΦ_odd : Φ % 2 = 1 := by
      dsimp only [Φ]
      rw [Finset.sum_nat_mod]
      have h1 : ∀ i ∈ Finset.range ℓ, q ^ i % 2 = 1 := fun i _ ↦ by
        rw [Nat.pow_mod, Nat.odd_iff.mp hq_odd, one_pow, Nat.one_mod]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      exact Nat.odd_iff.mp hℓ_odd
    have hΦ_gt1 : 1 < Φ := by
      have h01 : 1 + q ≤ Φ := by
        have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
        have h1_mem : 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
        have h01_sub : ({0, 1} : Finset ℕ) ⊆ Finset.range ℓ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) h01_sub
        rw [Finset.sum_pair (by decide), pow_zero, pow_one] at hsum
        exact hsum
      have hq2 := hq_prime.two_le
      omega
    have hΦ_pf_sub : Φ.primeFactors ⊆ {P.p} := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd_Φ : r ∣ Φ := Nat.dvd_of_mem_primeFactors hr
      have hr_ne2 : r ≠ 2 := by
        intro h2
        have h2_Φ : 2 ∣ Φ := h2 ▸ hr_dvd_Φ
        omega
      have hr_dvd_Z : (r : ℤ) ∣ (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) := by
        rw [phi_eval_sum_range_eet hℓ q]
        exact Int.natCast_dvd_natCast.mpr hr_dvd_Φ
      have hr_mod : r % ℓ = 1 := by
        rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq_prime hq_odd hℓ3 hr_prime hr_dvd_Z
          with hmod | ⟨hr_dvd_ℓ, _, _⟩
        · exact hmod
        · exfalso
          have hr_eq_ℓ : r = ℓ := (Nat.prime_dvd_prime_iff_eq hr_prime hℓ).mp hr_dvd_ℓ
          have hℓ_dvd_2n : ℓ ∣ 2 * n := hr_eq_ℓ ▸ dvd_trans hr_dvd_Φ (hΦ_dvd_2n q hq)
          rcases hℓ.dvd_mul.mp hℓ_dvd_2n with hℓ2 | hℓn
          · have : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓ2
            omega
          · exact hndvd hℓn
      have hr_dvd_2n : r ∣ 2 * n := dvd_trans hr_dvd_Φ (hΦ_dvd_2n q hq)
      rcases prime_dvd_two_mul_n_mem_or_eq_p_eet P hr_prime hr_ne2 hr_dvd_2n with hreq | hr_m
      · exact Finset.mem_singleton.mpr hreq
      · exfalso
        have hΦr_mod : (∑ i ∈ Finset.range ℓ, r ^ i) % ℓ = 0 := by
          rw [Finset.sum_nat_mod]
          have h1 : ∀ i ∈ Finset.range ℓ, r ^ i % ℓ = 1 := fun i _ ↦ by
            rw [Nat.pow_mod, hr_mod, one_pow, Nat.mod_eq_of_lt hℓ.one_lt]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
            Nat.mod_self]
        have hℓ_dvd_Φr : ℓ ∣ ∑ i ∈ Finset.range ℓ, r ^ i := Nat.dvd_of_mod_eq_zero hΦr_mod
        have hℓ_dvd_2n : ℓ ∣ 2 * n := dvd_trans hℓ_dvd_Φr (hΦ_dvd_2n r hr_m)
        rcases hℓ.dvd_mul.mp hℓ_dvd_2n with hℓ2 | hℓn
        · have : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓ2
          omega
        · exact hndvd hℓn
    have hpf_eq : Φ.primeFactors = {P.p} := by
      obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hΦ_gt1
      have hrp : r = P.p := Finset.mem_singleton.mp (hΦ_pf_sub hr)
      apply Finset.Subset.antisymm hΦ_pf_sub
      intro x hx
      rw [Finset.mem_singleton.mp hx, ← hrp]
      exact hr
    have hΦ_eq : Φ = P.p ^ Φ.factorization P.p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : Φ ≠ 0)]
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]
    have hp_mem : P.p ∈ Φ.primeFactors := by rw [hpf_eq]; exact Finset.mem_singleton_self P.p
    have hk_ge1 : 1 ≤ Φ.factorization P.p :=
      (P.hp_prime.dvd_iff_one_le_factorization (by omega : Φ ≠ 0)).mp
        (Nat.dvd_of_mem_primeFactors hp_mem)
    have hp_mod : P.p % ℓ = 1 := by
      have hp_dvd_Φ : P.p ∣ Φ := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_dvd_Z : (P.p : ℤ) ∣ (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) := by
        rw [phi_eval_sum_range_eet hℓ q]
        exact Int.natCast_dvd_natCast.mpr hp_dvd_Φ
      have hp_odd : Odd P.p := by
        have := P.hp4
        exact Nat.odd_iff.mpr (by omega)
      rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq_prime hq_odd hℓ3 P.hp_prime hp_dvd_Z
        with hmod | ⟨hp_dvd_ℓ, _, _⟩
      · exact hmod
      · exfalso
        have hp_eq_ℓ : P.p = ℓ := (Nat.prime_dvd_prime_iff_eq P.hp_prime hℓ).mp hp_dvd_ℓ
        apply hndvd
        have hα_pos : 1 ≤ P.α := by have := P.hα4; omega
        have hP_dvd_n : P.p ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
        rwa [← hp_eq_ℓ]
    have hq_mod_ne1 : q % ℓ ≠ 1 := by
      intro hq1
      have hΦ_mod : Φ % ℓ = 0 := by
        dsimp only [Φ]
        rw [Finset.sum_nat_mod]
        have h1 : ∀ i ∈ Finset.range ℓ, q ^ i % ℓ = 1 := fun i _ ↦ by
          rw [Nat.pow_mod, hq1, one_pow, Nat.mod_eq_of_lt hℓ.one_lt]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          Nat.mod_self]
      have hℓ_dvd_Φ : ℓ ∣ Φ := Nat.dvd_of_mod_eq_zero hΦ_mod
      rw [hΦ_eq] at hℓ_dvd_Φ
      have hℓ_dvd_p : ℓ ∣ P.p := hℓ.dvd_of_dvd_pow hℓ_dvd_Φ
      have hℓ_eq_p : ℓ = P.p := (Nat.prime_dvd_prime_iff_eq hℓ P.hp_prime).mp hℓ_dvd_p
      rw [← hℓ_eq_p] at hp_mod
      rw [Nat.mod_self] at hp_mod
      omega
    exact ⟨hq_neℓ, hq_mod_ne1, hk_ge1, hΦ_eq, hp_mod⟩
  have hm_nonempty : P.m.primeFactors.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hab := (abundancy_radical_totient_bound n hperf).1
    have hrad : radical n = P.p := by
      rw [(omega_and_radical_eq_of_params n P).2.2.2]
      unfold radical
      rw [hem, Finset.prod_empty, mul_one]
    have htot : (radical n).totient = P.p - 1 := by
      rw [hrad, Nat.totient_prime P.hp_prime]
    rw [htot, hrad] at hab
    have := P.hp_prime.two_le
    omega
  obtain ⟨q₀, hq₀⟩ := hm_nonempty
  exact ⟨(hmain q₀ hq₀).2.2.2.2, fun q hq ↦
    ⟨(hmain q hq).1, (hmain q hq).2.1, (hmain q hq).2.2.1, (hmain q hq).2.2.2.1⟩⟩

private lemma phi_k_ge_index_eet
    {S : Finset ℕ} {P_p ℓ : ℕ} (hp_prime : P_p.Prime) (hℓ : 2 ≤ ℓ)
    (hpow : ∀ q ∈ S,
      1 ≤ (∑ i ∈ Finset.range ℓ, q ^ i).factorization P_p ∧
      ∑ i ∈ Finset.range ℓ, q ^ i = P_p ^ (∑ i ∈ Finset.range ℓ, q ^ i).factorization P_p) :
    ∀ j (hj : j < (S.sort (· ≤ ·)).length),
      P_p ^ (j + 1) ≤ ∑ i ∈ Finset.range ℓ, ((S.sort (· ≤ ·))[j]) ^ i := by
  set L : List ℕ := S.sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort_eet S
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ S := fun j hj ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hk_ge : ∀ j (hj : j < L.length),
      j + 1 ≤ (∑ i ∈ Finset.range ℓ, L[j] ^ i).factorization P_p := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact (hpow L[0] (hL_mem 0 hj)).1
    | succ j ih =>
      intro hj
      have hj' : j < L.length := by omega
      have hih := ih hj'
      have hlt_q : L[j] < L[j + 1] :=
        (List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj' hj (by omega)
      have hlt_Φ : ∑ i ∈ Finset.range ℓ, L[j] ^ i < ∑ i ∈ Finset.range ℓ, L[j + 1] ^ i :=
        sum_range_strictMono_eet hℓ hlt_q
      rw [(hpow L[j] (hL_mem j hj')).2, (hpow L[j + 1] (hL_mem (j + 1) hj)).2] at hlt_Φ
      have hk_lt :
          (∑ i ∈ Finset.range ℓ, L[j] ^ i).factorization P_p <
            (∑ i ∈ Finset.range ℓ, L[j + 1] ^ i).factorization P_p :=
        (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp hlt_Φ
      omega
  intro j hj
  calc
    P_p ^ (j + 1)
      ≤ P_p ^ (∑ i ∈ Finset.range ℓ, L[j] ^ i).factorization P_p :=
        Nat.pow_le_pow_right hp_prime.pos (hk_ge j hj)
    _ = ∑ i ∈ Finset.range ℓ, L[j] ^ i := (hpow L[j] (hL_mem j hj)).2.symm

private lemma eleven_dvd_of_all_m_factorization_mod_eleven_eq_five_aux_eet
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hndvd11 : ¬ 11 ∣ n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 11 = 5) : False := by
  obtain ⟨hp_mod11, hΦ_info⟩ :=
    phi_prime_pow_of_all_mod_ell_eet hodd hperf P (by norm_num : Nat.Prime 11) (by decide)
      hndvd11 (fun q hq ↦ by simpa using hm q hq)
  have hp_ge89 : 89 ≤ P.p := by
    have hp4 := P.hp4
    have hp_mod44 : P.p % 44 = 1 := by omega
    have hcases : P.p = 1 ∨ P.p = 45 ∨ 89 ≤ P.p := by omega
    rcases hcases with h1 | h45 | h89
    · have := P.hp_prime.two_le; omega
    · exfalso
      have hp_pr := P.hp_prime
      rw [h45] at hp_pr
      norm_num at hp_pr
    · exact h89
  have hq_mod4 : ∀ q ∈ P.m.primeFactors, q % 4 = 3 := by
    intro q hq
    have hq_odd := odd_of_mem_m_primeFactors_eet hodd P hq
    have hodd_mod := Nat.odd_iff.mp hq_odd
    by_contra hne3
    have hq_mod1 : q % 4 = 1 := by omega
    have hΦ_mod4 : (∑ i ∈ Finset.range 11, q ^ i) % 4 = 3 := by
      rw [Finset.sum_nat_mod]
      have h1 : ∀ i ∈ Finset.range 11, q ^ i % 4 = 1 := fun i _ ↦ by
        rw [Nat.pow_mod, hq_mod1, one_pow, Nat.one_mod]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hΦ_eq := (hΦ_info q hq).2.2.2
    have hpow_mod4 : (P.p ^ (∑ i ∈ Finset.range 11, q ^ i).factorization P.p) % 4 = 1 := by
      rw [Nat.pow_mod, P.hp4, one_pow]
      rfl
    omega
  have h3_not : 3 ∉ P.m.primeFactors := by
    intro h3
    have h23_dvd : 23 ∣ ∑ i ∈ Finset.range 11, 3 ^ i := by norm_num
    rw [(hΦ_info 3 h3).2.2.2] at h23_dvd
    have h23_p : 23 = P.p :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp
        ((by norm_num : Nat.Prime 23).dvd_of_dvd_pow h23_dvd)
    have := P.hp4
    omega
  have h7_not : 7 ∉ P.m.primeFactors := by
    intro h7
    have h1123_dvd : 1123 ∣ ∑ i ∈ Finset.range 11, 7 ^ i := by norm_num
    rw [(hΦ_info 7 h7).2.2.2] at h1123_dvd
    have h1123_p : 1123 = P.p :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp
        ((by norm_num : Nat.Prime 1123).dvd_of_dvd_pow h1123_dvd)
    have := P.hp4
    omega
  have hq_ge19 : ∀ q ∈ P.m.primeFactors, 19 ≤ q := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_mod4' := hq_mod4 q hq
    have hq_ne11 := (hΦ_info q hq).1
    have hq_ne3 : q ≠ 3 := fun h ↦ h3_not (h ▸ hq)
    have hq_ne7 : q ≠ 7 := fun h ↦ h7_not (h ▸ hq)
    have hq_ne15 : q ≠ 15 := by
      intro h15
      rw [h15] at hq_prime
      norm_num at hq_prime
    have := hq_prime.two_le
    omega
  set S : Finset ℕ := P.m.primeFactors
  set L : List ℕ := S.sort (· ≤ ·)
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ S := fun j hj ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hΦ_pow : ∀ q ∈ S,
      1 ≤ (∑ i ∈ Finset.range 11, q ^ i).factorization P.p ∧
      ∑ i ∈ Finset.range 11, q ^ i = P.p ^ (∑ i ∈ Finset.range 11, q ^ i).factorization P.p :=
    fun q hq ↦ ⟨(hΦ_info q hq).2.2.1, (hΦ_info q hq).2.2.2⟩
  have hP_le_Φ := phi_k_ge_index_eet P.hp_prime (by decide : 2 ≤ 11) hΦ_pow
  have hbase2 : ∀ k : ℕ, 3 ≤ k → 2 * (2 ^ (k + 1)) ^ 10 < 89 ^ (2 * k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k < 3
      · have hk3 : k + 1 = 3 := by omega
        rw [hk3]
        norm_num
      · have hih := ih (by omega)
        have hLHS : 2 * (2 ^ (k + 1 + 1)) ^ 10 = (2 * (2 ^ (k + 1)) ^ 10) * 2 ^ 10 := by
          rw [pow_succ (2 : ℕ) (k + 1), mul_pow]
          ring
        have hRHS : 89 ^ (2 * (k + 1) + 1) = 89 ^ (2 * k + 1) * 89 ^ 2 := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        rw [hLHS, hRHS]
        calc
          (2 * (2 ^ (k + 1)) ^ 10) * 2 ^ 10
            < 89 ^ (2 * k + 1) * 2 ^ 10 := Nat.mul_lt_mul_of_pos_right hih (pow_pos (by decide : 0 < 2) 10)
          _ ≤ 89 ^ (2 * k + 1) * 89 ^ 2 := Nat.mul_le_mul_left _ (by decide)
  have hL_tail_lb : ∀ j (hj : j < L.length), 6 ≤ j → 2 ^ (j / 2 + 1) + 1 ≤ L[j] := by
    intro j hj hj6
    set k : ℕ := j / 2
    have hk3 : 3 ≤ k := by omega
    have hkj : 2 * k + 1 ≤ j + 1 := by omega
    have hq_mem := hL_mem j hj
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_ge3 : 3 ≤ L[j] := by have := hq_ge19 L[j] hq_mem; omega
    have hΦ_lt : ∑ i ∈ Finset.range 11, L[j] ^ i < 2 * L[j] ^ 10 :=
      sum_range_lt_two_mul_pow_eet hq_prime hq_ge3 (by decide)
    have h89_lt : 2 * (2 ^ (k + 1)) ^ 10 < 2 * L[j] ^ 10 := by
      calc
        2 * (2 ^ (k + 1)) ^ 10 < 89 ^ (2 * k + 1) := hbase2 k hk3
        _ ≤ P.p ^ (2 * k + 1) := Nat.pow_le_pow_left hp_ge89 _
        _ ≤ P.p ^ (j + 1) := Nat.pow_le_pow_right P.hp_prime.pos hkj
        _ ≤ ∑ i ∈ Finset.range 11, L[j] ^ i := hP_le_Φ j hj
        _ < 2 * L[j] ^ 10 := hΦ_lt
    have hpow_lt : (2 ^ (k + 1)) ^ 10 < L[j] ^ 10 := by omega
    have hlt : 2 ^ (k + 1) < L[j] := lt_of_pow_lt_pow_left₀ 10 (Nat.zero_le _) hpow_lt
    omega
  let g : ℕ → ℕ := fun j ↦ if j < L.length then L.getD j 1 else 2 ^ (j / 2 + 1) + 1
  have hg_ge : ∀ j, 6 ≤ j → 2 ^ (j / 2 + 1) + 1 ≤ g j := by
    intro j hj6
    dsimp only [g]
    split_ifs with hlt
    · rw [list_getD_eq_getElem_eet L j 1 hlt]
      exact hL_tail_lb j hlt hj6
    · exact le_rfl
  let M : ℕ := max 3 ((L.length + 1) / 2)
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hL_le_2M : L.length ≤ 2 * M := by
    have : (L.length + 1) / 2 ≤ M := le_max_right 3 _
    omega
  have htel_pair : ∀ m, 3 ≤ m →
      49 * (2 ^ m) ^ 2 * (∏ j ∈ Finset.Ico 6 (2 * m), g j) ≤
        64 * (2 ^ m - 1) ^ 2 * (∏ j ∈ Finset.Ico 6 (2 * m), (g j - 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : m < 3
      · have hm3 : m + 1 = 3 := by omega
        rw [hm3]
        simp only [show 2 * 3 = 6 by rfl, Finset.Ico_self, Finset.prod_empty, mul_one]
        decide
      · have hih := ih (by omega)
        have hIco_step : Finset.Ico 6 (2 * (m + 1)) =
            insert (2 * m + 1) (insert (2 * m) (Finset.Ico 6 (2 * m))) := by
          have h1 : Finset.Ico 6 (2 * m + 1) = insert (2 * m) (Finset.Ico 6 (2 * m)) := by
            rw [← Nat.Ico_succ_right_eq_insert_Ico (by omega : 6 ≤ 2 * m)]
          have h2 : Finset.Ico 6 (2 * (m + 1)) =
              insert (2 * m + 1) (Finset.Ico 6 (2 * m + 1)) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
              ← Nat.Ico_succ_right_eq_insert_Ico (by omega : 6 ≤ 2 * m + 1)]
          rw [h2, h1]
        have hnot1 : 2 * m ∉ Finset.Ico 6 (2 * m) := by simp
        have hnot2 : 2 * m + 1 ∉ insert (2 * m) (Finset.Ico 6 (2 * m)) := by simp
        set B : ℕ := 2 ^ m
        have hB8 : 8 ≤ B := by
          calc
            8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        set C : ℕ := B - 1
        have hC_pos : 0 < C := by omega
        have h2B1 : 2 ^ (m + 1) - 1 = 2 * C + 1 := by
          have : 2 ^ (m + 1) = 2 * B := by rw [pow_succ']
          omega
        have hdiv_a : (2 * m) / 2 + 1 = m + 1 := by omega
        have hdiv_b : (2 * m + 1) / 2 + 1 = m + 1 := by omega
        have ha_ge : 2 * B + 1 ≤ g (2 * m) := by
          have h := hg_ge (2 * m) (by omega)
          rw [hdiv_a, pow_succ'] at h
          exact h
        have hb_ge : 2 * B + 1 ≤ g (2 * m + 1) := by
          have h := hg_ge (2 * m + 1) (by omega)
          rw [hdiv_b, pow_succ'] at h
          exact h
        have hstep_fn : ∀ x : ℕ, 2 * B + 1 ≤ x → x * (2 * C) ≤ (x - 1) * (2 * C + 1) := by
          intro x hx
          set a : ℕ := x - 1
          have hx_eq : x = a + 1 := by omega
          rw [hx_eq]
          have h1 : (a + 1) * (2 * C) = 2 * a * C + 2 * C := by ring
          have h2 : a * (2 * C + 1) = 2 * a * C + a := by ring
          omega
        have hstep1 := hstep_fn (g (2 * m)) ha_ge
        have hstep2 := hstep_fn (g (2 * m + 1)) hb_ge
        have h2B_eq : 2 ^ (m + 1) = 2 * B := by rw [pow_succ']
        have hmul : C ^ 2 * (49 * (2 ^ (m + 1)) ^ 2 * (∏ j ∈ Finset.Ico 6 (2 * (m + 1)), g j)) ≤
            C ^ 2 * (64 * (2 ^ (m + 1) - 1) ^ 2 *
              (∏ j ∈ Finset.Ico 6 (2 * (m + 1)), (g j - 1))) := by
          rw [hIco_step, Finset.prod_insert hnot2, Finset.prod_insert hnot1,
            Finset.prod_insert hnot2, Finset.prod_insert hnot1, h2B1, h2B_eq]
          calc
            C ^ 2 * (49 * (2 * B) ^ 2 * (g (2 * m + 1) * (g (2 * m) * ∏ j ∈ Finset.Ico 6 (2 * m), g j)))
              = (49 * B ^ 2 * ∏ j ∈ Finset.Ico 6 (2 * m), g j) *
                  ((g (2 * m) * (2 * C)) * (g (2 * m + 1) * (2 * C))) := by ring
            _ ≤ (64 * C ^ 2 * ∏ j ∈ Finset.Ico 6 (2 * m), (g j - 1)) *
                  (((g (2 * m) - 1) * (2 * C + 1)) * ((g (2 * m + 1) - 1) * (2 * C + 1))) :=
                Nat.mul_le_mul hih (Nat.mul_le_mul hstep1 hstep2)
            _ = C ^ 2 * (64 * (2 * C + 1) ^ 2 *
                  ((g (2 * m + 1) - 1) * ((g (2 * m) - 1) * ∏ j ∈ Finset.Ico 6 (2 * m), (g j - 1)))) := by
                ring
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos hC_pos 2)
  have htail_bound :
      49 * (∏ j ∈ Finset.Ico 6 (max 6 L.length), L.getD j 1) ≤
        64 * (∏ j ∈ Finset.Ico 6 (max 6 L.length), (L.getD j 1 - 1)) := by
    set K : ℕ := max 6 L.length
    have hK6 : 6 ≤ K := le_max_left 6 L.length
    have hK_2M : K ≤ 2 * M := by omega
    have hIco_split_N :
        ∏ j ∈ Finset.Ico 6 (2 * M), g j =
          (∏ j ∈ Finset.Ico 6 K, L.getD j 1) * (∏ j ∈ Finset.Ico K (2 * M), g j) := by
      rw [← Finset.prod_Ico_consecutive g hK6 hK_2M]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      by_cases hlt : j < L.length
      · simp only [g, hlt, ↓reduceIte]
      · exfalso
        rcases lt_max_iff.mp hj.2 with h1 | h2
        · exact absurd h1 (by omega)
        · exact hlt h2
    have hIco_split_D :
        ∏ j ∈ Finset.Ico 6 (2 * M), (g j - 1) =
          (∏ j ∈ Finset.Ico 6 K, (L.getD j 1 - 1)) * (∏ j ∈ Finset.Ico K (2 * M), (g j - 1)) := by
      rw [← Finset.prod_Ico_consecutive (fun j ↦ g j - 1) hK6 hK_2M]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      by_cases hlt : j < L.length
      · simp only [g, hlt, ↓reduceIte]
      · exfalso
        rcases lt_max_iff.mp hj.2 with h1 | h2
        · exact absurd h1 (by omega)
        · exact hlt h2
    have hrem_pos : 0 < ∏ j ∈ Finset.Ico K (2 * M), g j := by
      refine Finset.prod_pos fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact lt_of_lt_of_le (Nat.succ_pos _) (hg_ge j (le_trans hK6 hj.1))
    have hrem_le : ∏ j ∈ Finset.Ico K (2 * M), (g j - 1) ≤ ∏ j ∈ Finset.Ico K (2 * M), g j :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ 1
    have h2M_sub_le : (2 ^ M - 1) ^ 2 ≤ (2 ^ M) ^ 2 :=
      Nat.pow_le_pow_left (Nat.sub_le _ 1) 2
    have hmain_tel := htel_pair M hM3
    rw [hIco_split_N, hIco_split_D] at hmain_tel
    have hmul : (2 ^ M) ^ 2 * (∏ j ∈ Finset.Ico K (2 * M), g j) *
          (49 * ∏ j ∈ Finset.Ico 6 K, L.getD j 1) ≤
        (2 ^ M) ^ 2 * (∏ j ∈ Finset.Ico K (2 * M), g j) *
          (64 * ∏ j ∈ Finset.Ico 6 K, (L.getD j 1 - 1)) := by
      calc
        (2 ^ M) ^ 2 * (∏ j ∈ Finset.Ico K (2 * M), g j) *
            (49 * ∏ j ∈ Finset.Ico 6 K, L.getD j 1)
          = (49 * (2 ^ M) ^ 2 * ((∏ j ∈ Finset.Ico 6 K, L.getD j 1) *
              (∏ j ∈ Finset.Ico K (2 * M), g j))) := by ring
        _ ≤ 64 * (2 ^ M - 1) ^ 2 * ((∏ j ∈ Finset.Ico 6 K, (L.getD j 1 - 1)) *
              (∏ j ∈ Finset.Ico K (2 * M), (g j - 1))) := hmain_tel
        _ ≤ 64 * (2 ^ M) ^ 2 * ((∏ j ∈ Finset.Ico 6 K, (L.getD j 1 - 1)) *
              (∏ j ∈ Finset.Ico K (2 * M), g j)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 64 h2M_sub_le)
              (Nat.mul_le_mul_left _ hrem_le)
        _ = (2 ^ M) ^ 2 * (∏ j ∈ Finset.Ico K (2 * M), g j) *
              (64 * ∏ j ∈ Finset.Ico 6 K, (L.getD j 1 - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul
      (Nat.mul_pos (pow_pos (pow_pos (by decide : 0 < 2) M) 2) hrem_pos)
  set P_fin : Finset ℕ := (Finset.range (min 6 L.length)).image (fun j ↦ L.getD j 1)
  have hpref_bound :
      18 ^ 6 * (∏ j ∈ Finset.range (min 6 L.length), L.getD j 1) ≤
        19 ^ 6 * (∏ j ∈ Finset.range (min 6 L.length), (L.getD j 1 - 1)) := by
    have hstep : ∀ t, t ≤ L.length → t ≤ 6 →
        18 ^ t * (∏ j ∈ Finset.range t, L.getD j 1) ≤
          19 ^ t * (∏ j ∈ Finset.range t, (L.getD j 1 - 1)) := by
      intro t
      induction t with
      | zero =>
        intro _ _
        simp only [pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, le_refl]
      | succ t ih =>
        intro htL ht6
        have ht_lt : t < L.length := by omega
        have hget : L.getD t 1 = L[t] := list_getD_eq_getElem_eet L t 1 ht_lt
        have h19 : 19 ≤ L[t] := hq_ge19 L[t] (hL_mem t ht_lt)
        have hstep_t : 18 * L[t] ≤ 19 * (L[t] - 1) := by omega
        rw [Finset.prod_range_succ, Finset.prod_range_succ, hget, pow_succ, pow_succ]
        calc
          18 ^ t * 18 * ((∏ j ∈ Finset.range t, L.getD j 1) * L[t])
            = (18 ^ t * ∏ j ∈ Finset.range t, L.getD j 1) * (18 * L[t]) := by ring
          _ ≤ (19 ^ t * ∏ j ∈ Finset.range t, (L.getD j 1 - 1)) * (19 * (L[t] - 1)) :=
              Nat.mul_le_mul (ih (by omega) (by omega)) hstep_t
          _ = 19 ^ t * 19 * ((∏ j ∈ Finset.range t, (L.getD j 1 - 1)) * (L[t] - 1)) := by ring
    have hbase := hstep (min 6 L.length) (min_le_right 6 L.length) (min_le_left 6 L.length)
    have hpow_le : 18 ^ (6 - min 6 L.length) ≤ 19 ^ (6 - min 6 L.length) :=
      Nat.pow_le_pow_left (by decide) _
    calc
      18 ^ 6 * ∏ j ∈ Finset.range (min 6 L.length), L.getD j 1
        = 18 ^ (6 - min 6 L.length) * (18 ^ min 6 L.length *
            ∏ j ∈ Finset.range (min 6 L.length), L.getD j 1) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (min_le_left 6 L.length)]
      _ ≤ 19 ^ (6 - min 6 L.length) * (19 ^ min 6 L.length *
            ∏ j ∈ Finset.range (min 6 L.length), (L.getD j 1 - 1)) :=
          Nat.mul_le_mul hpow_le hbase
      _ = 19 ^ 6 * ∏ j ∈ Finset.range (min 6 L.length), (L.getD j 1 - 1) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (min_le_left 6 L.length)]
  have hprod_S :
      ∏ q ∈ S, q =
        (∏ j ∈ Finset.range (min 6 L.length), L.getD j 1) *
          (∏ j ∈ Finset.Ico 6 (max 6 L.length), L.getD j 1) := by
    have h := finset_prod_eq_range_sort_prod_eet S id
    change ∏ q ∈ S, q = ∏ j ∈ Finset.range L.length, L.getD j 1 at h
    rw [h]
    by_cases hL6 : L.length ≤ 6
    · have hmin : min 6 L.length = L.length := min_eq_right hL6
      have hmax : max 6 L.length = 6 := max_eq_left hL6
      rw [hmin, hmax, Finset.Ico_self, Finset.prod_empty, mul_one]
    · have h6L : 6 ≤ L.length := by omega
      have hmin : min 6 L.length = 6 := min_eq_left h6L
      have hmax : max 6 L.length = L.length := max_eq_right h6L
      rw [hmin, hmax, Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1) h6L]
  have htot_S :
      ∏ q ∈ S, (q - 1) =
        (∏ j ∈ Finset.range (min 6 L.length), (L.getD j 1 - 1)) *
          (∏ j ∈ Finset.Ico 6 (max 6 L.length), (L.getD j 1 - 1)) := by
    have h := finset_prod_eq_range_sort_prod_eet S (· - 1)
    change ∏ q ∈ S, (q - 1) = ∏ j ∈ Finset.range L.length, (L.getD j 1 - 1) at h
    rw [h]
    by_cases hL6 : L.length ≤ 6
    · have hmin : min 6 L.length = L.length := min_eq_right hL6
      have hmax : max 6 L.length = 6 := max_eq_left hL6
      rw [hmin, hmax, Finset.Ico_self, Finset.prod_empty, mul_one]
    · have h6L : 6 ≤ L.length := by omega
      have hmin : min 6 L.length = 6 := min_eq_left h6L
      have hmax : max 6 L.length = L.length := max_eq_right h6L
      rw [hmin, hmax, Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1 - 1) h6L]
  have hrad_n : radical n = P.p * ∏ q ∈ S, q := (omega_and_radical_eq_of_params n P).2.2.2
  have htot_n : (radical n).totient = (P.p - 1) * ∏ q ∈ S, (q - 1) := by
    rw [totient_radical_eq_prod_sub_one, (omega_and_radical_eq_of_params n P).1,
      Finset.prod_insert (omega_and_radical_eq_of_params n P).2.1]
  have hab : 2 * (radical n).totient < radical n := (abundancy_radical_totient_bound n hperf).1
  have hp_rat : 88 * P.p ≤ 89 * (P.p - 1) := by omega
  have hfinal : (88 * 18 ^ 6 * 49) * radical n ≤ (89 * 19 ^ 6 * 64) * (radical n).totient := by
    rw [htot_n, hrad_n, hprod_S, htot_S]
    calc
      (88 * 18 ^ 6 * 49) * (P.p * ((∏ j ∈ Finset.range (min 6 L.length), L.getD j 1) *
          (∏ j ∈ Finset.Ico 6 (max 6 L.length), L.getD j 1)))
        = (88 * P.p) * ((18 ^ 6 * ∏ j ∈ Finset.range (min 6 L.length), L.getD j 1) *
            (49 * ∏ j ∈ Finset.Ico 6 (max 6 L.length), L.getD j 1)) := by ring
      _ ≤ (89 * (P.p - 1)) * ((19 ^ 6 * ∏ j ∈ Finset.range (min 6 L.length), (L.getD j 1 - 1)) *
            (64 * ∏ j ∈ Finset.Ico 6 (max 6 L.length), (L.getD j 1 - 1))) :=
          Nat.mul_le_mul hp_rat (Nat.mul_le_mul hpref_bound htail_bound)
      _ = (89 * 19 ^ 6 * 64) * ((P.p - 1) * ((∏ j ∈ Finset.range (min 6 L.length), (L.getD j 1 - 1)) *
            (∏ j ∈ Finset.Ico 6 (max 6 L.length), (L.getD j 1 - 1)))) := by ring
  exact contradiction_of_abundancy_le_eet hab hfinal (by norm_num)

/-- **[Bloc 2 — Congruence de Kanold `e_q ≡ 5 (mod 11) → 11 ∣ n`]** :
Si tous les exposants `P.m.factorization q` vérifient `e_q % 11 = 5`, alors `11 ∣ n`. -/
theorem eleven_dvd_of_all_m_factorization_mod_eleven_eq_five
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 11 = 5) : 11 ∣ n := by
  by_contra hndvd11
  exact eleven_dvd_of_all_m_factorization_mod_eleven_eq_five_aux_eet hodd hperf P hndvd11 hm

private lemma not_prime_pow_ge2_of_brackets_eet {Φ p k : ℕ} (a₂ a₃ a₄ a₅ : ℕ)
    (hΦ : Φ = p ^ k) (hk1 : 1 ≤ k) (hp53 : 53 ≤ p) (hΦ_lt : Φ < 53 ^ 6)
    (h2 : a₂ ^ 2 < Φ ∧ Φ < (a₂ + 1) ^ 2)
    (h3 : a₃ ^ 3 < Φ ∧ Φ < (a₃ + 1) ^ 3)
    (h4 : a₄ ^ 4 < Φ ∧ Φ < (a₄ + 1) ^ 4)
    (h5 : a₅ ^ 5 < Φ ∧ Φ < (a₅ + 1) ^ 5) : p = Φ := by
  by_cases hk_eq1 : k = 1
  · rw [hk_eq1, pow_one] at hΦ; exact hΦ.symm
  · exfalso
    have hk2 : 2 ≤ k := by omega
    by_cases hk_ge6 : 6 ≤ k
    · have hle : 53 ^ 6 ≤ p ^ k := by
        calc
          53 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp53 6
          _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk_ge6
      omega
    · have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [hΦ] at h2
        have hlo : a₂ < p := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2.1
        have hhi : p < a₂ + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2.2
        omega
      · rw [hΦ] at h3
        have hlo : a₃ < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3.1
        have hhi : p < a₃ + 1 := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3.2
        omega
      · rw [hΦ] at h4
        have hlo : a₄ < p := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h4.1
        have hhi : p < a₄ + 1 := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h4.2
        omega
      · rw [hΦ] at h5
        have hlo : a₅ < p := lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5.1
        have hhi : p < a₅ + 1 := lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5.2
        omega

private lemma thirteen_small_tail_lb_step_eet {q Φ j : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hj2 : 2 ≤ j) (hΦ_low1 : 2 * 16 ^ 12 < Φ ^ 3) (hΦ_low2 : 4096 < Φ)
    (hP_le : Φ ^ (j + 1) ≤ ∑ i ∈ Finset.range 13, q ^ i) :
    2 ^ (j + 2) + 1 ≤ q := by
  have hΦ_lt : ∑ i ∈ Finset.range 13, q ^ i < 2 * q ^ 12 :=
    sum_range_lt_two_mul_pow_eet hq hq3 (by decide)
  have hbase_lt : 2 * (2 ^ (j + 2)) ^ 12 < Φ ^ (j + 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj2
    have hLHS : 2 * (2 ^ (t + 2 + 2)) ^ 12 = (2 * 16 ^ 12) * 4096 ^ t := by
      have hpow : (2 ^ (t + 2 + 2)) ^ 12 = (2 ^ 4) ^ 12 * (2 ^ 12) ^ t := by
        rw [show t + 2 + 2 = 4 + t by omega, pow_add, mul_pow, ← pow_mul 2 t 12,
          mul_comm t 12, pow_mul 2 12 t]
      rw [hpow]
      ring
    have hRHS : Φ ^ (t + 2 + 1) = Φ ^ 3 * Φ ^ t := by
      rw [show t + 2 + 1 = 3 + t by omega, pow_add]
    rw [hLHS, hRHS]
    have h4096_le : 4096 ^ t ≤ Φ ^ t := Nat.pow_le_pow_left hΦ_low2.le t
    calc
      2 * 16 ^ 12 * 4096 ^ t ≤ 2 * 16 ^ 12 * Φ ^ t := Nat.mul_le_mul_left _ h4096_le
      _ < Φ ^ 3 * Φ ^ t := Nat.mul_lt_mul_of_pos_right hΦ_low1 (pow_pos (by omega) t)
  have hlt_pow : 2 * (2 ^ (j + 2)) ^ 12 < 2 * q ^ 12 :=
    lt_of_lt_of_le (lt_of_lt_of_le hbase_lt hP_le) hΦ_lt.le
  have hpow_lt : (2 ^ (j + 2)) ^ 12 < q ^ 12 := Nat.lt_of_mul_lt_mul_left hlt_pow
  have hlt : 2 ^ (j + 2) < q := lt_of_pow_lt_pow_left₀ 12 (Nat.zero_le _) hpow_lt
  omega

private lemma thirteen_small_q0_contra_eet
    {n q₀ Φ : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hq₀_mem : q₀ ∈ P.m.primeFactors)
    (hmin_q₀ : ∀ q ∈ P.m.primeFactors, q₀ ≤ q)
    (hq₀_le7 : q₀ = 3 ∨ q₀ = 5 ∨ q₀ = 7)
    (hp_eq : P.p = Φ) (hΦ_eq : Φ = ∑ i ∈ Finset.range 13, q₀ ^ i)
    (hΦ_low : 2 * 8 ^ 12 < Φ ^ 2 ∧ 2 * 16 ^ 12 < Φ ^ 3 ∧ 4096 < Φ)
    (hP_le_Φ : ∀ j (hj : j < (P.m.primeFactors.sort (· ≤ ·)).length),
      P.p ^ (j + 1) ≤ ∑ i ∈ Finset.range 13, ((P.m.primeFactors.sort (· ≤ ·))[j]) ^ i) :
    False := by
  set S : Finset ℕ := P.m.primeFactors
  set L : List ℕ := S.sort (· ≤ ·)
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ S := fun j hj ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hrad_n : radical n = P.p * ∏ q ∈ S, q := (omega_and_radical_eq_of_params n P).2.2.2
  have htot_n : (radical n).totient = (P.p - 1) * ∏ q ∈ S, (q - 1) := by
    rw [totient_radical_eq_prod_sub_one, (omega_and_radical_eq_of_params n P).1,
      Finset.prod_insert (omega_and_radical_eq_of_params n P).2.1]
  have hab : 2 * (radical n).totient < radical n := (abundancy_radical_totient_bound n hperf).1
  have hL_len_ge1 : 1 ≤ L.length := by
    have hcard : S.card = L.length := (Finset.length_sort (· ≤ ·)).symm
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨q₀, hq₀_mem⟩
    omega
  by_cases hL_len1 : L.length = 1
  · have hS_card1 : S.card = 1 := by
      have hlen : L.length = S.card := Finset.length_sort (· ≤ ·)
      omega
    have hS_eq : S = {q₀} := Finset.card_eq_one.mp hS_card1 |>.elim fun x hx ↦ by
      have hqx : q₀ ∈ ({x} : Finset ℕ) := hx ▸ hq₀_mem
      have hxeq : q₀ = x := Finset.mem_singleton.mp hqx
      rw [← hxeq] at hx
      exact hx
    rw [htot_n, hrad_n, hS_eq, Finset.prod_singleton, Finset.prod_singleton] at hab
    have hΦ_ge : 797161 ≤ P.p := by
      rw [hp_eq, hΦ_eq]
      rcases hq₀_le7 with rfl | rfl | rfl <;> norm_num
    have hq₀_ge3 : 3 ≤ q₀ := by rcases hq₀_le7 with rfl | rfl | rfl <;> decide
    have : P.p * q₀ ≤ 2 * (P.p - 1) * (q₀ - 1) := by
      have h1 : 3 * P.p ≤ 4 * (P.p - 1) := by omega
      have h2 : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
      have h3 : 6 * (P.p * q₀) ≤ 12 * ((P.p - 1) * (q₀ - 1)) := by
        calc
          6 * (P.p * q₀) = (3 * P.p) * (2 * q₀) := by ring
          _ ≤ (4 * (P.p - 1)) * (3 * (q₀ - 1)) := Nat.mul_le_mul h1 h2
          _ = 12 * ((P.p - 1) * (q₀ - 1)) := by ring
      omega
    linarith
  · have hL_len2 : 2 ≤ L.length := by omega
    have hL0_eq : L[0] = q₀ := by
      have h0_mem : L[0] ∈ S := hL_mem 0 (by omega)
      have h0_ge : q₀ ≤ L[0] := hmin_q₀ L[0] h0_mem
      have h0_le : L[0] ≤ q₀ := by
        have hperm : L.Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
        have hq₀_L : q₀ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hq₀_mem
        obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq₀_L
        by_cases hj0 : j = 0
        · subst hj0; exact hqj.le
        · have hL_lt := pairwise_lt_sort_eet S
          have hlt := (List.pairwise_iff_getElem.mp hL_lt) 0 j (lt_of_lt_of_le (by decide) hL_len2)
            hj (Nat.pos_of_ne_zero hj0)
          rw [hqj] at hlt
          exact absurd hlt (not_lt_of_ge h0_ge)
      omega
    have hL1_ge9 : 9 ≤ L[1] := by
      have hq1_mem := hL_mem 1 (by omega)
      have hq1_prime := Nat.prime_of_mem_primeFactors hq1_mem
      have hq1_ge3 : 3 ≤ L[1] := by
        have := hmin_q₀ L[1] hq1_mem
        rcases hq₀_le7 with rfl | rfl | rfl <;> omega
      have hΦ_lt : ∑ i ∈ Finset.range 13, L[1] ^ i < 2 * L[1] ^ 12 :=
        sum_range_lt_two_mul_pow_eet hq1_prime hq1_ge3 (by decide)
      have hlt_pow : 2 * 8 ^ 12 < 2 * L[1] ^ 12 := by
        calc
          2 * 8 ^ 12 < Φ ^ 2 := hΦ_low.1
          _ = P.p ^ 2 := by rw [hp_eq]
          _ ≤ ∑ i ∈ Finset.range 13, L[1] ^ i := hP_le_Φ 1 (by omega)
          _ < 2 * L[1] ^ 12 := hΦ_lt
      have h8_lt : 8 ^ 12 < L[1] ^ 12 := Nat.lt_of_mul_lt_mul_left hlt_pow
      have hlt : 8 < L[1] := lt_of_pow_lt_pow_left₀ 12 (Nat.zero_le _) h8_lt
      omega
    have hL_tail_lb : ∀ j (hj : j < L.length), 2 ≤ j → 2 ^ (j + 2) + 1 ≤ L[j] := by
      intro j hj hj2
      have hq_mem := hL_mem j hj
      have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_ge3 : 3 ≤ L[j] := by
        have := hmin_q₀ L[j] hq_mem
        rcases hq₀_le7 with rfl | rfl | rfl <;> omega
      have hP_le : Φ ^ (j + 1) ≤ ∑ i ∈ Finset.range 13, L[j] ^ i := by
        rw [← hp_eq]
        exact hP_le_Φ j hj
      exact thirteen_small_tail_lb_step_eet hq_prime hq_ge3 hj2 hΦ_low.2.1 hΦ_low.2.2 hP_le
    let N : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 2 t, L.getD j 1
    let D : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 2 t, (L.getD j 1 - 1)
    have htelesc : ∀ t, 2 ≤ t → t ≤ L.length →
        7 * 2 ^ (t + 1) * N t ≤ 8 * (2 ^ (t + 1) - 1) * D t := by
      intro t ht2
      induction t with
      | zero => omega
      | succ t ih =>
        intro htle
        by_cases ht1 : t = 1
        · subst ht1
          simp only [N, D, Finset.Ico_self, Finset.prod_empty, mul_one]
          decide
        · have ht_ge2 : 2 ≤ t := by omega
          have hih := ih ht_ge2 (by omega)
          have ht_lt : t < L.length := by omega
          have hget : L.getD t 1 = L[t] := list_getD_eq_getElem_eet L t 1 ht_lt
          have hN_step : N (t + 1) = N t * L[t] := by
            dsimp only [N]
            rw [Finset.prod_Ico_succ_top ht_ge2, hget]
          have hD_step : D (t + 1) = D t * (L[t] - 1) := by
            dsimp only [D]
            rw [Finset.prod_Ico_succ_top ht_ge2, hget]
          have hq_ge : 2 ^ (t + 2) + 1 ≤ L[t] := hL_tail_lb t ht_lt ht_ge2
          set B : ℕ := 2 ^ (t + 1)
          have hB8 : 8 ≤ B := by
            calc
              8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2B : 2 ^ (t + 2) = 2 * B := by
            dsimp only [B]
            rw [show t + 2 = (t + 1) + 1 by omega, pow_succ']
          set C : ℕ := B - 1
          have hC_pos : 0 < C := by omega
          have h2B1 : 2 ^ (t + 2) - 1 = 2 * C + 1 := by omega
          set a : ℕ := L[t] - 1
          have hq_eq : L[t] = a + 1 := by omega
          have ha_ge : 2 * C + 2 ≤ a := by omega
          have hstep_q : L[t] * (2 * C) ≤ a * (2 * C + 1) := by
            rw [hq_eq]
            have h1 : (a + 1) * (2 * C) = 2 * a * C + 2 * C := by ring
            have h2 : a * (2 * C + 1) = 2 * a * C + a := by ring
            omega
          have hmul : C * (7 * 2 ^ (t + 2) * N (t + 1)) ≤
              C * (8 * (2 ^ (t + 2) - 1) * D (t + 1)) := by
            rw [hN_step, hD_step, h2B1, h2B]
            calc
              C * (7 * (2 * B) * (N t * L[t]))
                = (7 * B * N t) * (L[t] * (2 * C)) := by ring
              _ ≤ (8 * C * D t) * (a * (2 * C + 1)) := Nat.mul_le_mul hih hstep_q
              _ = C * (8 * (2 * C + 1) * (D t * a)) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hC_pos
    have hND_le : 7 * N L.length ≤ 8 * D L.length := by
      have htel := htelesc L.length hL_len2 le_rfl
      have hsub_le : 2 ^ (L.length + 1) - 1 ≤ 2 ^ (L.length + 1) := Nat.sub_le _ 1
      have hmul : 2 ^ (L.length + 1) * (7 * N L.length) ≤
          2 ^ (L.length + 1) * (8 * D L.length) := by
        calc
          2 ^ (L.length + 1) * (7 * N L.length) = 7 * 2 ^ (L.length + 1) * N L.length := by ring
          _ ≤ 8 * (2 ^ (L.length + 1) - 1) * D L.length := htel
          _ ≤ 8 * 2 ^ (L.length + 1) * D L.length :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hsub_le)
          _ = 2 ^ (L.length + 1) * (8 * D L.length) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) _)
    have hsplit_N : ∏ q ∈ S, q = L[0] * L[1] * N L.length := by
      have h := finset_prod_eq_range_sort_prod_eet S id
      change ∏ q ∈ S, q = ∏ j ∈ Finset.range L.length, L.getD j 1 at h
      rw [h, ← Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1) hL_len2]
      have hr2 : ∏ j ∈ Finset.range 2, L.getD j 1 = L[0] * L[1] := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
          list_getD_eq_getElem_eet L 0 1 (by omega),
          list_getD_eq_getElem_eet L 1 1 (by omega)]
      rw [hr2]
    have hsplit_D : ∏ q ∈ S, (q - 1) = (L[0] - 1) * (L[1] - 1) * D L.length := by
      have h := finset_prod_eq_range_sort_prod_eet S (· - 1)
      change ∏ q ∈ S, (q - 1) = ∏ j ∈ Finset.range L.length, (L.getD j 1 - 1) at h
      rw [h, ← Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1 - 1) hL_len2]
      have hr2 : ∏ j ∈ Finset.range 2, (L.getD j 1 - 1) = (L[0] - 1) * (L[1] - 1) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
          list_getD_eq_getElem_eet L 0 1 (by omega),
          list_getD_eq_getElem_eet L 1 1 (by omega)]
      rw [hr2]
    have hL1_rat : 8 * L[1] ≤ 9 * (L[1] - 1) := by omega
    have hsmall_rat :
        (Φ - 1) * (q₀ - 1) * 8 * 7 * (P.p * (L[0] * L[1] * N L.length)) ≤
          Φ * q₀ * 9 * 8 * ((P.p - 1) * ((L[0] - 1) * (L[1] - 1) * D L.length)) := by
      have hp_rat : (Φ - 1) * P.p ≤ Φ * (P.p - 1) := by rw [hp_eq, mul_comm]
      have hq0_rat : (q₀ - 1) * L[0] ≤ q₀ * (L[0] - 1) := by rw [hL0_eq, mul_comm]
      calc
        (Φ - 1) * (q₀ - 1) * 8 * 7 * (P.p * (L[0] * L[1] * N L.length))
          = ((Φ - 1) * P.p) * (((q₀ - 1) * L[0]) * ((8 * L[1]) * (7 * N L.length))) := by ring
        _ ≤ (Φ * (P.p - 1)) * ((q₀ * (L[0] - 1)) * ((9 * (L[1] - 1)) * (8 * D L.length))) :=
            Nat.mul_le_mul hp_rat (Nat.mul_le_mul hq0_rat (Nat.mul_le_mul hL1_rat hND_le))
        _ = Φ * q₀ * 9 * 8 * ((P.p - 1) * ((L[0] - 1) * (L[1] - 1) * D L.length)) := by ring
    rw [← hsplit_N, ← hrad_n, ← hsplit_D, ← htot_n] at hsmall_rat
    have hlt_num : Φ * q₀ * 9 * 8 < 2 * ((Φ - 1) * (q₀ - 1) * 8 * 7) := by
      have hlt_pq : Φ * q₀ * 9 < 14 * (Φ - 1) * (q₀ - 1) := by
        rw [hΦ_eq]
        rcases hq₀_le7 with rfl | rfl | rfl <;> norm_num
      calc
        Φ * q₀ * 9 * 8 < (14 * (Φ - 1) * (q₀ - 1)) * 8 := Nat.mul_lt_mul_of_pos_right hlt_pq (by decide)
        _ = 2 * ((Φ - 1) * (q₀ - 1) * 8 * 7) := by ring
    exact contradiction_of_abundancy_le_eet hab hsmall_rat hlt_num

private lemma thirteen_ge11_contra_eet
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hp_ge53 : 53 ≤ P.p) (hndvd13 : ¬ 13 ∣ n)
    (h11_le : ∀ q ∈ P.m.primeFactors, 11 ≤ q)
    (hP_le_Φ : ∀ j (hj : j < (P.m.primeFactors.sort (· ≤ ·)).length),
      P.p ^ (j + 1) ≤ ∑ i ∈ Finset.range 13, ((P.m.primeFactors.sort (· ≤ ·))[j]) ^ i) :
    False := by
  set S : Finset ℕ := P.m.primeFactors
  set L : List ℕ := S.sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort_eet S
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ S := fun j hj ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hL_ap_lb : ∀ j (hj : j < L.length), 1 ≤ j → 17 + 2 * (j - 1) ≤ L[j] := by
    intro j
    induction j with
    | zero => intro _ h1; omega
    | succ j ih =>
      intro hj _
      by_cases hj0 : j = 0
      · subst hj0
        have hL0_ge11 : 11 ≤ L[0] := h11_le L[0] (hL_mem 0 (by omega))
        have hlt_01 : L[0] < L[1] :=
          (List.pairwise_iff_getElem.mp hL_lt) 0 1 (by omega) hj (by omega)
        have h1_mem := hL_mem 1 hj
        have h1_prime := Nat.prime_of_mem_primeFactors h1_mem
        have h1_odd := odd_of_mem_m_primeFactors_eet hodd P h1_mem
        have h1_ne13 : L[1] ≠ 13 := by
          intro h13
          apply hndvd13
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow (h13 ▸ Nat.dvd_of_mem_primeFactors h1_mem) (by decide)) _
        have h1_ne15 : L[1] ≠ 15 := by
          intro h15
          rw [h15] at h1_prime
          norm_num at h1_prime
        have h1_mod2 : L[1] % 2 = 1 := Nat.odd_iff.mp h1_odd
        have h17 : 17 ≤ L[1] := by omega
        simpa only [Nat.zero_add, mul_zero, add_zero] using h17
      · have hj1 : 1 ≤ j := by omega
        have hj' : j < L.length := by omega
        have hih := ih hj' hj1
        have hlt : L[j] < L[j + 1] :=
          (List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj' hj (by omega)
        have h1_odd := odd_of_mem_m_primeFactors_eet hodd P (hL_mem j hj')
        have h2_odd := odd_of_mem_m_primeFactors_eet hodd P (hL_mem (j + 1) hj)
        have hm1 := Nat.odd_iff.mp h1_odd
        have hm2 := Nat.odd_iff.mp h2_odd
        omega
  have hbase2 : ∀ k : ℕ, 4 ≤ k → 2 * (2 ^ (k + 2)) ^ 12 < 53 ^ (3 * k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk3 : k < 4
      · have hk4 : k + 1 = 4 := by omega
        rw [hk4]
        norm_num
      · have hih := ih (by omega)
        have hLHS : 2 * (2 ^ (k + 1 + 2)) ^ 12 = (2 * (2 ^ (k + 2)) ^ 12) * 2 ^ 12 := by
          rw [pow_succ (2 : ℕ) (k + 2), mul_pow]
          ring
        have hRHS : 53 ^ (3 * (k + 1) + 1) = 53 ^ (3 * k + 1) * 53 ^ 3 := by
          rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add]
        rw [hLHS, hRHS]
        calc
          (2 * (2 ^ (k + 2)) ^ 12) * 2 ^ 12
            < 53 ^ (3 * k + 1) * 2 ^ 12 := Nat.mul_lt_mul_of_pos_right hih (pow_pos (by decide : 0 < 2) 12)
          _ ≤ 53 ^ (3 * k + 1) * 53 ^ 3 := Nat.mul_le_mul_left _ (by decide)
  have hL_tail_lb : ∀ j (hj : j < L.length), 12 ≤ j → 2 ^ (j / 3 + 2) + 1 ≤ L[j] := by
    intro j hj hj12
    set k : ℕ := j / 3
    have hk4 : 4 ≤ k := by omega
    have hkj : 3 * k + 1 ≤ j + 1 := by omega
    have hq_mem := hL_mem j hj
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_ge3 : 3 ≤ L[j] := by have := h11_le L[j] hq_mem; omega
    have hΦ_lt : ∑ i ∈ Finset.range 13, L[j] ^ i < 2 * L[j] ^ 12 :=
      sum_range_lt_two_mul_pow_eet hq_prime hq_ge3 (by decide)
    have h53_lt : 2 * (2 ^ (k + 2)) ^ 12 < 2 * L[j] ^ 12 := by
      calc
        2 * (2 ^ (k + 2)) ^ 12 < 53 ^ (3 * k + 1) := hbase2 k hk4
        _ ≤ P.p ^ (3 * k + 1) := Nat.pow_le_pow_left hp_ge53 _
        _ ≤ P.p ^ (j + 1) := Nat.pow_le_pow_right P.hp_prime.pos hkj
        _ ≤ ∑ i ∈ Finset.range 13, L[j] ^ i := hP_le_Φ j hj
        _ < 2 * L[j] ^ 12 := hΦ_lt
    have hpow_lt : (2 ^ (k + 2)) ^ 12 < L[j] ^ 12 := by omega
    have hlt : 2 ^ (k + 2) < L[j] := lt_of_pow_lt_pow_left₀ 12 (Nat.zero_le _) hpow_lt
    omega
  let g : ℕ → ℕ := fun j ↦ if j < L.length then L.getD j 1 else 2 ^ (j / 3 + 2) + 1
  have hg_ge : ∀ j, 12 ≤ j → 2 ^ (j / 3 + 2) + 1 ≤ g j := by
    intro j hj12
    dsimp only [g]
    split_ifs with hlt
    · rw [list_getD_eq_getElem_eet L j 1 hlt]
      exact hL_tail_lb j hlt hj12
    · exact le_rfl
  let M : ℕ := max 4 ((L.length + 2) / 3)
  have hM4 : 4 ≤ M := le_max_left 4 _
  have hL_le_3M : L.length ≤ 3 * M := by
    have : (L.length + 2) / 3 ≤ M := le_max_right 4 _
    omega
  have htel_triple : ∀ m, 4 ≤ m →
      31 ^ 3 * (2 ^ (m + 1)) ^ 3 * (∏ j ∈ Finset.Ico 12 (3 * m), g j) ≤
        32 ^ 3 * (2 ^ (m + 1) - 1) ^ 3 * (∏ j ∈ Finset.Ico 12 (3 * m), (g j - 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 4
      · have hm4 : m + 1 = 4 := by omega
        rw [hm4]
        simp only [show 3 * 4 = 12 by rfl, Finset.Ico_self, Finset.prod_empty, mul_one]
        decide
      · have hih := ih (by omega)
        have hIco_step : Finset.Ico 12 (3 * (m + 1)) =
            insert (3 * m + 2) (insert (3 * m + 1) (insert (3 * m) (Finset.Ico 12 (3 * m)))) := by
          have h1 : Finset.Ico 12 (3 * m + 1) = insert (3 * m) (Finset.Ico 12 (3 * m)) := by
            rw [← Nat.Ico_succ_right_eq_insert_Ico (by omega : 12 ≤ 3 * m)]
          have h2 : Finset.Ico 12 (3 * m + 2) =
              insert (3 * m + 1) (Finset.Ico 12 (3 * m + 1)) := by
            rw [← Nat.Ico_succ_right_eq_insert_Ico (by omega : 12 ≤ 3 * m + 1)]
          have h3 : Finset.Ico 12 (3 * (m + 1)) =
              insert (3 * m + 2) (Finset.Ico 12 (3 * m + 2)) := by
            rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega,
              ← Nat.Ico_succ_right_eq_insert_Ico (by omega : 12 ≤ 3 * m + 2)]
          rw [h3, h2, h1]
        have hnot1 : 3 * m ∉ Finset.Ico 12 (3 * m) := by simp
        have hnot2 : 3 * m + 1 ∉ insert (3 * m) (Finset.Ico 12 (3 * m)) := by simp
        have hnot3 : 3 * m + 2 ∉
            insert (3 * m + 1) (insert (3 * m) (Finset.Ico 12 (3 * m))) := by simp
        set B : ℕ := 2 ^ (m + 1)
        have hB32 : 32 ≤ B := by
          calc
            32 = 2 ^ 5 := by decide
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        set C : ℕ := B - 1
        have hC_pos : 0 < C := by omega
        have h2B1 : 2 ^ (m + 1 + 1) - 1 = 2 * C + 1 := by
          have : 2 ^ (m + 1 + 1) = 2 * B := by rw [pow_succ']
          omega
        have hdiv_a : (3 * m) / 3 + 2 = m + 2 := by omega
        have hdiv_b : (3 * m + 1) / 3 + 2 = m + 2 := by omega
        have hdiv_c : (3 * m + 2) / 3 + 2 = m + 2 := by omega
        have ha_ge : 2 * B + 1 ≤ g (3 * m) := by
          have h := hg_ge (3 * m) (by omega)
          rw [hdiv_a, show m + 2 = (m + 1) + 1 by omega, pow_succ'] at h
          exact h
        have hb_ge : 2 * B + 1 ≤ g (3 * m + 1) := by
          have h := hg_ge (3 * m + 1) (by omega)
          rw [hdiv_b, show m + 2 = (m + 1) + 1 by omega, pow_succ'] at h
          exact h
        have hc_ge : 2 * B + 1 ≤ g (3 * m + 2) := by
          have h := hg_ge (3 * m + 2) (by omega)
          rw [hdiv_c, show m + 2 = (m + 1) + 1 by omega, pow_succ'] at h
          exact h
        have hstep_fn : ∀ x : ℕ, 2 * B + 1 ≤ x → x * (2 * C) ≤ (x - 1) * (2 * C + 1) := by
          intro x hx
          set a : ℕ := x - 1
          have hx_eq : x = a + 1 := by omega
          rw [hx_eq]
          have h1 : (a + 1) * (2 * C) = 2 * a * C + 2 * C := by ring
          have h2 : a * (2 * C + 1) = 2 * a * C + a := by ring
          omega
        have hstep1 := hstep_fn (g (3 * m)) ha_ge
        have hstep2 := hstep_fn (g (3 * m + 1)) hb_ge
        have hstep3 := hstep_fn (g (3 * m + 2)) hc_ge
        have h2B_eq : 2 ^ (m + 1 + 1) = 2 * B := by rw [pow_succ']
        have hmul : C ^ 3 * (31 ^ 3 * (2 ^ (m + 1 + 1)) ^ 3 * (∏ j ∈ Finset.Ico 12 (3 * (m + 1)), g j)) ≤
            C ^ 3 * (32 ^ 3 * (2 ^ (m + 1 + 1) - 1) ^ 3 *
              (∏ j ∈ Finset.Ico 12 (3 * (m + 1)), (g j - 1))) := by
          rw [hIco_step, Finset.prod_insert hnot3, Finset.prod_insert hnot2, Finset.prod_insert hnot1,
            Finset.prod_insert hnot3, Finset.prod_insert hnot2, Finset.prod_insert hnot1, h2B1, h2B_eq]
          calc
            C ^ 3 * (31 ^ 3 * (2 * B) ^ 3 * (g (3 * m + 2) * (g (3 * m + 1) * (g (3 * m) *
                ∏ j ∈ Finset.Ico 12 (3 * m), g j))))
              = (31 ^ 3 * B ^ 3 * ∏ j ∈ Finset.Ico 12 (3 * m), g j) *
                  ((g (3 * m) * (2 * C)) * (g (3 * m + 1) * (2 * C)) * (g (3 * m + 2) * (2 * C))) := by
                ring
            _ ≤ (32 ^ 3 * C ^ 3 * ∏ j ∈ Finset.Ico 12 (3 * m), (g j - 1)) *
                  (((g (3 * m) - 1) * (2 * C + 1)) * ((g (3 * m + 1) - 1) * (2 * C + 1)) *
                    ((g (3 * m + 2) - 1) * (2 * C + 1))) :=
                Nat.mul_le_mul hih (Nat.mul_le_mul (Nat.mul_le_mul hstep1 hstep2) hstep3)
            _ = C ^ 3 * (32 ^ 3 * (2 * C + 1) ^ 3 * ((g (3 * m + 2) - 1) * ((g (3 * m + 1) - 1) *
                  ((g (3 * m) - 1) * ∏ j ∈ Finset.Ico 12 (3 * m), (g j - 1))))) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos hC_pos 3)
  have htail_bound :
      31 ^ 3 * (∏ j ∈ Finset.Ico 12 (max 12 L.length), L.getD j 1) ≤
        32 ^ 3 * (∏ j ∈ Finset.Ico 12 (max 12 L.length), (L.getD j 1 - 1)) := by
    set K : ℕ := max 12 L.length
    have hK12 : 12 ≤ K := le_max_left 12 L.length
    have hK_3M : K ≤ 3 * M := by omega
    have hIco_split_N :
        ∏ j ∈ Finset.Ico 12 (3 * M), g j =
          (∏ j ∈ Finset.Ico 12 K, L.getD j 1) * (∏ j ∈ Finset.Ico K (3 * M), g j) := by
      rw [← Finset.prod_Ico_consecutive g hK12 hK_3M]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      by_cases hlt : j < L.length
      · simp only [g, hlt, ↓reduceIte]
      · exfalso
        rcases lt_max_iff.mp hj.2 with h1 | h2
        · exact absurd h1 (by omega)
        · exact hlt h2
    have hIco_split_D :
        ∏ j ∈ Finset.Ico 12 (3 * M), (g j - 1) =
          (∏ j ∈ Finset.Ico 12 K, (L.getD j 1 - 1)) * (∏ j ∈ Finset.Ico K (3 * M), (g j - 1)) := by
      rw [← Finset.prod_Ico_consecutive (fun j ↦ g j - 1) hK12 hK_3M]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      by_cases hlt : j < L.length
      · simp only [g, hlt, ↓reduceIte]
      · exfalso
        rcases lt_max_iff.mp hj.2 with h1 | h2
        · exact absurd h1 (by omega)
        · exact hlt h2
    have hrem_pos : 0 < ∏ j ∈ Finset.Ico K (3 * M), g j := by
      refine Finset.prod_pos fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact lt_of_lt_of_le (Nat.succ_pos _) (hg_ge j (le_trans hK12 hj.1))
    have hrem_le : ∏ j ∈ Finset.Ico K (3 * M), (g j - 1) ≤ ∏ j ∈ Finset.Ico K (3 * M), g j :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ 1
    have h2M_sub_le : (2 ^ (M + 1) - 1) ^ 3 ≤ (2 ^ (M + 1)) ^ 3 :=
      Nat.pow_le_pow_left (Nat.sub_le _ 1) 3
    have hmain_tel := htel_triple M hM4
    rw [hIco_split_N, hIco_split_D] at hmain_tel
    have hmul : (2 ^ (M + 1)) ^ 3 * (∏ j ∈ Finset.Ico K (3 * M), g j) *
          (31 ^ 3 * ∏ j ∈ Finset.Ico 12 K, L.getD j 1) ≤
        (2 ^ (M + 1)) ^ 3 * (∏ j ∈ Finset.Ico K (3 * M), g j) *
          (32 ^ 3 * ∏ j ∈ Finset.Ico 12 K, (L.getD j 1 - 1)) := by
      calc
        (2 ^ (M + 1)) ^ 3 * (∏ j ∈ Finset.Ico K (3 * M), g j) *
            (31 ^ 3 * ∏ j ∈ Finset.Ico 12 K, L.getD j 1)
          = (31 ^ 3 * (2 ^ (M + 1)) ^ 3 * ((∏ j ∈ Finset.Ico 12 K, L.getD j 1) *
              (∏ j ∈ Finset.Ico K (3 * M), g j))) := by ring
        _ ≤ 32 ^ 3 * (2 ^ (M + 1) - 1) ^ 3 * ((∏ j ∈ Finset.Ico 12 K, (L.getD j 1 - 1)) *
              (∏ j ∈ Finset.Ico K (3 * M), (g j - 1))) := hmain_tel
        _ ≤ 32 ^ 3 * (2 ^ (M + 1)) ^ 3 * ((∏ j ∈ Finset.Ico 12 K, (L.getD j 1 - 1)) *
              (∏ j ∈ Finset.Ico K (3 * M), g j)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (32 ^ 3) h2M_sub_le)
              (Nat.mul_le_mul_left _ hrem_le)
        _ = (2 ^ (M + 1)) ^ 3 * (∏ j ∈ Finset.Ico K (3 * M), g j) *
              (32 ^ 3 * ∏ j ∈ Finset.Ico 12 K, (L.getD j 1 - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul
      (Nat.mul_pos (pow_pos (pow_pos (by decide : 0 < 2) (M + 1)) 3) hrem_pos)
  let cNum : ℕ → ℕ := fun j ↦ if j = 0 then 11 else 17 + 2 * (j - 1)
  let cDen : ℕ → ℕ := fun j ↦ cNum j - 1
  have hpref_bound :
      (∏ j ∈ Finset.range 12, cDen j) * (∏ j ∈ Finset.range (min 12 L.length), L.getD j 1) ≤
        (∏ j ∈ Finset.range 12, cNum j) *
          (∏ j ∈ Finset.range (min 12 L.length), (L.getD j 1 - 1)) := by
    have hstep : ∀ t, t ≤ L.length → t ≤ 12 →
        (∏ j ∈ Finset.range t, cDen j) * (∏ j ∈ Finset.range t, L.getD j 1) ≤
          (∏ j ∈ Finset.range t, cNum j) * (∏ j ∈ Finset.range t, (L.getD j 1 - 1)) := by
      intro t
      induction t with
      | zero =>
        intro _ _
        simp only [Finset.range_zero, Finset.prod_empty, mul_one, le_refl]
      | succ t ih =>
        intro htL ht12
        have ht_lt : t < L.length := by omega
        have hget : L.getD t 1 = L[t] := list_getD_eq_getElem_eet L t 1 ht_lt
        have hlb : cNum t ≤ L[t] := by
          dsimp only [cNum]
          split_ifs with ht0
          · subst ht0
            exact h11_le L[0] (hL_mem 0 ht_lt)
          · exact hL_ap_lb t ht_lt (by omega)
        have hc_ge11 : 11 ≤ cNum t := by
          dsimp only [cNum]
          split_ifs <;> omega
        have hstep_t : cDen t * L[t] ≤ cNum t * (L[t] - 1) := by
          dsimp only [cDen]
          set c : ℕ := cNum t - 1
          set a : ℕ := L[t] - 1
          have hc_eq : cNum t = c + 1 := by omega
          have ha_eq : L[t] = a + 1 := by omega
          rw [hc_eq, ha_eq]
          have h1 : c * (a + 1) = c * a + c := by ring
          have h2 : (c + 1) * a = c * a + a := by ring
          omega
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_succ, hget]
        calc
          ((∏ j ∈ Finset.range t, cDen j) * cDen t) *
              ((∏ j ∈ Finset.range t, L.getD j 1) * L[t])
            = ((∏ j ∈ Finset.range t, cDen j) * (∏ j ∈ Finset.range t, L.getD j 1)) *
                (cDen t * L[t]) := by ring
          _ ≤ ((∏ j ∈ Finset.range t, cNum j) * (∏ j ∈ Finset.range t, (L.getD j 1 - 1))) *
                (cNum t * (L[t] - 1)) := Nat.mul_le_mul (ih (by omega) (by omega)) hstep_t
          _ = ((∏ j ∈ Finset.range t, cNum j) * cNum t) *
                ((∏ j ∈ Finset.range t, (L.getD j 1 - 1)) * (L[t] - 1)) := by ring
    have hbase := hstep (min 12 L.length) (min_le_right 12 L.length) (min_le_left 12 L.length)
    have hmin12 : min 12 L.length ≤ 12 := min_le_left 12 L.length
    have htail_pref :
        ∏ j ∈ Finset.Ico (min 12 L.length) 12, cDen j ≤
          ∏ j ∈ Finset.Ico (min 12 L.length) 12, cNum j :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ 1
    rw [← Finset.prod_range_mul_prod_Ico cDen hmin12,
      ← Finset.prod_range_mul_prod_Ico cNum hmin12]
    calc
      ((∏ j ∈ Finset.range (min 12 L.length), cDen j) *
          ∏ j ∈ Finset.Ico (min 12 L.length) 12, cDen j) *
          ∏ j ∈ Finset.range (min 12 L.length), L.getD j 1
        = ((∏ j ∈ Finset.range (min 12 L.length), cDen j) *
            ∏ j ∈ Finset.range (min 12 L.length), L.getD j 1) *
            ∏ j ∈ Finset.Ico (min 12 L.length) 12, cDen j := by ring
      _ ≤ ((∏ j ∈ Finset.range (min 12 L.length), cNum j) *
            ∏ j ∈ Finset.range (min 12 L.length), (L.getD j 1 - 1)) *
            ∏ j ∈ Finset.Ico (min 12 L.length) 12, cNum j :=
          Nat.mul_le_mul hbase htail_pref
      _ = ((∏ j ∈ Finset.range (min 12 L.length), cNum j) *
            ∏ j ∈ Finset.Ico (min 12 L.length) 12, cNum j) *
            ∏ j ∈ Finset.range (min 12 L.length), (L.getD j 1 - 1) := by ring
  have hprod_S :
      ∏ q ∈ S, q =
        (∏ j ∈ Finset.range (min 12 L.length), L.getD j 1) *
          (∏ j ∈ Finset.Ico 12 (max 12 L.length), L.getD j 1) := by
    have h := finset_prod_eq_range_sort_prod_eet S id
    change ∏ q ∈ S, q = ∏ j ∈ Finset.range L.length, L.getD j 1 at h
    rw [h]
    by_cases hL12 : L.length ≤ 12
    · rw [min_eq_right hL12, max_eq_left hL12, Finset.Ico_self, Finset.prod_empty, mul_one]
    · have h12L : 12 ≤ L.length := by omega
      rw [min_eq_left h12L, max_eq_right h12L,
        Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1) h12L]
  have htot_S :
      ∏ q ∈ S, (q - 1) =
        (∏ j ∈ Finset.range (min 12 L.length), (L.getD j 1 - 1)) *
          (∏ j ∈ Finset.Ico 12 (max 12 L.length), (L.getD j 1 - 1)) := by
    have h := finset_prod_eq_range_sort_prod_eet S (· - 1)
    change ∏ q ∈ S, (q - 1) = ∏ j ∈ Finset.range L.length, (L.getD j 1 - 1) at h
    rw [h]
    by_cases hL12 : L.length ≤ 12
    · rw [min_eq_right hL12, max_eq_left hL12, Finset.Ico_self, Finset.prod_empty, mul_one]
    · have h12L : 12 ≤ L.length := by omega
      rw [min_eq_left h12L, max_eq_right h12L,
        Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1 - 1) h12L]
  have hrad_n : radical n = P.p * ∏ q ∈ S, q := (omega_and_radical_eq_of_params n P).2.2.2
  have htot_n : (radical n).totient = (P.p - 1) * ∏ q ∈ S, (q - 1) := by
    rw [totient_radical_eq_prod_sub_one, (omega_and_radical_eq_of_params n P).1,
      Finset.prod_insert (omega_and_radical_eq_of_params n P).2.1]
  have hab : 2 * (radical n).totient < radical n := (abundancy_radical_totient_bound n hperf).1
  have hp_rat : 52 * P.p ≤ 53 * (P.p - 1) := by omega
  have hfinal :
      (52 * (∏ j ∈ Finset.range 12, cDen j) * 31 ^ 3) * radical n ≤
        (53 * (∏ j ∈ Finset.range 12, cNum j) * 32 ^ 3) * (radical n).totient := by
    rw [htot_n, hrad_n, hprod_S, htot_S]
    calc
      (52 * (∏ j ∈ Finset.range 12, cDen j) * 31 ^ 3) *
          (P.p * ((∏ j ∈ Finset.range (min 12 L.length), L.getD j 1) *
            (∏ j ∈ Finset.Ico 12 (max 12 L.length), L.getD j 1)))
        = (52 * P.p) * (((∏ j ∈ Finset.range 12, cDen j) *
              ∏ j ∈ Finset.range (min 12 L.length), L.getD j 1) *
            (31 ^ 3 * ∏ j ∈ Finset.Ico 12 (max 12 L.length), L.getD j 1)) := by ring
      _ ≤ (53 * (P.p - 1)) * (((∏ j ∈ Finset.range 12, cNum j) *
              ∏ j ∈ Finset.range (min 12 L.length), (L.getD j 1 - 1)) *
            (32 ^ 3 * ∏ j ∈ Finset.Ico 12 (max 12 L.length), (L.getD j 1 - 1))) :=
          Nat.mul_le_mul hp_rat (Nat.mul_le_mul hpref_bound htail_bound)
      _ = (53 * (∏ j ∈ Finset.range 12, cNum j) * 32 ^ 3) *
            ((P.p - 1) * ((∏ j ∈ Finset.range (min 12 L.length), (L.getD j 1 - 1)) *
              (∏ j ∈ Finset.Ico 12 (max 12 L.length), (L.getD j 1 - 1)))) := by ring
  exact contradiction_of_abundancy_le_eet hab hfinal (by decide)

/-- **[Bloc 2 — Congruence de Kanold `e_q ≡ 6 (mod 13) → 13 ∣ n`]** :
Si tous les exposants `P.m.factorization q` vérifient `e_q % 13 = 6`, alors `13 ∣ n`. -/
theorem thirteen_dvd_of_all_m_factorization_mod_thirteen_eq_six
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 13 = 6) : 13 ∣ n := by
  by_contra hndvd13
  obtain ⟨hp_mod13, hΦ_info⟩ :=
    phi_prime_pow_of_all_mod_ell_eet hodd hperf P (by norm_num : Nat.Prime 13) (by decide)
      hndvd13 (fun q hq ↦ by simpa using hm q hq)
  have hp_ge53 : 53 ≤ P.p := by
    have hp4 := P.hp4
    have hp_mod52 : P.p % 52 = 1 := by omega
    have hcases : P.p = 1 ∨ 53 ≤ P.p := by omega
    rcases hcases with h1 | h53
    · have := P.hp_prime.two_le; omega
    · exact h53
  have hΦ_pow : ∀ q ∈ P.m.primeFactors,
      1 ≤ (∑ i ∈ Finset.range 13, q ^ i).factorization P.p ∧
      ∑ i ∈ Finset.range 13, q ^ i = P.p ^ (∑ i ∈ Finset.range 13, q ^ i).factorization P.p :=
    fun q hq ↦ ⟨(hΦ_info q hq).2.2.1, (hΦ_info q hq).2.2.2⟩
  have hP_le_Φ := phi_k_ge_index_eet P.hp_prime (by decide : 2 ≤ 13) hΦ_pow
  by_cases h3 : 3 ∈ P.m.primeFactors
  · have hΦ3 : ∑ i ∈ Finset.range 13, 3 ^ i = 797161 := by norm_num
    have hpeq : P.p = 797161 :=
      not_prime_pow_ge2_of_brackets_eet 892 92 29 15 (hΦ3 ▸ (hΦ_info 3 h3).2.2.2)
        (hΦ_info 3 h3).2.2.1 hp_ge53 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact thirteen_small_q0_contra_eet hperf P h3
      (fun q hq ↦ by
        have hq_prime := Nat.prime_of_mem_primeFactors hq
        have hq_odd := odd_of_mem_m_primeFactors_eet hodd P hq
        have := hq_prime.two_le
        have := Nat.odd_iff.mp hq_odd
        omega)
      (Or.inl rfl) hpeq hΦ3.symm ⟨by norm_num, by norm_num, by norm_num⟩ hP_le_Φ
  · by_cases h5 : 5 ∈ P.m.primeFactors
    · have hΦ5 : ∑ i ∈ Finset.range 13, 5 ^ i = 305175781 := by norm_num
      have hpeq : P.p = 305175781 :=
        not_prime_pow_ge2_of_brackets_eet 17469 673 132 49 (hΦ5 ▸ (hΦ_info 5 h5).2.2.2)
          (hΦ_info 5 h5).2.2.1 hp_ge53 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact thirteen_small_q0_contra_eet hperf P h5
        (fun q hq ↦ by
          have hq_prime := Nat.prime_of_mem_primeFactors hq
          have hq_odd := odd_of_mem_m_primeFactors_eet hodd P hq
          have hne3 : q ≠ 3 := fun heq ↦ h3 (heq ▸ hq)
          have := hq_prime.two_le
          have := Nat.odd_iff.mp hq_odd
          omega)
        (Or.inr (Or.inl rfl)) hpeq hΦ5.symm ⟨by norm_num, by norm_num, by norm_num⟩ hP_le_Φ
    · by_cases h7 : 7 ∈ P.m.primeFactors
      · have hΦ7 : ∑ i ∈ Finset.range 13, 7 ^ i = 16148168401 := by norm_num
        have hpeq : P.p = 16148168401 :=
          not_prime_pow_ge2_of_brackets_eet 127075 2527 356 110 (hΦ7 ▸ (hΦ_info 7 h7).2.2.2)
            (hΦ_info 7 h7).2.2.1 hp_ge53 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact thirteen_small_q0_contra_eet hperf P h7
          (fun q hq ↦ by
            have hq_prime := Nat.prime_of_mem_primeFactors hq
            have hq_odd := odd_of_mem_m_primeFactors_eet hodd P hq
            have hne3 : q ≠ 3 := fun heq ↦ h3 (heq ▸ hq)
            have hne5 : q ≠ 5 := fun heq ↦ h5 (heq ▸ hq)
            have := hq_prime.two_le
            have := Nat.odd_iff.mp hq_odd
            omega)
          (Or.inr (Or.inr rfl)) hpeq hΦ7.symm ⟨by norm_num, by norm_num, by norm_num⟩ hP_le_Φ
      · have h11_le : ∀ q ∈ P.m.primeFactors, 11 ≤ q := by
          intro q hq
          have hq_prime := Nat.prime_of_mem_primeFactors hq
          have hq_odd := odd_of_mem_m_primeFactors_eet hodd P hq
          have hne3 : q ≠ 3 := fun heq ↦ h3 (heq ▸ hq)
          have hne5 : q ≠ 5 := fun heq ↦ h5 (heq ▸ hq)
          have hne7 : q ≠ 7 := fun heq ↦ h7 (heq ▸ hq)
          have hne9 : q ≠ 9 := by
            intro h9
            rw [h9] at hq_prime
            norm_num at hq_prime
          have := hq_prime.two_le
          have := Nat.odd_iff.mp hq_odd
          omega
        exact thirteen_ge11_contra_eet hodd hperf P hp_ge53 hndvd13 h11_le hP_le_Φ

private lemma five_dvd_of_all_m_factorization_mod_five_eq_two_aux_eet
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hndvd5 : ¬ 5 ∣ n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 5 = 2) : False := by
  obtain ⟨hp_mod5, hΦ_info⟩ :=
    phi_prime_pow_of_all_mod_ell_eet hodd hperf P (by norm_num : Nat.Prime 5) (by decide)
      hndvd5 (fun q hq ↦ by simpa using hm q hq)
  have hp_ge41 : 41 ≤ P.p := by
    have hp4 := P.hp4
    have hp_mod20 : P.p % 20 = 1 := by omega
    have hcases : P.p = 1 ∨ P.p = 21 ∨ 41 ≤ P.p := by omega
    rcases hcases with h1 | h21 | h41
    · have := P.hp_prime.two_le; omega
    · exfalso
      have hp_pr := P.hp_prime
      rw [h21] at hp_pr
      norm_num at hp_pr
    · exact h41
  have h3_not : 3 ∉ P.m.primeFactors := by
    intro h3
    have h11_dvd : 11 ∣ ∑ i ∈ Finset.range 5, 3 ^ i := by norm_num
    rw [(hΦ_info 3 h3).2.2.2] at h11_dvd
    have h11_p : 11 = P.p :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num) P.hp_prime).mp
        ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow h11_dvd)
    have := P.hp4
    omega
  have hq_ge7 : ∀ q ∈ P.m.primeFactors, 7 ≤ q := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd := odd_of_mem_m_primeFactors_eet hodd P hq
    have hq_ne3 : q ≠ 3 := fun h ↦ h3_not (h ▸ hq)
    have hq_ne5 := (hΦ_info q hq).1
    have := hq_prime.two_le
    have := Nat.odd_iff.mp hq_odd
    omega
  set S : Finset ℕ := P.m.primeFactors
  set L : List ℕ := S.sort (· ≤ ·)
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ S := fun j hj ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hΦ_pow : ∀ q ∈ S,
      1 ≤ (∑ i ∈ Finset.range 5, q ^ i).factorization P.p ∧
      ∑ i ∈ Finset.range 5, q ^ i = P.p ^ (∑ i ∈ Finset.range 5, q ^ i).factorization P.p :=
    fun q hq ↦ ⟨(hΦ_info q hq).2.2.1, (hΦ_info q hq).2.2.2⟩
  have hP_le_Φ := phi_k_ge_index_eet P.hp_prime (by decide : 2 ≤ 5) hΦ_pow
  have hbase2 : ∀ j : ℕ, 2 ≤ j → 2 * (2 ^ (j + 1)) ^ 4 < 41 ^ (j + 1) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj1 : j < 2
      · have hj2 : j + 1 = 2 := by omega
        rw [hj2]
        norm_num
      · have hih := ih (by omega)
        have hLHS : 2 * (2 ^ (j + 1 + 1)) ^ 4 = (2 * (2 ^ (j + 1)) ^ 4) * 2 ^ 4 := by
          rw [pow_succ (2 : ℕ) (j + 1), mul_pow]
          ring
        have hRHS : 41 ^ (j + 1 + 1) = 41 ^ (j + 1) * 41 := by rw [pow_succ]
        rw [hLHS, hRHS]
        calc
          (2 * (2 ^ (j + 1)) ^ 4) * 2 ^ 4
            < 41 ^ (j + 1) * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hih (pow_pos (by decide : 0 < 2) 4)
          _ ≤ 41 ^ (j + 1) * 41 := Nat.mul_le_mul_left _ (by decide)
  have hL_tail_lb : ∀ j (hj : j < L.length), 2 ≤ j → 2 ^ (j + 1) + 1 ≤ L[j] := by
    intro j hj hj2
    have hq_mem := hL_mem j hj
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_ge3 : 3 ≤ L[j] := by have := hq_ge7 L[j] hq_mem; omega
    have hΦ_lt : ∑ i ∈ Finset.range 5, L[j] ^ i < 2 * L[j] ^ 4 :=
      sum_range_lt_two_mul_pow_eet hq_prime hq_ge3 (by decide)
    have h41_lt : 2 * (2 ^ (j + 1)) ^ 4 < 2 * L[j] ^ 4 := by
      calc
        2 * (2 ^ (j + 1)) ^ 4 < 41 ^ (j + 1) := hbase2 j hj2
        _ ≤ P.p ^ (j + 1) := Nat.pow_le_pow_left hp_ge41 _
        _ ≤ ∑ i ∈ Finset.range 5, L[j] ^ i := hP_le_Φ j hj
        _ < 2 * L[j] ^ 4 := hΦ_lt
    have hpow_lt : (2 ^ (j + 1)) ^ 4 < L[j] ^ 4 := by omega
    have hlt : 2 ^ (j + 1) < L[j] := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) hpow_lt
    omega
  let N : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 2 t, L.getD j 1
  let D : ℕ → ℕ := fun t ↦ ∏ j ∈ Finset.Ico 2 t, (L.getD j 1 - 1)
  have htail_bound :
      3 * (∏ j ∈ Finset.Ico 2 (max 2 L.length), L.getD j 1) ≤
        4 * (∏ j ∈ Finset.Ico 2 (max 2 L.length), (L.getD j 1 - 1)) := by
    by_cases hL2 : L.length < 2
    · have hmax : max 2 L.length = 2 := max_eq_left (by omega)
      rw [hmax, Finset.Ico_self]
      simp only [Finset.prod_empty]
      decide
    · have h2L : 2 ≤ L.length := by omega
      have hmax : max 2 L.length = L.length := max_eq_right h2L
      rw [hmax]
      have htelesc : ∀ t, 2 ≤ t → t ≤ L.length →
          3 * 2 ^ t * N t ≤ 4 * (2 ^ t - 1) * D t := by
        intro t ht2
        induction t with
        | zero => omega
        | succ t ih =>
          intro htle
          by_cases ht1 : t = 1
          · subst ht1
            simp only [N, D, Finset.Ico_self, Finset.prod_empty, mul_one]
            decide
          · have ht_ge2 : 2 ≤ t := by omega
            have hih := ih ht_ge2 (by omega)
            have ht_lt : t < L.length := by omega
            have hget : L.getD t 1 = L[t] := list_getD_eq_getElem_eet L t 1 ht_lt
            have hN_step : N (t + 1) = N t * L[t] := by
              dsimp only [N]
              rw [Finset.prod_Ico_succ_top ht_ge2, hget]
            have hD_step : D (t + 1) = D t * (L[t] - 1) := by
              dsimp only [D]
              rw [Finset.prod_Ico_succ_top ht_ge2, hget]
            have hq_ge : 2 ^ (t + 1) + 1 ≤ L[t] := hL_tail_lb t ht_lt ht_ge2
            set B : ℕ := 2 ^ t
            have hB4 : 4 ≤ B := by
              calc
                4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
            have h2B : 2 ^ (t + 1) = 2 * B := by dsimp only [B]; rw [pow_succ']
            set C : ℕ := B - 1
            have hC_pos : 0 < C := by omega
            have h2B1 : 2 ^ (t + 1) - 1 = 2 * C + 1 := by omega
            set a : ℕ := L[t] - 1
            have hq_eq : L[t] = a + 1 := by omega
            have ha_ge : 2 * C + 2 ≤ a := by omega
            have hstep_q : L[t] * (2 * C) ≤ a * (2 * C + 1) := by
              rw [hq_eq]
              have h1 : (a + 1) * (2 * C) = 2 * a * C + 2 * C := by ring
              have h2 : a * (2 * C + 1) = 2 * a * C + a := by ring
              omega
            have hmul : C * (3 * 2 ^ (t + 1) * N (t + 1)) ≤
                C * (4 * (2 ^ (t + 1) - 1) * D (t + 1)) := by
              rw [hN_step, hD_step, h2B1, h2B]
              calc
                C * (3 * (2 * B) * (N t * L[t]))
                  = (3 * B * N t) * (L[t] * (2 * C)) := by ring
                _ ≤ (4 * C * D t) * (a * (2 * C + 1)) := Nat.mul_le_mul hih hstep_q
                _ = C * (4 * (2 * C + 1) * (D t * a)) := by ring
            exact Nat.le_of_mul_le_mul_left hmul hC_pos
      have htel := htelesc L.length h2L le_rfl
      have hsub_le : 2 ^ L.length - 1 ≤ 2 ^ L.length := Nat.sub_le _ 1
      have hmul : 2 ^ L.length * (3 * N L.length) ≤ 2 ^ L.length * (4 * D L.length) := by
        calc
          2 ^ L.length * (3 * N L.length) = 3 * 2 ^ L.length * N L.length := by ring
          _ ≤ 4 * (2 ^ L.length - 1) * D L.length := htel
          _ ≤ 4 * 2 ^ L.length * D L.length :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hsub_le)
          _ = 2 ^ L.length * (4 * D L.length) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) _)
  have hpref_bound :
      6 ^ 2 * (∏ j ∈ Finset.range (min 2 L.length), L.getD j 1) ≤
        7 ^ 2 * (∏ j ∈ Finset.range (min 2 L.length), (L.getD j 1 - 1)) := by
    have hstep : ∀ t, t ≤ L.length → t ≤ 2 →
        6 ^ t * (∏ j ∈ Finset.range t, L.getD j 1) ≤
          7 ^ t * (∏ j ∈ Finset.range t, (L.getD j 1 - 1)) := by
      intro t
      induction t with
      | zero =>
        intro _ _
        simp only [pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, le_refl]
      | succ t ih =>
        intro htL ht2
        have ht_lt : t < L.length := by omega
        have hget : L.getD t 1 = L[t] := list_getD_eq_getElem_eet L t 1 ht_lt
        have h7 : 7 ≤ L[t] := hq_ge7 L[t] (hL_mem t ht_lt)
        have hstep_t : 6 * L[t] ≤ 7 * (L[t] - 1) := by omega
        rw [Finset.prod_range_succ, Finset.prod_range_succ, hget, pow_succ, pow_succ]
        calc
          6 ^ t * 6 * ((∏ j ∈ Finset.range t, L.getD j 1) * L[t])
            = (6 ^ t * ∏ j ∈ Finset.range t, L.getD j 1) * (6 * L[t]) := by ring
          _ ≤ (7 ^ t * ∏ j ∈ Finset.range t, (L.getD j 1 - 1)) * (7 * (L[t] - 1)) :=
              Nat.mul_le_mul (ih (by omega) (by omega)) hstep_t
          _ = 7 ^ t * 7 * ((∏ j ∈ Finset.range t, (L.getD j 1 - 1)) * (L[t] - 1)) := by ring
    have hbase := hstep (min 2 L.length) (min_le_right 2 L.length) (min_le_left 2 L.length)
    have hpow_le : 6 ^ (2 - min 2 L.length) ≤ 7 ^ (2 - min 2 L.length) :=
      Nat.pow_le_pow_left (by decide) _
    calc
      6 ^ 2 * ∏ j ∈ Finset.range (min 2 L.length), L.getD j 1
        = 6 ^ (2 - min 2 L.length) * (6 ^ min 2 L.length *
            ∏ j ∈ Finset.range (min 2 L.length), L.getD j 1) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (min_le_left 2 L.length)]
      _ ≤ 7 ^ (2 - min 2 L.length) * (7 ^ min 2 L.length *
            ∏ j ∈ Finset.range (min 2 L.length), (L.getD j 1 - 1)) :=
          Nat.mul_le_mul hpow_le hbase
      _ = 7 ^ 2 * ∏ j ∈ Finset.range (min 2 L.length), (L.getD j 1 - 1) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (min_le_left 2 L.length)]
  have hprod_S :
      ∏ q ∈ S, q =
        (∏ j ∈ Finset.range (min 2 L.length), L.getD j 1) *
          (∏ j ∈ Finset.Ico 2 (max 2 L.length), L.getD j 1) := by
    have h := finset_prod_eq_range_sort_prod_eet S id
    change ∏ q ∈ S, q = ∏ j ∈ Finset.range L.length, L.getD j 1 at h
    rw [h]
    by_cases hL2 : L.length ≤ 2
    · rw [min_eq_right hL2, max_eq_left hL2, Finset.Ico_self, Finset.prod_empty, mul_one]
    · have h2L : 2 ≤ L.length := by omega
      rw [min_eq_left h2L, max_eq_right h2L,
        Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1) h2L]
  have htot_S :
      ∏ q ∈ S, (q - 1) =
        (∏ j ∈ Finset.range (min 2 L.length), (L.getD j 1 - 1)) *
          (∏ j ∈ Finset.Ico 2 (max 2 L.length), (L.getD j 1 - 1)) := by
    have h := finset_prod_eq_range_sort_prod_eet S (· - 1)
    change ∏ q ∈ S, (q - 1) = ∏ j ∈ Finset.range L.length, (L.getD j 1 - 1) at h
    rw [h]
    by_cases hL2 : L.length ≤ 2
    · rw [min_eq_right hL2, max_eq_left hL2, Finset.Ico_self, Finset.prod_empty, mul_one]
    · have h2L : 2 ≤ L.length := by omega
      rw [min_eq_left h2L, max_eq_right h2L,
        Finset.prod_range_mul_prod_Ico (fun j ↦ L.getD j 1 - 1) h2L]
  have hrad_n : radical n = P.p * ∏ q ∈ S, q := (omega_and_radical_eq_of_params n P).2.2.2
  have htot_n : (radical n).totient = (P.p - 1) * ∏ q ∈ S, (q - 1) := by
    rw [totient_radical_eq_prod_sub_one, (omega_and_radical_eq_of_params n P).1,
      Finset.prod_insert (omega_and_radical_eq_of_params n P).2.1]
  have hab : 2 * (radical n).totient < radical n := (abundancy_radical_totient_bound n hperf).1
  have hp_rat : 40 * P.p ≤ 41 * (P.p - 1) := by omega
  have hfinal : (40 * 6 ^ 2 * 3) * radical n ≤ (41 * 7 ^ 2 * 4) * (radical n).totient := by
    rw [htot_n, hrad_n, hprod_S, htot_S]
    calc
      (40 * 6 ^ 2 * 3) * (P.p * ((∏ j ∈ Finset.range (min 2 L.length), L.getD j 1) *
          (∏ j ∈ Finset.Ico 2 (max 2 L.length), L.getD j 1)))
        = (40 * P.p) * ((6 ^ 2 * ∏ j ∈ Finset.range (min 2 L.length), L.getD j 1) *
            (3 * ∏ j ∈ Finset.Ico 2 (max 2 L.length), L.getD j 1)) := by ring
      _ ≤ (41 * (P.p - 1)) * ((7 ^ 2 * ∏ j ∈ Finset.range (min 2 L.length), (L.getD j 1 - 1)) *
            (4 * ∏ j ∈ Finset.Ico 2 (max 2 L.length), (L.getD j 1 - 1))) :=
          Nat.mul_le_mul hp_rat (Nat.mul_le_mul hpref_bound htail_bound)
      _ = (41 * 7 ^ 2 * 4) * ((P.p - 1) * ((∏ j ∈ Finset.range (min 2 L.length), (L.getD j 1 - 1)) *
            (∏ j ∈ Finset.Ico 2 (max 2 L.length), (L.getD j 1 - 1)))) := by ring
  exact contradiction_of_abundancy_le_eet hab hfinal (by norm_num)

/-- **[Bloc 2 — Congruence de Kanold `e_q ≡ 2 (mod 5) → 5 ∣ n`]** :
Si tous les exposants `P.m.factorization q` vérifient `e_q % 5 = 2`, alors `5 ∣ n`. -/
theorem five_dvd_of_all_m_factorization_mod_five_eq_two
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 5 = 2) : 5 ∣ n := by
  by_contra hndvd5
  exact five_dvd_of_all_m_factorization_mod_five_eq_two_aux_eet hodd hperf P hndvd5 hm

/-! ### Bloc 3 — Filtre anti-*spoof* -/

/-- **[Bloc 3 — Filtre anti-*spoof* sur `descartesSpoof`]** :
Le *spoof* de Descartes `198585576189 = 3² · 7² · 11² · 13² · 19² · 61¹` viole la perfection,
la primalité de `22021` et la divisibilité par `5`, tout en exhibant ses exposants pairs (`= 2`
dans `factorization`) et le témoin Pocklington cubique `σ(61^6) = 52379047267 ≡ 3 (mod 4)`. -/
theorem descartesSpoof_even_exponents_tight_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    ¬ Nat.Prime 22021 ∧
    omega (spoofValue descartesSpoof).natAbs = 6 ∧
    bigOmega (spoofValue descartesSpoof).natAbs = 11 ∧
    ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
    (∀ q ∈ ({3, 7, 11, 13, 19} : Finset ℕ),
      (spoofValue descartesSpoof).natAbs.factorization q = 2) ∧
    52379047267 % 4 = 3 ∧
    σ 1 (61 ^ 6) = 52379047267 := by
  obtain ⟨hval, hnp_perf, hnp22021, hω, hΩ, _, _, _, _⟩ :=
    descartesSpoof_even_exponents_filter
  have hndvd5 : ¬ (5 ∣ (198585576189 : ℕ)) := by norm_num
  have hfac_eq2 : ∀ q ∈ ({3, 7, 11, 13, 19} : Finset ℕ),
      (198585576189 : ℕ).factorization q = 2 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    have check_q : ∀ {r : ℕ}, r.Prime → r ^ 2 ∣ 198585576189 → ¬ (r ^ 3 ∣ 198585576189) →
        (198585576189 : ℕ).factorization r = 2 := by
      intro r hr hd2 hnd3
      have hge2 : 2 ≤ (198585576189 : ℕ).factorization r :=
        (hr.pow_dvd_iff_le_factorization (by decide)).mp hd2
      have hlt3 : ¬ 3 ≤ (198585576189 : ℕ).factorization r := fun h3 ↦
        hnd3 ((hr.pow_dvd_iff_le_factorization (by decide)).mpr h3)
      omega
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact check_q (by norm_num) (by norm_num) (by norm_num)
    · exact check_q (by norm_num) (by norm_num) (by norm_num)
    · exact check_q (by norm_num) (by norm_num) (by norm_num)
    · exact check_q (by norm_num) (by norm_num) (by norm_num)
    · exact check_q (by norm_num) (by norm_num) (by norm_num)
  rw [hval]
  exact ⟨rfl, hnp_perf, hnp22021, hω, hΩ, hndvd5, hfac_eq2, by decide, sigma_61_6_eq_eet⟩

end Strategy.Proofs
