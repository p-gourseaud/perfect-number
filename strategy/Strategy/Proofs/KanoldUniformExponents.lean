module

public import Strategy.Proofs.EvenExponentsTight
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Obstructions uniformes de Kanold–Fermat (`T13a` Passe 2)

Démontre intégralement en Lean 4 (**100 % sur `ℕ` / `ℤ` / `ZMod`**, zéro `ℝ`, zéro `sorry`,
zéro `axiom`, zéro `native_decide`, zéro `instance` globale) :

- **Bloc 0** : Moteur Pocklington (`powModFuelK6 40`) certifiant `1806113`, `52009301` et
  `211677855071` sans `IMP-14`, lemme modulaire `prime_dvd_sigma_ten_of_powMod_kue` et
  auxiliaires `_kue` ;
- **Bloc 1** : Théorèmes maîtres de Kanold–Fermat (`not_prime_dvd_sigma_of_coprime_pred`,
  `dvd_n_of_all_two_mul_e_add_one_eq_prime_pow`,
  `mem_m_primeFactors_of_all_two_mul_e_add_one_eq_prime_pow_of_mod_four_eq_three`) et séparation
  explicite `P.p ≠ ℓ` pour `ℓ ∈ {5, 17, 29}` ;
- **Bloc 2** : Conséquences uniformes pour `e_q ∈ {6, 8, 9, 10, 11, 12, 14, 15}` ;
- **Bloc 3** : Contradiction complète `no_odd_perfect_all_m_factorization_eq_five` (`M^{10}`) ;
- **Bloc 4** : Filtre anti-*spoof* `descartesSpoof_kanold_uniform_exponents_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_kue`) & moteur Pocklington -/

private lemma coprime_list_prod_kue {q : ℕ} :
    ∀ {L : List ℕ}, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => Nat.coprime_one_right q
  | r :: t, h => by
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (coprime_list_prod_kue fun x hx ↦ h x (by simp [hx]))

private lemma dvd_prod_of_nodup_primes_kue {d : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ d) → L.prod ∣ d
  | [], _, _, _ => one_dvd d
  | q :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_dvd : q ∣ d := hdvd q (by simp)
    have ht_dvd : t.prod ∣ d :=
      dvd_prod_of_nodup_primes_kue hnd.2 (fun r hr ↦ hpr r (by simp [hr]))
        (fun r hr ↦ hdvd r (by simp [hr]))
    have hcop : Nat.Coprime q t.prod := coprime_list_prod_kue fun r hr ↦
      (Nat.coprime_primes hq_pr (hpr r (by simp [hr]))).mpr fun h ↦ hnd.1 (h ▸ hr)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma prime_of_pocklington_sqfree_kue {N a : ℕ} {L : List ℕ}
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
    refine dvd_trans (dvd_prod_of_nodup_primes_kue hL_nd hL_pr fun q hq ↦ ?_) hord_dvd_p1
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

private lemma prime_1806113_kue : Nat.Prime 1806113 :=
  prime_of_pocklington_sqfree_kue (a := 2) (L := [7, 11, 733])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

private lemma prime_52009301_kue : Nat.Prime 52009301 :=
  prime_of_pocklington_sqfree_kue (a := 2) (L := [7, 191, 389])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

private lemma prime_211677855071_kue : Nat.Prime 211677855071 :=
  prime_of_pocklington_sqfree_kue (a := 2) (L := [52009301])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [hq]; exact prime_52009301_kue)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [hq]; decide)

private lemma prime_dvd_sigma_ten_of_powMod_kue {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (hpow : powModFuelK6 40 q 11 r = 1) (hmod1 : q % r ≠ 1) :
    r ∣ σ 1 (q ^ 10) := by
  have h11 : 11 < 2 ^ 40 := by decide
  have hq11 : q ^ 11 % r = 1 := by
    rw [← powModFuelK6_eq 40 q 11 r h11]
    exact hpow
  have hgeom : 1 + (q - 1) * σ 1 (q ^ 10) = q ^ 11 :=
    one_add_pred_mul_sigma_one_prime_pow hq 10
  have hr_dvd_mul : r ∣ (q - 1) * σ 1 (q ^ 10) := by
    apply Nat.dvd_of_mod_eq_zero
    have hmod_eq : (1 + (q - 1) * σ 1 (q ^ 10)) % r = 1 := by
      rw [hgeom]
      exact hq11
    have h1r : 1 % r = 1 := Nat.mod_eq_of_lt hr.one_lt
    rw [Nat.add_mod, h1r] at hmod_eq
    have hlt : ((q - 1) * σ 1 (q ^ 10)) % r < r := Nat.mod_lt _ hr.pos
    by_contra hne
    by_cases htop : 1 + ((q - 1) * σ 1 (q ^ 10)) % r = r
    · rw [htop, Nat.mod_self] at hmod_eq; omega
    · have hlt2 : 1 + ((q - 1) * σ 1 (q ^ 10)) % r < r := by omega
      rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
  have hr_ndvd_pred : ¬ (r ∣ q - 1) := by
    intro hdv
    rcases hdv with ⟨k, hk⟩
    have hq_ge1 : 1 ≤ q := hq.one_le
    have hq_eq : q = r * k + 1 := by omega
    have hmod : q % r = 1 := by
      rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr.one_lt]
    exact hmod1 hmod
  exact (hr.dvd_mul.mp hr_dvd_mul).resolve_left hr_ndvd_pred

private theorem m_pos_kue {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_mul_eq_two_mul_kue {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_m_sq_dvd_two_mul_kue {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) ∣ 2 * n :=
  ⟨σ 1 (P.p ^ P.α), by rw [← sigma_mul_eq_two_mul_kue P, mul_comm]⟩

private theorem sigma_p_dvd_two_mul_kue {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) ∣ 2 * n :=
  ⟨σ 1 (P.m ^ 2), (sigma_mul_eq_two_mul_kue P).symm⟩

private theorem odd_of_mem_m_primeFactors_kue {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  rcases Nat.even_or_odd q with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
  · exact hod

private theorem prime_dvd_finset_prod_exists_kue {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem factorization_two_mul_n_eq_two_mul_m_kue {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos_kue P).ne'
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

private theorem prime_dvd_two_mul_n_mem_or_eq_p_kue {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_kue P).ne'⟩)

private theorem prime_dvd_p_add_one_mem_m_kue {n r : ℕ} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ P.p + 1) : r ∈ P.m.primeFactors := by
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
    one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans (dvd_trans hdvd hp1_dvd) (sigma_p_dvd_two_mul_kue P)
  rcases prime_dvd_two_mul_n_mem_or_eq_p_kue P hr hr_ne2 hr_dvd_2n with rfl | hmem
  · exfalso
    exact hr.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hdvd)
  · exact hmem

private theorem sigma_m_sq_eq_prod_components_kue {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_kue P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem sigma_prime_pow_pos_kue {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_prime_pow_dvd_of_succ_dvd_kue {q a b : ℕ} (hq : q.Prime) (hdvd : a + 1 ∣ b + 1) :
    σ 1 (q ^ a) ∣ σ 1 (q ^ b) := by
  apply Int.natCast_dvd_natCast.mp
  rw [cyclotomic_sigma_factorization q a hq, cyclotomic_sigma_factorization q b hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (Nat.succ_ne_zero b) hdvd))

private lemma phi_eval_sum_range_kue {ℓ : ℕ} (hℓ : ℓ.Prime) (q : ℕ) :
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

private lemma phi_prime_dvd_sigma_of_mod_kue {q e ℓ : ℕ} (hq : q.Prime) (hℓ3 : 3 ≤ ℓ)
    (hdvd : ℓ ∣ 2 * e + 1) :
    (Polynomial.cyclotomic ℓ ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (2 * e)) : ℤ) := by
  have hmem : ℓ ∈ (2 * e + 1).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdvd, by omega⟩⟩
  rw [cyclotomic_sigma_factorization q (2 * e) hq]
  exact Finset.dvd_prod_of_mem _ hmem

private theorem card_ge_of_list_subset_kue {S : Finset ℕ} {L : List ℕ} {k : ℕ}
    (hlen : L.length = k) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S) : k ≤ S.card := by
  classical
  have hsub' : L.toFinset ⊆ S := fun x hx ↦ hsub x (List.mem_toFinset.mp hx)
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card hsub'

/-! ### Bloc 1 — Théorèmes maîtres de Kanold–Fermat & séparation `P.p ≠ ℓ` -/

private lemma int_prime_dvd_finset_prod_exists_kue {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    {r : ℕ} (hr : r.Prime) (hdvd : (r : ℤ) ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, (r : ℤ) ∣ f i := by
  classical
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr_int.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr_int.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

/-- **[Bloc 1 — Lemme général de non-divisibilité Fermat / `ZMod`]** :
Si `s` et `q` sont premiers, `¬ s ∣ 2 * e + 1` et `Nat.Coprime (2 * e + 1) (s - 1)`, alors
`¬ s ∣ σ 1 (q ^ (2 * e))`. -/
theorem not_prime_dvd_sigma_of_coprime_pred {s q e : ℕ}
    (hs : s.Prime) (hq : q.Prime)
    (hndvd : ¬ s ∣ 2 * e + 1) (hcop : Nat.Coprime (2 * e + 1) (s - 1)) :
    ¬ s ∣ σ 1 (q ^ (2 * e)) := by
  intro hs_dvd
  by_cases hs_q : s ∣ q
  · have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
    have hs_lhs : s ∣ (q - 1) * σ 1 (q ^ (2 * e)) := dvd_mul_of_dvd_right hs_dvd (q - 1)
    have hs_rhs : s ∣ q ^ (2 * e + 1) := dvd_pow hs_q (Nat.succ_ne_zero (2 * e))
    rw [← hgeom] at hs_rhs
    exact hs.not_dvd_one ((Nat.dvd_add_left hs_lhs).mp hs_rhs)
  · by_cases hq_mod1 : q % s = 1
    · have hsum_mod : σ 1 (q ^ (2 * e)) % s = (2 * e + 1) % s := by
        rw [sigma_one_prime_pow hq, Finset.sum_nat_mod]
        have h1 : ∀ i ∈ Finset.range (2 * e + 1), q ^ i % s = 1 := fun i _ ↦ by
          rw [Nat.pow_mod, hq_mod1, one_pow, Nat.mod_eq_of_lt hs.one_lt]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hmod0 : (2 * e + 1) % s = 0 := by
        rw [← hsum_mod]
        exact Nat.mod_eq_zero_of_dvd hs_dvd
      exact hndvd (Nat.dvd_of_mod_eq_zero hmod0)
    · have : Fact s.Prime := ⟨hs⟩
      have hq_ne0 : (q : ZMod s) ≠ 0 :=
        (ZMod.natCast_eq_zero_iff q s).not.mpr hs_q
      set u : (ZMod s)ˣ := Units.mk0 (q : ZMod s) hq_ne0
      have hpow_zmod : (q : ZMod s) ^ (2 * e + 1) = 1 := by
        have hs_z : (σ 1 (q ^ (2 * e)) : ZMod s) = 0 :=
          (ZMod.natCast_eq_zero_iff _ s).mpr hs_dvd
        have hcast := congrArg (Nat.cast : ℕ → ZMod s)
          (one_add_pred_mul_sigma_one_prime_pow hq (2 * e))
        push_cast at hcast
        rw [hs_z, mul_zero, add_zero] at hcast
        exact hcast.symm
      have hu_pow : u ^ (2 * e + 1) = 1 := by
        ext
        simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
        exact hpow_zmod
      have hord_dvd1 : orderOf u ∣ 2 * e + 1 := orderOf_dvd_of_pow_eq_one hu_pow
      have hord_dvd2 : orderOf u ∣ s - 1 := by
        have h1 := orderOf_dvd_card (x := u)
        rwa [ZMod.card_units_eq_totient, Nat.totient_prime hs] at h1
      have hord_eq1 : orderOf u = 1 :=
        Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hord_dvd1 hord_dvd2)
      have hu_eq1 : u = 1 := orderOf_eq_one_iff.mp hord_eq1
      have hq_z1 : ((q : ℕ) : ZMod s) = ((1 : ℕ) : ZMod s) := by
        have := congrArg Units.val hu_eq1
        simpa [u] using this
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs.one_lt] at hq_z1
      exact hq_mod1 hq_z1

private lemma not_three_dvd_sigma_of_not_three_dvd_kue {q e : ℕ} (hq : q.Prime)
    (hndvd : ¬ 3 ∣ 2 * e + 1) : ¬ 3 ∣ σ 1 (q ^ (2 * e)) :=
  not_prime_dvd_sigma_of_coprime_pred Nat.prime_three hq hndvd
    ((Nat.odd_iff.mpr (by omega) : Odd (2 * e + 1)).coprime_two_right)

private lemma not_five_dvd_sigma_of_not_five_dvd_kue {q e : ℕ} (hq : q.Prime)
    (hndvd : ¬ 5 ∣ 2 * e + 1) : ¬ 5 ∣ σ 1 (q ^ (2 * e)) :=
  not_prime_dvd_sigma_of_coprime_pred (by norm_num : Nat.Prime 5) hq hndvd
    (((Nat.odd_iff.mpr (by omega) : Odd (2 * e + 1)).coprime_two_right).pow_right 2)

/-- **[Bloc 1 — Théorème maître de Kanold–Fermat]** :
Si `ℓ ≠ 2` est premier et si pour tout facteur premier `q ∣ P.m`, `2 * P.m.factorization q + 1`
est une puissance non triviale `ℓ ^ w` (`1 ≤ w`), alors `ℓ ∣ n`. -/
theorem dvd_n_of_all_two_mul_e_add_one_eq_prime_pow
    (n ℓ : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ_ne2 : ℓ ≠ 2)
    (hm : ∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = ℓ ^ w) :
    ℓ ∣ n := by
  have h3_le_idx : 3 ≤ P.index :=
    (dris_two_thirds_equivalences n hodd P).1.mp (dris_two_thirds_bound n hodd hperf P)
  obtain ⟨r, hr_prime, hr_dvd_idx⟩ := Nat.exists_prime_and_dvd (by omega : P.index ≠ 1)
  have hr_dvd_gcd : r ∣ Nat.gcd (P.m ^ 2) (σ 1 (P.m ^ 2)) := by
    rw [P.hgcd_eq]
    exact hr_dvd_idx
  have hr_dvd_m : r ∣ P.m :=
    hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_gcd (Nat.gcd_dvd_left _ _))
  have hr_mem : r ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, (m_pos_kue P).ne'⟩
  have hr_dvd_σm : r ∣ σ 1 (P.m ^ 2) := dvd_trans hr_dvd_gcd (Nat.gcd_dvd_right _ _)
  rw [sigma_m_sq_eq_prod_components_kue P] at hr_dvd_σm
  obtain ⟨q, hq_mem, hr_dvd_q⟩ :=
    prime_dvd_finset_prod_exists_kue P.m.primeFactors _ hr_prime hr_dvd_σm
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := odd_of_mem_m_primeFactors_kue hodd P hq_mem
  obtain ⟨w, hw1, hw_eq⟩ := hm q hq_mem
  have hr_dvd_cyc_prod : (r : ℤ) ∣ ∏ d ∈ (ℓ ^ w).divisors.erase 1,
      (Polynomial.cyclotomic d ℤ).eval (q : ℤ) := by
    rw [← hw_eq, ← cyclotomic_sigma_factorization q (2 * P.m.factorization q) hq_prime]
    exact Int.natCast_dvd_natCast.mpr hr_dvd_q
  obtain ⟨d, hd_mem, hr_dvd_d⟩ :=
    int_prime_dvd_finset_prod_exists_kue ((ℓ ^ w).divisors.erase 1) _ hr_prime hr_dvd_cyc_prod
  rw [Finset.mem_erase, Nat.mem_divisors] at hd_mem
  have hd_ne1 : d ≠ 1 := hd_mem.1
  have hd_dvd : d ∣ ℓ ^ w := hd_mem.2.1
  have hd_min_pr : d.minFac.Prime := Nat.minFac_prime hd_ne1
  have hd_min_eq : d.minFac = ℓ := (Nat.prime_dvd_prime_iff_eq hd_min_pr hℓ).mp
    (hd_min_pr.dvd_of_dvd_pow (dvd_trans (Nat.minFac_dvd d) hd_dvd))
  have hℓ_dvd_d : ℓ ∣ d := hd_min_eq ▸ Nat.minFac_dvd d
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (pow_pos hℓ.pos w)
  have hd3 : 3 ≤ d := le_trans hℓ3 (Nat.le_of_dvd hd_pos hℓ_dvd_d)
  rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq_prime hq_odd hd3 hr_prime hr_dvd_d with
    hr_mod_d | ⟨hr_dvd_d_nat, _, _⟩
  · have hr_mod_ℓ : r % ℓ = 1 := by
      have h1 := congrArg (· % ℓ) hr_mod_d
      rw [Nat.mod_mod_of_dvd _ hℓ_dvd_d, Nat.mod_eq_of_lt hℓ.one_lt] at h1
      exact h1
    obtain ⟨wr, hwr1, hwr_eq⟩ := hm r hr_mem
    have hℓ_dvd_exp : ℓ ∣ 2 * P.m.factorization r + 1 := by
      rw [hwr_eq]
      exact dvd_pow_self ℓ (by omega)
    have hphi_dvd : (Polynomial.cyclotomic ℓ ℤ).eval (r : ℤ) ∣
        (σ 1 (r ^ (2 * P.m.factorization r)) : ℤ) :=
      phi_prime_dvd_sigma_of_mod_kue hr_prime hℓ3 hℓ_dvd_exp
    rw [phi_eval_sum_range_kue hℓ r] at hphi_dvd
    have hsum_dvd_r : ∑ i ∈ Finset.range ℓ, r ^ i ∣ σ 1 (r ^ (2 * P.m.factorization r)) :=
      Int.natCast_dvd_natCast.mp hphi_dvd
    have hℓ_dvd_sum : ℓ ∣ ∑ i ∈ Finset.range ℓ, r ^ i := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Finset.sum_nat_mod]
      have h1 : ∀ i ∈ Finset.range ℓ, r ^ i % ℓ = 1 := fun i _ ↦ by
        rw [Nat.pow_mod, hr_mod_ℓ, one_pow, Nat.mod_eq_of_lt hℓ.one_lt]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        Nat.mod_self]
    have hσr_dvd_σm : σ 1 (r ^ (2 * P.m.factorization r)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_kue P]
      exact Finset.dvd_prod_of_mem _ hr_mem
    have hℓ_dvd_2n : ℓ ∣ 2 * n :=
      dvd_trans (dvd_trans hℓ_dvd_sum hsum_dvd_r) (dvd_trans hσr_dvd_σm (sigma_m_sq_dvd_two_mul_kue P))
    rcases hℓ.dvd_mul.mp hℓ_dvd_2n with hℓ2 | hℓn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓ2) hℓ_ne2
    · exact hℓn
  · have hr_eq_ℓ : r = ℓ := (Nat.prime_dvd_prime_iff_eq hr_prime hℓ).mp
      (hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_d_nat hd_dvd))
    rw [hr_eq_ℓ] at hr_dvd_m
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide)) _

/-- **[Bloc 1 — Corollaire maître `ℓ % 4 = 3`]** :
Sous les hypothèses du théorème maître, si de plus `ℓ % 4 = 3`, alors `ℓ ∈ P.m.primeFactors`. -/
theorem mem_m_primeFactors_of_all_two_mul_e_add_one_eq_prime_pow_of_mod_four_eq_three
    (n ℓ : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 3)
    (hm : ∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = ℓ ^ w) :
    ℓ ∈ P.m.primeFactors := by
  have hℓ_ne2 : ℓ ≠ 2 := by omega
  have hℓ_dvd_n : ℓ ∣ n :=
    dvd_n_of_all_two_mul_e_add_one_eq_prime_pow n ℓ hodd hperf P hℓ hℓ_ne2 hm
  have hℓ_nep : ℓ ≠ P.p := by have := P.hp4; omega
  exact (prime_dvd_two_mul_n_mem_or_eq_p_kue P hℓ hℓ_ne2
    (dvd_mul_of_dvd_right hℓ_dvd_n 2)).resolve_left hℓ_nep

private lemma six_dvd_of_five_pow_mod_nine_kue {k : ℕ} (hk : 5 ^ k % 9 = 1) : 6 ∣ k := by
  set q : ℕ := k / 6
  set r : ℕ := k % 6
  have hk_eq : k = 6 * q + r := by omega
  have hr_lt : r < 6 := Nat.mod_lt k (by decide)
  have h56 : 5 ^ 6 % 9 = 1 := by norm_num
  have hpow : 5 ^ k % 9 = 5 ^ r % 9 := by
    rw [hk_eq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (5 ^ 6) q 9, h56, one_pow]
    simp only [Nat.one_mod, one_mul, Nat.mod_mod]
  rw [hpow] at hk
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr
  · exact Nat.dvd_of_mod_eq_zero hr
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega

private lemma six_dvd_of_seventeen_pow_mod_27_kue {k : ℕ} (hk : 17 ^ k % 27 = 1) : 6 ∣ k := by
  set q : ℕ := k / 6
  set r : ℕ := k % 6
  have hk_eq : k = 6 * q + r := by omega
  have hr_lt : r < 6 := Nat.mod_lt k (by decide)
  have h176 : 17 ^ 6 % 27 = 1 := by norm_num
  have hpow : 17 ^ k % 27 = 17 ^ r % 27 := by
    rw [hk_eq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (17 ^ 6) q 27, h176, one_pow]
    simp only [Nat.one_mod, one_mul, Nat.mod_mod]
  rw [hpow] at hk
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr
  · exact Nat.dvd_of_mod_eq_zero hr
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega

private lemma ten_dvd_of_twenty_nine_pow_mod_25_kue {k : ℕ} (hk : 29 ^ k % 25 = 1) : 10 ∣ k := by
  set q : ℕ := k / 10
  set r : ℕ := k % 10
  have hk_eq : k = 10 * q + r := by omega
  have hr_lt : r < 10 := Nat.mod_lt k (by decide)
  have h2910 : 29 ^ 10 % 25 = 1 := by norm_num
  have hpow : 29 ^ k % 25 = 29 ^ r % 25 := by
    rw [hk_eq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (29 ^ 10) q 25, h2910, one_pow]
    simp only [Nat.one_mod, one_mul, Nat.mod_mod]
  rw [hpow] at hk
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
    omega
  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact Nat.dvd_of_mod_eq_zero hr
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega
  · rw [hr] at hk; omega

/-- **[Bloc 1 — Séparation `P.p ≠ 5`]** :
Si `2 * e_q + 1 = 5 ^ w_q` (`w_q ≥ 1`) pour tout `q ∈ P.m.primeFactors`, alors `5 ∣ n`,
`5 ∈ P.m.primeFactors` et `P.p ≠ 5`. -/
theorem mem_m_primeFactors_of_all_two_mul_e_add_one_eq_five_pow
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 5 ^ w) :
    5 ∣ n ∧ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5 := by
  have h5_pr : Nat.Prime 5 := by norm_num
  have h5_dvd : 5 ∣ n :=
    dvd_n_of_all_two_mul_e_add_one_eq_prime_pow n 5 hodd hperf P h5_pr (by decide) hm
  have hp_ne5 : P.p ≠ 5 := by
    intro hp5
    have h3_mem : 3 ∈ P.m.primeFactors :=
      prime_dvd_p_add_one_mem_m_kue P Nat.prime_three (by decide) (by rw [hp5]; decide)
    have h3_dvd_m : 3 ∣ P.m := Nat.dvd_of_mem_primeFactors h3_mem
    have h3_dvd_n : 3 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow h3_dvd_m (by decide)) _
    have h9_dvd_n : 9 ∣ n := by
      have h9_m2 : 9 ∣ P.m ^ 2 := by simpa using pow_dvd_pow_of_dvd h3_dvd_m 2
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right h9_m2 _
    have h3_ndvd_σm : ¬ 3 ∣ σ 1 (P.m ^ 2) := by
      intro h3σ
      rw [sigma_m_sq_eq_prod_components_kue P] at h3σ
      obtain ⟨q, hq_mem, h3q⟩ :=
        prime_dvd_finset_prod_exists_kue P.m.primeFactors _ Nat.prime_three h3σ
      obtain ⟨w, _, hw_eq⟩ := hm q hq_mem
      have h3_ndvd_exp : ¬ 3 ∣ 2 * P.m.factorization q + 1 := by
        rw [hw_eq]
        intro h3w
        have h35 : (3 : ℕ) ∣ 5 := Nat.prime_three.dvd_of_dvd_pow h3w
        omega
      exact not_three_dvd_sigma_of_not_three_dvd_kue
        (Nat.prime_of_mem_primeFactors hq_mem) h3_ndvd_exp h3q
    have hcop9 : Nat.Coprime 9 (σ 1 (P.m ^ 2)) := by
      have hcop3 : Nat.Coprime 3 (σ 1 (P.m ^ 2)) :=
        Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_σm
      simpa using hcop3.pow_left 2
    have h9_dvd_σp : 9 ∣ σ 1 (5 ^ P.α) := by
      rw [← hp5]
      have h9_2n : 9 ∣ σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by
        rw [sigma_mul_eq_two_mul_kue P]
        exact dvd_mul_of_dvd_right h9_dvd_n 2
      exact hcop9.dvd_of_dvd_mul_right h9_2n
    have hgeom : 1 + 4 * σ 1 (5 ^ P.α) = 5 ^ (P.α + 1) := by
      simpa using one_add_pred_mul_sigma_one_prime_pow h5_pr P.α
    have h5_mod9 : 5 ^ (P.α + 1) % 9 = 1 := by
      rcases h9_dvd_σp with ⟨k, hk⟩
      rw [← hgeom, hk]
      omega
    have h6_dvd : 6 ∣ P.α + 1 := six_dvd_of_five_pow_mod_nine_kue h5_mod9
    have hσ5_dvd : σ 1 (5 ^ 5) ∣ σ 1 (5 ^ P.α) :=
      sigma_prime_pow_dvd_of_succ_dvd_kue h5_pr h6_dvd
    have h7_dvd_σ5 : 7 ∣ σ 1 (5 ^ 5) := by
      rw [sigma_one_prime_pow h5_pr 5]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      norm_num
    have h7_dvd_2n : 7 ∣ 2 * n :=
      dvd_trans (dvd_trans h7_dvd_σ5 hσ5_dvd) (by rw [← hp5]; exact sigma_p_dvd_two_mul_kue P)
    have h7_pr : Nat.Prime 7 := by norm_num
    have h7_dvd_n : 7 ∣ n := (h7_pr.dvd_mul.mp h7_dvd_2n).resolve_left (by decide)
    have h15_dvd_n : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd_n h5_dvd
    have h105_dvd_n : 105 ∣ n :=
      (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd_n h7_dvd_n
    exact sylvester_not_dvd_105 n hodd hperf h105_dvd_n
  have h5_mem : 5 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_kue P h5_pr (by decide)
      (dvd_mul_of_dvd_right h5_dvd 2)).resolve_left hp_ne5.symm
  exact ⟨h5_dvd, h5_mem, hp_ne5⟩

/-- **[Bloc 1 — Séparation `P.p ≠ 17`]** :
Si `2 * e_q + 1 = 17 ^ w_q` (`w_q ≥ 1`) pour tout `q ∈ P.m.primeFactors`, alors `17 ∣ n`,
`17 ∈ P.m.primeFactors` et `P.p ≠ 17`. -/
theorem mem_m_primeFactors_of_all_two_mul_e_add_one_eq_seventeen_pow
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 17 ^ w) :
    17 ∣ n ∧ 17 ∈ P.m.primeFactors ∧ P.p ≠ 17 := by
  have h17_pr : Nat.Prime 17 := by norm_num
  have h17_dvd : 17 ∣ n :=
    dvd_n_of_all_two_mul_e_add_one_eq_prime_pow n 17 hodd hperf P h17_pr (by decide) hm
  have hp_ne17 : P.p ≠ 17 := by
    intro hp17
    have hm_ge8 : ∀ q ∈ P.m.primeFactors, 8 ≤ P.m.factorization q := by
      intro q hq
      obtain ⟨w, hw1, hw_eq⟩ := hm q hq
      have h17_le : 17 ≤ 17 ^ w := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) hw1
      omega
    have h3_mem : 3 ∈ P.m.primeFactors :=
      prime_dvd_p_add_one_mem_m_kue P Nat.prime_three (by decide) (by rw [hp17]; decide)
    have h3_exp_m : 8 ≤ P.m.factorization 3 := hm_ge8 3 h3_mem
    have h27_dvd_n : 27 ∣ n := by
      have h38_m : 3 ^ 8 ∣ P.m :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (m_pos_kue P).ne').mpr h3_exp_m
      have h27_m2 : 27 ∣ P.m ^ 2 := dvd_trans (by decide : 27 ∣ (3 ^ 8) ^ 2)
        (pow_dvd_pow_of_dvd h38_m 2)
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right h27_m2 _
    have h3_ndvd_σm : ¬ 3 ∣ σ 1 (P.m ^ 2) := by
      intro h3σ
      rw [sigma_m_sq_eq_prod_components_kue P] at h3σ
      obtain ⟨q, hq_mem, h3q⟩ :=
        prime_dvd_finset_prod_exists_kue P.m.primeFactors _ Nat.prime_three h3σ
      obtain ⟨w, _, hw_eq⟩ := hm q hq_mem
      have h3_ndvd_exp : ¬ 3 ∣ 2 * P.m.factorization q + 1 := by
        rw [hw_eq]
        intro h3w
        have h317 : (3 : ℕ) ∣ 17 := Nat.prime_three.dvd_of_dvd_pow h3w
        omega
      exact not_three_dvd_sigma_of_not_three_dvd_kue
        (Nat.prime_of_mem_primeFactors hq_mem) h3_ndvd_exp h3q
    have hcop27 : Nat.Coprime 27 (σ 1 (P.m ^ 2)) := by
      have hcop3 : Nat.Coprime 3 (σ 1 (P.m ^ 2)) :=
        Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_σm
      simpa using hcop3.pow_left 3
    have h27_dvd_σp : 27 ∣ σ 1 (17 ^ P.α) := by
      rw [← hp17]
      have h27_2n : 27 ∣ σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by
        rw [sigma_mul_eq_two_mul_kue P]
        exact dvd_mul_of_dvd_right h27_dvd_n 2
      exact hcop27.dvd_of_dvd_mul_right h27_2n
    have hgeom : 1 + 16 * σ 1 (17 ^ P.α) = 17 ^ (P.α + 1) := by
      simpa using one_add_pred_mul_sigma_one_prime_pow h17_pr P.α
    have h17_mod27 : 17 ^ (P.α + 1) % 27 = 1 := by
      rcases h27_dvd_σp with ⟨k, hk⟩
      rw [← hgeom, hk]
      omega
    have h6_dvd : 6 ∣ P.α + 1 := six_dvd_of_seventeen_pow_mod_27_kue h17_mod27
    have hσ17_dvd : σ 1 (17 ^ 5) ∣ σ 1 (17 ^ P.α) :=
      sigma_prime_pow_dvd_of_succ_dvd_kue h17_pr h6_dvd
    have hσ17_5 : σ 1 (17 ^ 5) = 1 + 17 + 17 ^ 2 + 17 ^ 3 + 17 ^ 4 + 17 ^ 5 := by
      rw [sigma_one_prime_pow h17_pr 5]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have h7_dvd_σ17 : 7 ∣ σ 1 (17 ^ 5) := by rw [hσ17_5]; norm_num
    have h13_dvd_σ17 : 13 ∣ σ 1 (17 ^ 5) := by rw [hσ17_5]; norm_num
    have hσ17_2n : σ 1 (17 ^ 5) ∣ 2 * n :=
      dvd_trans hσ17_dvd (by rw [← hp17]; exact sigma_p_dvd_two_mul_kue P)
    have h7_mem : 7 ∈ P.m.primeFactors :=
      (prime_dvd_two_mul_n_mem_or_eq_p_kue P (by norm_num) (by decide)
        (dvd_trans h7_dvd_σ17 hσ17_2n)).resolve_left (by rw [hp17]; decide)
    have h13_mem : 13 ∈ P.m.primeFactors :=
      (prime_dvd_two_mul_n_mem_or_eq_p_kue P (by norm_num) (by decide)
        (dvd_trans h13_dvd_σ17 hσ17_2n)).resolve_left (by rw [hp17]; decide)
    have hn0 : n ≠ 0 := hperf.2.ne'
    have hmem_n : ∀ q ∈ P.m.primeFactors, q ∈ n.primeFactors ∧ 6 ≤ n.factorization q := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_n : q ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
      have hq_nep : q ≠ P.p := by
        intro hqp
        exact Nat.not_coprime_of_dvd_of_dvd hq_pr.one_lt (hqp ▸ dvd_rfl)
          (Nat.dvd_of_mem_primeFactors hq) P.hcop
      have hq_n_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, hn0⟩
      have hq_ne2 : q ≠ 2 := by
        have := odd_of_mem_m_primeFactors_kue hodd P hq
        exact fun h2 ↦ by subst h2; revert this; decide
      have h2n_eq := factorization_two_mul_n_eq_two_mul_m_kue hperf P hq_pr hq_ne2 hq_nep
      have h2n_n : (2 * n).factorization q = n.factorization q := by
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply]
        have h2q : (2 : ℕ).factorization q = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          right; left
          intro hd
          exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hd)
        rw [h2q, zero_add]
      have hge8 := hm_ge8 q hq
      exact ⟨hq_n_mem, by omega⟩
    have h17_n_mem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17_pr, h17_dvd, hn0⟩
    have h17_exp : 1 ≤ n.factorization 17 :=
      (h17_pr.pow_dvd_iff_le_factorization hn0).mp (by simpa using h17_dvd)
    have hab : 2 * (3 ^ 6 * 7 ^ 6 * 13 ^ 6 * 17 ^ 1) <
        σ 1 (3 ^ 6) * σ 1 (7 ^ 6) * σ 1 (13 ^ 6) * σ 1 (17 ^ 1) := by
      rw [sigma_one_prime_pow Nat.prime_three 6,
        sigma_one_prime_pow (by norm_num : Nat.Prime 7) 6,
        sigma_one_prime_pow (by norm_num : Nat.Prime 13) 6,
        sigma_one_prime_pow h17_pr 1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      norm_num
    exact abundancy_bound_four_k6 hperf (hmem_n 3 h3_mem).1 (hmem_n 7 h7_mem).1
      (hmem_n 13 h13_mem).1 h17_n_mem (by decide) (by decide) (by decide)
      (hmem_n 3 h3_mem).2 (hmem_n 7 h7_mem).2 (hmem_n 13 h13_mem).2 h17_exp hab
  have h17_mem : 17 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_kue P h17_pr (by decide)
      (dvd_mul_of_dvd_right h17_dvd 2)).resolve_left hp_ne17.symm
  exact ⟨h17_dvd, h17_mem, hp_ne17⟩

/-- **[Bloc 1 — Séparation `P.p ≠ 29`]** :
Si `2 * e_q + 1 = 29 ^ w_q` (`w_q ≥ 1`) pour tout `q ∈ P.m.primeFactors`, alors `29 ∣ n`,
`29 ∈ P.m.primeFactors` et `P.p ≠ 29`. -/
theorem mem_m_primeFactors_of_all_two_mul_e_add_one_eq_twenty_nine_pow
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, ∃ w : ℕ, 1 ≤ w ∧ 2 * P.m.factorization q + 1 = 29 ^ w) :
    29 ∣ n ∧ 29 ∈ P.m.primeFactors ∧ P.p ≠ 29 := by
  have h29_pr : Nat.Prime 29 := by norm_num
  have h29_dvd : 29 ∣ n :=
    dvd_n_of_all_two_mul_e_add_one_eq_prime_pow n 29 hodd hperf P h29_pr (by decide) hm
  have hp_ne29 : P.p ≠ 29 := by
    intro hp29
    have hm_ge14 : ∀ q ∈ P.m.primeFactors, 14 ≤ P.m.factorization q := by
      intro q hq
      obtain ⟨w, hw1, hw_eq⟩ := hm q hq
      have h29_le : 29 ≤ 29 ^ w := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) hw1
      omega
    have h3_mem : 3 ∈ P.m.primeFactors :=
      prime_dvd_p_add_one_mem_m_kue P Nat.prime_three (by decide) (by rw [hp29]; decide)
    have h5_mem : 5 ∈ P.m.primeFactors :=
      prime_dvd_p_add_one_mem_m_kue P (by norm_num) (by decide) (by rw [hp29]; decide)
    have h5_exp_m : 14 ≤ P.m.factorization 5 := hm_ge14 5 h5_mem
    have h25_dvd_n : 25 ∣ n := by
      have h514_m : 5 ^ 14 ∣ P.m :=
        ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization (m_pos_kue P).ne').mpr h5_exp_m
      have h25_m2 : 25 ∣ P.m ^ 2 := dvd_trans (by decide : 25 ∣ (5 ^ 14) ^ 2)
        (pow_dvd_pow_of_dvd h514_m 2)
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right h25_m2 _
    have h5_ndvd_σm : ¬ 5 ∣ σ 1 (P.m ^ 2) := by
      intro h5σ
      rw [sigma_m_sq_eq_prod_components_kue P] at h5σ
      obtain ⟨q, hq_mem, h5q⟩ :=
        prime_dvd_finset_prod_exists_kue P.m.primeFactors _ (by norm_num : Nat.Prime 5) h5σ
      obtain ⟨w, _, hw_eq⟩ := hm q hq_mem
      have h5_ndvd_exp : ¬ 5 ∣ 2 * P.m.factorization q + 1 := by
        rw [hw_eq]
        intro h5w
        have h529 : (5 : ℕ) ∣ 29 := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5w
        omega
      exact not_five_dvd_sigma_of_not_five_dvd_kue
        (Nat.prime_of_mem_primeFactors hq_mem) h5_ndvd_exp h5q
    have hcop25 : Nat.Coprime 25 (σ 1 (P.m ^ 2)) := by
      have hcop5 : Nat.Coprime 5 (σ 1 (P.m ^ 2)) :=
        (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5_ndvd_σm
      simpa using hcop5.pow_left 2
    have h25_dvd_σp : 25 ∣ σ 1 (29 ^ P.α) := by
      rw [← hp29]
      have h25_2n : 25 ∣ σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by
        rw [sigma_mul_eq_two_mul_kue P]
        exact dvd_mul_of_dvd_right h25_dvd_n 2
      exact hcop25.dvd_of_dvd_mul_right h25_2n
    have hgeom : 1 + 28 * σ 1 (29 ^ P.α) = 29 ^ (P.α + 1) := by
      simpa using one_add_pred_mul_sigma_one_prime_pow h29_pr P.α
    have h29_mod25 : 29 ^ (P.α + 1) % 25 = 1 := by
      rcases h25_dvd_σp with ⟨k, hk⟩
      rw [← hgeom, hk]
      omega
    have h10_dvd : 10 ∣ P.α + 1 := ten_dvd_of_twenty_nine_pow_mod_25_kue h29_mod25
    have hσ29_dvd : σ 1 (29 ^ 9) ∣ σ 1 (29 ^ P.α) :=
      sigma_prime_pow_dvd_of_succ_dvd_kue h29_pr h10_dvd
    have hσ29_9 : σ 1 (29 ^ 9) = 1 + 29 + 29 ^ 2 + 29 ^ 3 + 29 ^ 4 +
        29 ^ 5 + 29 ^ 6 + 29 ^ 7 + 29 ^ 8 + 29 ^ 9 := by
      rw [sigma_one_prime_pow h29_pr 9]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have h11_dvd_σ29 : 11 ∣ σ 1 (29 ^ 9) := by rw [hσ29_9]; norm_num
    have hσ29_2n : σ 1 (29 ^ 9) ∣ 2 * n :=
      dvd_trans hσ29_dvd (by rw [← hp29]; exact sigma_p_dvd_two_mul_kue P)
    have h11_mem : 11 ∈ P.m.primeFactors :=
      (prime_dvd_two_mul_n_mem_or_eq_p_kue P (by norm_num) (by decide)
        (dvd_trans h11_dvd_σ29 hσ29_2n)).resolve_left (by rw [hp29]; decide)
    have hn0 : n ≠ 0 := hperf.2.ne'
    have hmem_n : ∀ q ∈ P.m.primeFactors, q ∈ n.primeFactors ∧ 2 ≤ n.factorization q := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_n : q ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
      have hq_nep : q ≠ P.p := by
        intro hqp
        exact Nat.not_coprime_of_dvd_of_dvd hq_pr.one_lt (hqp ▸ dvd_rfl)
          (Nat.dvd_of_mem_primeFactors hq) P.hcop
      have hq_n_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, hn0⟩
      have hq_ne2 : q ≠ 2 := by
        have := odd_of_mem_m_primeFactors_kue hodd P hq
        exact fun h2 ↦ by subst h2; revert this; decide
      have h2n_eq := factorization_two_mul_n_eq_two_mul_m_kue hperf P hq_pr hq_ne2 hq_nep
      have h2n_n : (2 * n).factorization q = n.factorization q := by
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply]
        have h2q : (2 : ℕ).factorization q = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          right; left
          intro hd
          exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hd)
        rw [h2q, zero_add]
      have hge14 := hm_ge14 q hq
      exact ⟨hq_n_mem, by omega⟩
    have h29_n_mem : 29 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h29_pr, h29_dvd, hn0⟩
    have h29_exp : 1 ≤ n.factorization 29 :=
      (h29_pr.pow_dvd_iff_le_factorization hn0).mp (by simpa using h29_dvd)
    have hab : 2 * (3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 29 ^ 1) <
        σ 1 (3 ^ 2) * σ 1 (5 ^ 2) * σ 1 (11 ^ 2) * σ 1 (29 ^ 1) := by
      rw [sigma_one_prime_pow Nat.prime_three 2,
        sigma_one_prime_pow (by norm_num : Nat.Prime 5) 2,
        sigma_one_prime_pow (by norm_num : Nat.Prime 11) 2,
        sigma_one_prime_pow h29_pr 1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      norm_num
    exact abundancy_bound_four_k6 hperf (hmem_n 3 h3_mem).1 (hmem_n 5 h5_mem).1
      (hmem_n 11 h11_mem).1 h29_n_mem (by decide) (by decide) (by decide)
      (hmem_n 3 h3_mem).2 (hmem_n 5 h5_mem).2 (hmem_n 11 h11_mem).2 h29_exp hab
  have h29_mem : 29 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_kue P h29_pr (by decide)
      (dvd_mul_of_dvd_right h29_dvd 2)).resolve_left hp_ne29.symm
  exact ⟨h29_dvd, h29_mem, hp_ne29⟩

/-! ### Bloc 2 — Conséquences uniformes pour `e_q ∈ {6, 8, 9, 10, 11, 12, 14, 15}` -/

private lemma dvd_n_of_mem_m_primeFactors_kue {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : q ∣ n := by
  conv_rhs => rw [P.hn_eq]
  exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _

/-- **[Bloc 2 — `e_q = 6`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 6`, alors
`13 ∣ n`. -/
theorem thirteen_dvd_of_all_m_factorization_eq_six
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 6) : 13 ∣ n :=
  dvd_n_of_all_two_mul_e_add_one_eq_prime_pow n 13 hodd hperf P (by norm_num) (by decide)
    fun q hq ↦ ⟨1, le_refl 1, by rw [hm q hq]; norm_num⟩

/-- **[Bloc 2 — `e_q = 8`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 8`, alors
`17 ∣ n`, `17 ∈ P.m.primeFactors` et `P.p ≠ 17`. -/
theorem seventeen_mem_m_of_all_m_factorization_eq_eight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 8) :
    17 ∣ n ∧ 17 ∈ P.m.primeFactors ∧ P.p ≠ 17 :=
  mem_m_primeFactors_of_all_two_mul_e_add_one_eq_seventeen_pow n hodd hperf P
    fun q hq ↦ ⟨1, le_refl 1, by rw [hm q hq]; norm_num⟩

/-- **[Bloc 2 — `e_q = 9`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 9`, alors
`19 ∣ n` et `19 ∈ P.m.primeFactors`. -/
theorem nineteen_mem_m_of_all_m_factorization_eq_nine
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 9) :
    19 ∣ n ∧ 19 ∈ P.m.primeFactors := by
  have h19 : 19 ∈ P.m.primeFactors :=
    mem_m_primeFactors_of_all_two_mul_e_add_one_eq_prime_pow_of_mod_four_eq_three
      n 19 hodd hperf P (by norm_num) (by decide) fun q hq ↦ ⟨1, le_refl 1, by rw [hm q hq]; norm_num⟩
  exact ⟨dvd_n_of_mem_m_primeFactors_kue P h19, h19⟩

/-- **[Bloc 2 — `e_q = 10`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 10`, alors
`3 ∣ n`, `3 ∈ P.m.primeFactors` et `3 ^ 20 ∣ n`. -/
theorem three_mem_m_pow_twenty_dvd_of_all_m_factorization_eq_ten
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) :
    3 ∣ n ∧ 3 ∈ P.m.primeFactors ∧ 3 ^ 20 ∣ n := by
  have h3_mem : 3 ∈ P.m.primeFactors :=
    (four_le_m_factorization_three_of_all_mod_three_eq_one n hodd hperf P
      fun q hq ↦ by rw [hm q hq]).1
  have h3_exp : P.m.factorization 3 = 10 := hm 3 h3_mem
  have h310_m : 3 ^ 10 ∣ P.m :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (m_pos_kue P).ne').mpr h3_exp.ge
  have h320_n : 3 ^ 20 ∣ n := by
    have h320_m2 : 3 ^ 20 ∣ P.m ^ 2 := by
      have : (3 ^ 10) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h310_m 2
      rwa [← pow_mul] at this
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right h320_m2 _
  exact ⟨dvd_n_of_mem_m_primeFactors_kue P h3_mem, h3_mem, h320_n⟩

/-- **[Bloc 2 — `e_q = 11`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 11`, alors
`23 ∣ n` et `23 ∈ P.m.primeFactors`. -/
theorem twenty_three_mem_m_of_all_m_factorization_eq_eleven
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 11) :
    23 ∣ n ∧ 23 ∈ P.m.primeFactors := by
  have h23 : 23 ∈ P.m.primeFactors :=
    mem_m_primeFactors_of_all_two_mul_e_add_one_eq_prime_pow_of_mod_four_eq_three
      n 23 hodd hperf P (by norm_num) (by decide) fun q hq ↦ ⟨1, le_refl 1, by rw [hm q hq]; norm_num⟩
  exact ⟨dvd_n_of_mem_m_primeFactors_kue P h23, h23⟩

/-- **[Bloc 2 — `e_q = 12`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 12`, alors
`5 ∣ n`, `5 ∈ P.m.primeFactors` et `P.p ≠ 5`. -/
theorem five_mem_m_of_all_m_factorization_eq_twelve
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) :
    5 ∣ n ∧ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5 :=
  mem_m_primeFactors_of_all_two_mul_e_add_one_eq_five_pow n hodd hperf P
    fun q hq ↦ ⟨2, by decide, by rw [hm q hq]; norm_num⟩

/-- **[Bloc 2 — `e_q = 14`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 14`, alors
`29 ∣ n`, `29 ∈ P.m.primeFactors` et `P.p ≠ 29`. -/
theorem twenty_nine_mem_m_of_all_m_factorization_eq_fourteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 14) :
    29 ∣ n ∧ 29 ∈ P.m.primeFactors ∧ P.p ≠ 29 :=
  mem_m_primeFactors_of_all_two_mul_e_add_one_eq_twenty_nine_pow n hodd hperf P
    fun q hq ↦ ⟨1, le_refl 1, by rw [hm q hq]; norm_num⟩

/-- **[Bloc 2 — `e_q = 15`]** : Si `∀ q ∈ P.m.primeFactors, P.m.factorization q = 15`, alors
`31 ∣ n` et `31 ∈ P.m.primeFactors`. -/
theorem thirty_one_mem_m_of_all_m_factorization_eq_fifteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 15) :
    31 ∣ n ∧ 31 ∈ P.m.primeFactors := by
  have h31 : 31 ∈ P.m.primeFactors :=
    mem_m_primeFactors_of_all_two_mul_e_add_one_eq_prime_pow_of_mod_four_eq_three
      n 31 hodd hperf P (by norm_num) (by decide) fun q hq ↦ ⟨1, le_refl 1, by rw [hm q hq]; norm_num⟩
  exact ⟨dvd_n_of_mem_m_primeFactors_kue P h31, h31⟩

/-! ### Bloc 3 — Contradiction complète pour `e_q = 5` (`M^{10}`) -/

private lemma sigma_m_sq_ne_zero_kue {n : ℕ} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos)
    (pow_pos P.hu_pos 2)).ne'

private lemma S11_card_le_ten_kue {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm5 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 5) (h11 : 11 ∈ P.m.primeFactors) :
    (P.m.primeFactors.filter (fun q ↦ q % 11 = 1)).card ≤ 10 := by
  set S₁₁ : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 11 = 1)
  have h11_pr : Nat.Prime 11 := by norm_num
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ 10) := by
    rw [sigma_m_sq_eq_prod_components_kue P]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [hm5 q hq]
  have hfact_σm : (σ 1 (P.m ^ 2)).factorization 11 =
      ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ 10)).factorization 11 := by
    rw [hσm_prod, Nat.factorization_prod_apply fun q hq ↦
      (sigma_prime_pow_pos_kue (Nat.prime_of_mem_primeFactors hq) 10).ne']
  have hcard_le_sum : S₁₁.card ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ 10)).factorization 11 := by
    have h1 : S₁₁.card ≤ ∑ q ∈ S₁₁, (σ 1 (q ^ 10)).factorization 11 := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq.1
      have h11_dvd : 11 ∣ σ 1 (q ^ 10) := by
        apply Nat.dvd_of_mod_eq_zero
        rw [sigma_one_prime_pow hq_pr 10, Finset.sum_nat_mod]
        have hq1 : ∀ i ∈ Finset.range 11, q ^ i % 11 = 1 := fun i _ ↦ by
          rw [Nat.pow_mod, hq.2, one_pow]
          rfl
        rw [Finset.sum_congr rfl hq1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          Nat.mod_self]
      have hne0 : (σ 1 (q ^ 10)).factorization 11 ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
        exact ⟨h11_pr, h11_dvd, (sigma_prime_pow_pos_kue hq_pr 10).ne'⟩
      omega
    exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 11 ≤ (2 * n).factorization 11 :=
    (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_kue P) (by have := hperf.2; omega)).mpr
      (sigma_m_sq_dvd_two_mul_kue P) 11
  have h11_nep : 11 ≠ P.p := by have := P.hp4; omega
  have h2n_11 : (2 * n).factorization 11 = 10 := by
    rw [factorization_two_mul_n_eq_two_mul_m_kue hperf P h11_pr (by decide) h11_nep,
      hm5 11 h11]
  omega

private lemma step_powMod_or_S11_kue {n q r : ℕ} (P : OddPerfectParams n)
    (hm5 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 5)
    (hq_mem : q ∈ P.m.primeFactors) (hr : r.Prime) (hr11 : r % 11 = 1)
    (hpow : powModFuelK6 40 q 11 r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors.filter (fun x ↦ x % 11 = 1) := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hr_dvd_σq : r ∣ σ 1 (q ^ 10) :=
    prime_dvd_sigma_ten_of_powMod_kue hq_pr hr hpow hmod1
  have hσq_dvd_σm : σ 1 (q ^ 10) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_components_kue P]
    have hq_exp : 2 * P.m.factorization q = 10 := by rw [hm5 q hq_mem]
    rw [← hq_exp]
    exact Finset.dvd_prod_of_mem _ hq_mem
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans (dvd_trans hr_dvd_σq hσq_dvd_σm) (sigma_m_sq_dvd_two_mul_kue P)
  rcases prime_dvd_two_mul_n_mem_or_eq_p_kue P hr (by omega) hr_dvd_2n with rfl | hmem
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hr11⟩)

private lemma step_powMod_S11_of_mod4_kue {n q r : ℕ} (P : OddPerfectParams n)
    (hm5 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 5)
    (hq_mem : q ∈ P.m.primeFactors) (hr : r.Prime) (hr11 : r % 11 = 1) (hr4 : r % 4 = 3)
    (hpow : powModFuelK6 40 q 11 r = 1) (hmod1 : q % r ≠ 1) :
    r ∈ P.m.primeFactors.filter (fun x ↦ x % 11 = 1) := by
  rcases step_powMod_or_S11_kue P hm5 hq_mem hr hr11 hpow hmod1 with rfl | hmem
  · exfalso; have := P.hp4; omega
  · exact hmem

private lemma e5_branch1_contra_kue {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm5 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 5)
    (h11_mem : 11 ∈ P.m.primeFactors)
    (h15797_mem : 15797 ∈ P.m.primeFactors.filter (fun x ↦ x % 11 = 1))
    (h1806113_or : 1806113 = P.p ∨ 1806113 ∈ P.m.primeFactors.filter (fun x ↦ x % 11 = 1)) :
    False := by
  set S₁₁ : Finset ℕ := P.m.primeFactors.filter (fun x ↦ x % 11 = 1)
  have hS_card : S₁₁.card ≤ 10 := S11_card_le_ten_kue hperf P hm5 h11_mem
  have h15797_m : 15797 ∈ P.m.primeFactors := (Finset.mem_filter.mp h15797_mem).1
  have h463_S : 463 ∈ S₁₁ :=
    step_powMod_S11_of_mod4_kue P hm5 h15797_m (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  have h463_m : 463 ∈ P.m.primeFactors := (Finset.mem_filter.mp h463_S).1
  have h23_S : 23 ∈ S₁₁ :=
    step_powMod_S11_of_mod4_kue P hm5 h463_m (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  have h5479_S : 5479 ∈ S₁₁ :=
    step_powMod_S11_of_mod4_kue P hm5 h463_m (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  have h5479_m : 5479 ∈ P.m.primeFactors := (Finset.mem_filter.mp h5479_S).1
  have h211_S : 211677855071 ∈ S₁₁ :=
    step_powMod_S11_of_mod4_kue P hm5 h463_m prime_211677855071_kue (by decide) (by decide)
      (by decide) (by decide)
  have h211_m : 211677855071 ∈ P.m.primeFactors := (Finset.mem_filter.mp h211_S).1
  have h1277_or : 1277 = P.p ∨ 1277 ∈ S₁₁ :=
    step_powMod_or_S11_kue P hm5 h5479_m (by norm_num) (by decide) (by decide) (by decide)
  have h18701_or : 18701 = P.p ∨ 18701 ∈ S₁₁ :=
    step_powMod_or_S11_kue P hm5 h5479_m (by norm_num) (by decide) (by decide) (by decide)
  have h67_S : 67 ∈ S₁₁ :=
    step_powMod_S11_of_mod4_kue P hm5 h211_m (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  have h67_m : 67 ∈ P.m.primeFactors := (Finset.mem_filter.mp h67_S).1
  have h353_or : 353 = P.p ∨ 353 ∈ S₁₁ :=
    step_powMod_or_S11_kue P hm5 h211_m (by norm_num) (by decide) (by decide) (by decide)
  have h33529_or : 33529 = P.p ∨ 33529 ∈ S₁₁ :=
    step_powMod_or_S11_kue P hm5 h211_m (by norm_num) (by decide) (by decide) (by decide)
  have h89_or : 89 = P.p ∨ 89 ∈ S₁₁ :=
    step_powMod_or_S11_kue P hm5 h67_m (by norm_num) (by decide) (by decide) (by decide)
  let L₁ : List ℕ :=
    [15797, 1806113, 463, 23, 5479, 211677855071, 1277, 18701, 67, 353, 33529, 89]
  have hL₁_len : L₁.length = 12 := rfl
  have hL₁_nd : L₁.Nodup := by decide
  have hL₁_sub : L₁.toFinset.erase P.p ⊆ S₁₁ := by
    intro x hx
    rw [Finset.mem_erase, List.mem_toFinset] at hx
    rcases hx with ⟨hne, hmem⟩
    simp only [L₁, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h15797_mem
    · exact h1806113_or.resolve_left hne
    · exact h463_S
    · exact h23_S
    · exact h5479_S
    · exact h211_S
    · exact h1277_or.resolve_left hne
    · exact h18701_or.resolve_left hne
    · exact h67_S
    · exact h353_or.resolve_left hne
    · exact h33529_or.resolve_left hne
    · exact h89_or.resolve_left hne
  have h11_le : 11 ≤ (L₁.toFinset.erase P.p).card := by
    have hcard_L : L₁.toFinset.card = 12 := by
      rw [List.toFinset_card_of_nodup hL₁_nd, hL₁_len]
    have hle := Finset.pred_card_le_card_erase (s := L₁.toFinset) (a := P.p)
    omega
  have h11_le_S : 11 ≤ S₁₁.card := le_trans h11_le (Finset.card_le_card hL₁_sub)
  omega

private lemma six_dvd_of_15797_pow_mod_nine_kue {k : ℕ} (hk : 15797 ^ k % 9 = 1) : 6 ∣ k := by
  set q : ℕ := k / 6
  set r : ℕ := k % 6
  have hk_eq : k = 6 * q + r := by omega
  have hr_lt : r < 6 := Nat.mod_lt k (by decide)
  have hpow6 : 15797 ^ 6 % 9 = 1 := by norm_num
  have hpow : 15797 ^ k % 9 = 15797 ^ r % 9 := by
    rw [hk_eq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (15797 ^ 6) q 9, hpow6, one_pow]
    simp only [Nat.one_mod, one_mul, Nat.mod_mod]
  rw [hpow] at hk
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with hr | hr | hr | hr | hr | hr
  · exact Nat.dvd_of_mod_eq_zero hr
  · rw [hr] at hk; norm_num at hk
  · rw [hr] at hk; norm_num at hk
  · rw [hr] at hk; norm_num at hk
  · rw [hr] at hk; norm_num at hk
  · rw [hr] at hk; norm_num at hk

private lemma e5_branch2_contra_kue {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm5 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 5)
    (h11_mem : 11 ∈ P.m.primeFactors) (hp_eq : P.p = 15797) : False := by
  set S₁₁ : Finset ℕ := P.m.primeFactors.filter (fun x ↦ x % 11 = 1)
  have hS_card : S₁₁.card ≤ 10 := S11_card_le_ten_kue hperf P hm5 h11_mem
  have h15797_pr : Nat.Prime 15797 := by norm_num
  have h3_mem : 3 ∈ P.m.primeFactors :=
    prime_dvd_p_add_one_mem_m_kue P Nat.prime_three (by decide) (by rw [hp_eq]; decide)
  have h2633_mem : 2633 ∈ P.m.primeFactors :=
    prime_dvd_p_add_one_mem_m_kue P (by norm_num) (by decide) (by rw [hp_eq]; decide)
  have h9_dvd_n : 9 ∣ n := by
    have h35_m : 3 ^ 5 ∣ P.m :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (m_pos_kue P).ne').mpr (hm5 3 h3_mem).ge
    have h9_m2 : 9 ∣ P.m ^ 2 := dvd_trans (by decide : 9 ∣ (3 ^ 5) ^ 2) (pow_dvd_pow_of_dvd h35_m 2)
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right h9_m2 _
  have h3_ndvd_σm : ¬ 3 ∣ σ 1 (P.m ^ 2) := by
    intro h3σ
    rw [sigma_m_sq_eq_prod_components_kue P] at h3σ
    obtain ⟨q, hq_mem, h3q⟩ :=
      prime_dvd_finset_prod_exists_kue P.m.primeFactors _ Nat.prime_three h3σ
    have h3_ndvd_exp : ¬ 3 ∣ 2 * P.m.factorization q + 1 := by
      rw [hm5 q hq_mem]
      decide
    exact not_three_dvd_sigma_of_not_three_dvd_kue
      (Nat.prime_of_mem_primeFactors hq_mem) h3_ndvd_exp h3q
  have hcop9 : Nat.Coprime 9 (σ 1 (P.m ^ 2)) := by
    have hcop3 : Nat.Coprime 3 (σ 1 (P.m ^ 2)) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_σm
    simpa using hcop3.pow_left 2
  have h9_dvd_σp : 9 ∣ σ 1 (15797 ^ P.α) := by
    rw [← hp_eq]
    have h9_2n : 9 ∣ σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := by
      rw [sigma_mul_eq_two_mul_kue P]
      exact dvd_mul_of_dvd_right h9_dvd_n 2
    exact hcop9.dvd_of_dvd_mul_right h9_2n
  have hgeom : 1 + 15796 * σ 1 (15797 ^ P.α) = 15797 ^ (P.α + 1) := by
    simpa using one_add_pred_mul_sigma_one_prime_pow h15797_pr P.α
  have hmod9 : 15797 ^ (P.α + 1) % 9 = 1 := by
    rcases h9_dvd_σp with ⟨k, hk⟩
    rw [← hgeom, hk]
    omega
  have h6_dvd : 6 ∣ P.α + 1 := six_dvd_of_15797_pow_mod_nine_kue hmod9
  have hσ_dvd : σ 1 (15797 ^ 5) ∣ σ 1 (15797 ^ P.α) :=
    sigma_prime_pow_dvd_of_succ_dvd_kue h15797_pr h6_dvd
  have hσ15797_5 : σ 1 (15797 ^ 5) =
      1 + 15797 + 15797 ^ 2 + 15797 ^ 3 + 15797 ^ 4 + 15797 ^ 5 := by
    rw [sigma_one_prime_pow h15797_pr 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have h7_dvd_σ : 7 ∣ σ 1 (15797 ^ 5) := by rw [hσ15797_5]; norm_num
  have h7_dvd_2n : 7 ∣ 2 * n :=
    dvd_trans (dvd_trans h7_dvd_σ hσ_dvd) (by rw [← hp_eq]; exact sigma_p_dvd_two_mul_kue P)
  have h7_mem : 7 ∈ P.m.primeFactors :=
    (prime_dvd_two_mul_n_mem_or_eq_p_kue P (by norm_num) (by decide) h7_dvd_2n).resolve_left
      (by rw [hp_eq]; decide)
  have step_b2 : ∀ {q r : ℕ}, q ∈ P.m.primeFactors → r.Prime → r % 11 = 1 → r ≠ 15797 →
      powModFuelK6 40 q 11 r = 1 → q % r ≠ 1 → r ∈ S₁₁ := by
    intro q r hq hr hr11 hr_ne hpow hmod1
    exact (step_powMod_or_S11_kue P hm5 hq hr hr11 hpow hmod1).resolve_left (by rw [hp_eq]; exact hr_ne)
  have h23_S : 23 ∈ S₁₁ :=
    step_b2 h3_mem (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h3851_S : 3851 ∈ S₁₁ :=
    step_b2 h3_mem (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h1123_S : 1123 ∈ S₁₁ :=
    step_b2 h7_mem (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h2113_S : 2113 ∈ S₁₁ :=
    step_b2 h2633_mem (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h2113_m : 2113 ∈ P.m.primeFactors := (Finset.mem_filter.mp h2113_S).1
  have h683_S : 683 ∈ S₁₁ :=
    step_b2 h2113_m (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h683_m : 683 ∈ P.m.primeFactors := (Finset.mem_filter.mp h683_S).1
  have h7459_S : 7459 ∈ S₁₁ :=
    step_b2 h2113_m (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h99859_S : 99859 ∈ S₁₁ :=
    step_b2 h683_m (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h99859_m : 99859 ∈ P.m.primeFactors := (Finset.mem_filter.mp h99859_S).1
  have h3719_S : 3719 ∈ S₁₁ :=
    step_b2 h99859_m (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h3719_m : 3719 ∈ P.m.primeFactors := (Finset.mem_filter.mp h3719_S).1
  have h8999_S : 8999 ∈ S₁₁ :=
    step_b2 h99859_m (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h463_S : 463 ∈ S₁₁ :=
    step_b2 h3719_m (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h463_m : 463 ∈ P.m.primeFactors := (Finset.mem_filter.mp h463_S).1
  have h5479_S : 5479 ∈ S₁₁ :=
    step_b2 h463_m (by norm_num) (by decide) (by decide) (by decide) (by decide)
  let L₂ : List ℕ := [23, 3851, 1123, 2113, 683, 7459, 99859, 3719, 8999, 463, 5479]
  have h11_le : 11 ≤ S₁₁.card := by
    refine card_ge_of_list_subset_kue (rfl : L₂.length = 11) (by decide) fun x hx ↦ ?_
    simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h23_S
    · exact h3851_S
    · exact h1123_S
    · exact h2113_S
    · exact h683_S
    · exact h7459_S
    · exact h99859_S
    · exact h3719_S
    · exact h8999_S
    · exact h463_S
    · exact h5479_S
  omega

/-- **[Bloc 3 — Contradiction complète pour `e_q = 5` (`M^{10}`)]** :
Aucun nombre parfait impair ne vérifie `P.m.factorization q = 5` pour tout facteur premier
`q ∈ P.m.primeFactors`. -/
theorem no_odd_perfect_all_m_factorization_eq_five
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm5 : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 5) : False := by
  have h11_pr : Nat.Prime 11 := by norm_num
  have h11_mem : 11 ∈ P.m.primeFactors :=
    mem_m_primeFactors_of_all_two_mul_e_add_one_eq_prime_pow_of_mod_four_eq_three
      n 11 hodd hperf P h11_pr (by decide) fun q hq ↦ ⟨1, le_refl 1, by rw [hm5 q hq]; norm_num⟩
  have hσ11_10 : σ 1 (11 ^ 10) = 15797 * 1806113 := by
    rw [sigma_one_prime_pow h11_pr 10]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    norm_num
  have hσ11_dvd_2n : σ 1 (11 ^ 10) ∣ 2 * n := by
    have h1 : σ 1 (11 ^ 10) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_components_kue P]
      have h11_exp : 2 * P.m.factorization 11 = 10 := by rw [hm5 11 h11_mem]
      rw [← h11_exp]
      exact Finset.dvd_prod_of_mem _ h11_mem
    exact dvd_trans h1 (sigma_m_sq_dvd_two_mul_kue P)
  have h15797_dvd_2n : 15797 ∣ 2 * n :=
    dvd_trans ⟨1806113, hσ11_10⟩ hσ11_dvd_2n
  have h1806113_dvd_2n : 1806113 ∣ 2 * n :=
    dvd_trans ⟨15797, by rw [hσ11_10, mul_comm]⟩ hσ11_dvd_2n
  have h15797_or : 15797 = P.p ∨ 15797 ∈ P.m.primeFactors.filter (fun x ↦ x % 11 = 1) := by
    rcases prime_dvd_two_mul_n_mem_or_eq_p_kue P (by norm_num) (by decide) h15797_dvd_2n with
      h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mpr ⟨h, by decide⟩)
  have h1806113_or : 1806113 = P.p ∨ 1806113 ∈ P.m.primeFactors.filter (fun x ↦ x % 11 = 1) := by
    rcases prime_dvd_two_mul_n_mem_or_eq_p_kue P prime_1806113_kue (by decide) h1806113_dvd_2n with
      h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mpr ⟨h, by decide⟩)
  rcases h15797_or with hp15797 | h15797_S
  · exact e5_branch2_contra_kue hperf P hm5 h11_mem hp15797.symm
  · exact e5_branch1_contra_kue hperf P hm5 h11_mem h15797_S h1806113_or

/-! ### Bloc 4 — Filtre anti-*spoof* -/

/-- **[Bloc 4 — Filtre anti-*spoof* sur `descartesSpoof`]** :
Le *spoof* de Descartes `198585576189 = 3² · 7² · 11² · 13² · 19² · 61¹` viole la perfection,
la primalité de `22021`, et la divisibilité par `5, 17, 23, 29, 31` tout en exhibant ses exposants
pairs (`= 2`), et vérifie les certificats Pocklington `1806113` et `211677855071 ≡ 3 (mod 4)` de
`σ(11^10) = 15797 * 1806113`. -/
theorem descartesSpoof_kanold_uniform_exponents_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    ¬ Nat.Prime 22021 ∧
    ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
    ¬ (17 ∣ (spoofValue descartesSpoof).natAbs) ∧
    ¬ (23 ∣ (spoofValue descartesSpoof).natAbs) ∧
    ¬ (29 ∣ (spoofValue descartesSpoof).natAbs) ∧
    ¬ (31 ∣ (spoofValue descartesSpoof).natAbs) ∧
    (∀ q ∈ ({3, 7, 11, 13, 19} : Finset ℕ),
      (spoofValue descartesSpoof).natAbs.factorization q = 2) ∧
    Nat.Prime 1806113 ∧
    Nat.Prime 211677855071 ∧
    211677855071 % 4 = 3 ∧
    σ 1 (11 ^ 10) = 15797 * 1806113 := by
  obtain ⟨hval, hnp_perf, hnp22021, _, _, hndvd5, hfac_eq2, _, _⟩ :=
    descartesSpoof_even_exponents_tight_filter
  have hσ11_10 : σ 1 (11 ^ 10) = 15797 * 1806113 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11) 10]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    norm_num
  rw [hval] at hnp_perf hndvd5 hfac_eq2 ⊢
  exact ⟨rfl, hnp_perf, hnp22021, hndvd5, by norm_num, by norm_num, by norm_num, by norm_num,
    hfac_eq2, prime_1806113_kue, prime_211677855071_kue, by decide, hσ11_10⟩

end Strategy.Proofs
