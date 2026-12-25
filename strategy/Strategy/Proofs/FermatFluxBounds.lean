module

public import Mathlib.NumberTheory.Fermat
public import Mathlib.Tactic.NormNum.Prime
public import Strategy.Proofs.EulerSupportAndFlowLaws

/-!
# Fermat-prime flux: support, universal prime gap, and size/`Ω` bounds

For a Fermat prime `F = 2 ^ k + 1` dividing an odd perfect number `n` with Euler data `P`:
* **T1** (`fermat_support`, `fermat_support_bounds`, `fermat_size_bound`, `fermat_size_bound_sq`):
  when `p ≢ ±1 [F]`, the flux law forces a prime `q ≡ 1 [F]` with `F ∣ a_q + 1`, hence `q ≥ 2F + 1`,
  `a_q ≥ F - 1`, and (`F ≥ 17`) `q ≥ 6F + 1`.
* **T1(b)** (`fermat_lt_exists_primeFactor`, `not_fermat_max_primeFactor`,
  `fermat_lt_max_primeFactor`, `max_primeFactor_ne_fermat`): unconditionally (for **all** residues
  `p % F`), there exists `r ∈ n.primeFactors` with `r ≥ 2F - 1 > F` (and `r ≥ 2F + 1` for `F ≥ 5`,
  `r ≥ 6F - 1` for `F ≥ 17`); in particular the largest prime factor of `n` is never a Fermat prime.
* **Sharp `a_F ≥ 2` bounds** (`fermat_size_bound_sharp`, `fermat_17_sharp_bounds`,
  `fermat_257_sharp_bounds`): when `F ≠ p` and `p ≢ ±1 [F]`, `2 ≤ v_F n` forces either one prime
  `q ≡ 1 [F]` with `a_q ≥ F² - 1` or two distinct primes `q₁, q₂ ≡ 1 [F]` with `a_{qᵢ} ≥ F - 1`,
  giving `F² * (2F + 1) ^ (2(F - 1)) ≤ n`, `2F + 1 ≤ Ω n`, and (`F ≥ 17`)
  `F² * (6F + 1) ^ (2(F - 1)) ≤ n` (in particular `n > 10 ^ 66`, `Ω n ≥ 35` for `F = 17` and
  `n > 10 ^ 1637`, `Ω n ≥ 515` for `F = 257`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega

/-- **T1**: if `F ∣ n` is a Fermat prime and `p ≢ ±1 [F]`, some prime `q ≠ p`, `q ≡ 1 [F]`
has `F ∣ a_q + 1`. -/
theorem fermat_support {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) (hp : ¬ (P.p % F = 1 ∨ P.p % F = F - 1)) :
    ∃ q ∈ n.primeFactors, q ≠ P.p ∧ q % F = 1 ∧ F ∣ n.factorization q + 1 := by
  have flux := fermat_flux_law hodd hperf P hF hFk hk
  have h2 : ¬ P.p % F = F - 1 := fun h => hp (Or.inr h)
  have h1 : ¬ P.p % F = 1 := fun h => hp (Or.inl h)
  simp only [h1, h2, or_self, ↓reduceIte, zero_add] at flux
  have hpos : 0 < n.factorization F :=
    hF.factorization_pos_of_dvd (euler_n_ne_zero P) hFn
  have hne : ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % F = 1),
      (n.factorization q + 1).factorization F ≠ 0 := by
    rw [← flux]
    exact hpos.ne'
  obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hqS, hqp, hqF⟩ := Finset.mem_filter.mp hq
  exact ⟨q, hqS, hqp, hqF, Nat.dvd_of_factorization_pos hqne⟩


/-- Shape of a prime `q ≡ 1 [F]` dividing an odd `n`: `q = 2 j F + 1`, `j ≥ 1`. -/
private theorem q_form {n F k q : ℕ} (hodd : Odd n) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hq : q ∈ n.primeFactors) (hqF : q % F = 1) :
    ∃ j, 1 ≤ j ∧ q = F * (2 * j) + 1 := by
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqodd : Odd q := Odd.of_dvd_nat hodd (Nat.mem_primeFactors.mp hq).2.1
  have hFeven : Even (2 ^ k) := (Nat.even_pow).2 ⟨even_two, hk.ne'⟩
  have hFodd : Odd F := by rw [hFk]; exact hFeven.add_one
  have hdm := Nat.div_add_mod q F
  have hq' : q = F * (q / F) + 1 := by omega
  have hev : Even (F * (q / F)) := by
    obtain ⟨c, hc⟩ := hqodd
    exact ⟨c, by omega⟩
  have hj'ev : Even (q / F) :=
    (Nat.even_mul.1 hev).resolve_left (Nat.not_even_iff_odd.2 hFodd)
  obtain ⟨j, hj⟩ := hj'ev
  have hj1 : 1 ≤ j := by
    by_contra h
    have hj0 : j = 0 := by omega
    rw [hj, hj0] at hq'
    have := hqprime.one_lt
    simp at hq'
    omega
  exact ⟨j, hj1, by rw [hq', hj]; ring⟩

/-- For a Fermat prime `F ≥ 5`, `F ≡ 2 [3]`. -/
private theorem fermat_mod_three {F k : ℕ} (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (h5 : 5 ≤ F) : F % 3 = 2 := by
  have hP : (2 ^ k + 1).Prime := hFk ▸ hF
  obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by norm_num) hk.ne' hP
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    simp only [pow_zero] at hm
    subst hm
    omega
  have h2 : 2 ∣ k := by
    rw [hm]
    have : 2 ^ 1 ∣ 2 ^ m := pow_dvd_pow 2 hm1
    simpa using this
  obtain ⟨t, ht⟩ := h2
  have h4 : 2 ^ k % 3 = 1 := by
    rw [ht, pow_mul]
    norm_num [Nat.pow_mod]
  omega

/-- For a Fermat prime `F ≥ 17`, `F ≡ 2 [15]`. -/
private theorem fermat_mod_fifteen {F k : ℕ} (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (h17 : 17 ≤ F) : F % 15 = 2 := by
  have hP : (2 ^ k + 1).Prime := hFk ▸ hF
  obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by norm_num) hk.ne' hP
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp at hm <;> subst hm <;> omega
  have h4 : 4 ∣ k := by
    rw [hm]
    have : 2 ^ 2 ∣ 2 ^ m := pow_dvd_pow 2 hm2
    simpa using this
  obtain ⟨t, ht⟩ := h4
  have h16 : 2 ^ k % 15 = 1 := by
    rw [ht, pow_mul]
    norm_num [Nat.pow_mod]
  omega

/-- Any prime factor `q ≡ 1 [F]` of odd `n` satisfies `q ≥ 2F + 1` (and `q ≥ 6F + 1` if `F ≥ 17`). -/
private theorem prime_ge_of_mod_one {n F k q : ℕ} (hodd : Odd n) (hF : F.Prime)
    (hFk : F = 2 ^ k + 1) (hk : 0 < k) (hqS : q ∈ n.primeFactors) (hqF : q % F = 1) :
    2 * F + 1 ≤ q ∧ (17 ≤ F → 6 * F + 1 ≤ q) := by
  have hqprime := Nat.prime_of_mem_primeFactors hqS
  obtain ⟨j, hj1, hqj⟩ := q_form hodd hFk hk hqS hqF
  have h2F : 2 * F + 1 ≤ q := by
    have : F * 2 ≤ F * (2 * j) := Nat.mul_le_mul_left F (by omega)
    omega
  refine ⟨h2F, fun h17 => ?_⟩
  have h15 := fermat_mod_fifteen hF hFk hk h17
  by_contra hlt
  have hlt' : F * (2 * j) < F * 6 := by omega
  have hj3 : 2 * j < 6 := Nat.lt_of_mul_lt_mul_left hlt'
  have hj12 : j = 1 ∨ j = 2 := by omega
  rcases hj12 with rfl | rfl
  · have h5 : 5 ∣ q := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hqprime 5 h5) with h | h <;> omega
  · have h3 : 3 ∣ q := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd hqprime 3 h3) with h | h <;> omega

/-- **T1 bounds**: the support prime `q` of `fermat_support` satisfies `q ≥ 2F + 1`
(`q ≥ 6F + 1` if `F ≥ 17`), `a_q ≥ F - 1`, `q ^ (F - 1) ∣ n`. -/
theorem fermat_support_bounds {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) (hp : ¬ (P.p % F = 1 ∨ P.p % F = F - 1)) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ P.p ∧ q % F = 1 ∧ 2 * F + 1 ≤ q ∧ (17 ≤ F → 6 * F + 1 ≤ q) ∧
      F - 1 ≤ n.factorization q ∧ q ^ (F - 1) ∣ n ∧ Nat.Coprime F (q ^ (F - 1)) := by
  obtain ⟨q, hqS, hqp, hqF, hdiv⟩ := fermat_support hodd hperf P hF hFk hk hFn hp
  have hqprime := Nat.prime_of_mem_primeFactors hqS
  obtain ⟨h2F, h6F⟩ := prime_ge_of_mod_one hodd hF hFk hk hqS hqF
  have hFq : F ≠ q := by
    rintro rfl
    simp at hqF
  have hle : F ≤ n.factorization q + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  have hpow : q ^ (F - 1) ∣ n :=
    (pow_dvd_pow q (by omega : F - 1 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q)
  exact ⟨q, hqprime, (Nat.mem_primeFactors.mp hqS).2.1, hqp, hqF, h2F, h6F, by omega, hpow,
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hF hqprime).2 hFq)⟩

/-- **T1 size bound**: `F * (2F+1)^(F-1) ≤ n`. -/
theorem fermat_size_bound {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) (hp : ¬ (P.p % F = 1 ∨ P.p % F = F - 1)) :
    F * (2 * F + 1) ^ (F - 1) ≤ n := by
  obtain ⟨q, hqp, -, -, -, h2F, -, -, hpow, hcop⟩ :=
    fermat_support_bounds hodd hperf P hF hFk hk hFn hp
  have hdvd : F * q ^ (F - 1) ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hFn hpow
  calc F * (2 * F + 1) ^ (F - 1) ≤ F * q ^ (F - 1) :=
        Nat.mul_le_mul_left F (Nat.pow_le_pow_left h2F _)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (euler_n_ne_zero P)) hdvd

/-- `F² ∣ n` when `F ∣ n` is a prime different from the Euler prime. -/
theorem sq_dvd_of_ne_euler {n F : ℕ} (P : OddPerfectParams n) (hF : F.Prime) (hFn : F ∣ n)
    (hFp : F ≠ P.p) : F ^ 2 ∣ n := by
  have hpos : 0 < n.factorization F := hF.factorization_pos_of_dvd (euler_n_ne_zero P) hFn
  obtain ⟨c, hc⟩ := even_val_of_ne_euler P hF hFp
  exact (hF.pow_dvd_iff_le_factorization (euler_n_ne_zero P)).2 (by omega)

/-- **T1 size bound (squared form)**: `F² * (2F+1)^(F-1) ≤ n` when `F ≠ p`; and with
`6F+1` instead of `2F+1` when `F ≥ 17`. -/
theorem fermat_size_bound_sq {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) (hp : ¬ (P.p % F = 1 ∨ P.p % F = F - 1)) (hFp : F ≠ P.p) :
    F ^ 2 * (2 * F + 1) ^ (F - 1) ≤ n ∧
      (17 ≤ F → F ^ 2 * (6 * F + 1) ^ (F - 1) ≤ n ∧ F + 1 ≤ cardFactors n) := by
  obtain ⟨q, hqp, -, -, -, h2F, h6F, -, hpow, hcop⟩ :=
    fermat_support_bounds hodd hperf P hF hFk hk hFn hp
  have hsq := sq_dvd_of_ne_euler P hF hFn hFp
  have hcop2 : Nat.Coprime (F ^ 2) (q ^ (F - 1)) := Nat.Coprime.pow_left 2 hcop
  have hdvd : F ^ 2 * q ^ (F - 1) ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 hsq hpow
  have hn0 := euler_n_ne_zero P
  have hle : F ^ 2 * q ^ (F - 1) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  refine ⟨le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2F _)) hle, fun h17 => ?_⟩
  refine ⟨le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h6F h17) _)) hle, ?_⟩
  obtain ⟨e, he⟩ := hdvd
  have hq0 : q ≠ 0 := hqp.ne_zero
  have hF0 : F ≠ 0 := hF.ne_zero
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
    exact hn0 he
  have h1 : cardFactors n = 2 + (F - 1) + cardFactors e := by
    rw [he, cardFactors_mul (mul_ne_zero (pow_ne_zero _ hF0) (pow_ne_zero _ hq0)) he0,
      cardFactors_mul (pow_ne_zero _ hF0) (pow_ne_zero _ hq0), cardFactors_apply_prime_pow hF,
      cardFactors_apply_prime_pow hqp]
  have : 1 ≤ F := hF.one_le
  omega

/-- **Numeric corollary (`F = 257`)**: if `257 ∣ n`, `257 ≠ p` and `p ≢ ±1 [257]`, then
`n ≥ 257² * 1543 ^ 256 > 10 ^ 821` and `Ω n ≥ 258`. -/
theorem fermat_257_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hFn : 257 ∣ n) (hp : ¬ (P.p % 257 = 1 ∨ P.p % 257 = 256)) (hFp : 257 ≠ P.p) :
    257 ^ 2 * 1543 ^ 256 ≤ n ∧ 10 ^ 821 < n ∧ 258 ≤ cardFactors n := by
  have hF : Nat.Prime 257 := by norm_num
  have h := (fermat_size_bound_sq (k := 8) hodd hperf P hF (by norm_num) (by norm_num) hFn
    (by simpa using hp) hFp).2 (by norm_num)
  obtain ⟨hb, hΩ⟩ := h
  have hnum : 10 ^ 821 < 257 ^ 2 * 1543 ^ 256 := by
    set_option exponentiation.threshold 2000 in norm_num
  refine ⟨by simpa using hb, lt_of_lt_of_le hnum (by simpa using hb), by simpa using hΩ⟩

/-! ### T1(b): universal Fermat prime gap (`P₁` is never a Fermat prime) -/

private theorem euler_prime_mem_primeFactors {n : ℕ} (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, euler_n_ne_zero P⟩
  have hα0 : P.α ≠ 0 := by have := P.hα4; omega
  have hdvd : P.p ∣ P.p ^ P.α * P.m ^ 2 :=
    Dvd.dvd.mul_right (dvd_pow_self P.p hα0) _
  rwa [← P.hn_eq] at hdvd

/-- When the Euler prime satisfies `p ≡ -1 [F]` for a Fermat prime `F = 2 ^ k + 1`, we have
`p ≥ 2F - 1`, and for `F ≥ 5`, `p ≥ 6F - 1`. -/
private theorem euler_prime_ge_of_mod_neg_one {n F k : ℕ} (P : OddPerfectParams n)
    (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k) (hneg : P.p % F = F - 1) :
    2 * F - 1 ≤ P.p ∧ (5 ≤ F → 6 * F - 1 ≤ P.p) := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hF3 : 3 ≤ F := by omega
  have hFeven : Even (2 ^ k) := (Nat.even_pow).2 ⟨even_two, hk.ne'⟩
  have hFodd : Odd F := by rw [hFk]; exact hFeven.add_one
  have hdm := Nat.div_add_mod P.p F
  have hp1 : P.p + 1 = F * (P.p / F + 1) := by rw [Nat.mul_add, mul_one]; omega
  have hev : Even (F * (P.p / F + 1)) := by
    rw [← hp1]
    exact ⟨P.p / 2 + 1, by have := P.hp4; omega⟩
  have hmev : Even (P.p / F + 1) :=
    (Nat.even_mul.1 hev).resolve_left (Nat.not_even_iff_odd.2 hFodd)
  obtain ⟨j, hj⟩ := hmev
  have hj1 : 1 ≤ j := by
    rcases j with _ | j
    · simp at hj
    · exact Nat.succ_pos j
  have hpj : P.p + 1 = F * (2 * j) := by rw [hp1, hj]; ring
  have h2F : 2 * F - 1 ≤ P.p := by
    have : F * 2 ≤ F * (2 * j) := Nat.mul_le_mul_left F (by omega)
    omega
  refine ⟨h2F, fun h5 => ?_⟩
  have hmod3 := fermat_mod_three hF hFk hk h5
  by_contra hlt
  have hlt' : F * (2 * j) < F * 6 := by omega
  have hj3 : 2 * j < 6 := Nat.lt_of_mul_lt_mul_left hlt'
  have hj12 : j = 1 ∨ j = 2 := by omega
  rcases hj12 with rfl | rfl
  · have h3 : 3 ∣ P.p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases P.hp_prime.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  · have := P.hp4
    omega

/-- **T1(b) (universal Fermat prime gap)**: for ANY odd perfect number `n` with Euler data `P`
and ANY Fermat prime `F = 2 ^ k + 1` (`k > 0`) dividing `n` (with NO congruence assumption on
`P.p % F`), there is a prime factor `r ∈ n.primeFactors` satisfying `2 * F - 1 ≤ r` and `F < r`
(and `2 * F + 1 ≤ r` if `5 ≤ F`, and `6 * F - 1 ≤ r` if `17 ≤ F`). -/
theorem fermat_lt_exists_primeFactor {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) :
    ∃ r ∈ n.primeFactors, 2 * F - 1 ≤ r ∧ F < r ∧
      (5 ≤ F → 2 * F + 1 ≤ r) ∧ (17 ≤ F → 6 * F - 1 ≤ r) := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hF3 : 3 ≤ F := by omega
  by_cases hp : P.p % F = 1 ∨ P.p % F = F - 1
  · rcases hp with h1 | hneg
    · have hpS := euler_prime_mem_primeFactors P
      obtain ⟨h2F, h6F⟩ := prime_ge_of_mod_one hodd hF hFk hk hpS h1
      exact ⟨P.p, hpS, by omega, by omega, fun _ => h2F, fun h17 => by have := h6F h17; omega⟩
    · have hpS := euler_prime_mem_primeFactors P
      obtain ⟨h2F, h6F⟩ := euler_prime_ge_of_mod_neg_one P hF hFk hk hneg
      exact ⟨P.p, hpS, h2F, by omega, fun h5 => by have := h6F h5; omega,
        fun h17 => h6F (by omega)⟩
  · obtain ⟨q, hqp, hqn, -, -, h2F, h6F, -⟩ :=
      fermat_support_bounds hodd hperf P hF hFk hk hFn hp
    have hqS : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, euler_n_ne_zero P⟩
    exact ⟨q, hqS, by omega, by omega, fun _ => h2F, fun h17 => by have := h6F h17; omega⟩

/-- **Corollary (`P₁` is never a Fermat prime)**: no Fermat prime dividing an odd perfect number
can be its largest prime factor. -/
theorem not_fermat_max_primeFactor {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) : ¬ ∀ r ∈ n.primeFactors, r ≤ F := by
  intro hmax
  obtain ⟨r, hr, -, hFr, -⟩ := fermat_lt_exists_primeFactor hodd hperf P hF hFk hk hFn
  exact absurd (hmax r hr) (not_le.mpr hFr)

/-- Every Fermat prime dividing an odd perfect number `n` is strictly smaller than the largest
prime factor `n.primeFactors.max'`. -/
theorem fermat_lt_max_primeFactor {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) (hne : n.primeFactors.Nonempty) : F < n.primeFactors.max' hne := by
  obtain ⟨r, hr, -, hFr, -⟩ := fermat_lt_exists_primeFactor hodd hperf P hF hFk hk hFn
  exact lt_of_lt_of_le hFr (Finset.le_max' n.primeFactors r hr)

/-- The largest prime factor `n.primeFactors.max'` of an odd perfect number is never a Fermat
prime. -/
theorem max_primeFactor_ne_fermat {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hne : n.primeFactors.Nonempty) : n.primeFactors.max' hne ≠ F := by
  intro heq
  have hFn : F ∣ n := by
    have hmem : F ∈ n.primeFactors := heq ▸ Finset.max'_mem n.primeFactors hne
    exact (Nat.mem_primeFactors.mp hmem).2.1
  exact (ne_of_gt (fermat_lt_max_primeFactor hodd hperf P hF hFk hk hFn hne)) heq

/-! ### Sharp `a_F ≥ 2` size and `Ω` bounds -/

private theorem cardFactors_le_of_dvd {a n : ℕ} (hn0 : n ≠ 0) (hdvd : a ∣ n) :
    cardFactors a ≤ cardFactors n := by
  obtain ⟨e, he⟩ := hdvd
  have ha0 : a ≠ 0 := by rintro rfl; simp only [zero_mul] at he; exact hn0 he
  have he0 : e ≠ 0 := by rintro rfl; simp only [mul_zero] at he; exact hn0 he
  rw [he, cardFactors_mul ha0 he0]
  exact Nat.le_add_right _ _

/-- **Sharp `a_F ≥ 2` size and `Ω` bounds**: when a Fermat prime `F ∣ n` satisfies `F ≠ p` and
`p ≢ ±1 [F]`, `2 ≤ v_F n` forces either a single prime `q ≡ 1 [F]` with `F² ∣ a_q + 1` (hence
`a_q ≥ F² - 1 ≥ 2(F - 1)`) or two distinct primes `q₁, q₂ ≡ 1 [F]` with `a_{qᵢ} ≥ F - 1`.
Together with `P.p` (coprime to `F` and all `qᵢ`), this yields
`F² * (2F + 1) ^ (2(F - 1)) ≤ n`, `2F + 1 ≤ Ω n`, and for `F ≥ 17`,
`F² * (6F + 1) ^ (2(F - 1)) ≤ n`. -/
theorem fermat_size_bound_sharp {n F k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hF : F.Prime) (hFk : F = 2 ^ k + 1) (hk : 0 < k)
    (hFn : F ∣ n) (hp : ¬ (P.p % F = 1 ∨ P.p % F = F - 1)) (hFp : F ≠ P.p) :
    F ^ 2 * (2 * F + 1) ^ (2 * (F - 1)) ≤ n ∧
      2 * F + 1 ≤ cardFactors n ∧
      (17 ≤ F → F ^ 2 * (6 * F + 1) ^ (2 * (F - 1)) ≤ n) := by
  have hn0 := euler_n_ne_zero P
  have hsq : F ^ 2 ∣ n := sq_dvd_of_ne_euler P hF hFn hFp
  have hpS : P.p ∈ n.primeFactors := euler_prime_mem_primeFactors P
  have hpn : P.p ∣ n := (Nat.mem_primeFactors.mp hpS).2.1
  have h2Fval : 2 ≤ n.factorization F := (hF.pow_dvd_iff_le_factorization hn0).1 hsq
  have hF1 : 1 ≤ F := hF.one_le
  have hcop_pF : Nat.Coprime P.p (F ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes P.hp_prime hF).2 hFp.symm)
  have hdvd_pF : P.p * F ^ 2 ∣ n := hcop_pF.mul_dvd_of_dvd_of_dvd hpn hsq
  have flux := fermat_flux_law hodd hperf P hF hFk hk
  have h1 : ¬ P.p % F = 1 := fun h => hp (Or.inl h)
  have h2 : ¬ P.p % F = F - 1 := fun h => hp (Or.inr h)
  simp only [h1, h2, or_self, ↓reduceIte, zero_add] at flux
  let T := n.primeFactors.filter (fun q => q ≠ P.p ∧ q % F = 1)
  let f : ℕ → ℕ := fun q => (n.factorization q + 1).factorization F
  have hsum2 : 2 ≤ ∑ q ∈ T, f q := by
    change 2 ≤ ∑ q ∈ n.primeFactors.filter (fun q => q ≠ P.p ∧ q % F = 1),
      (n.factorization q + 1).factorization F
    rw [← flux]
    exact h2Fval
  by_cases hex : ∃ q ∈ T, 2 ≤ f q
  · obtain ⟨q, hqT, hfq⟩ := hex
    obtain ⟨hqS, hqp, hqF⟩ := Finset.mem_filter.mp hqT
    have hqprime := Nat.prime_of_mem_primeFactors hqS
    obtain ⟨h2F, h6F⟩ := prime_ge_of_mod_one hodd hF hFk hk hqS hqF
    have hF2dvd : F ^ 2 ∣ n.factorization q + 1 :=
      (hF.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).2 hfq
    have hF2le : F ^ 2 ≤ n.factorization q + 1 := Nat.le_of_dvd (Nat.succ_pos _) hF2dvd
    have h2Fm1 : 2 * (F - 1) ≤ n.factorization q := by
      have hF1' : F = (F - 1) + 1 := (Nat.sub_add_cancel hF1).symm
      have hsq' : F ^ 2 = (F - 1) ^ 2 + 2 * (F - 1) + 1 := by
        conv_lhs => rw [hF1']
        ring
      omega
    have hqpow : q ^ (2 * (F - 1)) ∣ n :=
      (pow_dvd_pow q h2Fm1).trans (Nat.ordProj_dvd n q)
    have hFq : F ≠ q := by
      rintro rfl
      simp at hqF
    have hcop_pq : Nat.Coprime P.p (q ^ (2 * (F - 1))) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes P.hp_prime hqprime).2 hqp.symm)
    have hcop_Fq : Nat.Coprime (F ^ 2) (q ^ (2 * (F - 1))) :=
      Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes hF hqprime).2 hFq))
    have hdvd : P.p * F ^ 2 * q ^ (2 * (F - 1)) ∣ n :=
      (hcop_pq.mul_left hcop_Fq).mul_dvd_of_dvd_of_dvd hdvd_pF hqpow
    have hle_n : F ^ 2 * q ^ (2 * (F - 1)) ≤ n := by
      calc F ^ 2 * q ^ (2 * (F - 1))
          = 1 * (F ^ 2 * q ^ (2 * (F - 1))) := (one_mul _).symm
        _ ≤ P.p * (F ^ 2 * q ^ (2 * (F - 1))) := Nat.mul_le_mul_right _ P.hp_prime.one_le
        _ = P.p * F ^ 2 * q ^ (2 * (F - 1)) := (mul_assoc _ _ _).symm
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have hΩ : 2 * F + 1 ≤ cardFactors n := by
      have hle := cardFactors_le_of_dvd hn0 hdvd
      rw [cardFactors_mul (mul_ne_zero P.hp_prime.ne_zero (pow_ne_zero _ hF.ne_zero))
            (pow_ne_zero _ hqprime.ne_zero),
        cardFactors_mul P.hp_prime.ne_zero (pow_ne_zero _ hF.ne_zero),
        cardFactors_apply_prime P.hp_prime, cardFactors_apply_prime_pow hF,
        cardFactors_apply_prime_pow hqprime] at hle
      omega
    exact ⟨le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2F _)) hle_n, hΩ,
      fun h17 => le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h6F h17) _)) hle_n⟩
  · have hle1 : ∀ q ∈ T, f q ≤ 1 := fun q hq => by
      by_contra h
      exact hex ⟨q, hq, by omega⟩
    let T₁ := T.filter (fun q => 1 ≤ f q)
    have hsum_card : ∑ q ∈ T, f q = T₁.card := by
      calc ∑ q ∈ T, f q
          = ∑ q ∈ T, if 1 ≤ f q then f q else 0 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              split_ifs with h
              · rfl
              · omega
        _ = ∑ q ∈ T₁, f q := (Finset.sum_filter _ _).symm
        _ = ∑ _q ∈ T₁, 1 := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hqT := (Finset.mem_filter.mp hq).1
              have hge1 := (Finset.mem_filter.mp hq).2
              have hqle1 := hle1 q hqT
              omega
        _ = T₁.card := by simp
    have hcard : 1 < T₁.card := by omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨hq₁T, hfq₁⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂T, hfq₂⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨hq₁S, hq₁p, hq₁F⟩ := Finset.mem_filter.mp hq₁T
    obtain ⟨hq₂S, hq₂p, hq₂F⟩ := Finset.mem_filter.mp hq₂T
    have hq₁prime := Nat.prime_of_mem_primeFactors hq₁S
    have hq₂prime := Nat.prime_of_mem_primeFactors hq₂S
    obtain ⟨h2F₁, h6F₁⟩ := prime_ge_of_mod_one hodd hF hFk hk hq₁S hq₁F
    obtain ⟨h2F₂, h6F₂⟩ := prime_ge_of_mod_one hodd hF hFk hk hq₂S hq₂F
    have hq₁pow : q₁ ^ (F - 1) ∣ n := by
      have hdiv : F ∣ n.factorization q₁ + 1 :=
        Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hfq₁)
      have hle : F ≤ n.factorization q₁ + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdiv
      exact (pow_dvd_pow q₁ (by omega : F - 1 ≤ n.factorization q₁)).trans (Nat.ordProj_dvd n q₁)
    have hq₂pow : q₂ ^ (F - 1) ∣ n := by
      have hdiv : F ∣ n.factorization q₂ + 1 :=
        Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hfq₂)
      have hle : F ≤ n.factorization q₂ + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdiv
      exact (pow_dvd_pow q₂ (by omega : F - 1 ≤ n.factorization q₂)).trans (Nat.ordProj_dvd n q₂)
    have hFq₁ : F ≠ q₁ := by rintro rfl; simp at hq₁F
    have hFq₂ : F ≠ q₂ := by rintro rfl; simp at hq₂F
    have hcop_1 : Nat.Coprime (P.p * F ^ 2) (q₁ ^ (F - 1)) :=
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P.hp_prime hq₁prime).2 hq₁p.symm)).mul_left
        (Nat.Coprime.pow_left 2
          (Nat.Coprime.pow_right _ ((Nat.coprime_primes hF hq₁prime).2 hFq₁)))
    have hdvd1 : P.p * F ^ 2 * q₁ ^ (F - 1) ∣ n :=
      hcop_1.mul_dvd_of_dvd_of_dvd hdvd_pF hq₁pow
    have hcop_2 : Nat.Coprime (P.p * F ^ 2 * q₁ ^ (F - 1)) (q₂ ^ (F - 1)) :=
      ((Nat.Coprime.pow_right _ ((Nat.coprime_primes P.hp_prime hq₂prime).2 hq₂p.symm)).mul_left
        (Nat.Coprime.pow_left 2
          (Nat.Coprime.pow_right _ ((Nat.coprime_primes hF hq₂prime).2 hFq₂)))).mul_left
        (Nat.Coprime.pow_left _
          (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq₁prime hq₂prime).2 hne12)))
    have hdvd : P.p * F ^ 2 * q₁ ^ (F - 1) * q₂ ^ (F - 1) ∣ n :=
      hcop_2.mul_dvd_of_dvd_of_dvd hdvd1 hq₂pow
    have hprod_le : ∀ B : ℕ, B ≤ q₁ → B ≤ q₂ → F ^ 2 * B ^ (2 * (F - 1)) ≤ n := fun B hB₁ hB₂ => by
      calc F ^ 2 * B ^ (2 * (F - 1))
          = F ^ 2 * (B ^ (F - 1) * B ^ (F - 1)) := by rw [two_mul, pow_add]
        _ ≤ F ^ 2 * (q₁ ^ (F - 1) * q₂ ^ (F - 1)) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul (Nat.pow_le_pow_left hB₁ _) (Nat.pow_le_pow_left hB₂ _))
        _ = 1 * (F ^ 2 * (q₁ ^ (F - 1) * q₂ ^ (F - 1))) := (one_mul _).symm
        _ ≤ P.p * (F ^ 2 * (q₁ ^ (F - 1) * q₂ ^ (F - 1))) :=
            Nat.mul_le_mul_right _ P.hp_prime.one_le
        _ = P.p * F ^ 2 * q₁ ^ (F - 1) * q₂ ^ (F - 1) := by ring
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have hΩ : 2 * F + 1 ≤ cardFactors n := by
      have hle := cardFactors_le_of_dvd hn0 hdvd
      rw [cardFactors_mul
            (mul_ne_zero (mul_ne_zero P.hp_prime.ne_zero (pow_ne_zero _ hF.ne_zero))
              (pow_ne_zero _ hq₁prime.ne_zero))
            (pow_ne_zero _ hq₂prime.ne_zero),
        cardFactors_mul (mul_ne_zero P.hp_prime.ne_zero (pow_ne_zero _ hF.ne_zero))
          (pow_ne_zero _ hq₁prime.ne_zero),
        cardFactors_mul P.hp_prime.ne_zero (pow_ne_zero _ hF.ne_zero),
        cardFactors_apply_prime P.hp_prime, cardFactors_apply_prime_pow hF,
        cardFactors_apply_prime_pow hq₁prime, cardFactors_apply_prime_pow hq₂prime] at hle
      omega
    exact ⟨hprod_le (2 * F + 1) h2F₁ h2F₂, hΩ,
      fun h17 => hprod_le (6 * F + 1) (h6F₁ h17) (h6F₂ h17)⟩

/-- **Sharp numeric corollary (`F = 17`)**: if `17 ∣ n`, `17 ≠ p` and `p ≢ ±1 [17]`, then
`n ≥ 17² * 103 ^ 32 > 10 ^ 66` and `Ω n ≥ 35`. -/
theorem fermat_17_sharp_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hFn : 17 ∣ n)
    (hp : ¬ (P.p % 17 = 1 ∨ P.p % 17 = 16)) (hFp : 17 ≠ P.p) :
    17 ^ 2 * 103 ^ 32 ≤ n ∧ 10 ^ 66 < n ∧ 35 ≤ cardFactors n := by
  have hF : Nat.Prime 17 := by norm_num
  obtain ⟨-, hΩ, h17⟩ := fermat_size_bound_sharp (k := 4) hodd hperf P hF
    (by norm_num) (by norm_num) hFn (by simpa using hp) hFp
  have hb : 17 ^ 2 * 103 ^ 32 ≤ n := by simpa using h17 (by norm_num)
  have hnum : 10 ^ 66 < 17 ^ 2 * 103 ^ 32 := by
    calc 10 ^ 66 = 10 ^ 2 * (10 ^ 4) ^ 16 := by rw [← pow_mul, ← pow_add]
      _ < 17 ^ 2 * (10 ^ 4) ^ 16 :=
          Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
      _ ≤ 17 ^ 2 * (103 ^ 2) ^ 16 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) 16)
      _ = 17 ^ 2 * 103 ^ 32 := by rw [← pow_mul]
  exact ⟨hb, lt_of_lt_of_le hnum hb, by simpa using hΩ⟩

/-- **Sharp numeric corollary (`F = 257`)**: if `257 ∣ n`, `257 ≠ p` and `p ≢ ±1 [257]`, then
`n ≥ 257² * 1543 ^ 512 > 10 ^ 1637` (exceeding Ochem–Rao's `10 ^ 1500` by elementary means) and
`Ω n ≥ 515`. -/
theorem fermat_257_sharp_bounds {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hFn : 257 ∣ n)
    (hp : ¬ (P.p % 257 = 1 ∨ P.p % 257 = 256)) (hFp : 257 ≠ P.p) :
    257 ^ 2 * 1543 ^ 512 ≤ n ∧ 10 ^ 1637 < n ∧ 515 ≤ cardFactors n := by
  have hF : Nat.Prime 257 := by norm_num
  obtain ⟨-, hΩ, h17⟩ := fermat_size_bound_sharp (k := 8) hodd hperf P hF
    (by norm_num) (by norm_num) hFn (by simpa using hp) hFp
  have hb : 257 ^ 2 * 1543 ^ 512 ≤ n := by
    have h := h17 (by norm_num)
    have h1 : 6 * 257 + 1 = 1543 := by norm_num
    have h2 : 2 * (257 - 1) = 512 := by norm_num
    rwa [h1, h2] at h
  have hnum : 10 ^ 1637 < 257 ^ 2 * 1543 ^ 512 := by
    calc 10 ^ 1637 = 10 ^ 69 * 10 ^ 1568 := by rw [← pow_add]
      _ < (257 ^ 2 * 103 ^ 32) * 10 ^ 1568 :=
          Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) _)
      _ = 257 ^ 2 * (103 * 10 ^ 49) ^ 32 := by
          rw [mul_assoc, mul_pow, ← pow_mul]
      _ ≤ 257 ^ 2 * (1543 ^ 16) ^ 32 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) 32)
      _ = 257 ^ 2 * 1543 ^ 512 := by rw [← pow_mul]
  exact ⟨hb, lt_of_lt_of_le hnum hb, by simpa using hΩ⟩

end Strategy.Proofs
