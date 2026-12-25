module

public import Assumptions.DensityAndMersenne
public import Assumptions.Helpers
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.PrimeCounting
public import PerfectNumber.EvenPerfect
import all Assumptions.DensityAndMersenne
import all PerfectNumber.EvenPerfect
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even Perfect Numbers and Mersenne Arithmetic Structure (Pure Mathlib)

Unconditional formalization in Lean `v4.37.0` (zero `sorry`, zero custom `axiom`,
zero `native_decide`) of core structural theorems on Mersenne numbers `M_n = 2^n - 1`
and even perfect numbers:

1. Exact Mersenne GCD identity `gcd (M_m, M_n) = M_{gcd(m, n)}` and pairwise coprimality;
2. Euler–Lagrange–Fermat theorem on prime divisors `q ∣ M_p` (`p ≠ 2`);
3. `ω(M_p)` and `Ω(M_p)` bounds from the `2p k + 1` divisor congruence;
4. Infinitude of distinct prime divisors of `{M_p : p prime}`;
5. Catalan–Mersenne tower strict monotonicity and pairwise coprimality;
6. Euler's Sophie Germain dichotomy for primes `p ≥ 3` with `2p + 1` prime;
7. Gerono's perfect-power impossibility (`M_n ≠ a^k` for `n, k ≥ 2`) and `IsPrimePow`;
8. Exact Wieferich characterization of squared prime divisors of `M_p`;
9. Lenstra–Pomerance–Wagstaff heuristic → `infinite_even_perfect` and sharp `π(⌊log₂ x / 2⌋ + 1)`
   counting upper bound for even perfect numbers;
10. Lucas–Lehmer certification of the first 14 Mersenne primes and even perfect numbers (`p ≤ 607`).
-/

public section

namespace Strategy.Proofs

open Assumptions Finset

/-! ### Block 1 — Exact Mersenne GCD & Pairwise Coprimality -/

private theorem mersenne_add_ems (a b : ℕ) :
    mersenne (a + b) = 2 ^ b * mersenne a + mersenne b := by
  apply Nat.add_right_cancel (m := 1)
  calc
    mersenne (a + b) + 1 = 2 ^ (a + b) := succ_mersenne (a + b)
    _ = 2 ^ b * 2 ^ a := by rw [pow_add, mul_comm]
    _ = 2 ^ b * (mersenne a + 1) := by rw [succ_mersenne]
    _ = 2 ^ b * mersenne a + 2 ^ b := by ring
    _ = 2 ^ b * mersenne a + (mersenne b + 1) := by rw [succ_mersenne]
    _ = (2 ^ b * mersenne a + mersenne b) + 1 := by ring

private theorem mersenne_dvd_mersenne_mul_ems (m k : ℕ) :
    mersenne m ∣ mersenne (m * k) := by
  induction k with
  | zero => simp only [mul_zero, mersenne_zero, dvd_zero]
  | succ k ih =>
    rw [mul_add, mul_one, mersenne_add_ems]
    exact dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl

private theorem gcd_add_mul_right_ems (r d t : ℕ) :
    Nat.gcd (r + d * t) d = Nat.gcd d r := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
    have h1 : Nat.gcd (r + d * t) d ∣ r + d * t := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (r + d * t) d ∣ d * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) t
    exact (Nat.dvd_add_left h2).mp h1
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
    exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) t)

private theorem gcd_mersenne_mod_ems (a b : ℕ) :
    Nat.gcd (mersenne a) (mersenne b) = Nat.gcd (mersenne b) (mersenne (a % b)) := by
  obtain ⟨c, hc⟩ := mersenne_dvd_mersenne_mul_ems b (a / b)
  have ha : mersenne a = mersenne (a % b) + mersenne b * (2 ^ (a % b) * c) := by
    conv_lhs => rw [← Nat.div_add_mod a b]
    rw [mersenne_add_ems, hc]
    ring
  rw [ha]
  exact gcd_add_mul_right_ems (mersenne (a % b)) (mersenne b) (2 ^ (a % b) * c)

/-- Exact divisibility GCD identity for Mersenne numbers:
`gcd (2^m - 1, 2^n - 1) = 2^(gcd m n) - 1`. -/
theorem mersenne_gcd_eq (m n : ℕ) :
    Nat.gcd (mersenne m) (mersenne n) = mersenne (Nat.gcd m n) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [mersenne_zero, Nat.gcd_zero_right]
    · have hlt : m % n < n := Nat.mod_lt m (Nat.pos_of_ne_zero hn)
      calc
        Nat.gcd (mersenne m) (mersenne n)
            = Nat.gcd (mersenne n) (mersenne (m % n)) := gcd_mersenne_mod_ems m n
        _ = mersenne (Nat.gcd n (m % n)) := ih (m % n) hlt n
        _ = mersenne (Nat.gcd (m % n) n) := by rw [Nat.gcd_comm]
        _ = mersenne (Nat.gcd n m) := by rw [← Nat.gcd_rec]
        _ = mersenne (Nat.gcd m n) := by rw [Nat.gcd_comm]

/-- Divisibility characterization for Mersenne numbers: `M_m ∣ M_n ↔ m ∣ n`. -/
theorem mersenne_dvd_mersenne_iff {m n : ℕ} :
    mersenne m ∣ mersenne n ↔ m ∣ n := by
  constructor
  · intro hdvd
    have hgcd : Nat.gcd (mersenne m) (mersenne n) = mersenne m := Nat.gcd_eq_left hdvd
    rw [mersenne_gcd_eq] at hgcd
    have hm : Nat.gcd m n = m := strictMono_mersenne.injective hgcd
    exact hm ▸ Nat.gcd_dvd_right m n
  · rintro ⟨k, rfl⟩
    exact mersenne_dvd_mersenne_mul_ems m k

/-- Coprime exponents yield coprime Mersenne numbers. -/
theorem coprime_mersenne_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    Nat.Coprime (mersenne m) (mersenne n) := by
  unfold Nat.Coprime at h ⊢
  rw [mersenne_gcd_eq, h]
  decide

/-- Distinct prime exponents yield pairwise coprime Mersenne numbers. -/
theorem coprime_mersenne_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (mersenne p) (mersenne q) :=
  coprime_mersenne_of_coprime ((Nat.coprime_primes hp hq).mpr hne)

/-- Any prime `q` divides `M_p` for at most one prime exponent `p`. -/
theorem mersenne_prime_divisor_unique_exponent {q : ℕ} (hq : q.Prime) :
    Set.Subsingleton {p : ℕ | p.Prime ∧ q ∣ mersenne p} := by
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  have hcop : Nat.Coprime (mersenne p₁) (mersenne p₂) :=
    coprime_mersenne_primes hp₁.1 hp₂.1 hne
  have hdvd1 : q ∣ 1 := hcop ▸ Nat.dvd_gcd hp₁.2 hp₂.2
  exact hq.not_dvd_one hdvd1

/-- For every `n ≥ 1`, `2^n - 1` and `2^n + 1` are coprime. -/
theorem coprime_mersenne_two_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime (mersenne n) (2 ^ n + 1) := by
  unfold Nat.Coprime
  set d := Nat.gcd (mersenne n) (2 ^ n + 1)
  have hd1 : d ∣ mersenne n := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 2 ^ n + 1 := Nat.gcd_dvd_right _ _
  have hadd : mersenne n + 2 = 2 ^ n + 1 := by
    have h := succ_mersenne n
    omega
  rw [← hadd] at hd2
  have hd_two : d ∣ 2 := (Nat.dvd_add_right hd1).mp hd2
  have hodd : Odd (mersenne n) := mersenne_odd.mpr (by omega)
  have hnot2 : ¬ 2 ∣ mersenne n := by
    intro h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd_two
  have hd_ne0 : d ≠ 0 := by
    intro h0
    rw [h0] at hd_two
    exact absurd (zero_dvd_iff.mp hd_two) (by decide)
  have hd_ne2 : d ≠ 2 := by
    intro h2
    rw [h2] at hd1
    exact hnot2 hd1
  omega

/-! ### Block 2 — Euler–Lagrange–Fermat Divisor Theorem -/

/-- If `p` and `q` are primes with `q ∣ M_p`, then the multiplicative order of `2` mod `q` is `p`. -/
theorem orderOf_two_eq_of_dvd_mersenne_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ mersenne p) : orderOf (2 : ZMod q) = p := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hmers0 : (mersenne p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (mersenne p) q).mpr hdvd
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have hcast : ((mersenne p + 1 : ℕ) : ZMod q) = ((2 ^ p : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) (succ_mersenne p)
    push_cast at hcast
    rw [hmers0, zero_add] at hcast
    exact hcast.symm
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h21
    have h10 : (1 : ZMod q) = 0 := by
      have h := congrArg (fun x : ZMod q ↦ x - 1) h21
      simpa only [sub_self, show (2 : ZMod q) - 1 = 1 by ring] using h
    exact one_ne_zero h10
  exact orderOf_eq_prime hpow hne1

/-- **Euler–Lagrange–Fermat theorem** on prime divisors of `M_p` (`p` odd prime):
if `q` is prime and `q ∣ M_p`, then `ord_q(2) = p`, `q ≡ 1 [MOD 2p]`, `2p + 1 ≤ q`,
and `q ≡ ±1 [MOD 8]`. -/
theorem euler_lagrange_mersenne_divisor {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hdvd : q ∣ mersenne p) :
    orderOf (2 : ZMod q) = p ∧ q % (2 * p) = 1 ∧ 2 * p + 1 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  have : Fact q.Prime := ⟨hq⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hord : orderOf (2 : ZMod q) = p := orderOf_two_eq_of_dvd_mersenne_prime hp hq hdvd
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have hodd_m : Odd (mersenne p) := mersenne_odd.mpr hp.ne_zero
    exact (Nat.not_even_iff_odd.mpr hodd_m) (even_iff_two_dvd.mpr hdvd)
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hq_dvd2 : q ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
    omega
  have hp_dvd : p ∣ q - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one h2ne0
    rwa [hord] at h
  have h2_dvd : 2 ∣ q - 1 := by
    rcases hq_odd with ⟨t, rfl⟩
    exact ⟨t, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have h2p_dvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  obtain ⟨k, hk⟩ := h2p_dvd
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hq_eq : q = 2 * p * k + 1 := by omega
  have hq_ge : 2 * p + 1 ≤ q := by
    have : 2 * p * 1 ≤ 2 * p * k := Nat.mul_le_mul_left (2 * p) hk_pos
    omega
  have hq_mod : q % (2 * p) = 1 := by
    rw [hq_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have h := pow_orderOf_eq_one (2 : ZMod q)
    rwa [hord] at h
  have hsq2 : IsSquare (2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
    have h2div : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by
      rcases hp_odd with ⟨r, rfl⟩
      omega
    rw [← pow_add, h2div, pow_succ, hpow, one_mul]
  have hq_mod8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq2).mp hsq2
  exact ⟨hord, hq_mod, hq_ge, hq_mod8⟩

/-! ### Block 3 — `ω(M_p)` and `Ω(M_p)` Bounds -/

/-- For an odd prime `p`, every upper bound `M` on the prime factors of `M_p` yields
`ω(M_p) ≤ M / (2p)`. -/
theorem mersenne_prime_omega_le_div {p M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : ∀ q ∈ (mersenne p).primeFactors, q ≤ M) :
    Assumptions.omega (mersenne p) ≤ M / (2 * p) := by
  unfold Assumptions.omega
  set S := (mersenne p).primeFactors
  have hsub : S.image (fun q ↦ q / (2 * p)) ⊆ Finset.Icc 1 (M / (2 * p)) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨q, hqS, rfl⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqS
    have hqdvd : q ∣ mersenne p := Nat.dvd_of_mem_primeFactors hqS
    have hel := euler_lagrange_mersenne_divisor hp hp2 hqp hqdvd
    have hge1 : 1 ≤ q / (2 * p) := by
      have hpos : 0 < 2 * p := by have := hp.pos; omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hleM : q / (2 * p) ≤ M / (2 * p) := Nat.div_le_div_right (hM q hqS)
    exact Finset.mem_Icc.mpr ⟨hge1, hleM⟩
  have hinj : Set.InjOn (fun q ↦ q / (2 * p)) (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ hdiv
    have hel₁ := euler_lagrange_mersenne_divisor hp hp2
      (Nat.prime_of_mem_primeFactors hq₁) (Nat.dvd_of_mem_primeFactors hq₁)
    have hel₂ := euler_lagrange_mersenne_divisor hp hp2
      (Nat.prime_of_mem_primeFactors hq₂) (Nat.dvd_of_mem_primeFactors hq₂)
    have heq₁ : 2 * p * (q₁ / (2 * p)) + 1 = q₁ := by
      have h := Nat.div_add_mod q₁ (2 * p)
      rw [hel₁.2.1] at h
      exact h
    have heq₂ : 2 * p * (q₂ / (2 * p)) + 1 = q₂ := by
      have h := Nat.div_add_mod q₂ (2 * p)
      rw [hel₂.2.1] at h
      exact h
    dsimp only at hdiv
    rw [← heq₁, ← heq₂, hdiv]
  calc
    S.card = (S.image (fun q ↦ q / (2 * p))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (M / (2 * p))).card := Finset.card_le_card hsub
    _ = M / (2 * p) := by rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- For an odd prime `p`, `ω(M_p) ≤ P_max(M_p) / (2p)`. -/
theorem mersenne_prime_omega_le_maxPrime_div {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Assumptions.omega (mersenne p) ≤ (mersenne p).primeFactors.sup id / (2 * p) :=
  mersenne_prime_omega_le_div hp hp2 (fun _ hq ↦ Finset.le_sup (f := id) hq)

private theorem pow_length_le_prod_list_ems (c : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, c ≤ x) :
    c ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
  | cons a t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    have ha : c ≤ a := hl a List.mem_cons_self
    have ht : c ^ t.length ≤ t.prod := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    exact Nat.mul_le_mul ha ht

/-- For an odd prime `p`, `(2p + 1) ^ Ω(M_p) ≤ M_p`. -/
theorem bigOmega_mersenne_prime_pow_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 * p + 1) ^ (Assumptions.bigOmega (mersenne p)) ≤ mersenne p := by
  unfold Assumptions.bigOmega
  have hne0 : mersenne p ≠ 0 := mersenne_ne_zero.mpr hp.ne_zero
  calc
    (2 * p + 1) ^ (mersenne p).primeFactorsList.length
        ≤ (mersenne p).primeFactorsList.prod := by
          refine pow_length_le_prod_list_ems (2 * p + 1) (mersenne p).primeFactorsList ?_
          intro q hq
          have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
          have hqdvd : q ∣ mersenne p := Nat.dvd_of_mem_primeFactorsList hq
          exact (euler_lagrange_mersenne_divisor hp hp2 hqp hqdvd).2.2.1
    _ = mersenne p := Nat.prod_primeFactorsList hne0

/-! ### Block 4 — Infinitely Many Distinct Prime Divisors of Mersenne Numbers -/

/-- There are infinitely many distinct primes dividing some Mersenne number `M_p` (`p` prime). -/
theorem infinite_prime_divisors_of_mersenne_primes :
    {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q ∣ mersenne p}.Infinite := by
  let f : ℕ → ℕ := fun p ↦ (mersenne p).minFac
  have hsub : f '' {p : ℕ | p.Prime} ⊆
      {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q ∣ mersenne p} := by
    rintro q ⟨p, hp, rfl⟩
    have hm1 : mersenne p ≠ 1 := (one_lt_mersenne.mpr hp.one_lt).ne'
    exact ⟨Nat.minFac_prime hm1, p, hp, Nat.minFac_dvd (mersenne p)⟩
  have hinj : Set.InjOn f {p : ℕ | p.Prime} := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hm1 : mersenne p₁ ≠ 1 := (one_lt_mersenne.mpr hp₁.one_lt).ne'
    have hq : (f p₁).Prime := Nat.minFac_prime hm1
    have hd₁ : f p₁ ∣ mersenne p₁ := Nat.minFac_dvd (mersenne p₁)
    have hd₂ : f p₁ ∣ mersenne p₂ := heq ▸ Nat.minFac_dvd (mersenne p₂)
    exact mersenne_prime_divisor_unique_exponent hq ⟨hp₁, hd₁⟩ ⟨hp₂, hd₂⟩
  exact (Nat.infinite_setOfPred_prime.image hinj).mono hsub

/-! ### Block 5 — Catalan–Mersenne Tower -/

/-- Catalan–Mersenne sequence: `c_0 = 2`, `c_{n+1} = 2^{c_n} - 1`. -/
@[expose] def catalanMersenne : ℕ → ℕ
  | 0 => 2
  | n + 1 => mersenne (catalanMersenne n)

private theorem two_le_catalanMersenne_ems (n : ℕ) : 2 ≤ catalanMersenne n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change 2 ≤ mersenne (catalanMersenne n)
    have h3 : mersenne 2 ≤ mersenne (catalanMersenne n) := mersenne_le_mersenne.mpr ih
    have hm2 : mersenne 2 = 3 := by decide
    omega

private theorem lt_mersenne_of_two_le_ems {m : ℕ} (hm : 2 ≤ m) : m < mersenne m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [mersenne_succ]
    omega

/-- The Catalan–Mersenne sequence is strictly increasing. -/
theorem catalanMersenne_strictMono : StrictMono catalanMersenne :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_mersenne_of_two_le_ems (two_le_catalanMersenne_ems n)

private theorem catalanMersenne_coprime_of_lt_ems {m n : ℕ} (h : m < n) :
    Nat.Coprime (catalanMersenne m) (catalanMersenne n) := by
  induction m generalizing n with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change Nat.Coprime 2 (mersenne (catalanMersenne k))
    have hpos : catalanMersenne k ≠ 0 := by
      have := two_le_catalanMersenne_ems k
      omega
    exact (mersenne_odd.mpr hpos).coprime_two_left
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact coprime_mersenne_of_coprime (ih (by omega))

/-- Terms of the Catalan–Mersenne sequence are pairwise coprime. -/
theorem catalanMersenne_pairwise_coprime {m n : ℕ} (hne : m ≠ n) :
    Nat.Coprime (catalanMersenne m) (catalanMersenne n) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact catalanMersenne_coprime_of_lt_ems h
  · exact (catalanMersenne_coprime_of_lt_ems h).symm

/-! ### Block 6 — Euler's Sophie Germain Dichotomy -/

private theorem two_mul_add_one_lt_mersenne_ems {p : ℕ} (hp : 4 ≤ p) :
    2 * p + 1 < mersenne p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [mersenne_succ]
    omega

/-- **Euler's Sophie Germain dichotomy**: for a prime `p ≥ 3` such that `q = 2p + 1` is prime:
- if `p ≡ 3 [MOD 4]`, then `q ∣ M_p`, `ord_q(2) = p`, and for `p > 3`, `M_p` is composite;
- if `p ≡ 1 [MOD 4]`, then `q ∣ 2^p + 1`, `q ∤ M_p`, and `ord_q(2) = 2p`. -/
theorem sophie_germain_mersenne_dichotomy {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : (2 * p + 1).Prime) :
    (p % 4 = 3 → (2 * p + 1) ∣ mersenne p ∧ orderOf (2 : ZMod (2 * p + 1)) = p ∧
      (3 < p → ¬ (mersenne p).Prime)) ∧
    (p % 4 = 1 → (2 * p + 1) ∣ 2 ^ p + 1 ∧ ¬ (2 * p + 1) ∣ mersenne p ∧
      orderOf (2 : ZMod (2 * p + 1)) = 2 * p) := by
  have : Fact (2 * p + 1).Prime := ⟨hq⟩
  have hq2 : 2 * p + 1 ≠ 2 := by omega
  have h2ne0 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h0
    have hdvd2 : (2 * p + 1) ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).mp (by simpa only [Nat.cast_ofNat] using h0)
    have hle : 2 * p + 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  constructor
  · intro hp4
    have hq8 : (2 * p + 1) % 8 = 7 := by omega
    have hsq2 : IsSquare (2 : ZMod (2 * p + 1)) :=
      (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr hq8)
    rcases hsq2 with ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha
      exact h2ne0 ha
    have hpow : (2 : ZMod (2 * p + 1)) ^ p = 1 := by
      calc
        (2 : ZMod (2 * p + 1)) ^ p = (a * a) ^ p := by rw [ha]
        _ = (a ^ 2) ^ p := by rw [sq]
        _ = a ^ (2 * p) := by rw [← pow_mul]
        _ = a ^ ((2 * p + 1) - 1) := by congr 1
        _ = 1 := ZMod.pow_card_sub_one_eq_one ha0
    have hdvd : (2 * p + 1) ∣ mersenne p := by
      apply (ZMod.natCast_eq_zero_iff (mersenne p) (2 * p + 1)).mp
      have hcast : ((mersenne p + 1 : ℕ) : ZMod (2 * p + 1)) =
          ((2 ^ p : ℕ) : ZMod (2 * p + 1)) :=
        congrArg (Nat.cast : ℕ → ZMod (2 * p + 1)) (succ_mersenne p)
      push_cast at hcast
      rw [hpow] at hcast
      exact add_right_cancel (b := (1 : ZMod (2 * p + 1))) (by simpa only [zero_add] using hcast)
    have hord : orderOf (2 : ZMod (2 * p + 1)) = p :=
      orderOf_two_eq_of_dvd_mersenne_prime hp hq hdvd
    have hcomp : 3 < p → ¬ (mersenne p).Prime := by
      intro h3lt hmp
      have hlt : 2 * p + 1 < mersenne p := two_mul_add_one_lt_mersenne_ems (by omega)
      rcases hmp.eq_one_or_self_of_dvd (2 * p + 1) hdvd with h1 | hself
      · omega
      · omega
    exact ⟨hdvd, hord, hcomp⟩
  · intro hp4
    have hq8 : (2 * p + 1) % 8 = 3 := by omega
    have hnsq2 : ¬ IsSquare (2 : ZMod (2 * p + 1)) := by
      rw [ZMod.exists_sq_eq_two_iff hq2]
      omega
    have hsq_pow : ((2 : ZMod (2 * p + 1)) ^ p) ^ 2 = 1 := by
      calc
        ((2 : ZMod (2 * p + 1)) ^ p) ^ 2 = (2 : ZMod (2 * p + 1)) ^ (p * 2) := by rw [← pow_mul]
        _ = (2 : ZMod (2 * p + 1)) ^ ((2 * p + 1) - 1) := by congr 1; omega
        _ = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
    have hpow_ne1 : (2 : ZMod (2 * p + 1)) ^ p ≠ 1 := by
      intro h1
      apply hnsq2
      refine ⟨(2 : ZMod (2 * p + 1)) ^ ((p + 1) / 2), ?_⟩
      have h2div : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by omega
      rw [← pow_add, h2div, pow_succ, h1, one_mul]
    have hpow_neg1 : (2 : ZMod (2 * p + 1)) ^ p = -1 := by
      rcases sq_eq_one_iff.mp hsq_pow with h1 | hm1
      · exact absurd h1 hpow_ne1
      · exact hm1
    have hdvd_add : (2 * p + 1) ∣ 2 ^ p + 1 := by
      apply (ZMod.natCast_eq_zero_iff (2 ^ p + 1) (2 * p + 1)).mp
      push_cast
      rw [hpow_neg1]
      ring
    have hndvd_mers : ¬ (2 * p + 1) ∣ mersenne p := by
      intro hm
      have hcop := coprime_mersenne_two_pow_add_one (by omega : 1 ≤ p)
      have hd1 : (2 * p + 1) ∣ Nat.gcd (mersenne p) (2 ^ p + 1) := Nat.dvd_gcd hm hdvd_add
      rw [hcop.gcd_eq_one] at hd1
      exact hq.not_dvd_one hd1
    have hord : orderOf (2 : ZMod (2 * p + 1)) = 2 * p := by
      set d := orderOf (2 : ZMod (2 * p + 1))
      have hd_dvd : d ∣ 2 * p := by
        simpa only [Nat.add_sub_cancel] using ZMod.orderOf_dvd_card_sub_one h2ne0
      have hd_ndvd_p : ¬ d ∣ p := by
        intro hdp
        have h1 : (2 : ZMod (2 * p + 1)) ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hdp
        exact hpow_ne1 h1
      have hd_ndvd_2 : ¬ d ∣ 2 := by
        intro hd2
        have h1 : (2 : ZMod (2 * p + 1)) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
        have h30 : ((3 : ℕ) : ZMod (2 * p + 1)) = 0 := by
          have hsub : (2 : ZMod (2 * p + 1)) ^ 2 - 1 = 0 := sub_eq_zero.mpr h1
          have h3eq : ((3 : ℕ) : ZMod (2 * p + 1)) = (2 : ZMod (2 * p + 1)) ^ 2 - 1 := by
            norm_num
          rw [h3eq, hsub]
        have hq3 : (2 * p + 1) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 (2 * p + 1)).mp h30
        have hle : 2 * p + 1 ≤ 3 := Nat.le_of_dvd (by decide) hq3
        omega
      have h2_dvd_d : 2 ∣ d := by
        by_contra h2nd
        have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm
        exact hd_ndvd_p (hcop.dvd_of_dvd_mul_left hd_dvd)
      obtain ⟨k, hk⟩ := h2_dvd_d
      have hkp : k ∣ p := by
        rw [hk] at hd_dvd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd_dvd
      rcases hp.eq_one_or_self_of_dvd k hkp with rfl | rfl
      · exfalso
        exact hd_ndvd_2 (by rw [hk, mul_one])
      · exact hk
    exact ⟨hdvd_add, hndvd_mers, hord⟩

/-! ### Block 7 — Gerono's Perfect-Power Impossibility (1870) -/

private theorem odd_pow_add_one_factor_ems (a m : ℕ) (ha : 1 ≤ a) :
    (a + 1) * (1 + (a - 1) * ∑ i ∈ Finset.range m, a ^ (2 * i + 1)) = a ^ (2 * m + 1) + 1 := by
  have hsq : (a + 1) * (a - 1) + 1 = a ^ 2 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
    simp only [Nat.add_sub_cancel]
    ring
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, mul_one, zero_add, pow_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add (a - 1), ← add_assoc, mul_add (a + 1), ih]
    calc
      a ^ (2 * m + 1) + 1 + (a + 1) * ((a - 1) * a ^ (2 * m + 1))
          = ((a + 1) * (a - 1) + 1) * a ^ (2 * m + 1) + 1 := by ring
      _ = a ^ 2 * a ^ (2 * m + 1) + 1 := by rw [hsq]
      _ = a ^ (2 * (m + 1) + 1) + 1 := by
          rw [← pow_add]
          congr 2
          omega

/-- **Gerono's theorem (1870)**: no Mersenne number `M_n = 2^n - 1` (`n ≥ 2`) is a nontrivial
perfect power `a^k` (`k ≥ 2`). -/
theorem mersenne_not_perfect_power {n a k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    mersenne n ≠ a ^ k := by
  intro h
  have hm3 : 3 ≤ mersenne n := by
    have h2 : mersenne 2 ≤ mersenne n := mersenne_le_mersenne.mpr hn
    have hm2 : mersenne 2 = 3 := by decide
    omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha_le1 : a = 0 ∨ a = 1 := by omega
    rcases ha_le1 with rfl | rfl
    · rw [zero_pow (by omega : k ≠ 0)] at h
      omega
    · rw [one_pow] at h
      omega
  have ha_odd : Odd a := by
    have hm_odd : Odd (mersenne n) := mersenne_odd.mpr (by omega)
    rcases Nat.even_or_odd a with ha_ev | ha_od
    · exfalso
      have hpow_ev : Even (a ^ k) := ha_ev.pow_of_ne_zero (by omega)
      rw [← h] at hpow_ev
      exact (Nat.not_even_iff_odd.mpr hm_odd) hpow_ev
    · exact ha_od
  have ha3 : 3 ≤ a := by
    rcases ha_odd with ⟨t, rfl⟩
    omega
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow_sq : a ^ (m + m) = (a ^ m) ^ 2 := by
      rw [pow_add, sq]
    have ham_odd : Odd (a ^ m) := ha_odd.pow
    rcases ham_odd with ⟨t, ht⟩
    have hmod4 : mersenne n % 4 = 1 := by
      rw [h, hpow_sq, ht]
      have h4 : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
      rw [h4, Nat.mul_add_mod]
    have hm4 : mersenne n % 4 = 3 := mersenne_mod_four hn
    omega
  · have hm1 : 1 ≤ m := by omega
    set F := 1 + (a - 1) * ∑ i ∈ Finset.range m, a ^ (2 * i + 1)
    have hfac : (a + 1) * F = 2 ^ n := by
      calc
        (a + 1) * F = a ^ (2 * m + 1) + 1 := odd_pow_add_one_factor_ems a m (by omega)
        _ = mersenne n + 1 := by rw [← h]
        _ = 2 ^ n := succ_mersenne n
    have hF_dvd : F ∣ 2 ^ n := ⟨a + 1, by rw [mul_comm, hfac]⟩
    have hF_odd : Odd F := by
      rcases ha_odd with ⟨t, ht⟩
      refine ⟨t * ∑ i ∈ Finset.range m, a ^ (2 * i + 1), ?_⟩
      change 1 + (a - 1) * ∑ i ∈ Finset.range m, a ^ (2 * i + 1) =
        2 * (t * ∑ i ∈ Finset.range m, a ^ (2 * i + 1)) + 1
      have ha_sub : a - 1 = 2 * t := by omega
      rw [ha_sub]
      ring
    have hF_gt1 : 1 < F := by
      have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hsum_ge : a ≤ ∑ i ∈ Finset.range m, a ^ (2 * i + 1) := by
        have h0 := Finset.single_le_sum (f := fun i ↦ a ^ (2 * i + 1)) (fun _ _ ↦ Nat.zero_le _) h0mem
        rwa [mul_zero, zero_add, pow_one] at h0
      have hmul_ge : 2 * 3 ≤ (a - 1) * ∑ i ∈ Finset.range m, a ^ (2 * i + 1) :=
        Nat.mul_le_mul (by omega) (le_trans ha3 hsum_ge)
      change 1 < 1 + (a - 1) * ∑ i ∈ Finset.range m, a ^ (2 * i + 1)
      omega
    obtain ⟨j, _, hFj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hF_dvd
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [pow_zero] at hFj
      omega
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have h2_dvd_F : 2 ∣ F := by
        rw [hFj, pow_succ']
        exact dvd_mul_right 2 _
      exact (Nat.not_even_iff_odd.mpr hF_odd) (even_iff_two_dvd.mpr h2_dvd_F)

/-- For `n ≥ 2`, `M_n` is a prime power if and only if `M_n` is prime. -/
theorem isPrimePow_mersenne_iff {n : ℕ} (hn : 2 ≤ n) :
    IsPrimePow (mersenne n) ↔ (mersenne n).Prime := by
  constructor
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk_pos, hpk⟩
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [pow_one] at hpk
      rwa [← hpk]
    · exact absurd hpk.symm (mersenne_not_perfect_power hn (by omega))
  · exact Nat.Prime.isPrimePow

/-! ### Block 8 — Exact Wieferich Characterization of Squared Divisors of `M_p` -/

private theorem zmod_one_add_mul_pow_ems (q k m : ℕ) :
    (1 + (k : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) ^ m =
      1 + (m : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
  have hq2_zero : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
    have h : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := ZMod.natCast_self (q ^ 2)
    simpa only [sq, Nat.cast_mul] using h
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
  | succ m ih =>
    rw [pow_succ _ m, ih]
    push_cast
    calc
      (1 + (m : ZMod (q ^ 2)) * k * q) * (1 + k * q)
          = 1 + ((m : ZMod (q ^ 2)) + 1) * k * q +
              (m : ZMod (q ^ 2)) * k ^ 2 * ((q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) := by ring
      _ = 1 + ((m : ZMod (q ^ 2)) + 1) * k * q := by rw [hq2_zero, mul_zero, add_zero]

private theorem mod_eq_one_iff_zmod_eq_one_ems {a b : ℕ} (hb : 1 < b) :
    a % b = 1 ↔ (a : ZMod b) = 1 := by
  rw [show (1 : ZMod b) = ((1 : ℕ) : ZMod b) by simp only [Nat.cast_one],
    ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hb]

/-- If a prime `q ∤ n` satisfies `q^2 ∣ M_n` (`n ≥ 1`), then `q` is a base-2 Wieferich prime:
`2^(q - 1) ≡ 1 [MOD q^2]`. -/
theorem wieferich_of_sq_dvd_mersenne {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hndvd : ¬ q ∣ n) (hsq : q ^ 2 ∣ mersenne n) :
    2 ^ (q - 1) % q ^ 2 = 1 := by
  have hq2_gt1 : 1 < q ^ 2 := by
    have := hq.two_le
    nlinarith
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    have h2dvd : 2 ∣ mersenne n := dvd_trans (by decide : 2 ∣ 2 ^ 2) hsq
    have hodd : Odd (mersenne n) := mersenne_odd.mpr (Nat.ne_of_gt hn)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
  have hcop2 : Nat.Coprime 2 (q ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr hq_ne2.symm).pow_right 2
  have hphi : Nat.totient (q ^ 2) = q * (q - 1) := by
    simpa only [pow_one] using Nat.totient_prime_pow_succ hq 1
  have hpow_phi : (2 : ZMod (q ^ 2)) ^ (q * (q - 1)) = 1 := by
    have hmod : 2 ^ (q * (q - 1)) ≡ 1 [MOD q ^ 2] := by
      rw [← hphi]
      exact Nat.ModEq.pow_totient hcop2
    have hcast : ((2 ^ (q * (q - 1)) : ℕ) : ZMod (q ^ 2)) = ((1 : ℕ) : ZMod (q ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
  have hpow_n : (2 : ZMod (q ^ 2)) ^ n = 1 := by
    have hm0 : (mersenne n : ZMod (q ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff (mersenne n) (q ^ 2)).mpr hsq
    have hcast : ((mersenne n + 1 : ℕ) : ZMod (q ^ 2)) = ((2 ^ n : ℕ) : ZMod (q ^ 2)) :=
      congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (succ_mersenne n)
    push_cast at hcast
    rw [hm0, zero_add] at hcast
    exact hcast.symm
  set d := orderOf (2 : ZMod (q ^ 2))
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hpow_n
  have hd_dvd_phi : d ∣ q * (q - 1) := orderOf_dvd_of_pow_eq_one hpow_phi
  have hndvd_d : ¬ q ∣ d := fun hqd ↦ hndvd (dvd_trans hqd hd_dvd_n)
  have hcop_dq : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hndvd_d).symm
  have hd_dvd_q1 : d ∣ q - 1 := hcop_dq.dvd_of_dvd_mul_left hd_dvd_phi
  have hpow_q1 : (2 : ZMod (q ^ 2)) ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_dvd_q1
  rw [mod_eq_one_iff_zmod_eq_one_ems hq2_gt1]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpow_q1

/-- Exact Wieferich characterization for prime divisors `q ∣ M_p` (`p` prime):
`q^2 ∣ M_p ↔ 2^(q - 1) ≡ 1 [MOD q^2]`. -/
theorem sq_dvd_mersenne_prime_iff_wieferich {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ mersenne p) :
    q ^ 2 ∣ mersenne p ↔ 2 ^ (q - 1) % q ^ 2 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    have hodd : Odd (mersenne p) := mersenne_odd.mpr hp.ne_zero
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hq_dvd2 : q ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
    omega
  have hord : orderOf (2 : ZMod q) = p := orderOf_two_eq_of_dvd_mersenne_prime hp hq hdvd
  have hp_dvd_q1 : p ∣ q - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one h2ne0
    rwa [hord] at h
  have hq_ndvd_p : ¬ q ∣ p := by
    intro hqp
    have hle1 : q ≤ p := Nat.le_of_dvd hp.pos hqp
    have hle2 : p ≤ q - 1 := Nat.le_of_dvd (by omega) hp_dvd_q1
    omega
  constructor
  · exact wieferich_of_sq_dvd_mersenne hp.one_le hq hq_ndvd_p
  · intro hw
    have hq2_gt1 : 1 < q ^ 2 := by nlinarith
    obtain ⟨m, hm⟩ := hp_dvd_q1
    obtain ⟨k, hk⟩ := hdvd
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    have hm_lt_q : m < q := by
      have h1 : 1 * m ≤ p * m := Nat.mul_le_mul_right m hp.one_le
      omega
    have hq_ndvd_m : ¬ q ∣ m := fun hqm ↦ by
      have := Nat.le_of_dvd hm_pos hqm
      omega
    have h2p_eq : 2 ^ p = 1 + k * q := by
      have h := succ_mersenne p
      rw [hk] at h
      rw [← h, mul_comm, add_comm]
    have h2p_zmod : (2 : ZMod (q ^ 2)) ^ p =
        1 + (k : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) h2p_eq
      push_cast at hcast
      exact hcast
    have h2q1_zmod : (2 : ZMod (q ^ 2)) ^ (q - 1) = 1 := by
      have h := (mod_eq_one_iff_zmod_eq_one_ems hq2_gt1).mp hw
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have heq_zmod :
        (1 : ZMod (q ^ 2)) + (m : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 1 := by
      calc
        (1 : ZMod (q ^ 2)) + (m : ZMod (q ^ 2)) * k * q
            = (1 + (k : ZMod (q ^ 2)) * q) ^ m := (zmod_one_add_mul_pow_ems q k m).symm
        _ = ((2 : ZMod (q ^ 2)) ^ p) ^ m := by rw [← h2p_zmod]
        _ = (2 : ZMod (q ^ 2)) ^ (p * m) := by rw [← pow_mul]
        _ = (2 : ZMod (q ^ 2)) ^ (q - 1) := by rw [← hm]
        _ = 1 := h2q1_zmod
    have hmkq_zero : ((m * k * q : ℕ) : ZMod (q ^ 2)) = 0 := by
      have h0 : (m : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 :=
        add_left_cancel (a := (1 : ZMod (q ^ 2))) (by simpa only [add_zero] using heq_zmod)
      simpa only [Nat.cast_mul] using h0
    have hq2_dvd_mkq : q ^ 2 ∣ m * k * q :=
      (ZMod.natCast_eq_zero_iff (m * k * q) (q ^ 2)).mp hmkq_zero
    have hq_dvd_mk : q ∣ m * k := by
      rw [sq] at hq2_dvd_mkq
      exact (Nat.mul_dvd_mul_iff_right hq.pos).mp hq2_dvd_mkq
    have hq_dvd_k : q ∣ k := (hq.dvd_mul.mp hq_dvd_mk).resolve_left hq_ndvd_m
    obtain ⟨r, rfl⟩ := hq_dvd_k
    exact ⟨r, by rw [hk]; ring⟩

/-- For prime `p`, `M_p` is squarefree if and only if it has no base-2 Wieferich prime divisor. -/
theorem squarefree_mersenne_prime_iff_no_wieferich_divisor {p : ℕ} (hp : p.Prime) :
    Squarefree (mersenne p) ↔
      ∀ q : ℕ, q.Prime → q ∣ mersenne p → 2 ^ (q - 1) % q ^ 2 ≠ 1 := by
  constructor
  · intro hsf q hq hdvd hw
    have hsq : q ^ 2 ∣ mersenne p := (sq_dvd_mersenne_prime_iff_wieferich hp hq hdvd).mpr hw
    have hu : IsUnit q := hsf q (by simpa only [sq] using hsq)
    exact hq.ne_one (Nat.isUnit_iff.mp hu)
  · intro hno d hd
    by_contra hnu
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hnu (by rw [h1]; exact isUnit_one)
    have hq : d.minFac.Prime := Nat.minFac_prime hd_ne1
    have hqd : d.minFac ∣ d := Nat.minFac_dvd d
    have hsq : d.minFac ^ 2 ∣ mersenne p := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hqd hqd) hd
    have hqm : d.minFac ∣ mersenne p := dvd_trans (by rw [sq]; exact dvd_mul_right _ _) hsq
    have hw : 2 ^ (d.minFac - 1) % d.minFac ^ 2 = 1 :=
      (sq_dvd_mersenne_prime_iff_wieferich hp hq hqm).mp hsq
    exact hno d.minFac hq hqm hw

/-- Infinitely many non-squarefree `M_p` (`p` prime) would imply infinitely many
base-2 Wieferich primes. -/
theorem mersenne_non_squarefree_inf_imp_wieferich_inf :
    {p : ℕ | p.Prime ∧ ¬ Squarefree (mersenne p)}.Infinite →
      {q : ℕ | q.Prime ∧ 2 ^ (q - 1) % q ^ 2 = 1}.Infinite := by
  intro hinf
  have hex : ∀ p ∈ {p : ℕ | p.Prime ∧ ¬ Squarefree (mersenne p)},
      ∃ q : ℕ, q.Prime ∧ q ∣ mersenne p ∧ 2 ^ (q - 1) % q ^ 2 = 1 := by
    rintro p ⟨hp, hnsf⟩
    by_contra hnone
    push Not at hnone
    exact hnsf ((squarefree_mersenne_prime_iff_no_wieferich_divisor hp).mpr hnone)
  classical
  let f : ℕ → ℕ := fun p ↦
    if h : p ∈ {p : ℕ | p.Prime ∧ ¬ Squarefree (mersenne p)} then
      Classical.choose (hex p h)
    else 0
  have hf_spec : ∀ p (h : p ∈ {p : ℕ | p.Prime ∧ ¬ Squarefree (mersenne p)}),
      (f p).Prime ∧ f p ∣ mersenne p ∧ 2 ^ (f p - 1) % (f p) ^ 2 = 1 := by
    intro p h
    have hf_eq : f p = Classical.choose (hex p h) := by simp only [f, h, ↓reduceDIte]
    rw [hf_eq]
    exact Classical.choose_spec (hex p h)
  have hsub : f '' {p : ℕ | p.Prime ∧ ¬ Squarefree (mersenne p)} ⊆
      {q : ℕ | q.Prime ∧ 2 ^ (q - 1) % q ^ 2 = 1} := by
    rintro q ⟨p, hp, rfl⟩
    have hsp := hf_spec p hp
    exact ⟨hsp.1, hsp.2.2⟩
  have hinj : Set.InjOn f {p : ℕ | p.Prime ∧ ¬ Squarefree (mersenne p)} := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hsp₁ := hf_spec p₁ hp₁
    have hsp₂ := hf_spec p₂ hp₂
    have hd₂ : f p₁ ∣ mersenne p₂ := heq ▸ hsp₂.2.1
    exact mersenne_prime_divisor_unique_exponent hsp₁.1 ⟨hp₁.1, hsp₁.2.1⟩ ⟨hp₂.1, hd₂⟩
  exact (hinf.image hinj).mono hsub

/-! ### Block 9 — Wagstaff Conjecture → `infinite_even_perfect` & Sharp Counting Upper Bound -/

/-- The Lenstra–Pomerance–Wagstaff heuristic conjecture implies the infinitude of
even perfect numbers. -/
theorem wagstaff_conjecture_imp_infinite_even_perfect (γ : ℝ)
    (hW : Assumptions.WagstaffMersenneConjectureStmt γ) :
    {n : ℕ | Even n ∧ Nat.Perfect n}.Infinite := by
  rw [PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes]
  by_contra hnotinf
  have hfin : {p : ℕ | Nat.Prime (mersenne p)}.Finite := Set.not_infinite.mp hnotinf
  set K := hfin.toFinset.card
  have hcount_le : ∀ x : ℕ, Assumptions.mersennePrimeExponentCount x ≤ K := by
    intro x
    unfold Assumptions.mersennePrimeExponentCount
    refine Finset.card_le_card ?_
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hfin.mem_toFinset.mpr hp.2.2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := Real.exp γ / Real.log 2
  have hc_pos : 0 < c := div_pos (Real.exp_pos γ) hlog2_pos
  have hev : ∀ᶠ x : ℕ in Filter.atTop,
      (1 / 2 : ℝ) < (Assumptions.mersennePrimeExponentCount x : ℝ) / (c * Real.log x) :=
    hW.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  set x : ℕ := max X₁ (max 2 (Nat.ceil (Real.exp (2 * ((K : ℝ) + 1) / c))))
  have hx_ge_X₁ : X₁ ≤ x := le_max_left _ _
  have hx_ge_2 : 2 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx_ge_exp : Real.exp (2 * ((K : ℝ) + 1) / c) ≤ (x : ℝ) := by
    calc
      Real.exp (2 * ((K : ℝ) + 1) / c)
          ≤ (Nat.ceil (Real.exp (2 * ((K : ℝ) + 1) / c)) : ℝ) := Nat.le_ceil _
      _ ≤ (x : ℝ) :=
          Nat.cast_le.mpr (le_trans (le_max_right 2 _) (le_max_right X₁ _))
  have hx_gt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
  have hclog_pos : 0 < c * Real.log (x : ℝ) := mul_pos hc_pos hlogx_pos
  have hlogx_ge : 2 * ((K : ℝ) + 1) / c ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rwa [Real.log_exp] at h
  have hclog_ge : 2 * ((K : ℝ) + 1) ≤ c * Real.log (x : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogx_ge hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at h
  have hratio : (1 / 2 : ℝ) <
      (Assumptions.mersennePrimeExponentCount x : ℝ) / (c * Real.log (x : ℝ)) :=
    hX₁ x hx_ge_X₁
  have hcount_gt : c * Real.log (x : ℝ) < 2 * (Assumptions.mersennePrimeExponentCount x : ℝ) := by
    have h := (lt_div_iff₀ hclog_pos).mp hratio
    linarith
  have hcount_le_R : (Assumptions.mersennePrimeExponentCount x : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hcount_le x
  linarith

/-- Counting function of even perfect numbers `≤ x`. -/
@[expose] noncomputable def evenPerfectCount (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun n ↦ Even n ∧ Nat.Perfect n).card

/-- Sharp unconditional counting upper bound for even perfect numbers:
`evenPerfectCount x ≤ π(⌊log₂ x / 2⌋ + 1)`. -/
theorem evenPerfectCount_le_primeCounting_log (x : ℕ) :
    evenPerfectCount x ≤ Nat.primeCounting (Nat.log 2 x / 2 + 1) := by
  unfold evenPerfectCount
  set S := (Finset.Icc 1 x).filter fun n ↦ Even n ∧ Nat.Perfect n
  set T := Nat.primesLE (Nat.log 2 x / 2 + 1)
  have hsub : S ⊆ T.image PerfectNumber.evenPerfectOfExponent := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnx⟩, hev, hperf⟩
    obtain ⟨k, hpr, rfl⟩ := PerfectNumber.eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
    refine Finset.mem_image.mpr ⟨k + 1, ?_, ?_⟩
    · rw [Nat.mem_primesLE]
      have hp : (k + 1).Prime := Nat.Prime.of_mersenne hpr
      have h2k_le_m : 2 ^ k ≤ mersenne (k + 1) := by
        have hsucc := succ_mersenne (k + 1)
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        omega
      have hpow_le_x : 2 ^ (2 * k) ≤ x := by
        calc
          2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
          _ ≤ 2 ^ k * mersenne (k + 1) := Nat.mul_le_mul_left (2 ^ k) h2k_le_m
          _ ≤ x := hnx
      have h2k_le_log : 2 * k ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hpow_le_x
      exact ⟨by omega, hp⟩
    · unfold PerfectNumber.evenPerfectOfExponent
      rw [Nat.add_sub_cancel]
  calc
    S.card ≤ (T.image PerfectNumber.evenPerfectOfExponent).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = Nat.primeCounting (Nat.log 2 x / 2 + 1) := Nat.primesLE_card_eq_primeCounting _

/-! ### Block 10 — 14 Certified Mersenne Primes & Even Perfect Numbers (`p ≤ 607`) -/

/-- If `M_p` is prime, then `evenPerfectOfExponent p = 2^(p - 1) * M_p` is perfect. -/
theorem perfect_evenPerfectOfExponent_of_prime {p : ℕ} (hpr : (mersenne p).Prime) :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent p) := by
  have hp1 : 1 ≤ p := (Nat.Prime.of_mersenne hpr).one_le
  unfold PerfectNumber.evenPerfectOfExponent
  have hpr' : (mersenne ((p - 1) + 1)).Prime := by rwa [Nat.sub_add_cancel hp1]
  have h := PerfectNumber.perfect_two_pow_mul_mersenne_of_prime (p - 1) hpr'
  rwa [Nat.sub_add_cancel hp1] at h

/-- 1st Mersenne prime: `M_2 = 3`. -/
theorem mersenne_prime_2 : (mersenne 2).Prime := by decide

/-- 2nd Mersenne prime: `M_3 = 7`. -/
theorem mersenne_prime_3 : (mersenne 3).Prime :=
  lucas_lehmer_sufficiency 3 (by norm_num) (by norm_num)

/-- 3rd Mersenne prime: `M_5 = 31`. -/
theorem mersenne_prime_5 : (mersenne 5).Prime :=
  lucas_lehmer_sufficiency 5 (by norm_num) (by norm_num)

/-- 4th Mersenne prime: `M_7 = 127`. -/
theorem mersenne_prime_7 : (mersenne 7).Prime :=
  lucas_lehmer_sufficiency 7 (by norm_num) (by norm_num)

/-- 5th Mersenne prime: `M_13 = 8191`. -/
theorem mersenne_prime_13 : (mersenne 13).Prime :=
  lucas_lehmer_sufficiency 13 (by norm_num) (by norm_num)

/-- 6th Mersenne prime: `M_17 = 131071`. -/
theorem mersenne_prime_17 : (mersenne 17).Prime :=
  lucas_lehmer_sufficiency 17 (by norm_num) (by norm_num)

/-- 7th Mersenne prime: `M_19 = 524287`. -/
theorem mersenne_prime_19 : (mersenne 19).Prime :=
  lucas_lehmer_sufficiency 19 (by norm_num) (by norm_num)

/-- 8th Mersenne prime: `M_31 = 2147483647` (Euler, 1772). -/
theorem mersenne_prime_31 : (mersenne 31).Prime :=
  lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)

/-- 9th Mersenne prime: `M_61` (Pervushin, 1883). -/
theorem mersenne_prime_61 : (mersenne 61).Prime :=
  lucas_lehmer_sufficiency 61 (by norm_num) (by norm_num)

/-- 10th Mersenne prime: `M_89` (Powers, 1911). -/
theorem mersenne_prime_89 : (mersenne 89).Prime :=
  lucas_lehmer_sufficiency 89 (by norm_num) (by norm_num)

/-- 11th Mersenne prime: `M_107` (Powers, 1914). -/
theorem mersenne_prime_107 : (mersenne 107).Prime :=
  lucas_lehmer_sufficiency 107 (by norm_num) (by norm_num)

/-- 12th Mersenne prime: `M_127` (Lucas, 1876). -/
theorem mersenne_prime_127 : (mersenne 127).Prime :=
  lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)

/-- 13th Mersenne prime: `M_521` (Robinson, 1952). -/
theorem mersenne_prime_521 : (mersenne 521).Prime :=
  lucas_lehmer_sufficiency 521 (by norm_num) (by norm_num)

/-- 14th Mersenne prime: `M_607` (Robinson, 1952). -/
theorem mersenne_prime_607 : (mersenne 607).Prime :=
  lucas_lehmer_sufficiency 607 (by norm_num) (by norm_num)

/-- 6th even perfect number: `2^16 * (2^17 - 1)`. -/
theorem perfect_evenPerfectOfExponent_17 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 17) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_17

/-- 7th even perfect number: `2^18 * (2^19 - 1)`. -/
theorem perfect_evenPerfectOfExponent_19 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 19) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_19

/-- 8th even perfect number: `2^30 * (2^31 - 1)`. -/
theorem perfect_evenPerfectOfExponent_31 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 31) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_31

/-- 9th even perfect number: `2^60 * (2^61 - 1)`. -/
theorem perfect_evenPerfectOfExponent_61 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 61) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_61

/-- 10th even perfect number: `2^88 * (2^89 - 1)`. -/
theorem perfect_evenPerfectOfExponent_89 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 89) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_89

/-- 11th even perfect number: `2^106 * (2^107 - 1)`. -/
theorem perfect_evenPerfectOfExponent_107 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 107) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_107

/-- 12th even perfect number: `2^126 * (2^127 - 1)`. -/
theorem perfect_evenPerfectOfExponent_127 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 127) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_127

/-- 13th even perfect number: `2^520 * (2^521 - 1)`. -/
theorem perfect_evenPerfectOfExponent_521 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 521) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_521

/-- 14th even perfect number: `2^606 * (2^607 - 1)`. -/
theorem perfect_evenPerfectOfExponent_607 :
    Nat.Perfect (PerfectNumber.evenPerfectOfExponent 607) :=
  perfect_evenPerfectOfExponent_of_prime mersenne_prime_607

/-- Lower bound certifying at least 12 Mersenne prime exponents `≤ 127`. -/
theorem twelve_le_mersennePrimeExponentCount_127 :
    12 ≤ Assumptions.mersennePrimeExponentCount 127 := by
  unfold Assumptions.mersennePrimeExponentCount
  let S : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127}
  have hcard : S.card = 12 := by decide
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_3⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_5⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_7⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_13⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_17⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_19⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_31⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_61⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_89⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_107⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_127⟩

/-- Lower bound certifying at least 14 Mersenne prime exponents `≤ 607`. -/
theorem fourteen_le_mersennePrimeExponentCount_607 :
    14 ≤ Assumptions.mersennePrimeExponentCount 607 := by
  unfold Assumptions.mersennePrimeExponentCount
  let S : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607}
  have hcard : S.card = 14 := by decide
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_3⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_5⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_7⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_13⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_17⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_19⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_31⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_61⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_89⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_107⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_127⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_521⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, mersenne_prime_607⟩

end Strategy.Proofs
