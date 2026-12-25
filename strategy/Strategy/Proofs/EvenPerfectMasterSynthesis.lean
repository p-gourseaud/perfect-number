module

public import Assumptions.DensityAndMersenne
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.PrimeCounting
public import Strategy.CanonicalForm
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.EvenPerfectABCAndBarriers
public import Strategy.Proofs.EvenPerfectGRHAndERH
public import Strategy.Proofs.EvenPerfectMersenneStructure
public import Strategy.Proofs.EvenPerfectToOPNBridges
public import Strategy.Proofs.RamanujanNagellPure
import all Assumptions.DensityAndMersenne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even Perfect Numbers & OPN Bridges — Pure-Mathlib Master Synthesis Hub

Flat, self-contained synthesis hub (zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero global `instance`, zero `TauCeti`) unifying the five pure-Mathlib `v4.37.0` campaign modules:
- `Strategy.Proofs.EvenPerfectMersenneStructure` (49 theorems, 2 `@[expose]` defs);
- `Strategy.Proofs.EvenPerfectABCAndBarriers` (24 theorems, 3 `@[expose]` defs);
- `Strategy.Proofs.RamanujanNagellPure` (3 theorems — full 1948 Ramanujan–Nagell);
- `Strategy.Proofs.EvenPerfectToOPNBridges` (25 theorems — 5 Even ↔ OPN bridges);
- `Strategy.Proofs.EvenPerfectGRHAndERH` (19 theorems, 8 defs/stmts — GRH, Linnik, Hasse `7/24`,
  Hooley Artin `𝔽_2[T]`, Barrier M3).

### Exported Declarations (`namespace Strategy.Proofs`)
1. `mersennePrimeExponentCount_127_eq_twelve`: exact equality `mersennePrimeExponentCount 127 = 12`
   (combining Lucas–Lehmer certification of the 12 prime exponents with fuel-bounded modular
   exponentiation factors for all 19 composite prime exponents `p ≤ 127`);
2. **Part E1 (`even_perfect_unconditional_master`)**: 20-way unconditional headline synthesis;
3. **Part E2 (`even_perfect_conditional_abc_grh_erh_master`)**: unified conditional synthesis
   under `abc` / `EffectiveABC` / `BakerExplicitABC` / `PastenDec2026` / `ExplicitGRHThetaAP` /
   `EffectiveLinnikERH` / `EffectiveChebotarevKummerERH` / `HooleyArtinPrimitiveRootERH` /
   Wagstaff heuristic;
4. **Part E3 (`even_perfect_to_opn_bridges_master`)**: unified Even ↔ OPN bridge synthesis
   (Wieferich–Silverman duality, QR `σ`-graph + Tier C `q₀ % 12 = 1`, Ramanujan–Nagell,
   Goormaghtigh–OPN `EffectiveABC` finiteness, `JointRadicalBound` Wall 2 `deg_Y(P) ≥ ⌈1/η⌉ - 3`,
   and Tier C ↔ even-perfect radical dichotomy);
5. **Part E4 (`even_perfect_barriers_and_anti_spoof_master`)**: formal Barrier M2 (*abc*-family
   no-go + `{11, 23, 29}` spoof), formal Barrier M3 (GRH quadratic blindness + `√M_p` sparsity),
   Wall-`1/2` even-perfect obstruction, and pure-`ℕ` anti-spoof / sharpness certification.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Filter Finset
open scoped sigma

/-! ### Exact Counting Theorem: `Assumptions.mersennePrimeExponentCount 127 = 12` -/

private def powModF (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, base, exp, acc =>
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc % m
      powModF m fuel ((base * base) % m) (exp / 2) acc'

private theorem powModF_spec (m fuel base exp acc : ℕ) (hbound : exp < 2 ^ fuel) :
    powModF m fuel base exp acc = (acc * base ^ exp) % m := by
  induction fuel generalizing base exp acc with
  | zero =>
    have hexp0 : exp = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    rw [hexp0, pow_zero, mul_one]
    rfl
  | succ fuel ih =>
    dsimp only [powModF]
    have hhalf : exp / 2 < 2 ^ fuel := by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega
    rw [ih ((base * base) % m) (exp / 2) _ hhalf]
    have hsq : ((base * base) % m) ^ (exp / 2) ≡ base ^ (2 * (exp / 2)) [MOD m] := by
      calc
        ((base * base) % m) ^ (exp / 2)
            ≡ (base * base) ^ (exp / 2) [MOD m] := (Nat.mod_modEq (base * base) m).pow (exp / 2)
        _ = (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = base ^ (2 * (exp / 2)) := by rw [← pow_mul]
    split_ifs with hodd
    · have hmod : ((acc * base) % m) * ((base * base) % m) ^ (exp / 2) ≡
          acc * base ^ exp [MOD m] := by
        calc
          ((acc * base) % m) * ((base * base) % m) ^ (exp / 2)
              ≡ (acc * base) * base ^ (2 * (exp / 2)) [MOD m] :=
                (Nat.mod_modEq (acc * base) m).mul hsq
          _ = acc * (base * base ^ (2 * (exp / 2))) := by ring
          _ = acc * base ^ (2 * (exp / 2) + 1) := by rw [← pow_succ']
          _ = acc * base ^ exp := by congr 2; omega
      exact hmod
    · have hmod : (acc % m) * ((base * base) % m) ^ (exp / 2) ≡
          acc * base ^ exp [MOD m] := by
        calc
          (acc % m) * ((base * base) % m) ^ (exp / 2)
              ≡ acc * base ^ (2 * (exp / 2)) [MOD m] :=
                (Nat.mod_modEq acc m).mul hsq
          _ = acc * base ^ exp := by congr 2; omega
      exact hmod

private theorem not_prime_mersenne_of_powModF {p q k : ℕ} (hq1 : 1 < q) (hp_lt : p < 2 ^ 8)
    (hk_le : k ≤ p) (hq_lt : q + 1 < 2 ^ k) (hmod : powModF q 8 2 p 1 = 1) :
    ¬ (mersenne p).Prime := by
  have h2p_mod : 2 ^ p % q = 1 := by
    have h := powModF_spec q 8 2 p 1 hp_lt
    rw [one_mul] at h
    exact h.symm.trans hmod
  have hq_dvd : q ∣ mersenne p := by
    have hdiv := Nat.div_add_mod (2 ^ p) q
    rw [h2p_mod] at hdiv
    have hsucc := succ_mersenne p
    exact ⟨2 ^ p / q, by omega⟩
  have hq_lt_m : q < mersenne p := by
    have hpow : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hk_le
    have hsucc := succ_mersenne p
    omega
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd q hq_dvd with h1 | hself
  · omega
  · omega

private def primesLe127List : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private theorem primes_lt_64_mem_ems :
    ∀ p : ℕ, p < 64 → p.Prime → p ∈ primesLe127List := by
  decide

private theorem primes_64_128_mem_ems :
    ∀ k : ℕ, k < 64 → (k + 64).Prime → (k + 64) ∈ primesLe127List := by
  decide

private theorem primes_le_127_mem_ems {p : ℕ} (hp_lt : p < 128) (hpp : p.Prime) :
    p ∈ primesLe127List := by
  by_cases h64 : p < 64
  · exact primes_lt_64_mem_ems p h64 hpp
  · have heq : (p - 64) + 64 = p := by omega
    rw [← heq] at hpp ⊢
    exact primes_64_128_mem_ems (p - 64) (by omega) hpp

/-- **Exact Mersenne Prime Exponent Count up to `127`**:
there are **exactly `12`** prime exponents `p ≤ 127` for which `M_p = 2^p - 1` is prime
(`p ∈ {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127}`). -/
theorem mersennePrimeExponentCount_127_eq_twelve :
    Assumptions.mersennePrimeExponentCount 127 = 12 := by
  refine le_antisymm ?_ twelve_le_mersennePrimeExponentCount_127
  unfold Assumptions.mersennePrimeExponentCount
  let S12 : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127}
  have hcard : S12.card = 12 := by decide
  rw [← hcard]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hpp, hmp⟩
  have hp_lt : p < 128 := by
    have := (Finset.mem_Icc.mp hIcc).2
    omega
  have hmem := primes_le_127_mem_ems hp_lt hpp
  simp only [primesLe127List, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 23) (k := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · decide
  · decide
  · decide
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 47) (k := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 233) (k := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · decide
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 223) (k := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 13367) (k := 14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 431) (k := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 2351) (k := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 6361) (k := 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 179951) (k := 18)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · decide
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 193707721) (k := 28)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 228479) (k := 18)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 439) (k := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 2687) (k := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 167) (k := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · decide
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 11447) (k := 14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 7432339208719) (k := 43)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 2550183799) (k := 32)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · decide
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 745988807) (k := 30)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · exact absurd hmp (not_prime_mersenne_of_powModF (q := 3391) (k := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
  · decide

/-! ### Part E1 — Unconditional Master Synthesis -/

/-- **Part E1 — Unconditional Master Synthesis for Even Perfect Numbers, Mersenne Primes &
Unconditional OPN Bridges** (20 headline unconditional theorems, 100% pure Mathlib). -/
theorem even_perfect_unconditional_master :
    (∀ m n : ℕ, Nat.gcd (mersenne m) (mersenne n) = mersenne (Nat.gcd m n)) ∧
    (∀ {p q : ℕ}, p.Prime → p ≠ 2 → q.Prime → q ∣ mersenne p →
      orderOf (2 : ZMod q) = p ∧ q % (2 * p) = 1 ∧ 2 * p + 1 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 7)) ∧
    {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q ∣ mersenne p}.Infinite ∧
    (∀ {m n : ℕ}, m ≠ n → Nat.Coprime (catalanMersenne m) (catalanMersenne n)) ∧
    (∀ {p : ℕ}, p.Prime → 3 ≤ p → (2 * p + 1).Prime →
      (p % 4 = 3 → (2 * p + 1) ∣ mersenne p ∧ orderOf (2 : ZMod (2 * p + 1)) = p ∧
        (3 < p → ¬ (mersenne p).Prime)) ∧
      (p % 4 = 1 → (2 * p + 1) ∣ 2 ^ p + 1 ∧ ¬ (2 * p + 1) ∣ mersenne p ∧
        orderOf (2 : ZMod (2 * p + 1)) = 2 * p)) ∧
    (∀ {n a k : ℕ}, 2 ≤ n → 2 ≤ k → mersenne n ≠ a ^ k) ∧
    (∀ {p q : ℕ}, p.Prime → q.Prime → q ∣ mersenne p →
      (q ^ 2 ∣ mersenne p ↔ 2 ^ (q - 1) % q ^ 2 = 1)) ∧
    ({p : ℕ | p.Prime ∧ ¬ Squarefree (mersenne p)}.Infinite →
      {q : ℕ | q.Prime ∧ 2 ^ (q - 1) % q ^ 2 = 1}.Infinite) ∧
    (∀ x : ℕ, evenPerfectCount x ≤ Nat.primeCounting (Nat.log 2 x / 2 + 1)) ∧
    (Assumptions.mersennePrimeExponentCount 127 = 12) ∧
    (14 ≤ Assumptions.mersennePrimeExponentCount 607) ∧
    (∀ {x n : ℕ}, 3 ≤ n → (x ^ 2 + 7 = 2 ^ n ↔
      (x = 1 ∧ n = 3) ∨ (x = 3 ∧ n = 4) ∨ (x = 5 ∧ n = 5) ∨
        (x = 11 ∧ n = 7) ∨ (x = 181 ∧ n = 15))) ∧
    (∀ {q k : ℕ}, q.Prime → Odd q → 1 ≤ k → (σ 1 (q ^ 2) = mersenne k ↔ q = 5 ∧ k = 5)) ∧
    (∀ {q e k : ℕ}, 3 ≤ q → Odd q → 1 ≤ e → 1 ≤ k →
      ∑ i ∈ Finset.range (2 * e + 1), q ^ i = mersenne k →
      q % 4 = 1 ∧ Odd e ∧ ((q % 8 = 1 ∧ e % 4 = 3) ∨ (q % 8 = 5 ∧ e % 4 = 1)) ∧
        ∀ r : ℕ, 2 ≤ r → q ≠ mersenne r) ∧
    (∀ {n r : ℕ} (P : OddPerfectParams n), 2 ≤ r → mersenne r ≠ P.p) ∧
    (∀ {r : ℕ}, r.Prime → 3 ≤ r → (mersenne r).Prime →
      mersenne r % 24 = 7 ∧ (σ 1 ((mersenne r) ^ 2)).factorization 3 = 1 ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 3 → ℓ ∣ σ 1 ((mersenne r) ^ 2) → ℓ % (6 * r) = 1) ∧
    (∀ {n r : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      r.Prime → 3 ≤ r → (mersenne r).Prime → mersenne r ∣ n →
      (3 ∣ 2 * P.m.factorization (mersenne r) + 1 → 3 ∣ n) ∧
      (¬ 3 ∣ n → (mersenne r) ^ 4 ∣ n) ∧
      (P.m.factorization (mersenne r) = 1 ∧ P.p ∣ σ 1 ((mersenne r) ^ 2) → P.p % (12 * r) = 1)) ∧
    (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ ∣ P.s * P.v ^ 2 →
      q₀ % 12 = 1 ∧ q₀ ≠ 7 ∧ ∀ r : ℕ, 2 ≤ r → q₀ ≠ mersenne r) ∧
    (∀ {n : ℕ}, Even n → Nat.Perfect n →
      (∃ k : ℕ, 1 ≤ k ∧ (mersenne (k + 1)).Prime ∧ n = 2 ^ k * mersenne (k + 1) ∧
        radical n = 2 * mersenne (k + 1) ∧
        radical n ^ 2 + 4 * mersenne (k + 1) = 8 * n) ∧
      6 * n ≤ radical n ^ 2 ∧ radical n ^ 2 < 8 * n ∧ (6 < n → 7 * n ≤ radical n ^ 2)) ∧
    (∀ {n : ℕ}, Nat.Perfect n →
      (Even n ↔ omega n = 2) ∧ (Odd n ↔ 6 ≤ omega n) ∧ (Odd n ↔ (σ 1 n).factorization 2 = 1)) :=
  ⟨mersenne_gcd_eq,
   fun hp hp2 hq hd ↦ euler_lagrange_mersenne_divisor hp hp2 hq hd,
   infinite_prime_divisors_of_mersenne_primes,
   fun hne ↦ catalanMersenne_pairwise_coprime hne,
   fun hp hp3 hq ↦ sophie_germain_mersenne_dichotomy hp hp3 hq,
   fun hn hk ↦ mersenne_not_perfect_power hn hk,
   fun hp hq hd ↦ sq_dvd_mersenne_prime_iff_wieferich hp hq hd,
   mersenne_non_squarefree_inf_imp_wieferich_inf,
   evenPerfectCount_le_primeCounting_log,
   mersennePrimeExponentCount_127_eq_twelve,
   fourteen_le_mersennePrimeExponentCount_607,
   fun hn ↦ ramanujan_nagell_nat hn,
   fun hq hodd hk ↦ sigma_odd_prime_sq_eq_mersenne_iff hq hodd hk,
   fun hq3 hq_odd he hk heq ↦ goormaghtigh_opn_two_adic_and_mod_eight_obstructions hq3 hq_odd he hk heq,
   fun P hr ↦ mersenne_prime_ne_euler_prime P hr,
   fun hr hr3 hmr ↦ mersenne_prime_sigma_sq_anatomy hr hr3 hmr,
   fun hodd hperf P hr hr3 hmr hdvd ↦
     opn_mersenne_prime_factor_forces_three_dvd_and_mod_12r hodd hperf P hr hr3 hmr hdvd,
   fun hodd hperf P hα1 htc hq₀ hp_dvd ha1 ↦
     tier_C_a_eq_one_q0_mod_twelve_eq_one hodd hperf P hα1 htc hq₀ hp_dvd ha1,
   fun hev hperf ↦ even_perfect_exact_radical_identity hev hperf,
   fun hperf ↦ perfect_parity_characterizations hperf⟩

/-! ### Part E2 — Conditional Master Synthesis (`abc` / `Baker` / `Pasten` / `GRH` / `ERH` / `Hooley` / `Wagstaff`) -/

private theorem explicitGRHThetaAP_mono_ems {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : ExplicitGRHThetaAPStmt c₁) : ExplicitGRHThetaAPStmt c₂ := by
  intro q hq a ha x hx
  have h1 := h q hq a ha x hx
  have hnn : 0 ≤ Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2 := by positivity
  calc
    |thetaAP q a x - x / (q.totient : ℝ)|
        ≤ c₁ * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2 := h1
    _ = c₁ * (Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2) := by ring
    _ ≤ c₂ * (Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2) :=
        mul_le_mul_of_nonneg_right hle hnn
    _ = c₂ * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2 := by ring

private theorem effectiveChebotarevKummer_mono_ems {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : EffectiveChebotarevKummerERHStmt c₁) : EffectiveChebotarevKummerERHStmt c₂ := by
  intro a b ha hb hba x hx
  have h1 := h a b ha hb hba x hx
  have hnn : 0 ≤ Real.sqrt x * Real.log ((2 : ℝ) ^ (a + b) * x) ^ 2 := by positivity
  calc
    |thetaKummerTwoPow a b x - x / (2 : ℝ) ^ (a + b - 2)|
        ≤ c₁ * Real.sqrt x * Real.log ((2 : ℝ) ^ (a + b) * x) ^ 2 := h1
    _ = c₁ * (Real.sqrt x * Real.log ((2 : ℝ) ^ (a + b) * x) ^ 2) := by ring
    _ ≤ c₂ * (Real.sqrt x * Real.log ((2 : ℝ) ^ (a + b) * x) ^ 2) :=
        mul_le_mul_of_nonneg_right hle hnn
    _ = c₂ * Real.sqrt x * Real.log ((2 : ℝ) ^ (a + b) * x) ^ 2 := by ring

/-- **Part E2 — Conditional Master Synthesis under the *abc* / GRH / ERH / Hooley / Wagstaff
Conjecture Landscape** (15 headline conditional theorems). -/
theorem even_perfect_conditional_abc_grh_erh_master
    {K : ℝ → ℝ} {C c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hABC : ABCConjectureStmt)
    (hEff : EffectiveABCConjectureStmt K)
    (hBaker : BakerExplicitABCStmt)
    (hPasten : PastenDec2026ABCStmt C)
    (hGRH : ExplicitGRHThetaAPStmt c₁)
    (hLinnik : EffectiveLinnikERHStmt)
    (hCheb : EffectiveChebotarevKummerERHStmt c₂)
    (hHooley : HooleyArtinPrimitiveRootERHStmt) :
    (∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 1 ≤ n →
      (2 ^ n : ℝ) < K ε * (2 * (radical (mersenne n) : ℝ)) ^ (1 + ε)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 1 ≤ n →
      (powerfulPart (mersenne n) : ℝ) ^ (1 + ε) <
        (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 1 ≤ n →
      (mersenne n : ℝ) ^ (1 + ε) <
        (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (2 ^ n : ℝ) ^ (2 * ε) *
          (sqfreePart (mersenne n) : ℝ) ^ (1 + ε)) ∧
    (∃ C_B : ℝ, 0 < C_B ∧ ∀ k p : ℕ, 1 ≤ k → p.Prime → 3 ≤ p → omega (mersenne p) ≤ k →
      (powerfulPart (mersenne p) : ℝ) <
        16 * C_B ^ 2 * Real.exp (2 * ((k + 1 : ℕ) : ℝ)) * (p : ℝ) ^ (2 * (k + 1))) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (1 - δ) * Real.log 2 * (p : ℝ) ^ 2 / Real.log (p : ℝ) ≤ (maxPrimeFac (mersenne p) : ℝ)) ∧
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (1 / (2 * C)) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Real.log (2 * (radical (mersenne n) : ℝ))) ∧
    (∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (1 / (4 * C)) * (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤ (maxPrimeFac (mersenne p) : ℝ)) ∧
    (∀ {x : ℝ}, 3 ≤ x →
      (1 / 2 : ℝ) * x - 2 * c₁ * Real.sqrt x * Real.log (8 * x) ^ 2 ≤
        thetaMersenneOddNonDiv x) ∧
    (∀ {q : ℕ}, q.Prime → q ≠ 2 → ∀ {x : ℝ}, 3 ≤ x →
      (1 / 2 : ℝ) * x - c₁ * ((q - 1 : ℕ) : ℝ) * Real.sqrt x * Real.log (4 * (q : ℝ) * x) ^ 2 ≤
        thetaSigmaEvenNonDiv q x) ∧
    (∃ C_L : ℝ, 0 < C_L ∧ ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
        q₁ % (2 * p) = 1 ∧ q₁ % 8 = 1 ∧
        q₂ % (2 * p) = 1 ∧ q₂ % 8 = 7 ∧
        (q₁ : ℝ) ≤ C_L * (4 * ((p - 1 : ℕ) : ℝ) * Real.log (8 * (p : ℝ))) ^ 2 ∧
        (q₂ : ℝ) ≤ C_L * (4 * ((p - 1 : ℕ) : ℝ) * Real.log (8 * (p : ℝ))) ^ 2) ∧
    (∃ C_L : ℝ, 0 < C_L ∧ ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
      let M : ℕ := 8 * ∏ q ∈ S, q
      ∃ ℓ : ℕ, ℓ.Prime ∧
        (ℓ : ℝ) ≤ C_L * ((M.totient : ℝ) * Real.log (M : ℝ)) ^ 2 ∧
        (∀ m : ℕ, Odd m → ¬ (ℓ ∣ mersenne m)) ∧
        (∀ q ∈ S, ∀ e : ℕ, ¬ (ℓ ∣ σ 1 (q ^ (2 * e))))) ∧
    Tendsto (fun x : ℝ ↦ thetaOddOrderTwo x / x) atTop (nhds (7 / 24 : ℝ)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (17 / 24 - ε) * x ≤ thetaMersenneOddNonDiv x) ∧
    {p : ℕ | p.Prime ∧ Irreducible (Polynomial.cyclotomic p (ZMod 2))}.Infinite ∧
    (∀ γ : ℝ, Assumptions.WagstaffMersenneConjectureStmt γ →
      {n : ℕ | Even n ∧ Nat.Perfect n}.Infinite) := by
  set c : ℝ := max c₁ c₂
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁ (le_max_left c₁ c₂)
  have _ := hc₂
  have hGRH_c : ExplicitGRHThetaAPStmt c := explicitGRHThetaAP_mono_ems (le_max_left c₁ c₂) hGRH
  have hCheb_c : EffectiveChebotarevKummerERHStmt c :=
    effectiveChebotarevKummer_mono_ems (le_max_right c₁ c₂) hCheb
  exact
    ⟨fun {_} hε {_} hn ↦ effective_abc_mersenne_radical_lower hEff hε hn,
     fun {_} hε {_} hn ↦ effective_abc_mersenne_powerful_upper hEff hε hn,
     fun {_} hε {_} hn ↦ effective_abc_mersenne_sqfree_lower hEff hε hn,
     baker_explicit_abc_mersenne_bounded_omega hBaker,
     abc_mersenne_largest_prime_factor_quadratic_div_log hABC,
     pasten_dec2026_mersenne_rad_log_loglog hPasten,
     pasten_dec2026_mersenne_largest_prime_factor_loglog hPasten,
     fun {_} hx ↦ grh_mersenne_nondiv_theta_ge_half hGRH hx,
     fun {_} hq hq2 {_} hx ↦ grh_opn_sigma_nondiv_theta_ge_half hGRH hq hq2 hx,
     effectiveLinnik_mersenne_both_euler_classes hLinnik,
     effectiveLinnik_simultaneous_mersenne_and_opn_nondiv hLinnik,
     hasse_seven_twentyfourths_tendsto_of_erh hc_pos hGRH_c hCheb_c,
     fun {_} hε ↦ erh_mersenne_nondiv_ge_seventeen_twentyfourths hc_pos hGRH_c hCheb_c hε,
     infinite_irreducible_mersenne_poly_zmod2_of_hooley hHooley,
     wagstaff_conjecture_imp_infinite_even_perfect⟩

/-! ### Part E3 — Even ↔ OPN Bridges Master Synthesis -/

/-- **Part E3 — Unified Even Perfect ↔ Odd Perfect Number Bridges Master Synthesis**
(13 unconditional & conditional cross-fertilization bridges, including Tier C `q₀ % 12 = 1`,
Ramanujan–Nagell, Goormaghtigh–OPN `EffectiveABC` finiteness, and the OPN Wall 2
`⌈1/η⌉ - 3 ≤ P.degreeOf 1` degree lower bound on `JointRadicalBoundStmt`). -/
theorem even_perfect_to_opn_bridges_master {K : ℝ → ℝ}
    (hEff : EffectiveABCConjectureStmt K) (hJRB : JointRadicalBoundStmt) :
    (∀ {q d ℓ : ℕ}, 2 ≤ q → 1 ≤ d → ℓ.Prime → ¬ ℓ ∣ d →
      ℓ ^ 2 ∣ ∑ i ∈ Finset.range d, q ^ i →
      ¬ ℓ ∣ q ∧ ¬ ℓ ∣ (q - 1) ∧ q ^ (ℓ - 1) % ℓ ^ 2 = 1) ∧
    (∀ {n q ℓ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      q ∈ P.m.primeFactors → ℓ.Prime → ℓ ≠ P.p →
      ℓ ∣ σ 1 (q ^ (2 * P.m.factorization q)) → ¬ ℓ ∣ (2 * P.m.factorization q + 1) →
      ¬ ℓ ∣ σ 1 (P.p ^ P.α) →
      (∀ r ∈ P.m.primeFactors, r ≠ q → ¬ ℓ ∣ σ 1 (r ^ (2 * P.m.factorization r))) →
      ℓ ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) ∧ q ^ (ℓ - 1) % ℓ ^ 2 = 1) ∧
    (∀ {n q ℓ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      q ∈ P.m.primeFactors → ℓ.Prime → ℓ ≠ P.p →
      ℓ ∣ σ 1 (q ^ (2 * P.m.factorization q)) → ¬ ℓ ∣ (2 * P.m.factorization q + 1) →
      q ^ (ℓ - 1) % ℓ ^ 2 ≠ 1 →
      ∃ r ∈ n.primeFactors, r ≠ q ∧ ℓ ∣ σ 1 (r ^ n.factorization r)) ∧
    (∀ {q e : ℕ}, q.Prime → 1 ≤ e → ∀ {ε : ℝ}, 0 < ε →
      let S := σ 1 (q ^ (2 * e))
      let D_q := S / radical S
      let V_q := powerfulPart S
      (D_q : ℝ) ^ (1 + ε) < K ε * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε) ∧
      (V_q : ℝ) ^ (1 + ε) < (K ε) ^ 2 * (q : ℝ) ^ (2 + ((4 * e + 4 : ℕ) : ℝ) * ε)) ∧
    (∀ {q e : ℕ}, q.Prime → 1 ≤ e → ∀ {ε : ℝ}, 0 < ε →
      (q : ℝ) ^ ((2 * (e : ℝ) - 2) - (2 * (e : ℝ) + 4) * ε) <
        (K ε) ^ 2 * (sqfreePart (σ 1 (q ^ (2 * e))) : ℝ) ^ (1 + ε)) ∧
    (∀ {q e : ℕ}, q.Prime → 1 ≤ e → ∀ {C θ : ℝ}, 0 < C → 0 < θ →
      ((q ^ (2 * e + 1) : ℝ) <
        C * (radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) : ℝ) ^ θ) →
      (q : ℝ) ^ (2 * ((2 * (e : ℝ) + 1) - ((e : ℝ) + 2) * θ)) <
        C ^ 2 * (sqfreePart (σ 1 (q ^ (2 * e))) : ℝ) ^ θ) ∧
    (∀ {a b ea eb : ℕ}, 2 ≤ a → 2 ≤ b → a ≠ b →
      (mersenne a).Prime → (mersenne b).Prime → 1 ≤ ea → 1 ≤ eb →
      ¬ (mersenne b ∣ σ 1 ((mersenne a) ^ (2 * ea)) ∧
        mersenne a ∣ σ 1 ((mersenne b) ^ (2 * eb)))) ∧
    (∀ {n q e : ℕ} (P : OddPerfectParams n), q.Prime → Odd q → 1 ≤ e →
      P.p ∣ σ 1 (q ^ (2 * e)) → q ∣ P.p + 1 → q % 4 = 1) ∧
    (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ ∣ P.s * P.v ^ 2 →
      q₀ % 12 = 1 ∧ q₀ ≠ 7 ∧ ∀ r : ℕ, 2 ≤ r → q₀ ≠ mersenne r) ∧
    (∀ {q k : ℕ}, q.Prime → Odd q → 1 ≤ k → (σ 1 (q ^ 2) = mersenne k ↔ q = 5 ∧ k = 5)) ∧
    (∀ {q e k : ℕ}, 3 ≤ q → Odd q → 2 ≤ e → 1 ≤ k →
      ∑ i ∈ Finset.range (2 * e + 1), q ^ i = mersenne k →
      (q : ℝ) ^ (2 * e - 3) < K (1 / 3) ∧ (5 : ℝ) ^ (2 * e - 3) < K (1 / 3) ∧
        (q : ℝ) ^ 3 < K (1 / 3)) ∧
    (∀ {η : ℝ}, 0 < η → η < 1 / 3 →
      ∃ (P : MvPolynomial (Fin 2) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
        (∀ m ∈ Finset.Icc 2 (Nat.ceil (1 / η) - 2), ∀ t : ℚ, MvPolynomial.aeval ![t, t ^ m] P = 0) ∧
        Nat.ceil (1 / η) - 3 ≤ P.degreeOf 1) ∧
    ((∀ n : ℕ, Odd n → Nat.Perfect n → radical n ^ 2 < n) ↔
      (∀ n : ℕ, Nat.Perfect n → (Even n ↔ n ≤ radical n ^ 2))) := by
  refine
    ⟨fun hq hd hℓ hnd hsq ↦ geom_sum_sq_dvd_imp_wieferich hq hd hℓ hnd hsq,
     fun hodd hperf P hq hℓ hne hd hnd hip him ↦
       opn_isolated_prime_is_wieferich hodd hperf P hq hℓ hne hd hnd hip him,
     fun hodd hperf P hq hℓ hne hd hnd hnw ↦
       opn_nonWieferich_prime_must_collide hodd hperf P hq hℓ hne hd hnd hnw,
     fun {_ _} hq he {_} hε ↦ silverman_opn_deficit_and_powerful_abc_bound hEff hq he hε,
     fun {_ _} hq he {_} hε ↦ silverman_opn_colliding_sqfree_mass_of_abc hEff hq he hε,
     fun {_ _} hq he {_ _} hC hθ hW ↦ silverman_opn_weak_abc_theta_lt_two hq he hC hθ hW,
     fun ha hb hab hma hmb hea heb ↦
       opn_no_two_cycle_of_mersenne_primes ha hb hab hma hmb hea heb,
     fun P hq hodd he hpd hqd ↦
       opn_euler_gen_dvd_p_add_one_forces_mod_four_eq_one P hq hodd he hpd hqd,
     fun hodd hperf P hα1 htc hq₀ hp_dvd ha1 ↦
       tier_C_a_eq_one_q0_mod_twelve_eq_one hodd hperf P hα1 htc hq₀ hp_dvd ha1,
     fun hq hodd hk ↦ sigma_odd_prime_sq_eq_mersenne_iff hq hodd hk,
     fun hq3 hq_odd he2 hk heq ↦
       goormaghtigh_opn_abc_effective_finiteness hEff hq3 hq_odd he2 hk heq,
     ?_,
     tier_C_iff_even_perfect_radical_dichotomy⟩
  intro η hη hη3
  obtain ⟨P, C, hP, hC, hJ⟩ := hJRB 2 η hη
  obtain ⟨hvan, hdeg⟩ := jointRadicalBound_poly_degreeOf_ge_of_mersenne_chains hη hη3 hP hC hJ
  exact ⟨P, C, hP, hC, hvan, hdeg⟩

/-! ### Part E4 — Formal Barriers (M2, M3, Wall-`1/2`) & Anti-Spoof Certification Master -/

/-- **Part E4 — Formal Barriers & Pure-`ℕ` Anti-Spoof Master Synthesis**:
unifies Barrier M2 (*abc*-family no-go + `{11, 23, 29}` squarefree composite spoof),
Barrier M3 (GRH quadratic blindness + `√M_p` super-polynomial sparsity),
the Wall-`1/2` obstruction from `infinite_even_perfect`, and the full anti-spoof / sharpness
certification suite. -/
theorem even_perfect_barriers_and_anti_spoof_master :
    (∀ {S : Finset ℕ}, S.Nonempty → (∀ p ∈ S, p.Prime) → (∀ p ∈ S, Squarefree (mersenne p)) →
      (∀ p ∈ S, ∀ ε : ℝ, 0 < ε →
        (2 ^ p : ℝ) < 1 * (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
      (∀ p ∈ S, ∀ ε : ℝ, 0 < ε →
        (2 ^ p : ℝ) < 1 * ε ^ (-(omega (1 * mersenne p * 2 ^ p) : ℤ)) *
          (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
      (∀ p ∈ S,
        Real.log (Real.log ((2 ^ p : ℕ) : ℝ)) ≤
          1 * Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ) /
            Real.log (Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ))) ∧
      ((∏ p ∈ S, (2 ^ p : ℝ)) < (radical (∏ p ∈ S, 1 * mersenne p * 2 ^ p) : ℝ))) ∧
    (let S₀ : Finset ℕ := {11, 23, 29};
      (∀ p ∈ S₀, p.Prime ∧ ¬ (mersenne p).Prime ∧ Squarefree (mersenne p)) ∧
      (∀ p ∈ S₀, ∀ ε : ℝ, 0 < ε →
        (2 ^ p : ℝ) < 1 * (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
      (∀ p ∈ S₀, ∀ ε : ℝ, 0 < ε →
        (2 ^ p : ℝ) < 1 * ε ^ (-(omega (1 * mersenne p * 2 ^ p) : ℤ)) *
          (radical (1 * mersenne p * 2 ^ p) : ℝ) ^ (1 + ε)) ∧
      (∀ p ∈ S₀,
        Real.log (Real.log ((2 ^ p : ℕ) : ℝ)) ≤
          1 * Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ) /
            Real.log (Real.log (radical (1 * mersenne p * 2 ^ p) : ℝ))) ∧
      ((∏ p ∈ S₀, (2 ^ p : ℝ)) < (radical (∏ p ∈ S₀, 1 * mersenne p * 2 ^ p) : ℝ))) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ {X : ℝ}, 3 ≤ X →
      X ≤ 16 * c ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2 →
      X / (2 * ((p - 1 : ℕ) : ℝ)) ≤ 2 * c * Real.sqrt X * Real.log (8 * (p : ℝ) * X) ^ 2) ∧
    (∀ A : ℕ, ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      (p : ℝ) ^ A < (2 : ℝ) ^ ((p : ℝ) / 2) / (2 * (p : ℝ)) ∧
      (p : ℝ) ^ A < (2 : ℝ) ^ ((p : ℝ) / 2) / (2 * ((p - 1 : ℕ) : ℝ))) ∧
    ({n : ℕ | Even n ∧ Nat.Perfect n}.Infinite →
      ∀ C : ℝ, C < 8 → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ < n ∧ Nat.Perfect n ∧
        C * (n : ℝ) < (radical n : ℝ) ^ 2) ∧
    (let N := (spoofValue descartesSpoof).natAbs;
      ((σ 1 (13 ^ 2)).factorization 61 = 1 ∧
        13 ^ 60 % 3721 ≠ 1 ∧
        ¬ 61 ∣ σ 1 (3 ^ 2) * σ 1 (7 ^ 2) * σ 1 (11 ^ 2) * 22022 ∧
        radical N ^ 2 = 61 * N ∧ 60 * N < radical N ^ 2) ∧
      (σ 1 (3 ^ 4) = 11 ^ 2 ∧ 3 ^ 10 % 121 = 1) ∧
      (7 ^ 2 ∣ σ 1 (23 ^ 20) ∧ 23 ^ 6 % 49 ≠ 1) ∧
      (3 ^ 2 ∣ σ 1 (7 ^ 8) ∧ 7 ^ 2 % 9 ≠ 1) ∧
      (90 ^ 2 + 90 + 1 = mersenne 13 ∧ ¬ Nat.Prime 90) ∧
      (89 ∣ mersenne 11 ∧ 2 ∣ 90 ∧ Nat.Prime 89 ∧ Nat.Prime 2)) :=
  ⟨fun hS hSp hSqf ↦ mersenne_abc_barrier_no_go hS hSp hSqf,
   mersenne_semiprime_spoof_barrier_witness,
   fun {_} hc {_} hp hp2 {_} hX hXle ↦ grh_error_dominates_main_below_quadratic hc hp hp2 hX hXle,
   grh_kummer_index_superpoly_at_sqrt_mersenne,
   infinite_even_perfect_obstructs_all_perfect_sub_half_radical,
   even_odd_bridges_anti_spoof_and_sharpness_filter⟩

end Strategy.Proofs
