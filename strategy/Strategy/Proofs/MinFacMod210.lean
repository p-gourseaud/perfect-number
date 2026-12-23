module

public import Assumptions.OddPerfect
import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Track B2 — Unconditional Modulo `30` and Modulo `210` Upper Bounds on `n.minFac`

Completely proves in Lean 4 (**100% unconditional over `ℕ`**, zero `ℝ`, zero `sorry`,
zero `axiom`, zero `native_decide`, zero new global `instance`), improving unconditionally
upon Grün (1952, slope `2/3`), the modulo `6` cubic bound (`GrunAndMinFac.lean`, slope `3/7`),
and Andrew Stone (*Integers* 24, 2024, `p₁ < (3/7) ω(n) + 3`):

## Main exported theorems (`Strategy.Proofs`)
- `minFac_mod30_bound_tight`:
  `∀ n, Odd n → Nat.Perfect n → 332 * n.minFac < 100 * omega n + 1909`
  (slope `25 / 83 ≈ 0.301205`, intercept `5.75`);
- `minFac_mod30_bound`:
  `∀ n, Odd n → Nat.Perfect n → 16 * n.minFac < 5 * omega n + 92`
  (slope `5 / 16 = 0.3125`, intercept `5.75`);
- `minFac_mod210_bound_tight`:
  `∀ n, Odd n → Nat.Perfect n → 1128 * n.minFac < 250 * omega n + 13113`
  (slope `125 / 564 ≈ 0.221631`, intercept `11.625`, nearly `2×` sharper than `3/7`);
- `minFac_mod210_bound`:
  `∀ n, Odd n → Nat.Perfect n → 112 * n.minFac < 25 * omega n + 1302`
  (slope `25 / 112 ≈ 0.223214`, intercept `11.625`).

## Proof architecture
1. **Block 0**: Sorted prime factor specification and scaled pure-`ℕ` abundancy monotonicity
   (`g j ≤ Q * L[j]` yields `2 * ∏ (g j - Q) < ∏ g j`).
2. **Block 1**: Generic pure-`ℕ` power-telescoping engine for `(P, Q, s)` reducing a
   single-term positive-coefficient polynomial identity to `2 ^ P * c ^ Q < (c + P * k) ^ Q`,
   plus rational power linearization (`num ^ Q ≤ 2 ^ P * den ^ Q → num * c < den * (c + P * k)`).
3. **Block 2**: Single-pass residue-counting engine `idxOf` / `scanOf` / `rankOf` with
   30-element `decide` batches (zero `maxRecDepth`, `IMP-14`-safe), giving exact linear
   sandwiches for primes coprime to `30` (`P = 15, Q = 4`) and `210` (`P = 35, Q = 8`).
4. **Block 3**: Explicit degree-17 (mod `30`) and degree-41 (mod `210`) positive-coefficient
   polynomial certificates via `ring`, and assembly of all four main bounds with zero
   small-`p₁` case splits on `ω(n)`.
-/

public section

namespace Strategy.Proofs

open Assumptions Finset

/-! ### Block 0 — Sorted prime factors and scaled abundancy monotonicity -/

private theorem odd_of_dvd_odd_m210 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem pairwise_lt_sort_m210 (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem sorted_primeFactors_spec_m210 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let L := n.primeFactors.sort (· ≤ ·)
    L.length = omega n ∧
    1 ≤ L.length ∧
    L.Pairwise (· < ·) ∧
    (∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n) ∧
    ∀ (h0 : 0 < L.length), L[0]'h0 = n.minFac := by
  intro L
  have hlen : L.length = omega n := Finset.length_sort (· ≤ ·)
  have hab := (abundancy_radical_totient_bound n hperf).2
  have hne : n.primeFactors.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.prod_empty, Finset.prod_empty] at hab
    omega
  have hω1 : 1 ≤ omega n := Finset.one_le_card.mpr hne
  have hlen1 : 1 ≤ L.length := by omega
  have hlt : L.Pairwise (· < ·) := pairwise_lt_sort_m210 n.primeFactors
  have hinfo : ∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n := by
    intro i hi
    have hmem : L[i] ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hp : L[i].Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : L[i] ∣ n := Nat.dvd_of_mem_primeFactors hmem
    have hod : Odd L[i] := odd_of_dvd_odd_m210 hodd hdvd
    have := hp.two_le
    have := Nat.odd_iff.mp hod
    exact ⟨hp, hod, by omega, hdvd⟩
  have hfirst : ∀ (h0 : 0 < L.length), L[0]'h0 = n.minFac := by
    intro h0
    have h0_info := hinfo 0 h0
    have hmin_le : n.minFac ≤ L[0]'h0 := Nat.minFac_le_of_dvd h0_info.1.two_le h0_info.2.2.2
    have hn_ne1 : n ≠ 1 := by
      intro h1
      rw [h1, Nat.primeFactors_one] at hne
      exact Finset.not_nonempty_empty hne
    have hmin_mem_pf : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn_ne1, Nat.minFac_dvd n, hperf.2.ne'⟩
    have hmin_mem_L : n.minFac ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmin_mem_pf
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmin_mem_L
    by_cases hi0 : i = 0
    · subst hi0
      exact hi_eq
    · exfalso
      have h0i : L[0]'h0 < L[i]'hi :=
        (List.pairwise_iff_getElem.mp hlt) 0 i h0 hi (by omega)
      omega
  exact ⟨hlen, hlen1, hlt, hinfo, hfirst⟩

private theorem finset_prod_eq_sort_prod_m210 (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q = ((S.sort (· ≤ ·)).map f).prod := by
  have hperm : (S.sort (· ≤ ·)).Perm S.toList := Finset.sort_perm_toList S (· ≤ ·)
  rw [(hperm.map f).prod_eq, Finset.prod_eq_multiset_prod]
  have hcoe : (S.toList : Multiset ℕ) = S.val := Finset.coe_toList S
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]

private theorem list_map_prod_eq_range_prod_m210 (l : List ℕ) (f : ℕ → ℕ) :
    (l.map f).prod = ∏ j ∈ Finset.range l.length, f (l.getD j 1) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, Finset.range_zero, Finset.prod_empty]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Finset.prod_range_succ', mul_comm, ih]
    rfl

private theorem finset_prod_eq_range_sort_prod_m210 (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ q ∈ S, f q =
      ∏ j ∈ Finset.range (S.sort (· ≤ ·)).length, f ((S.sort (· ≤ ·)).getD j 1) := by
  rw [finset_prod_eq_sort_prod_m210, list_map_prod_eq_range_prod_m210]

private theorem mul_sub_le_of_le_mul_m210 {Q a b : ℕ} (ha : Q + 1 ≤ a) (hb : 2 ≤ b)
    (hab : a ≤ Q * b) : b * (a - Q) ≤ (b - 1) * a := by
  have haQ : a - Q + Q = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have h1 : b * (a - Q) + Q * b = b * a := by
    calc
      b * (a - Q) + Q * b = b * (a - Q + Q) := by ring
      _ = b * a := by rw [haQ]
  have h2 : (b - 1) * a + a = b * a := by
    calc
      (b - 1) * a + a = (b - 1 + 1) * a := by ring
      _ = b * a := by rw [hb1]
  omega

private theorem prod_range_abundancy_scaled_mono_m210 (Q k : ℕ) (f g : ℕ → ℕ)
    (h : ∀ j < k, Q + 1 ≤ g j ∧ 2 ≤ f j ∧ g j ≤ Q * f j) :
    (∏ j ∈ Finset.range k, f j) * (∏ j ∈ Finset.range k, (g j - Q)) ≤
      (∏ j ∈ Finset.range k, (f j - 1)) * (∏ j ∈ Finset.range k, g j) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, le_refl]
  | succ k ih =>
    have hih := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    have hstep : f k * (g k - Q) ≤ (f k - 1) * g k :=
      mul_sub_le_of_le_mul_m210 hk.1 hk.2.1 hk.2.2
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ]
    calc
      (∏ j ∈ Finset.range k, f j) * f k * ((∏ j ∈ Finset.range k, (g j - Q)) * (g k - Q))
        = ((∏ j ∈ Finset.range k, f j) * (∏ j ∈ Finset.range k, (g j - Q))) *
            (f k * (g k - Q)) := by ring
      _ ≤ ((∏ j ∈ Finset.range k, (f j - 1)) * (∏ j ∈ Finset.range k, g j)) *
            ((f k - 1) * g k) := Nat.mul_le_mul hih hstep
      _ = (∏ j ∈ Finset.range k, (f j - 1)) * (f k - 1) *
            ((∏ j ∈ Finset.range k, g j) * g k) := by ring

private theorem abundancy_lower_scaled_seq_m210 {n : ℕ} (hperf : Nat.Perfect n) (Q : ℕ)
    (g : ℕ → ℕ)
    (hg : ∀ j (hj : j < omega n),
      Q + 1 ≤ g j ∧
      2 ≤ (n.primeFactors.sort (· ≤ ·))[j]'(by rw [Finset.length_sort]; exact hj) ∧
      g j ≤ Q * (n.primeFactors.sort (· ≤ ·))[j]'(by rw [Finset.length_sort]; exact hj)) :
    2 * (∏ j ∈ Finset.range (omega n), (g j - Q)) < ∏ j ∈ Finset.range (omega n), g j := by
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = omega n := Finset.length_sort (· ≤ ·)
  have hab : 2 * ∏ q ∈ n.primeFactors, (q - 1) < ∏ q ∈ n.primeFactors, q :=
    (abundancy_radical_totient_bound n hperf).2
  have hP : ∏ q ∈ n.primeFactors, q = ∏ j ∈ Finset.range (omega n), L.getD j 1 := by
    rw [← hL_len]
    exact finset_prod_eq_range_sort_prod_m210 n.primeFactors id
  have hR : ∏ q ∈ n.primeFactors, (q - 1) = ∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1) := by
    rw [← hL_len]
    exact finset_prod_eq_range_sort_prod_m210 n.primeFactors (· - 1)
  rw [hP, hR] at hab
  have hdom : ∀ j < omega n, Q + 1 ≤ g j ∧ 2 ≤ L.getD j 1 ∧ g j ≤ Q * L.getD j 1 := by
    intro j hj
    have hget : L.getD j 1 = L[j]'(by rw [hL_len]; exact hj) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hL_len]; exact hj),
        Option.getD_some]
    rw [hget]
    exact hg j hj
  have hmono := prod_range_abundancy_scaled_mono_m210 Q (omega n) (fun j ↦ L.getD j 1) g hdom
  have hRg_pos : 0 < ∏ j ∈ Finset.range (omega n), (g j - Q) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have := (hg j (Finset.mem_range.mp hj)).1
    omega
  have hmul :
      (2 * ∏ j ∈ Finset.range (omega n), (g j - Q)) *
          (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) <
        (∏ j ∈ Finset.range (omega n), g j) *
          (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) := by
    calc
      (2 * ∏ j ∈ Finset.range (omega n), (g j - Q)) *
          (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1))
        = (2 * ∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) *
            (∏ j ∈ Finset.range (omega n), (g j - Q)) := by ring
      _ < (∏ j ∈ Finset.range (omega n), L.getD j 1) *
            (∏ j ∈ Finset.range (omega n), (g j - Q)) :=
          Nat.mul_lt_mul_of_pos_right hab hRg_pos
      _ ≤ (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) *
            (∏ j ∈ Finset.range (omega n), g j) := hmono
      _ = (∏ j ∈ Finset.range (omega n), g j) *
            (∏ j ∈ Finset.range (omega n), (L.getD j 1 - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-! ### Block 1 — Generic pure-`ℕ` power-telescoping engine -/

private theorem pow_telescoping_core_m210 {P Q s c k : ℕ}
    (hP : 0 < P) (hc : 1 ≤ c)
    (hpoly : ∀ u : ℕ, (u + s + 1) ^ P * (u + 1) ^ Q ≤ (u + s + 1 - Q) ^ P * (u + P + 1) ^ Q)
    (h : 2 * (∏ j ∈ Finset.range k, (c + P * j + s - Q)) <
      ∏ j ∈ Finset.range k, (c + P * j + s)) :
    2 ^ P * c ^ Q < (c + P * k) ^ Q := by
  set A : ℕ := ∏ j ∈ Finset.range k, (c + P * j + s)
  set B : ℕ := ∏ j ∈ Finset.range k, (c + P * j + s - Q)
  set U : ℕ := ∏ j ∈ Finset.range k, (c + P * j + P)
  set D : ℕ := ∏ j ∈ Finset.range k, (c + P * j)
  have htelesc : c * U = (c + P * k) * D := by
    dsimp only [U, D]
    clear h
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, mul_zero, add_zero]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc
        c * ((∏ j ∈ Finset.range m, (c + P * j + P)) * (c + P * m + P))
          = (c * ∏ j ∈ Finset.range m, (c + P * j + P)) * (c + P * m + P) := by ring
        _ = ((c + P * m) * ∏ j ∈ Finset.range m, (c + P * j)) * (c + P * m + P) := by rw [ih]
        _ = (c + P * (m + 1)) * ((∏ j ∈ Finset.range m, (c + P * j)) * (c + P * m)) := by ring
  have hAD_le : A ^ P * D ^ Q ≤ B ^ P * U ^ Q := by
    dsimp only [A, B, U, D]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    set u : ℕ := c - 1 + P * j
    have hu1 : c + P * j + s = u + s + 1 := by omega
    have hu2 : c + P * j = u + 1 := by omega
    have hu3 : u + 1 + P = u + P + 1 := by omega
    rw [hu1, hu2, hu3]
    exact hpoly u
  have hUQ_pos : 0 < U ^ Q := Nat.pow_pos (Finset.prod_pos fun j _ ↦ by omega)
  have hpow : (2 * B) ^ P < A ^ P := Nat.pow_lt_pow_left h (by omega)
  have h2D_mul : (2 ^ P * D ^ Q) * A ^ P < U ^ Q * A ^ P := by
    calc
      (2 ^ P * D ^ Q) * A ^ P = 2 ^ P * (A ^ P * D ^ Q) := by ring
      _ ≤ 2 ^ P * (B ^ P * U ^ Q) := Nat.mul_le_mul_left _ hAD_le
      _ = U ^ Q * (2 ^ P * B ^ P) := by ring
      _ = U ^ Q * (2 * B) ^ P := by rw [← mul_pow]
      _ < U ^ Q * A ^ P := Nat.mul_lt_mul_of_pos_left hpow hUQ_pos
  have h2D_lt_U : 2 ^ P * D ^ Q < U ^ Q := Nat.lt_of_mul_lt_mul_right h2D_mul
  have hcQ_pos : 0 < c ^ Q := Nat.pow_pos (by omega)
  have hmul : (2 ^ P * c ^ Q) * D ^ Q < (c + P * k) ^ Q * D ^ Q := by
    calc
      (2 ^ P * c ^ Q) * D ^ Q = c ^ Q * (2 ^ P * D ^ Q) := by ring
      _ < c ^ Q * U ^ Q := Nat.mul_lt_mul_of_pos_left h2D_lt_U hcQ_pos
      _ = (c * U) ^ Q := by rw [← mul_pow]
      _ = ((c + P * k) * D) ^ Q := by rw [htelesc]
      _ = (c + P * k) ^ Q * D ^ Q := mul_pow _ _ _
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem linear_of_pow_bound_m210 {P Q c k num den : ℕ}
    (hden : 0 < den) (happrox : num ^ Q ≤ 2 ^ P * den ^ Q)
    (hpow : 2 ^ P * c ^ Q < (c + P * k) ^ Q) :
    num * c < den * (c + P * k) := by
  have hlt : (num * c) ^ Q < (den * (c + P * k)) ^ Q := by
    calc
      (num * c) ^ Q = num ^ Q * c ^ Q := mul_pow num c Q
      _ ≤ (2 ^ P * den ^ Q) * c ^ Q := Nat.mul_le_mul_right _ happrox
      _ = den ^ Q * (2 ^ P * c ^ Q) := by ring
      _ < den ^ Q * (c + P * k) ^ Q := Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos hden)
      _ = (den * (c + P * k)) ^ Q := (mul_pow _ _ _).symm
  by_contra hge
  have hle : den * (c + P * k) ≤ num * c := Nat.le_of_not_lt hge
  exact not_lt_of_ge (Nat.pow_le_pow_left hle Q) hlt

/-! ### Block 2 — Single-pass residue-counting engine (`IMP-14`-safe batches of `30`) -/

private def idxOf (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => idxOf f r + if f r then 1 else 0

private def scanOf (f : ℕ → Bool) (P Q lo hi cap : ℕ) (start cnt : ℕ) : ℕ → Bool × ℕ
  | 0 => (true, cnt)
  | n + 1 =>
    let ok :=
      !f start || (decide (P * cnt + lo ≤ Q * start + hi) && decide (Q * start ≤ P * cnt + cap))
    let cnt' := cnt + if f start then 1 else 0
    let res := scanOf f P Q lo hi cap (start + 1) cnt' n
    (ok && res.1, res.2)

private theorem idxOf_mono (f : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) : idxOf f a ≤ idxOf f b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_refl _
  | succ m ih =>
    by_cases h : a ≤ m
    · exact le_trans (ih h) (Nat.le_add_right _ _)
    · have : a = m + 1 := by omega
      subst this
      exact le_refl _

private theorem idxOf_lt_of_true (f : ℕ → Bool) {a b : ℕ} (ha : f a = true) (hab : a < b) :
    idxOf f a < idxOf f b := by
  have hstep : idxOf f (a + 1) = idxOf f a + 1 := by
    simp only [idxOf, ha, ↓reduceIte]
  have hle : idxOf f (a + 1) ≤ idxOf f b := idxOf_mono f hab
  omega

private theorem scanOf_sound (f : ℕ → Bool) (P Q lo hi cap : ℕ) :
    ∀ (n start : ℕ),
      (scanOf f P Q lo hi cap start (idxOf f start) n).2 = idxOf f (start + n) ∧
      ((scanOf f P Q lo hi cap start (idxOf f start) n).1 = true →
        ∀ r, start ≤ r → r < start + n → f r = true →
          P * idxOf f r + lo ≤ Q * r + hi ∧ Q * r ≤ P * idxOf f r + cap)
  | 0, start => ⟨by simp only [scanOf, add_zero], fun _ r h1 h2 _ ↦ by omega⟩
  | n + 1, start => by
    have ih := scanOf_sound f P Q lo hi cap n (start + 1)
    have hcnt : idxOf f start + (if f start then 1 else 0) = idxOf f (start + 1) := rfl
    have hadd : start + 1 + n = start + (n + 1) := by omega
    refine ⟨?_, ?_⟩
    · simp only [scanOf, hcnt, ih.1, hadd]
    · intro htrue r hlo hhi hr
      simp only [scanOf, hcnt, Bool.and_eq_true] at htrue
      rcases htrue with ⟨hok, hrest⟩
      by_cases heq : r = start
      · subst heq
        simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok
      · exact ih.2 hrest r (by omega) (by omega) hr

private def rankOf (f : ℕ → Bool) (M phi q : ℕ) : ℕ :=
  phi * (q / M) + idxOf f (q % M)

private theorem rankOf_lt_of_lt (f : ℕ → Bool) {M phi q₁ q₂ : ℕ}
    (hM : 0 < M) (hphi : idxOf f M = phi) (hq₁ : f (q₁ % M) = true) (hlt : q₁ < q₂) :
    rankOf f M phi q₁ < rankOf f M phi q₂ := by
  unfold rankOf
  have hmod1 : q₁ % M < M := Nat.mod_lt q₁ hM
  have hidx_lt : idxOf f (q₁ % M) < phi := by
    rw [← hphi]
    exact idxOf_lt_of_true f hq₁ hmod1
  have hdiv_le : q₁ / M ≤ q₂ / M := Nat.div_le_div_right (le_of_lt hlt)
  by_cases hdiv_eq : q₁ / M = q₂ / M
  · have hq1_eq := Nat.div_add_mod q₁ M
    have hq2_eq := Nat.div_add_mod q₂ M
    rw [hdiv_eq] at hq1_eq
    have hmod_lt : q₁ % M < q₂ % M := by omega
    have hidx_step : idxOf f (q₁ % M) < idxOf f (q₂ % M) :=
      idxOf_lt_of_true f hq₁ hmod_lt
    rw [hdiv_eq]
    omega
  · have hdiv_lt : q₁ / M + 1 ≤ q₂ / M := by omega
    have hmul_le : phi * (q₁ / M + 1) ≤ phi * (q₂ / M) := Nat.mul_le_mul_left phi hdiv_lt
    have hmul_add : phi * (q₁ / M + 1) = phi * (q₁ / M) + phi := by ring
    omega

private theorem rankOf_sandwich (f : ℕ → Bool) {M phi P Q lo hi cap q : ℕ}
    (hM : 0 < M) (hQM : Q * M = P * phi)
    (hsand : ∀ r < M, f r = true → P * idxOf f r + lo ≤ Q * r + hi ∧ Q * r ≤ P * idxOf f r + cap)
    (hq : f (q % M) = true) :
    P * rankOf f M phi q + lo ≤ Q * q + hi ∧ Q * q ≤ P * rankOf f M phi q + cap := by
  unfold rankOf
  have hbase := hsand (q % M) (Nat.mod_lt q hM) hq
  have hdiv : M * (q / M) + q % M = q := Nat.div_add_mod q M
  have hQq : Q * q = P * (phi * (q / M)) + Q * (q % M) := by
    calc
      Q * q = Q * (M * (q / M) + q % M) := by rw [hdiv]
      _ = (Q * M) * (q / M) + Q * (q % M) := by ring
      _ = (P * phi) * (q / M) + Q * (q % M) := by rw [hQM]
      _ = P * (phi * (q / M)) + Q * (q % M) := by ring
  have hPr : P * (phi * (q / M) + idxOf f (q % M)) =
      P * (phi * (q / M)) + P * idxOf f (q % M) := by ring
  omega

private theorem list_ap_lower_of_rankOf (f : ℕ → Bool) {M phi P Q lo hi cap : ℕ}
    (hM : 0 < M) (hphi : idxOf f M = phi) (hQM : Q * M = P * phi)
    (hsand : ∀ r < M, f r = true → P * idxOf f r + lo ≤ Q * r + hi ∧ Q * r ≤ P * idxOf f r + cap)
    (L : List ℕ) (hlt : L.Pairwise (· < ·))
    (hcop : ∀ j (hj : j < L.length), f (L[j] % M) = true)
    (j : ℕ) (hj : j < L.length) :
    Q * L[0]'(by omega) + P * j + lo ≤ Q * L[j] + hi + cap := by
  have hrank_inc : ∀ t (ht : t < L.length),
      rankOf f M phi (L[0]'(by omega)) + t ≤ rankOf f M phi L[t] := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [add_zero, le_refl]
    | succ m ih =>
      intro hm1
      have hm : m < L.length := by omega
      have hih := ih hm
      have hlt_m : L[m] < L[m + 1] :=
        (List.pairwise_iff_getElem.mp hlt) m (m + 1) hm hm1 (by omega)
      have hstep : rankOf f M phi L[m] < rankOf f M phi L[m + 1] :=
        rankOf_lt_of_lt f hM hphi (hcop m hm) hlt_m
      omega
  have hs0 := rankOf_sandwich f hM hQM hsand (hcop 0 (by omega))
  have hsj := rankOf_sandwich f hM hQM hsand (hcop j hj)
  have hrj := hrank_inc j hj
  have hPmul : P * (rankOf f M phi (L[0]'(by omega)) + j) ≤ P * rankOf f M phi L[j] :=
    Nat.mul_le_mul_left P hrj
  have hPdist : P * (rankOf f M phi (L[0]'(by omega)) + j) =
      P * rankOf f M phi (L[0]'(by omega)) + P * j := by ring
  omega

private theorem prime_mod_ne_zero_m210 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    q % p ≠ 0 := by
  intro h0
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
  omega

/-! ### Block 3 — Mod `30` (`P = 15, Q = 4, s = 10`) certificate and bounds -/

private def isCop30 (r : ℕ) : Bool :=
  r % 2 != 0 && r % 3 != 0 && r % 5 != 0

private theorem isCop30_of_prime_ge7 {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    isCop30 (q % 30) = true := by
  have h2 : q % 2 ≠ 0 := prime_mod_ne_zero_m210 Nat.prime_two hq (by omega)
  have h3 : q % 3 ≠ 0 := prime_mod_ne_zero_m210 Nat.prime_three hq (by omega)
  have h5 : q % 5 ≠ 0 := prime_mod_ne_zero_m210 Nat.prime_five hq (by omega)
  have h2' : q % 30 % 2 ≠ 0 := by omega
  have h3' : q % 30 % 3 ≠ 0 := by omega
  have h5' : q % 30 % 5 ≠ 0 := by omega
  simp only [isCop30, bne_iff_ne, ne_eq, Bool.and_eq_true]
  exact ⟨⟨h2', h3'⟩, h5'⟩

private theorem mod30_idx_and_sandwich :
    idxOf isCop30 30 = 8 ∧
    ∀ r < 30, isCop30 r = true →
      15 * idxOf isCop30 r + 1 ≤ 4 * r + 0 ∧ 4 * r ≤ 15 * idxOf isCop30 r + 14 := by
  have hscan : scanOf isCop30 15 4 1 0 14 0 0 30 = (true, 8) := by decide
  have hsound := scanOf_sound isCop30 15 4 1 0 14 30 0
  change (scanOf isCop30 15 4 1 0 14 0 0 30).2 = idxOf isCop30 30 ∧ _ at hsound
  rw [hscan] at hsound
  refine ⟨hsound.1.symm, fun r hr hcop ↦ hsound.2 rfl r (Nat.zero_le r) hr hcop⟩

private theorem poly_mod30_m210 (u : ℕ) :
    (u + 11) ^ 15 * (u + 1) ^ 4 ≤ (u + 7) ^ 15 * (u + 16) ^ 4 := by
  have h :
      (u + 7) ^ 15 * (u + 16) ^ 4 =
        (u + 11) ^ 15 * (u + 1) ^ 4 +
          (306958942946208797 + 722099217130975853 * u + 789219402589522527 * u ^ 2 +
            528527886298589063 * u ^ 3 + 241537091532745307 * u ^ 4 +
            79748960716680099 * u ^ 5 + 19696485770268251 * u ^ 6 +
            3720501093923939 * u ^ 7 + 544848154849401 * u ^ 8 +
            62288264847809 * u ^ 9 + 5563839408413 * u ^ 10 +
            386267774997 * u ^ 11 + 20584194553 * u ^ 12 +
            823636177 * u ^ 13 + 23854953 * u ^ 14 +
            469825 * u ^ 15 + 5590 * u ^ 16 + 30 * u ^ 17) := by
    ring
  rw [h]
  exact Nat.le_add_right _ _

/-- **[Track B2 — Mod `30` tight bound]**:
For every odd perfect number `n`, `332 * n.minFac < 100 * omega n + 1909`
(i.e. `p₁ < (25 / 83) * ω(n) + 5.75 ≈ 0.30121 * ω(n) + 5.75`). -/
theorem minFac_mod30_bound_tight (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    332 * n.minFac < 100 * omega n + 1909 := by
  obtain ⟨hL_len, hL_len1, hL_lt, hL_info, hL_first⟩ := sorted_primeFactors_spec_m210 hodd hperf
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hmin_info := hL_info 0 (by omega)
  rw [hL_first (by omega)] at hmin_info
  have hmin_odd := Nat.odd_iff.mp hmin_info.2.1
  by_cases hmin7 : n.minFac < 7
  · omega
  · have hge7 : 7 ≤ n.minFac := by omega
    have hcop : ∀ j (hj : j < L.length), isCop30 (L[j] % 30) = true := by
      intro j hj
      have hj_ge7 : 7 ≤ L[j] := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [hL_first hj]
          exact hge7
        · have h0j : L[0]'(by omega) < L[j] :=
            (List.pairwise_iff_getElem.mp hL_lt) 0 j (by omega) hj (by omega)
          rw [hL_first (by omega)] at h0j
          omega
      exact isCop30_of_prime_ge7 (hL_info j hj).1 hj_ge7
    obtain ⟨hphi30, hsand30⟩ := mod30_idx_and_sandwich
    set c : ℕ := 4 * n.minFac - 23
    have hc1 : 1 ≤ c := by omega
    have hdom : ∀ j (hj : j < omega n),
        4 + 1 ≤ c + 15 * j + 10 ∧
        2 ≤ L[j]'(by rw [hL_len]; exact hj) ∧
        c + 15 * j + 10 ≤ 4 * L[j]'(by rw [hL_len]; exact hj) := by
      intro j hj
      have hjL : j < L.length := by rw [hL_len]; exact hj
      have hap := list_ap_lower_of_rankOf isCop30 (by decide : 0 < 30) hphi30
        (by decide : 4 * 30 = 15 * 8) hsand30 L hL_lt hcop j hjL
      rw [hL_first (by omega)] at hap
      have hLj2 : 2 ≤ L[j]'hjL := (hL_info j hjL).1.two_le
      exact ⟨by omega, hLj2, by omega⟩
    have hab := abundancy_lower_scaled_seq_m210 hperf 4 (fun j ↦ c + 15 * j + 10) hdom
    have hpow : 2 ^ 15 * c ^ 4 < (c + 15 * omega n) ^ 4 :=
      pow_telescoping_core_m210 (by decide : 0 < 15) hc1 poly_mod30_m210 hab
    have hlin : 269 * c < 20 * (c + 15 * omega n) :=
      linear_of_pow_bound_m210 (by decide : 0 < 20) (by norm_num : 269 ^ 4 ≤ 2 ^ 15 * 20 ^ 4) hpow
    omega

/-- **[Track B2 — Mod `30` clean bound]**:
For every odd perfect number `n`, `16 * n.minFac < 5 * omega n + 92`
(i.e. `p₁ < (5 / 16) * ω(n) + 5.75 = 0.3125 * ω(n) + 5.75`). -/
theorem minFac_mod30_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    16 * n.minFac < 5 * omega n + 92 := by
  have htight := minFac_mod30_bound_tight n hodd hperf
  omega

/-! ### Block 4 — Mod `210` (`P = 35, Q = 8, s = 22`) certificate and bounds -/

private def isCop210 (r : ℕ) : Bool :=
  r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 != 0

private theorem isCop210_of_prime_ge11 {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) :
    isCop210 (q % 210) = true := by
  have h7p : Nat.Prime 7 := by decide
  have h2 : q % 2 ≠ 0 := prime_mod_ne_zero_m210 Nat.prime_two hq (by omega)
  have h3 : q % 3 ≠ 0 := prime_mod_ne_zero_m210 Nat.prime_three hq (by omega)
  have h5 : q % 5 ≠ 0 := prime_mod_ne_zero_m210 Nat.prime_five hq (by omega)
  have h7 : q % 7 ≠ 0 := prime_mod_ne_zero_m210 h7p hq (by omega)
  have h2' : q % 210 % 2 ≠ 0 := by omega
  have h3' : q % 210 % 3 ≠ 0 := by omega
  have h5' : q % 210 % 5 ≠ 0 := by omega
  have h7' : q % 210 % 7 ≠ 0 := by omega
  simp only [isCop210, bne_iff_ne, ne_eq, Bool.and_eq_true]
  exact ⟨⟨⟨h2', h3'⟩, h5'⟩, h7'⟩

private theorem mod210_batch_step {start cnt cnt' : ℕ}
    (hidx : idxOf isCop210 start = cnt)
    (hscan : scanOf isCop210 35 8 0 18 53 start cnt 30 = (true, cnt')) :
    idxOf isCop210 (start + 30) = cnt' ∧
    ∀ r, start ≤ r → r < start + 30 → isCop210 r = true →
      35 * idxOf isCop210 r + 0 ≤ 8 * r + 18 ∧ 8 * r ≤ 35 * idxOf isCop210 r + 53 := by
  have hs := scanOf_sound isCop210 35 8 0 18 53 30 start
  rw [hidx, hscan] at hs
  exact ⟨hs.1.symm, hs.2 rfl⟩

private theorem mod210_idx_and_sandwich :
    idxOf isCop210 210 = 48 ∧
    ∀ r < 210, isCop210 r = true →
      35 * idxOf isCop210 r + 0 ≤ 8 * r + 18 ∧ 8 * r ≤ 35 * idxOf isCop210 r + 53 := by
  have b0 := mod210_batch_step (start := 0) (cnt := 0) (cnt' := 7) rfl (by decide)
  have b1 := mod210_batch_step (start := 30) (cnt := 7) (cnt' := 14) b0.1 (by decide)
  have b2 := mod210_batch_step (start := 60) (cnt := 14) (cnt' := 21) b1.1 (by decide)
  have b3 := mod210_batch_step (start := 90) (cnt := 21) (cnt' := 27) b2.1 (by decide)
  have b4 := mod210_batch_step (start := 120) (cnt := 27) (cnt' := 34) b3.1 (by decide)
  have b5 := mod210_batch_step (start := 150) (cnt := 34) (cnt' := 41) b4.1 (by decide)
  have b6 := mod210_batch_step (start := 180) (cnt := 41) (cnt' := 48) b5.1 (by decide)
  refine ⟨b6.1, fun r hr hcop ↦ ?_⟩
  by_cases h30 : r < 30
  · exact b0.2 r (by omega) h30 hcop
  · by_cases h60 : r < 60
    · exact b1.2 r (by omega) h60 hcop
    · by_cases h90 : r < 90
      · exact b2.2 r (by omega) h90 hcop
      · by_cases h120 : r < 120
        · exact b3.2 r (by omega) h120 hcop
        · by_cases h150 : r < 150
          · exact b4.2 r (by omega) h150 hcop
          · by_cases h180 : r < 180
            · exact b5.2 r (by omega) h180 hcop
            · exact b6.2 r (by omega) hr hcop

private theorem poly_mod210_m210 (u : ℕ) :
    (u + 23) ^ 35 * (u + 1) ^ 8 ≤ (u + 15) ^ 35 * (u + 36) ^ 8 := by
  have h :
      (u + 15) ^ 35 * (u + 36) ^ 8 =
        (u + 23) ^ 35 * (u + 1) ^ 8 +
          (410784066009255814835329623759021589224222203280367993 +
            1049778314384331769786205425604116232721941848626112629 * u +
            1308152310407563881779845464935693740799895983111908399 * u ^ 2 +
            1059168832975864495660198514180350716512826387745406763 * u ^ 3 +
            626438386669624650003101893658924088654738063110467810 * u ^ 4 +
            288468159985859211929234091264860862188832688238294010 * u ^ 5 +
            107638333850536854132883139532814551241814013609777910 * u ^ 6 +
            33438928803897438974053412874578744382324514811962830 * u ^ 7 +
            8817349402447859106546976407583772100107055978193000 * u ^ 8 +
            2001626857803120640626820339722135693868836558882840 * u ^ 9 +
            395370859713415853409041493784018066445506547925124 * u ^ 10 +
            68504320345527234647242344760013620883574800933652 * u ^ 11 +
            10477018779242965345972738818479363508624286827952 * u ^ 12 +
            1421313716181225314115542380802588265564973959024 * u ^ 13 +
            171696456404671206201058460721451994557592200240 * u ^ 14 +
            18526903602824254035322553210591484669950163312 * u ^ 15 +
            1790192029527086105227197293001906374183120326 * u ^ 16 +
            155208856533425589651332794663292170703202606 * u ^ 17 +
            12092781603998974772594245814167513219447962 * u ^ 18 +
            847667308228788976921646926607330497090050 * u ^ 19 +
            53498589857393083956472116698281493588820 * u ^ 20 +
            3041149959951795558354630426659244779460 * u ^ 21 +
            155704799335778854612708340422144694460 * u ^ 22 +
            7177051556212297856547643603730008620 * u ^ 23 +
            297570692502555115494408673528604100 * u ^ 24 +
            11082713555744945763813249164208276 * u ^ 25 +
            370079015881577107588659493121028 * u ^ 26 +
            11052332775873286905535564952468 * u ^ 27 +
            294266760147703130623965983616 * u ^ 28 +
            6956921239201669382692344320 * u ^ 29 +
            145316366628659868962809440 * u ^ 30 +
            2665262390646374969418080 * u ^ 31 +
            42592768280181024239145 * u ^ 32 +
            587332590978161607845 * u ^ 33 +
            6902647436044196655 * u ^ 34 +
            68040081675381419 * u ^ 35 +
            550615073756442 * u ^ 36 +
            3551568659282 * u ^ 37 +
            17487384894 * u ^ 38 +
            61383350 * u ^ 39 +
            135660 * u ^ 40 +
            140 * u ^ 41) := by
    ring
  rw [h]
  exact Nat.le_add_right _ _

/-- **[Track B2 — Mod `210` tight bound]**:
For every odd perfect number `n`, `1128 * n.minFac < 250 * omega n + 13113`
(i.e. `p₁ < (125 / 564) * ω(n) + 11.625 ≈ 0.22163 * ω(n) + 11.625`, nearly `2×` sharper
than Andrew Stone, *Integers* 24 (2024), `p₁ < (3 / 7) * ω(n) + 3`). -/
theorem minFac_mod210_bound_tight (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    1128 * n.minFac < 250 * omega n + 13113 := by
  obtain ⟨hL_len, hL_len1, hL_lt, hL_info, hL_first⟩ := sorted_primeFactors_spec_m210 hodd hperf
  set L : List ℕ := n.primeFactors.sort (· ≤ ·)
  by_cases hmin12 : n.minFac < 12
  · omega
  · have hge12 : 12 ≤ n.minFac := by omega
    have hcop : ∀ j (hj : j < L.length), isCop210 (L[j] % 210) = true := by
      intro j hj
      have hj_ge11 : 11 ≤ L[j] := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [hL_first hj]
          omega
        · have h0j : L[0]'(by omega) < L[j] :=
            (List.pairwise_iff_getElem.mp hL_lt) 0 j (by omega) hj (by omega)
          rw [hL_first (by omega)] at h0j
          omega
      exact isCop210_of_prime_ge11 (hL_info j hj).1 hj_ge11
    obtain ⟨hphi210, hsand210⟩ := mod210_idx_and_sandwich
    set c : ℕ := 8 * n.minFac - 93
    have hc1 : 1 ≤ c := by omega
    have hdom : ∀ j (hj : j < omega n),
        8 + 1 ≤ c + 35 * j + 22 ∧
        2 ≤ L[j]'(by rw [hL_len]; exact hj) ∧
        c + 35 * j + 22 ≤ 8 * L[j]'(by rw [hL_len]; exact hj) := by
      intro j hj
      have hjL : j < L.length := by rw [hL_len]; exact hj
      have hap := list_ap_lower_of_rankOf isCop210 (by decide : 0 < 210) hphi210
        (by decide : 8 * 210 = 35 * 48) hsand210 L hL_lt hcop j hjL
      rw [hL_first (by omega)] at hap
      have hLj2 : 2 ≤ L[j]'hjL := (hL_info j hjL).1.two_le
      exact ⟨by omega, hLj2, by omega⟩
    have hab := abundancy_lower_scaled_seq_m210 hperf 8 (fun j ↦ c + 35 * j + 22) hdom
    have hpow : 2 ^ 35 * c ^ 8 < (c + 35 * omega n) ^ 8 :=
      pow_telescoping_core_m210 (by decide : 0 < 35) hc1 poly_mod210_m210 hab
    have hlin : 1037 * c < 50 * (c + 35 * omega n) :=
      linear_of_pow_bound_m210 (by decide : 0 < 50) (by norm_num : 1037 ^ 8 ≤ 2 ^ 35 * 50 ^ 8) hpow
    omega

/-- **[Track B2 — Mod `210` clean bound]**:
For every odd perfect number `n`, `112 * n.minFac < 25 * omega n + 1302`
(i.e. `p₁ < (25 / 112) * ω(n) + 11.625 ≈ 0.22321 * ω(n) + 11.625`). -/
theorem minFac_mod210_bound (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    112 * n.minFac < 25 * omega n + 1302 := by
  have htight := minFac_mod210_bound_tight n hodd hperf
  omega

end Strategy.Proofs
