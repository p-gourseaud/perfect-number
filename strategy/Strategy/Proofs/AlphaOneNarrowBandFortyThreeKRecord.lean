module

public import Strategy.Proofs.AlphaOneSpectralGapAndSubTwoTotient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Annihilation of `ω_odd(q - 1) = 4`, World Record `21945 * P₁(n)³ < 43891 * n`, and `10 ^ 234 < n`

Pure-`ℕ`/`ℚ` (**0 `ℝ`**, **0 `sorry`**, **0 `axiom`**, **0 `native_decide`**, **0 global `instance`**):
- **Block 1**: Certified `powMod` + `stripP` + `firstP` checker for the two finite modular windows (`1020 ∣ q - 1`, `q < 196608` and `60 ∣ q - 1`, `q < 27648`).
- **Block 2**: Complete annihilation of `ω_odd(q - 1) = 4` in the Dris narrow band: `5 ≤ omegaOdd (q - 1)`, `43891 ≤ q`, `78541 ≤ q`, and `e = 8 → 106261 ≤ q`.
- **Block 3**: Global world records `21945 * P₁(n)³ < 43891 * n` (`39270 * P₁(n)³ < 78541 * n`), narrow-band size records `10 ^ 234 < n` (`10 ^ 240 < n`),
  and parametric lift `e₀ ≤ e → 43891 ^ (6 * e₀) < 2 * n` (plus `128 ≤ e → 10 ^ 3565 < n ∧ 10 ^ 3759 < n`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Certified `powMod` + `stripP` Checker for `ω_odd(q - 1) = 4` -/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc => if e = 0 then acc else powModAux fuel ((b * b) % m) (e / 2) m (if e % 2 = 1 then (acc * b) % m else acc)

private theorem powModAux_eq : ∀ fuel b e m acc, 1 < m → e < 2 ^ fuel → acc < m → powModAux fuel b e m acc = (acc * b ^ e) % m
  | 0, _, e, m, acc, _, he, hacc => by have h0 : e = 0 := by omega
                                       subst h0; simp only [powModAux, pow_zero, mul_one]; exact (Nat.mod_eq_of_lt hacc).symm
  | fuel + 1, b, e, m, acc, hm, he, hacc => by
      unfold powModAux; split_ifs with h0 h1
      · subst h0; simp only [pow_zero, mul_one]; exact (Nat.mod_eq_of_lt hacc).symm
      · rw [powModAux_eq fuel _ _ m _ hm (by omega) (Nat.mod_lt _ (by omega)), Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1; conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, pow_mul, sq]
        ring
      · rw [powModAux_eq fuel _ _ m _ hm (by omega) hacc, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1; conv_rhs => rw [show e = 2 * (e / 2) by omega, pow_mul, sq]

private def powMod (b e m : ℕ) : ℕ := powModAux 16 b e m 1

private theorem powMod_eq {b e m : ℕ} (hm : 1 < m) (he : e < 65536) : powMod b e m = b ^ e % m := by
  dsimp only [powMod]; rw [powModAux_eq 16 b e m 1 hm (by omega) hm, one_mul]

private def stripP (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p = 0 then stripP p fuel (x / p) else x

private theorem stripP_spec (p : ℕ) (hp : 2 ≤ p) : ∀ fuel x, 1 ≤ x → x < 2 ^ fuel →
    1 ≤ stripP p fuel x ∧ stripP p fuel x ≤ x ∧ stripP p fuel x ∣ x ∧ (∃ k, x = p ^ k * stripP p fuel x) ∧ ¬ (p ∣ stripP p fuel x)
  | 0, x, _, hxf => by simp only [pow_zero] at hxf; omega
  | fuel + 1, x, hx1, hxf => by
      unfold stripP; split_ifs with h0
      · have hdiv : p ∣ x := Nat.dvd_of_mod_eq_zero h0
        have hx'f : x / p < 2 ^ fuel := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hxf; have := Nat.mul_le_mul_right (2 ^ fuel) hp; omega)
        obtain ⟨h1, hle, hd, ⟨k, hk⟩, hnd⟩ := stripP_spec p hp fuel (x / p) (Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by omega)) hx'f
        exact ⟨h1, le_trans hle (Nat.div_le_self x p), dvd_trans hd (Nat.div_dvd_of_dvd hdiv), ⟨k + 1, by rw [pow_succ', mul_assoc, ← hk, Nat.mul_div_cancel' hdiv]⟩, hnd⟩
      · exact ⟨hx1, le_rfl, dvd_rfl, ⟨0, by simp only [pow_zero, one_mul]⟩, fun hd ↦ h0 (Nat.mod_eq_zero_of_dvd hd)⟩

private def firstP (u : ℕ) : ℕ :=
  if u % 7 = 0 then 7 else if u % 11 = 0 then 11 else if u % 13 = 0 then 13 else if u % 17 = 0 then 17 else if u % 19 = 0 then 19 else u

private theorem firstP_spec {u : ℕ} (hu1 : 1 < u) (hu460 : u ≤ 460) (h2 : ¬ 2 ∣ u) (h3 : ¬ 3 ∣ u) (h5 : ¬ 5 ∣ u) :
    (firstP u).Prime ∧ firstP u ∣ u ∧ 7 ≤ firstP u := by
  unfold firstP; split_ifs with h7 h11 h13 h17 h19
  · exact ⟨by decide, Nat.dvd_of_mod_eq_zero h7, by decide⟩
  · exact ⟨by decide, Nat.dvd_of_mod_eq_zero h11, by decide⟩
  · exact ⟨by decide, Nat.dvd_of_mod_eq_zero h13, by decide⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h17, by decide⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h19, by decide⟩
  · have hu2 : u % 2 ≠ 0 := fun h ↦ h2 (Nat.dvd_of_mod_eq_zero h); have hu3 : u % 3 ≠ 0 := fun h ↦ h3 (Nat.dvd_of_mod_eq_zero h); have hu5 : u % 5 ≠ 0 := fun h ↦ h5 (Nat.dvd_of_mod_eq_zero h)
    have hu7 : 7 ≤ u := by by_contra hlt; rcases (show u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨?_, dvd_rfl, hu7⟩
    by_contra hnp; have hmf := Nat.minFac_prime (by omega : u ≠ 1); have hmd := Nat.minFac_dvd u; have hsq := Nat.minFac_sq_le_self (by omega) hnp; rw [sq] at hsq
    have hge23 : 23 ≤ u.minFac := by
      have hne : u.minFac ≠ 2 ∧ u.minFac ≠ 3 ∧ u.minFac ≠ 5 ∧ u.minFac ≠ 7 ∧ u.minFac ≠ 11 ∧ u.minFac ≠ 13 ∧ u.minFac ≠ 17 ∧ u.minFac ≠ 19 :=
        ⟨fun h ↦ h2 (h ▸ hmd), fun h ↦ h3 (h ▸ hmd), fun h ↦ h5 (h ▸ hmd), fun h ↦ h7 (Nat.mod_eq_zero_of_dvd (h ▸ hmd)),
         fun h ↦ h11 (Nat.mod_eq_zero_of_dvd (h ▸ hmd)), fun h ↦ h13 (Nat.mod_eq_zero_of_dvd (h ▸ hmd)),
         fun h ↦ h17 (Nat.mod_eq_zero_of_dvd (h ▸ hmd)), fun h ↦ h19 (Nat.mod_eq_zero_of_dvd (h ▸ hmd))⟩
      have h9 : u.minFac ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ hmf); have h15 : u.minFac ≠ 15 := fun h ↦ (by decide : ¬ Nat.Prime 15) (h ▸ hmf)
      have h21 : u.minFac ≠ 21 := fun h ↦ (by decide : ¬ Nat.Prime 21) (h ▸ hmf); have := hmf.two_le; have := Nat.odd_iff.mp (hmf.odd_of_ne_two hne.1); omega
    have := Nat.mul_le_mul hge23 hge23; omega

private def divs4a : List ℕ := [7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 73, 79, 83, 89, 103, 107, 113, 131, 151, 157, 163, 179, 191, 227, 239, 241, 281, 409]
private def divs4b : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 67, 83, 89, 113, 131, 139]

private def check4a (m : ℕ) : Bool :=
  let q := 1 + 1020 * m; let u := stripP 17 10 (stripP 5 10 (stripP 3 10 (stripP 2 10 m)))
  if u == 1 then true else let p4 := firstP u; let u1 := stripP p4 10 u
  if 1 < u1 then true else if divs4a.any (fun d ↦ decide (1 < d ∧ d < q) && (q % d == 0)) then true
  else (powMod 3 3 q != 1) && (powMod 3 5 q != 1) && (powMod 3 17 q != 1) && (powMod 3 p4 q != 1)

private def check4b (m : ℕ) : Bool :=
  let q := 1 + 60 * m; let u := stripP 5 10 (stripP 3 10 (stripP 2 10 m))
  if u == 1 then true else let p1 := firstP u; let u1 := stripP p1 10 u
  if u1 == 1 then true else let p2 := firstP u1; let u2 := stripP p2 10 u1
  if 1 < u2 then true else if divs4b.any (fun d ↦ decide (1 < d ∧ d < q) && (q % d == 0)) then true
  else (powMod 3 3 q != 1) && (powMod 3 5 q != 1) && (powMod 3 p1 q != 1) && (powMod 3 p2 q != 1)

private theorem prime_eq_of_dvd_pow_ft3 {ℓ p k : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hd : ℓ ∣ p ^ k) : ℓ = p :=
  (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow hd)

private theorem prime_dvd_235_ft3 {ℓ a b c : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hd : ℓ ∣ 2 ^ a * 3 ^ b * 5 ^ c) : ℓ = 3 ∨ ℓ = 5 :=
  (hℓ.dvd_mul.mp hd).elim (fun h ↦ (hℓ.dvd_mul.mp h).elim (fun h' ↦ absurd (prime_eq_of_dvd_pow_ft3 hℓ Nat.prime_two h') hℓ2)
    fun h' ↦ Or.inl (prime_eq_of_dvd_pow_ft3 hℓ Nat.prime_three h')) fun h ↦ Or.inr (prime_eq_of_dvd_pow_ft3 hℓ (by decide) h)

private theorem strip235_spec_ft3 {m : ℕ} (hm1 : 1 ≤ m) (hm460 : m ≤ 460) :
    let u := stripP 5 10 (stripP 3 10 (stripP 2 10 m))
    1 ≤ u ∧ u ≤ m ∧ u ∣ m ∧ ¬ 2 ∣ u ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ∃ k2 k3 k5, 60 * m = (2 ^ (k2 + 2) * 3 ^ (k3 + 1) * 5 ^ (k5 + 1)) * u := by
  obtain ⟨h2a, h2b, h2c, ⟨k2, hk2⟩, h2nd⟩ := stripP_spec 2 (by decide) 10 m hm1 (by omega)
  obtain ⟨h3a, h3b, h3c, ⟨k3, hk3⟩, h3nd⟩ := stripP_spec 3 (by decide) 10 (stripP 2 10 m) h2a (by omega)
  obtain ⟨h5a, h5b, h5c, ⟨k5, hk5⟩, h5nd⟩ := stripP_spec 5 (by decide) 10 (stripP 3 10 (stripP 2 10 m)) h3a (by omega)
  refine ⟨h5a, le_trans h5b (le_trans h3b h2b), dvd_trans h5c (dvd_trans h3c h2c),
    fun hd ↦ h2nd (dvd_trans hd (dvd_trans h5c h3c)), fun hd ↦ h3nd (dvd_trans hd h5c), h5nd, k2, k3, k5, ?_⟩
  conv_lhs => rw [hk2, hk3, hk5]
  ring

private theorem five_odd_primes_contra_ft3 {N : ℕ} (a b c d e : ℕ) (hN : N ≠ 0) (hω : omegaOdd N = 4)
    (ha : a.Prime ∧ a ≠ 2 ∧ a ∣ N) (hb : b.Prime ∧ b ≠ 2 ∧ b ∣ N) (hc : c.Prime ∧ c ≠ 2 ∧ c ∣ N) (hd : d.Prime ∧ d ≠ 2 ∧ d ∣ N) (he : e.Prime ∧ e ≠ 2 ∧ e ∣ N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : False := by
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ N.primeFactors.erase 2 := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rw [mem_erase, Nat.mem_primeFactors]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨ha.2.1, ha.1, ha.2.2, hN⟩
    · exact ⟨hb.2.1, hb.1, hb.2.2, hN⟩
    · exact ⟨hc.2.1, hc.1, hc.2.2, hN⟩
    · exact ⟨hd.2.1, hd.1, hd.2.2, hN⟩
    · exact ⟨he.2.1, he.1, he.2.2, hN⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega), card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega), card_pair hde] at hcard; unfold omegaOdd at hω; omega

private theorem divs_any_contra_ft3 {q : ℕ} {ds : List ℕ} (hq : q.Prime) (h : ds.any (fun d ↦ decide (1 < d ∧ d < q) && (q % d == 0)) = true) : False := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega

private theorem powMod_four_contra_ft3 {q p1 p2 ℓ : ℕ} (hq : 1 < q) (hp1 : p1 < 65536) (hp2 : p2 < 65536)
    (hchk : ((powMod 3 3 q != 1) && (powMod 3 5 q != 1) && (powMod 3 p1 q != 1) && (powMod 3 p2 q != 1)) = true) (hℓ : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = p1 ∨ ℓ = p2) (h3ℓ : 3 ^ ℓ % q = 1) : False := by
  simp only [Bool.and_eq_true, bne_iff_ne] at hchk
  rcases hℓ with rfl | rfl | rfl | rfl
  · exact hchk.1.1.1 (by rw [powMod_eq hq (by decide)]; exact h3ℓ)
  · exact hchk.1.1.2 (by rw [powMod_eq hq (by decide)]; exact h3ℓ)
  · exact hchk.1.2 (by rw [powMod_eq hq hp1]; exact h3ℓ)
  · exact hchk.2 (by rw [powMod_eq hq hp2]; exact h3ℓ)

private theorem check4a_sound {m : ℕ} (hm1 : 1 ≤ m) (hm192 : m ≤ 192) (hchk : check4a m = true)
    (hq : (1 + 1020 * m).Prime) (hω : omegaOdd (1020 * m) = 4) (h3 : ∃ ℓ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 1020 * m ∧ 3 ^ ℓ % (1 + 1020 * m) = 1) : False := by
  obtain ⟨h5a, h5b, h5c, h5nd2, h5nd3, h5nd5, k2, k3, k5, h60m⟩ := strip235_spec_ft3 hm1 (by omega); set u5 := stripP 5 10 (stripP 3 10 (stripP 2 10 m))
  obtain ⟨h17a, h17b, h17c, ⟨k17, hk17⟩, h17nd⟩ := stripP_spec 17 (by decide) 10 u5 h5a (by omega); set u := stripP 17 10 u5
  have hu_dvd : u ∣ m := dvd_trans h17c h5c; have hu_nd2 : ¬ 2 ∣ u := fun hd ↦ h5nd2 (dvd_trans hd h17c)
  have hu_nd3 : ¬ 3 ∣ u := fun hd ↦ h5nd3 (dvd_trans hd h17c); have hu_nd5 : ¬ 5 ∣ u := fun hd ↦ h5nd5 (dvd_trans hd h17c)
  have hm_eq : 1020 * m = (2 ^ (k2 + 2) * 3 ^ (k3 + 1) * 5 ^ (k5 + 1) * 17 ^ (k17 + 1)) * u := by
    calc 1020 * m = 17 * (60 * m) := by ring
      _ = 17 * ((2 ^ (k2 + 2) * 3 ^ (k3 + 1) * 5 ^ (k5 + 1)) * (17 ^ k17 * u)) := by rw [h60m, hk17]
      _ = _ := by ring
  unfold check4a at hchk; change (if u == 1 then true else _) = true at hchk
  by_cases hu1 : u = 1
  · have hsub : (1020 * m).primeFactors.erase 2 ⊆ {3, 5, 17} := fun p hp ↦ by
      obtain ⟨hp2, hpf⟩ := mem_erase.mp hp; have hpp := Nat.prime_of_mem_primeFactors hpf; have hd := Nat.dvd_of_mem_primeFactors hpf; rw [hm_eq, hu1, mul_one] at hd
      simp only [mem_insert, mem_singleton]; exact (hpp.dvd_mul.mp hd).elim (fun h ↦ (prime_dvd_235_ft3 hpp hp2 h).elim Or.inl (Or.inr ∘ Or.inl)) fun h ↦ Or.inr (Or.inr (prime_eq_of_dvd_pow_ft3 hpp (by norm_num) h))
    have hc := card_le_card hsub; rw [show ({3, 5, 17} : Finset ℕ).card = 3 by decide] at hc; unfold omegaOdd at hω; omega
  · simp only [beq_iff_eq, hu1, ↓reduceIte] at hchk
    obtain ⟨hp4, hp4d, hp47⟩ := firstP_spec (by omega) (by omega) hu_nd2 hu_nd3 hu_nd5; set p4 := firstP u
    obtain ⟨h1a, _, h1c, ⟨k4, hk4⟩, h1nd⟩ := stripP_spec p4 hp4.two_le 10 u h17a (by omega); set u1 := stripP p4 10 u
    by_cases hu1_gt : 1 < u1
    · obtain ⟨p5, hp5p, hp5d⟩ := Nat.exists_prime_and_dvd (by omega : u1 ≠ 1); have hp5_u : p5 ∣ u := dvd_trans hp5d h1c
      exact five_odd_primes_contra_ft3 3 5 17 p4 p5 (by omega) hω ⟨by decide, by decide, dvd_mul_of_dvd_left (by decide) m⟩ ⟨by decide, by decide, dvd_mul_of_dvd_left (by decide) m⟩
        ⟨by norm_num, by decide, dvd_mul_of_dvd_left (by decide) m⟩ ⟨hp4, by omega, dvd_mul_of_dvd_right (dvd_trans hp4d hu_dvd) 1020⟩
        ⟨hp5p, fun h ↦ hu_nd2 (h ▸ hp5_u), dvd_mul_of_dvd_right (dvd_trans hp5_u hu_dvd) 1020⟩ (by decide) (by decide) (by omega) (fun h ↦ hu_nd3 (h ▸ hp5_u))
        (by decide) (by omega) (fun h ↦ hu_nd5 (h ▸ hp5_u)) (fun h ↦ h17nd (h ▸ hp4d)) (fun h ↦ h17nd (h ▸ hp5_u)) (fun h ↦ h1nd (h ▸ hp5d))
    · have hu1_eq1 : u1 = 1 := by omega
      simp only [hu1_gt, ↓reduceIte] at hchk; split_ifs at hchk with hcomp
      · exact divs_any_contra_ft3 hq hcomp
      · obtain ⟨ℓ, hℓp, hℓo, hℓd, h3ℓ⟩ := h3; rw [hm_eq, hk4, hu1_eq1, mul_one] at hℓd
        exact powMod_four_contra_ft3 (by omega) (by decide) (by have := Nat.le_of_dvd (by omega) hp4d; omega) hchk
          ((hℓp.dvd_mul.mp hℓd).elim (fun h ↦ (hℓp.dvd_mul.mp h).elim (fun h' ↦ (prime_dvd_235_ft3 hℓp (by have := Nat.odd_iff.mp hℓo; omega) h').elim Or.inl (Or.inr ∘ Or.inl))
            fun h' ↦ Or.inr (Or.inr (Or.inl (prime_eq_of_dvd_pow_ft3 hℓp (by norm_num) h')))) fun h ↦ Or.inr (Or.inr (Or.inr (prime_eq_of_dvd_pow_ft3 hℓp hp4 h)))) h3ℓ

private theorem check4b_sound {m : ℕ} (hm1 : 1 ≤ m) (hm460 : m ≤ 460) (hchk : check4b m = true)
    (hq : (1 + 60 * m).Prime) (hω : omegaOdd (60 * m) = 4) (h3 : ∃ ℓ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 60 * m ∧ 3 ^ ℓ % (1 + 60 * m) = 1) : False := by
  obtain ⟨h5a, h5b, hu_dvd, hu_nd2, hu_nd3, h5nd, k2, k3, k5, hm_eq⟩ := strip235_spec_ft3 hm1 hm460
  set u := stripP 5 10 (stripP 3 10 (stripP 2 10 m)); unfold check4b at hchk; change (if u == 1 then true else _) = true at hchk
  by_cases hu1 : u = 1
  · have hsub : (60 * m).primeFactors.erase 2 ⊆ {3, 5} := fun p hp ↦ by
      obtain ⟨hp2, hpf⟩ := mem_erase.mp hp; have hd := Nat.dvd_of_mem_primeFactors hpf; rw [hm_eq, hu1, mul_one] at hd
      simp only [mem_insert, mem_singleton]; exact prime_dvd_235_ft3 (Nat.prime_of_mem_primeFactors hpf) hp2 hd
    have hc := card_le_card hsub; rw [show ({3, 5} : Finset ℕ).card = 2 by decide] at hc; unfold omegaOdd at hω; omega
  · simp only [beq_iff_eq, hu1, ↓reduceIte] at hchk
    obtain ⟨hp1, hp1d, hp17⟩ := firstP_spec (by omega) (by omega) hu_nd2 hu_nd3 h5nd; set p1 := firstP u
    obtain ⟨h1a, h1b, h1c, ⟨k1, hk1⟩, h1nd⟩ := stripP_spec p1 hp1.two_le 10 u h5a (by omega); set u1 := stripP p1 10 u
    by_cases hu1_eq1 : u1 = 1
    · have hsub : (60 * m).primeFactors.erase 2 ⊆ {3, 5, p1} := fun p hp ↦ by
        obtain ⟨hp2, hpf⟩ := mem_erase.mp hp; have hpp := Nat.prime_of_mem_primeFactors hpf; have hd := Nat.dvd_of_mem_primeFactors hpf; rw [hm_eq, hk1, hu1_eq1, mul_one] at hd
        simp only [mem_insert, mem_singleton]; exact (hpp.dvd_mul.mp hd).elim (fun h ↦ (prime_dvd_235_ft3 hpp hp2 h).elim Or.inl (Or.inr ∘ Or.inl)) fun h ↦ Or.inr (Or.inr (prime_eq_of_dvd_pow_ft3 hpp hp1 h))
      have hc := card_le_card hsub; have : ({3, 5, p1} : Finset ℕ).card ≤ 3 := le_trans (card_insert_le _ _) (Nat.succ_le_succ (card_insert_le _ _)); unfold omegaOdd at hω; omega
    · simp only [hu1_eq1, ↓reduceIte] at hchk
      obtain ⟨hp2, hp2d, hp27⟩ := firstP_spec (by omega) (by omega) (fun hd ↦ hu_nd2 (dvd_trans hd h1c)) (fun hd ↦ hu_nd3 (dvd_trans hd h1c)) (fun hd ↦ h5nd (dvd_trans hd h1c))
      set p2 := firstP u1; obtain ⟨_, _, h2c', ⟨k2', hk2'⟩, h2nd'⟩ := stripP_spec p2 hp2.two_le 10 u1 h1a (by omega); set u2' := stripP p2 10 u1
      by_cases hu2_gt : 1 < u2'
      · obtain ⟨p3, hp3p, hp3d⟩ := Nat.exists_prime_and_dvd (by omega : u2' ≠ 1); have hp3_u1 : p3 ∣ u1 := dvd_trans hp3d h2c'; have hp3_u : p3 ∣ u := dvd_trans hp3_u1 h1c
        exact five_odd_primes_contra_ft3 3 5 p1 p2 p3 (by omega) hω ⟨by decide, by decide, dvd_mul_of_dvd_left (by decide) m⟩ ⟨by decide, by decide, dvd_mul_of_dvd_left (by decide) m⟩
          ⟨hp1, by omega, dvd_mul_of_dvd_right (dvd_trans hp1d hu_dvd) 60⟩ ⟨hp2, by omega, dvd_mul_of_dvd_right (dvd_trans (dvd_trans hp2d h1c) hu_dvd) 60⟩
          ⟨hp3p, fun h ↦ hu_nd2 (h ▸ hp3_u), dvd_mul_of_dvd_right (dvd_trans hp3_u hu_dvd) 60⟩ (by decide) (by omega) (by omega) (fun h ↦ hu_nd3 (h ▸ hp3_u))
          (by omega) (by omega) (fun h ↦ h5nd (h ▸ hp3_u)) (fun h ↦ h1nd (h ▸ hp2d)) (fun h ↦ h1nd (h ▸ hp3_u1)) (fun h ↦ h2nd' (h ▸ hp3d))
      · have hu2_eq1 : u2' = 1 := by omega
        simp only [hu2_gt, ↓reduceIte] at hchk; split_ifs at hchk with hcomp
        · exact divs_any_contra_ft3 hq hcomp
        · obtain ⟨ℓ, hℓp, hℓo, hℓd, h3ℓ⟩ := h3; rw [hm_eq, hk1, hk2', hu2_eq1, mul_one] at hℓd
          exact powMod_four_contra_ft3 (by omega) (by have := Nat.le_of_dvd (by omega) hp1d; omega) (by have := Nat.le_of_dvd (by omega) hp2d; omega) hchk
            ((hℓp.dvd_mul.mp hℓd).elim (fun h ↦ (prime_dvd_235_ft3 hℓp (by have := Nat.odd_iff.mp hℓo; omega) h).elim Or.inl (Or.inr ∘ Or.inl))
              fun h ↦ (hℓp.dvd_mul.mp h).elim (fun h' ↦ Or.inr (Or.inr (Or.inl (prime_eq_of_dvd_pow_ft3 hℓp hp1 h')))) fun h' ↦ Or.inr (Or.inr (Or.inr (prime_eq_of_dvd_pow_ft3 hℓp hp2 h')))) h3ℓ

private theorem check4a_all : ∀ m, 5 ≤ m → m ≤ 192 → check4a m = true := by
  have c1 : (List.range 95).all (fun i ↦ check4a (5 + i)) = true := by decide
  have c2 : (List.range 93).all (fun i ↦ check4a (100 + i)) = true := by decide
  intro m hm1 hm2; by_cases h : m < 100
  · simpa only [show 5 + (m - 5) = m by omega] using List.all_eq_true.mp c1 (m - 5) (List.mem_range.mpr (by omega))
  · simpa only [show 100 + (m - 100) = m by omega] using List.all_eq_true.mp c2 (m - 100) (List.mem_range.mpr (by omega))

private theorem check4b_all : ∀ m, 77 ≤ m → m ≤ 460 → check4b m = true := by
  have c1 : (List.range 129).all (fun i ↦ check4b (77 + i)) = true := by decide
  have c2 : (List.range 128).all (fun i ↦ check4b (206 + i)) = true := by decide
  have c3 : (List.range 127).all (fun i ↦ check4b (334 + i)) = true := by decide
  intro m hm1 hm2; by_cases h1 : m < 206
  · simpa only [show 77 + (m - 77) = m by omega] using List.all_eq_true.mp c1 (m - 77) (List.mem_range.mpr (by omega))
  · by_cases h2 : m < 334
    · simpa only [show 206 + (m - 206) = m by omega] using List.all_eq_true.mp c2 (m - 206) (List.mem_range.mpr (by omega))
    · simpa only [show 334 + (m - 334) = m by omega] using List.all_eq_true.mp c3 (m - 334) (List.mem_range.mpr (by omega))

/-! ### Block 2 — Annihilation of `ω_odd(q - 1) = 4`: `5 ≤ ω_odd(q - 1)`, `43891 / 78541 / 106261 ≤ q` -/

private theorem nb_gen_eq_ft3 {n q q' : ℕ} (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors)
    (hq' : q' ∈ P.m.primeFactors) (hu : P.u = q ^ P.m.factorization q) (hu' : P.u = q' ^ P.m.factorization q') : q = q' := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq
  have he1 : 1 ≤ P.m.factorization q := (hq_pr.dvd_iff_one_le_factorization (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  exact (Nat.prime_dvd_prime_iff_eq hq_pr (Nat.prime_of_mem_primeFactors hq')).mp (hq_pr.dvd_of_dvd_pow (by rw [← hu', hu]; exact dvd_pow_self q (by omega)))

private theorem totient_anti_ft3 {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) : (y : ℚ) / ((y : ℚ) - 1) ≤ (x : ℚ) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := (by exact_mod_cast hx); have hxy' : (x : ℚ) ≤ y := (by exact_mod_cast hxy); rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private theorem prod_four_odd_primes_ge_ft3 {S : Finset ℕ} (h4 : 4 ≤ S.card) (hS : ∀ r ∈ S, r.Prime ∧ Odd r ∧ 3 ≤ r) : 1155 ≤ ∏ r ∈ S, r :=
  le_trans (by decide : 1155 ≤ ∏ b ∈ ({3, 5, 7, 11} : Finset ℕ), b)
    (finset_prod_ge_of_card (M := 11) (by decide) (by rw [show ({3, 5, 7, 11} : Finset ℕ).card = 4 by decide]; exact h4) (by decide) fun r hr ↦ by
      obtain ⟨hrS, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨rp, ro, r3⟩ := hS r hrS; simp only [mem_insert, mem_singleton, not_or] at hrnB
      have : r ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ rp); have := Nat.odd_iff.mp ro; omega)

private theorem q_ge_of_comp_mul_ft3 {q d a b B : ℕ} (hq : q.Prime) (hd : d ∣ q - 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a * b = d + 1) (hB : B ≤ 2 * d) : B + 1 ≤ q := by
  rcases hd with ⟨t, ht⟩; have hq2 := hq.two_le; have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; omega
  have ht1 : t ≠ 1 := by rintro rfl; rw [mul_one] at ht; have hqab : q = a * b := (by omega); rcases hq.eq_one_or_self_of_dvd a ⟨b, hqab⟩ with h | h <;> nlinarith
  have h2d : 2 * d ≤ d * t := (by rw [mul_comm]; exact Nat.mul_le_mul_left d (by omega)); omega

/-- **[Block 2 — Main Theorem]** Annihilation of `ω_odd(q - 1) = 4`: `5 ≤ omegaOdd (q - 1)`, `43891 ≤ q`, `78541 ≤ q`, and `P.m.factorization q = 8 → 106261 ≤ q`. -/
theorem narrow_band_omega_odd_q_sub_one_ge_five (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    5 ≤ omegaOdd (q - 1) ∧ 43891 ≤ q ∧ (q % 4 = 1 → 78541 ≤ q) ∧ 78541 ≤ q ∧ (P.m.factorization q = 8 → 106261 ≤ q) := by
  obtain ⟨hω4, _, _, hq4621, hnot3⟩ := narrow_band_omega_odd_q_sub_one_ge_four n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  obtain ⟨H, hH_sub, hH_card, hH_small, hH_info, hH_lt2, hcontra⟩ := narrow_band_head_split hodd hperf P hα1 hm_lt hq_mem hu_eq
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, hq'7, he'2, _, hu'_eq, _, hp_eq, h2v2, _, _, hcomp⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' := nb_gen_eq_ft3 P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd := hq_pr.odd_of_ne_two (by omega); have h2_dvd : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hq_odd; omega)
  have hcas := narrow_band_small_prime_mod_cascade n hodd hperf P hα1 hm_lt q hq_mem hu_eq; have hnp : ∀ {k x : ℕ}, ¬ Nat.Prime k → x.Prime → x ≠ k := fun hk hx h ↦ hk (h ▸ hx)
  have hω5 : 5 ≤ omegaOdd (q - 1) := by
    by_contra hlt; have hω_eq4 : omegaOdd (q - 1) = 4 := by unfold omegaOdd at hlt ⊢; omega
    have h3n : 3 ∣ n := by by_contra hno; have := (hnot3 hno).1; unfold omegaOdd at hω_eq4; omega
    have h3v := (dris_narrow_band_mod_four_three_and_three_dvd_obstruction n hodd hperf P hα1 hm_lt q hq_mem hu_eq hp_eq h2v2 hq'7 he'2 hcomp).2.1.mp h3n
    have h3H : 3 ∈ H := hH_small 3 h3v (by omega)
    have h3_ord : ∃ ℓ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ q - 1 ∧ 3 ^ ℓ % q = 1 := by
      obtain ⟨c, hc1, _, hc_eq⟩ := hcomp 3 h3v; have hf1 : 1 ≤ P.v.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization P.hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors h3v)
      obtain ⟨hℓp, hℓd, _, _⟩ := sigma_even_pow_eq_prime_pow_prime_index hq_pr hq_odd Nat.prime_three (by decide) hf1 hc1 hc_eq
      refine ⟨2 * P.v.factorization 3 + 1, hℓp, ⟨P.v.factorization 3, rfl⟩, hℓd, ?_⟩
      have hg := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * P.v.factorization 3); rw [hc_eq] at hg
      rcases dvd_pow_self q (by omega : c ≠ 0) with ⟨w, hw⟩; rw [← hg, hw, show (3 - 1) * (q * w) = q * ((3 - 1) * w) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq_pr.one_lt]
    by_cases hcard3 : H.card ≤ 3
    · have hU : ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) ≤ 255 / 128 := by
        by_cases h5H : 5 ∈ H
        · refine le_trans (finset_totient_prod_le_of_card (B := {3, 5, 17}) (M := 17) (by decide) (by rw [show ({3, 5, 17} : Finset ℕ).card = 3 by decide]; exact hcard3) (by decide) fun r hr ↦ ?_)
            (by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num)
          obtain ⟨hrH, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨rp, ro, r3⟩ := hH_info r hrH; simp only [mem_insert, mem_singleton, not_or] at hrnB
          by_contra hlt17; have := hnp (k := 15) (by decide) rp; have hr13 : r ≤ 13 := by have := Nat.odd_iff.mp ro; omega
          have hsub3 : ({3, 5, r} : Finset ℕ) ⊆ H := fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hge := prod_le_prod_of_subset_of_one_le₀ (f := fun x : ℕ ↦ (x : ℚ) / ((x : ℚ) - 1)) hsub3
            (fun x hx ↦ by have : (2 : ℚ) ≤ x := (by exact_mod_cast (hH_info x (hsub3 hx)).1.two_le); exact div_nonneg (by linarith) (by linarith))
            (fun x hx _ ↦ by have : (2 : ℚ) ≤ x := (by exact_mod_cast (hH_info x hx).1.two_le); rw [one_le_div (by linarith)]; linarith)
          rw [prod_insert (by simp only [mem_insert, mem_singleton]; omega), prod_pair (Ne.symm hrnB.2.1)] at hge
          have hmul := mul_le_mul_of_nonneg_left (totient_anti_ft3 rp.two_le hr13) (by norm_num : (0 : ℚ) ≤ ((3 : ℚ) / (3 - 1)) * ((5 : ℚ) / (5 - 1)))
          have hge' : ((3 : ℚ) / (3 - 1)) * ((5 : ℚ) / (5 - 1)) * ((r : ℚ) / ((r : ℚ) - 1)) ≤ ∏ x ∈ H, (x : ℚ) / ((x : ℚ) - 1) := by push_cast at hge; linarith
          norm_num at hmul; linarith
        · refine le_trans (finset_totient_prod_le_of_card (B := {3, 7, 11}) (M := 11) (by decide) (by rw [show ({3, 7, 11} : Finset ℕ).card = 3 by decide]; exact hcard3) (by decide) fun r hr ↦ by
              obtain ⟨hrH, hrnB⟩ := mem_sdiff.mp hr; obtain ⟨rp, ro, r3⟩ := hH_info r hrH; simp only [mem_insert, mem_singleton, not_or] at hrnB
              have : r ≠ 5 := fun h ↦ h5H (h ▸ hrH); have := hnp (k := 9) (by decide) rp; have := Nat.odd_iff.mp ro; omega)
            (by simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; norm_num)
      exact hcontra 4621 4 (255 / 128) (by decide) hq4621 hω_eq4.le hU (by norm_num) (by norm_num)
    · have hcard4 : H.card = 4 := by omega
      set L := H.sort (· ≤ ·); have hL_len : L.length = 4 := by rw [Finset.length_sort, hcard4]
      have hL_lt : L.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
        lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort H (· ≤ ·))) i j hi hj hij) ((List.pairwise_iff_getElem.mp (Finset.sort_nodup H (· ≤ ·))) i j hi hj hij)
      rcases hLeq : L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try (have := congrArg List.length hLeq; simp only [List.length_nil, List.length_cons] at this; omega)
      rw [hLeq] at hL_lt; simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL_lt
      have hH_eq : H = {a, b, c, d} := by ext x; rw [← Finset.mem_sort (· ≤ ·)]; change x ∈ L ↔ _; rw [hLeq]; simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
      have ha := hH_info a (by simp only [hH_eq, mem_insert, true_or]); have hb := hH_info b (by simp only [hH_eq, mem_insert, mem_singleton, true_or, or_true])
      have hc := hH_info c (by simp only [hH_eq, mem_insert, mem_singleton, true_or, or_true]); have hd := hH_info d (by simp only [hH_eq, mem_insert, mem_singleton, or_true])
      have ha3 : a = 3 := by have h3m : 3 ∈ ({a, b, c, d} : Finset ℕ) := hH_eq ▸ h3H; simp only [mem_insert, mem_singleton] at h3m; rcases h3m with h | h | h | h <;> omega
      have h4prod : ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) = ((a : ℚ) / (a - 1)) * ((b : ℚ) / (b - 1)) * ((c : ℚ) / (c - 1)) * ((d : ℚ) / (d - 1)) := by
        rw [hH_eq, prod_insert (by simp only [mem_insert, mem_singleton]; omega), prod_insert (by simp only [mem_insert, mem_singleton]; omega), prod_pair (by omega)]; ring
      have h4lt2 : ((a : ℚ) / (a - 1)) * ((b : ℚ) / (b - 1)) * ((c : ℚ) / (c - 1)) * ((d : ℚ) / (d - 1)) < 2 := h4prod ▸ hH_lt2
      have hnn : ∀ x : ℕ, 2 ≤ x → (0 : ℚ) ≤ (x : ℚ) / ((x : ℚ) - 1) := fun x hx ↦ by have : (2 : ℚ) ≤ x := (by exact_mod_cast hx); exact div_nonneg (by linarith) (by linarith)
      have hdom4 : ∀ A B C D : ℕ, 2 ≤ A → 2 ≤ B → 2 ≤ C → 2 ≤ D → A ≤ a → B ≤ b → C ≤ c → D ≤ d →
          ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) ≤ ((A : ℚ) / (A - 1)) * ((B : ℚ) / (B - 1)) * ((C : ℚ) / (C - 1)) * ((D : ℚ) / (D - 1)) :=
        fun A B C D hA hB hC hD ha' hb' hc' hd' ↦ h4prod ▸ mul_le_mul (mul_le_mul (mul_le_mul (totient_anti_ft3 hA ha') (totient_anti_ft3 hB hb') (hnn b hb.1.two_le) (hnn A hA))
          (totient_anti_ft3 hC hc') (hnn c hc.1.two_le) (mul_nonneg (hnn A hA) (hnn B hB))) (totient_anti_ft3 hD hd') (hnn d hd.1.two_le) (mul_nonneg (mul_nonneg (hnn A hA) (hnn B hB)) (hnn C hC))
      have hlb_d : ∀ A B C D : ℕ, a = A → b = B → c = C → d ≤ D → (2 : ℚ) ≤ ((A : ℚ) / (A - 1)) * ((B : ℚ) / (B - 1)) * ((C : ℚ) / (C - 1)) * ((D : ℚ) / (D - 1)) → False := by
        rintro A B C D rfl rfl rfl hdD h2; exact not_lt_of_ge (le_trans h2 (mul_le_mul_of_nonneg_left (totient_anti_ft3 hd.1.two_le hdD) (mul_nonneg (mul_nonneg (hnn a ha.1.two_le) (hnn b hb.1.two_le)) (hnn c hc.1.two_le)))) h4lt2
      by_cases hb5 : b = 5
      · have h5H : 5 ∈ H := by simp only [hH_eq, hb5, mem_insert, mem_singleton, true_or, or_true]
        have hc17 : 17 ≤ c := by
          by_contra hlt17; have := hnp (k := 15) (by decide) hc.1; have hc13 : c ≤ 13 := by have := Nat.odd_iff.mp hc.2.1; omega
          have hd_ge1 : (1 : ℚ) ≤ (d : ℚ) / (d - 1) := by have : (2 : ℚ) ≤ d := (by exact_mod_cast hd.1.two_le); rw [one_le_div (by linarith)]; linarith
          have h1 := totient_anti_ft3 hc.1.two_le hc13; rw [ha3, hb5] at h4lt2; norm_num at h4lt2 h1; nlinarith
        by_cases hc_eq17 : c = 17
        · have h17H : 17 ∈ H := by simp only [hH_eq, hc_eq17, mem_insert, mem_singleton, true_or, or_true]
          have hd257 : 257 ≤ d := by by_contra hlt257; exact hlb_d 3 5 17 255 ha3 hb5 hc_eq17 (by have := Nat.odd_iff.mp hd.2.1; omega) (by norm_num)
          by_cases hq_hi : 196608 ≤ q
          · exact hcontra 196608 4 (65535 / 32768) (by decide) hq_hi hω_eq4.le (le_trans (hdom4 3 5 17 257 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hd257) (by norm_num)) (by norm_num) (by norm_num)
          · rcases (Nat.dvd_of_mod_eq_zero (by have := (hcas.1 h3v).1; have := (hcas.2.1 (hH_sub h5H)).1; have := (hcas.2.2.2 (hH_sub h17H)).1; omega) : 1020 ∣ q - 1) with ⟨m, hm⟩
            have hq_eq : q = 1 + 1020 * m := by omega
            exact check4a_sound (by omega) (by omega) (check4a_all m (by omega) (by omega)) (hq_eq ▸ hq_pr) (hm ▸ hω_eq4) (by rwa [← hq_eq, ← hm])
        · by_cases hc_eq19 : c = 19
          · have hd97 : 97 ≤ d := by by_contra hlt97; exact hlb_d 3 5 19 95 ha3 hb5 hc_eq19 (by have := Nat.odd_iff.mp hd.2.1; omega) (by norm_num)
            by_cases hq_hi : 27648 ≤ q
            · exact hcontra 27648 4 (9215 / 4608) (by decide) hq_hi hω_eq4.le (le_trans (hdom4 3 5 19 97 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hd97) (by norm_num)) (by norm_num) (by norm_num)
            · rcases (Nat.dvd_of_mod_eq_zero (by have := (hcas.1 h3v).1; have := (hcas.2.1 (hH_sub h5H)).1; omega) : 60 ∣ q - 1) with ⟨m, hm⟩
              have hq_eq : q = 1 + 60 * m := by omega
              exact check4b_sound (by omega) (by omega) (check4b_all m (by omega) (by omega)) (hq_eq ▸ hq_pr) (hm ▸ hω_eq4) (by rwa [← hq_eq, ← hm])
          · have hc23 : 23 ≤ c := by have := hnp (k := 21) (by decide) hc.1; have := Nat.odd_iff.mp hc.2.1; omega
            have hU : ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) ≤ 18285 / 9152 := by
              by_cases hc37 : 37 ≤ c
              · exact le_trans (hdom4 3 5 37 41 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hc37 (by have := hnp (k := 39) (by decide) hd.1; have := Nat.odd_iff.mp hd.2.1; omega)) (by norm_num)
              · have := hnp (k := 25) (by decide) hc.1; have := hnp (k := 27) (by decide) hc.1; have := hnp (k := 33) (by decide) hc.1; have := hnp (k := 35) (by decide) hc.1
                rcases (show c = 23 ∨ c = 29 ∨ c = 31 by have := Nat.odd_iff.mp hc.2.1; omega) with hc23e | hc29 | hc31
                · have hd53 : 53 ≤ d := by by_contra hlt53; have := hnp (k := 49) (by decide) hd.1; have := hnp (k := 51) (by decide) hd.1; exact hlb_d 3 5 23 47 ha3 hb5 hc23e (by have := Nat.odd_iff.mp hd.2.1; omega) (by norm_num)
                  exact le_trans (hdom4 3 5 23 53 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hd53) (by norm_num)
                · have hd37 : 37 ≤ d := by by_contra hlt37; have := hnp (k := 33) (by decide) hd.1; have := hnp (k := 35) (by decide) hd.1; exact hlb_d 3 5 29 31 ha3 hb5 hc29 (by have := Nat.odd_iff.mp hd.2.1; omega) (by norm_num)
                  exact le_trans (hdom4 3 5 29 37 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hd37) (by norm_num)
                · exact le_trans (hdom4 3 5 31 37 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by have := hnp (k := 33) (by decide) hd.1; have := hnp (k := 35) (by decide) hd.1; have := Nat.odd_iff.mp hd.2.1; omega)) (by norm_num)
            exact hcontra 4621 4 (18285 / 9152) (by decide) hq4621 hω_eq4.le hU (by norm_num) (by norm_num)
      · have hb7 : 7 ≤ b := by have := Nat.odd_iff.mp hb.2.1; omega
        have hU : ∏ r ∈ H, (r : ℚ) / ((r : ℚ) - 1) ≤ 319 / 160 := by
          by_cases hb11 : 11 ≤ b
          · exact le_trans (hdom4 3 11 13 17 (by decide) (by decide) (by decide) (by decide) (by omega) hb11 (by have := Nat.odd_iff.mp hc.2.1; omega) (by have := Nat.odd_iff.mp hc.2.1; have := hnp (k := 15) (by decide) hd.1; have := Nat.odd_iff.mp hd.2.1; omega)) (by norm_num)
          · have hb_eq7 : b = 7 := by have := hnp (k := 9) (by decide) hb.1; have := Nat.odd_iff.mp hb.2.1; omega
            have hc11 : 11 ≤ c := by have := hnp (k := 9) (by decide) hc.1; have := Nat.odd_iff.mp hc.2.1; omega
            by_cases hc17 : 17 ≤ c
            · exact le_trans (hdom4 3 7 17 19 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hc17 (by have := Nat.odd_iff.mp hd.2.1; omega)) (by norm_num)
            · have := hnp (k := 15) (by decide) hc.1
              rcases (show c = 11 ∨ c = 13 by have := Nat.odd_iff.mp hc.2.1; omega) with hc11e | hc13e
              · have hd29 : 29 ≤ d := by by_contra hlt29; have := hnp (k := 25) (by decide) hd.1; have := hnp (k := 27) (by decide) hd.1; exact hlb_d 3 7 11 23 ha3 hb_eq7 hc11e (by have := Nat.odd_iff.mp hd.2.1; omega) (by norm_num)
                exact le_trans (hdom4 3 7 11 29 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hd29) (by norm_num)
              · have hd23 : 23 ≤ d := by by_contra hlt23; have := hnp (k := 21) (by decide) hd.1; exact hlb_d 3 7 13 19 ha3 hb_eq7 hc13e (by have := Nat.odd_iff.mp hd.2.1; omega) (by norm_num)
                exact le_trans (hdom4 3 7 13 23 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hd23) (by norm_num)
        exact hcontra 4621 4 (319 / 160) (by decide) hq4621 hω_eq4.le hU (by norm_num) (by norm_num)
  set S := (q - 1).primeFactors.erase 2; have hS5 : 5 ≤ S.card := hω5; have hprod_dvd := two_mul_odd_primeFactors_prod_dvd h2_dvd
  have hS_info : ∀ r ∈ S, r.Prime ∧ Odd r ∧ 3 ≤ r := fun r hr ↦ by obtain ⟨hr2, hrf⟩ := mem_erase.mp hr; have rp := Nat.prime_of_mem_primeFactors hrf; have ro := rp.odd_of_ne_two hr2; exact ⟨rp, ro, by have := rp.two_le; have := Nat.odd_iff.mp ro; omega⟩
  have hq3_big : q % 4 ≠ 1 → 9699691 ≤ q := fun hne ↦ (hnot3 (dris_narrow_band_q_mod_four_eq_three_obstruction n hodd hperf P hα1 hm_lt q hq_mem hu_eq hp_eq h2v2 hq'7 he'2 (by have := Nat.odd_iff.mp hq_odd; omega) hcomp).1).2
  have hq78541 : 78541 ≤ q := by
    by_cases hq4 : q % 4 = 1
    · have h4P : 4 * (∏ p ∈ S, p) ∣ q - 1 := hprod_dvd.2 (Nat.dvd_of_mod_eq_zero (by omega))
      by_cases hsub : S ⊆ {3, 5, 7, 11, 13}
      · have hSeq : S = {3, 5, 7, 11, 13} := Finset.eq_of_subset_of_card_le hsub (by rw [show ({3, 5, 7, 11, 13} : Finset ℕ).card = 5 by decide]; exact hS5)
        rw [hSeq, show 4 * (∏ p ∈ ({3, 5, 7, 11, 13} : Finset ℕ), p) = 60060 by decide] at h4P
        exact q_ge_of_comp_mul_ft3 hq_pr h4P (by decide : 2 ≤ 17) (by decide : 2 ≤ 3533) (by decide) (by decide)
      · obtain ⟨p₀, hp₀S, hp₀n⟩ := Finset.not_subset.mp hsub; obtain ⟨rp, ro, r3⟩ := hS_info p₀ hp₀S; simp only [mem_insert, mem_singleton, not_or] at hp₀n
        have := hnp (k := 9) (by decide) rp; have := hnp (k := 15) (by decide) rp; have hp₀17 : 17 ≤ p₀ := by have := Nat.odd_iff.mp ro; omega
        have hP4 := prod_four_odd_primes_ge_ft3 (by rw [card_erase_of_mem hp₀S]; omega) fun r hr ↦ hS_info r (mem_of_mem_erase hr)
        have hP5 : 19635 ≤ ∏ p ∈ S, p := by rw [← Finset.mul_prod_erase S (fun x ↦ x) hp₀S]; exact le_trans (by decide : 19635 ≤ 17 * 1155) (Nat.mul_le_mul hp₀17 hP4)
        have := Nat.le_of_dvd (by omega) h4P; omega
    · have := hq3_big hq4; omega
  have he8_106 : P.m.factorization q = 8 → 106261 ≤ q := fun he8 ↦ by
    by_cases hq4 : q % 4 = 1
    · have h4P : 4 * (∏ p ∈ S, p) ∣ q - 1 := hprod_dvd.2 (Nat.dvd_of_mod_eq_zero (by omega))
      have h17nS : 17 ∉ S := fun h17S ↦ by
        have h17d : 17 ∣ q - 1 := Nat.dvd_of_mem_primeFactors (mem_erase.mp h17S).2
        have hp_mod := sigma_one_prime_pow_mod_of_mod_one hq_pr (by decide : 1 < 17) (by omega) (2 * P.m.factorization q); rw [← hp_eq, he8] at hp_mod
        have hp17 := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 17) P.hp_prime).mp (Nat.dvd_of_mod_eq_zero hp_mod)
        have hqm : q ≤ P.m := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos) (Nat.dvd_of_mem_primeFactors hq_mem); omega
      by_cases hbig : ∃ p₀ ∈ S, 23 ≤ p₀
      · obtain ⟨p₀, hp₀S, hp₀23⟩ := hbig; have hP4 := prod_four_odd_primes_ge_ft3 (by rw [card_erase_of_mem hp₀S]; omega) fun r hr ↦ hS_info r (mem_of_mem_erase hr)
        have hP5 : 26565 ≤ ∏ p ∈ S, p := by rw [← Finset.mul_prod_erase S (fun x ↦ x) hp₀S]; exact le_trans (by decide : 26565 ≤ 23 * 1155) (Nat.mul_le_mul hp₀23 hP4)
        have := Nat.le_of_dvd (by omega) h4P; omega
      · push Not at hbig; set B6 : Finset ℕ := {3, 5, 7, 11, 13, 19}
        have hsub6 : S ⊆ B6 := fun r hr ↦ by obtain ⟨rp, ro, r3⟩ := hS_info r hr; have hr23 := hbig r hr; have := hnp (k := 9) (by decide) rp; have := hnp (k := 15) (by decide) rp; have : r ≠ 17 := fun h ↦ h17nS (h ▸ hr); have := hnp (k := 21) (by decide) rp; have := Nat.odd_iff.mp ro; simp only [B6, mem_insert, mem_singleton]; omega
        have hSc_le : S.card ≤ 6 := (by decide : B6.card = 6) ▸ card_le_card hsub6
        by_cases hSc6 : S.card = 6
        · rw [Finset.eq_of_subset_of_card_le hsub6 (by rw [show B6.card = 6 by decide]; exact hSc6.ge), show 4 * (∏ p ∈ B6, p) = 1141140 by decide] at h4P; have := Nat.le_of_dvd (by omega) h4P; omega
        · have hdiff1 : (B6 \ S).card = 1 := by have := Finset.card_sdiff_add_card_eq_card hsub6; have hB6c : B6.card = 6 := (by decide); omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1; have hxB6 : x ∈ B6 := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1
          have hSeq : S = B6.erase x := by ext y; exact ⟨fun hy ↦ mem_erase.mpr ⟨fun hyx ↦ (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2 (hyx ▸ hy), hsub6 hy⟩, fun hy ↦ by obtain ⟨hyx, hyB⟩ := mem_erase.mp hy; by_contra hynS; exact hyx (mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hyB, hynS⟩))⟩
          rw [hSeq] at h4P; simp only [B6, mem_insert, mem_singleton] at hxB6
          rcases hxB6 with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [show 4 * (∏ p ∈ B6.erase 3, p) = 380380 by decide] at h4P; have := Nat.le_of_dvd (by omega) h4P; omega
          · rw [show 4 * (∏ p ∈ B6.erase 5, p) = 228228 by decide] at h4P; have := Nat.le_of_dvd (by omega) h4P; omega
          · rw [show 4 * (∏ p ∈ B6.erase 7, p) = 163020 by decide] at h4P; have := Nat.le_of_dvd (by omega) h4P; omega
          · rw [show 4 * (∏ p ∈ B6.erase 11, p) = 103740 by decide] at h4P; exact q_ge_of_comp_mul_ft3 hq_pr h4P (by decide : 2 ≤ 11) (by decide : 2 ≤ 9431) (by decide) (by decide)
          · rw [show 4 * (∏ p ∈ B6.erase 13, p) = 87780 by decide] at h4P; exact q_ge_of_comp_mul_ft3 hq_pr h4P (by decide : 2 ≤ 41) (by decide : 2 ≤ 2141) (by decide) (by decide)
          · rw [show 4 * (∏ p ∈ B6.erase 19, p) = 60060 by decide] at h4P; exact q_ge_of_comp_mul_ft3 hq_pr h4P (by decide : 2 ≤ 17) (by decide : 2 ≤ 3533) (by decide) (by decide)
    · have := hq3_big hq4; omega
  exact ⟨hω5, by omega, fun _ ↦ hq78541, hq78541, he8_106⟩

/-! ### Block 3 — Global World Records (`21945/43891`, `39270/78541`), `10 ^ 234 < n`, & Parametric Lift -/

private theorem narrow_band_u_pow_six_lt_two_mul_n {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) : P.u ^ 6 < 2 * n := by
  obtain ⟨hs1, _, _, _, _, _, _, _, q, hq_mem, _, he2, _, _, hd_eq, hp_eq, h2v2, _, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hp_gt : P.u ^ 2 < P.p := by
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    rw [← hd_u2, hd_eq, hp_eq, sigma_one_prime_pow hq_pr, sum_range_succ]
    have : 0 < ∑ i ∈ range (2 * P.m.factorization q), q ^ i := sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, mem_range.mpr (by omega)⟩; omega
  have h2n_eq : 2 * n = P.p * P.u ^ 2 * (P.p + 1) := by
    conv_lhs => rw [P.hn_eq]
    rw [hα1, pow_one, hs1, one_mul]; calc 2 * (P.p * (P.u * P.v) ^ 2) = P.p * P.u ^ 2 * (2 * P.v ^ 2) := by ring
      _ = P.p * P.u ^ 2 * (P.p + 1) := by rw [h2v2]
  rw [h2n_eq, show P.u ^ 6 = (P.u ^ 2 * P.u ^ 2) * P.u ^ 2 by ring]; exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right hp_gt (pow_pos P.hu_pos 2)) (by omega)

/-- **[Block 3 — T1 (GLOBAL WORLD RECORD)]** Every odd perfect number `n` satisfies `21945 * P₁(n)³ < 43891 * n` and `39270 * P₁(n)³ < 78541 * n`. -/
theorem odd_perfect_largest_prime_cube_world_record (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    21945 * (nthLargestPrimeFactor n 1) ^ 3 < 43891 * n ∧ (∀ r ∈ n.primeFactors, 21945 * r ^ 3 < 43891 * n) ∧
    39270 * (nthLargestPrimeFactor n 1) ^ 3 < 78541 * n ∧ ∀ r ∈ n.primeFactors, 39270 * r ^ 3 < 78541 * n :=
  let h1 := odd_perfect_largest_prime_cube_of_q_lb (K := 21945) (by decide) (fun m hm hp P hα1 hlt q hq hu ↦ (narrow_band_omega_odd_q_sub_one_ge_five m hm hp P hα1 hlt q hq hu).2.1) n hodd hperf
  let h2 := odd_perfect_largest_prime_cube_of_q_lb (K := 39270) (by decide) (fun m hm hp P hα1 hlt q hq hu ↦ (narrow_band_omega_odd_q_sub_one_ge_five m hm hp P hα1 hlt q hq hu).2.2.2.1) n hodd hperf
  ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **[Block 3 — T2]** Direct unconditional `43891` world record on `P₁(n)³`: `21945 * (nthLargestPrimeFactor n 1) ^ 3 < 43891 * n`. -/
theorem odd_perfect_largest_prime_cube_43891_record {n : ℕ} (hPerf : Nat.Perfect n) (hOdd : Odd n) :
    21945 * (nthLargestPrimeFactor n 1) ^ 3 < 43891 * n :=
  (odd_perfect_largest_prime_cube_world_record n hOdd hPerf).1

/-- **[Block 3 — T3 (Parametric Lift)]** Any narrow-band bound `e₀ ≤ P.m.factorization q` yields `43891 ^ (6 * e₀) < 2 * n` and `78541 ^ (6 * e₀) < 2 * n`. -/
theorem odd_perfect_narrow_band_lower_bound_of_e_and_q_43891
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p)
    (q : ℕ) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) {e₀ : ℕ} (he₀ : e₀ ≤ P.m.factorization q) :
    43891 ^ e₀ ≤ P.u ∧ 78541 ^ e₀ ≤ P.u ∧ 43891 ^ (6 * e₀) < 2 * n ∧ 78541 ^ (6 * e₀) < 2 * n := by
  obtain ⟨_, hq43, _, hq78, _⟩ := narrow_band_omega_odd_q_sub_one_ge_five n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have hq_pos := (Nat.prime_of_mem_primeFactors hq_mem).pos; have h2n := narrow_band_u_pow_six_lt_two_mul_n hodd hperf P hα1 hm_lt
  have hu43 : 43891 ^ e₀ ≤ P.u := by rw [hu_eq]; exact le_trans (Nat.pow_le_pow_left hq43 e₀) (Nat.pow_le_pow_right hq_pos he₀)
  have hu78 : 78541 ^ e₀ ≤ P.u := by rw [hu_eq]; exact le_trans (Nat.pow_le_pow_left hq78 e₀) (Nat.pow_le_pow_right hq_pos he₀)
  exact ⟨hu43, hu78, by rw [mul_comm, pow_mul]; exact lt_of_le_of_lt (Nat.pow_le_pow_left hu43 6) h2n, by rw [mul_comm, pow_mul]; exact lt_of_le_of_lt (Nat.pow_le_pow_left hu78 6) h2n⟩

private theorem pow_768_chain_ft3 {b c1 c2 c3 e1 e2 e3 e4 E : ℕ} (hE : e4 + 8 * (e3 + 4 * (e2 + 4 * e1)) = E)
    (h1 : c1 * 10 ^ e1 ≤ b ^ 6) (h2 : c2 * 10 ^ e2 ≤ c1 ^ 4) (h3 : c3 * 10 ^ e3 ≤ c2 ^ 4) (h4 : 2 * 10 ^ e4 < c3 ^ 8) : 2 * 10 ^ E < b ^ 768 := by
  subst hE
  have s1 : c2 * 10 ^ (e2 + 4 * e1) ≤ b ^ 24 := by rw [pow_add, mul_comm 4 e1, pow_mul, ← mul_assoc]; exact le_trans (Nat.mul_le_mul_right _ h2) (by rw [← mul_pow, show 24 = 6 * 4 by decide, pow_mul]; exact Nat.pow_le_pow_left h1 4)
  have s2 : c3 * 10 ^ (e3 + 4 * (e2 + 4 * e1)) ≤ b ^ 96 := by rw [pow_add, mul_comm 4 _, pow_mul, ← mul_assoc]; exact le_trans (Nat.mul_le_mul_right _ h3) (by rw [← mul_pow, show 96 = 24 * 4 by decide, pow_mul]; exact Nat.pow_le_pow_left s1 4)
  rw [pow_add, mul_comm 8 _, pow_mul, ← mul_assoc]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h4 (by positivity)) (by rw [← mul_pow, show 768 = 96 * 8 by decide, pow_mul]; exact Nat.pow_le_pow_left s2 8)

/-- **[Block 3 — T4 (Plug-in for `128 ≤ e`)]** Any narrow-band bound `128 ≤ P.m.factorization q` immediately yields `10 ^ 3565 < n` and `10 ^ 3759 < n`. -/
theorem odd_perfect_narrow_band_10_pow_3565_of_e_ge_128
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p)
    (q : ℕ) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) (he128 : 128 ≤ P.m.factorization q) : 10 ^ 3565 < n ∧ 10 ^ 3759 < n := by
  obtain ⟨_, _, h43, h78⟩ := odd_perfect_narrow_band_lower_bound_of_e_and_q_43891 n hodd hperf P hα1 hm_lt q hq_mem hu_eq he128
  rw [show 6 * 128 = 768 by decide] at h43 h78
  have h1 : 2 * 10 ^ 3565 < 43891 ^ 768 := pow_768_chain_ft3 (c1 := 7149) (c2 := 2612) (c3 := 4654) (e1 := 24) (e2 := 12) (e3 := 10) (e4 := 29) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 2 * 10 ^ 3759 < 78541 ^ 768 := pow_768_chain_ft3 (c1 := 2347) (c2 := 3034) (c3 := 8473) (e1 := 26) (e2 := 10) (e3 := 10) (e4 := 31) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Nat.lt_of_mul_lt_mul_left (lt_trans h1 h43), Nat.lt_of_mul_lt_mul_left (lt_trans h2 h78)⟩

/-- **[Block 3 — T5 (Narrow-Band Record)]** In the Dris narrow band: `78541 ^ 8 ≤ P.u`, `106261 ^ 8 ≤ P.u`, `10 ^ 234 < n`, and `10 ^ 240 < n`. -/
theorem dris_narrow_band_record_78541_and_10_pow_240
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    78541 ^ 8 ≤ P.u ∧ 106261 ^ 8 ≤ P.u ∧ 10 ^ 234 < n ∧ 10 ^ 240 < n ∧
    ∃ q ∈ P.m.primeFactors, 5 ≤ omegaOdd (q - 1) ∧ 43891 ≤ q ∧ 78541 ≤ q ∧
      P.u = q ^ P.m.factorization q ∧ P.index = q ^ (2 * P.m.factorization q) ∧ P.p = σ 1 (q ^ (2 * P.m.factorization q)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q, hq_mem, _, he8, _, _, hu_eq, hd_eq, hp_eq, _, _, _, _, hbr1, hbr3⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  obtain ⟨hω5, hq43891, _, hq78541, h106_of_e8⟩ := narrow_band_omega_odd_q_sub_one_ge_five n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem; have hq_odd := hq_pr.odd_of_ne_two (by omega); set e := P.m.factorization q
  have hu78 : 78541 ^ 8 ≤ P.u := by rw [hu_eq]; exact le_trans (Nat.pow_le_pow_left hq78541 8) (Nat.pow_le_pow_right hq_pr.pos he8)
  have hu106 : 106261 ^ 8 ≤ P.u := by
    rw [hu_eq]; rcases (show q % 4 = 1 ∨ q % 4 = 3 by have := Nat.odd_iff.mp hq_odd; omega) with hq1 | hq3
    · rcases (hbr1 hq1).1 with ⟨k, hk⟩; by_cases hk1 : k = 1
      · exact le_trans (Nat.pow_le_pow_left (h106_of_e8 (by omega)) 8) (Nat.pow_le_pow_right hq_pr.pos he8)
      · exact le_trans (by rw [show 16 = 2 * 8 by decide, pow_mul]; exact Nat.pow_le_pow_left (by norm_num : 106261 ≤ 78541 ^ 2) 8) (le_trans (Nat.pow_le_pow_left hq78541 16) (Nat.pow_le_pow_right hq_pr.pos (by omega : 16 ≤ e)))
    · exact le_trans (by norm_num : 106261 ^ 8 ≤ 78541 ^ 11) (le_trans (Nat.pow_le_pow_left hq78541 11) (Nat.pow_le_pow_right hq_pr.pos (hbr3 hq3).2.1))
  have hn240 : 10 ^ 240 < n := by
    have hchain : 2 * 10 ^ 240 < (106261 ^ 8) ^ 6 := calc
      2 * 10 ^ 240 = (2 * 10 ^ 6) * (10 ^ 39) ^ 6 := by rw [← pow_mul, mul_assoc, ← pow_add]
      _ < (16 * 10 ^ 39) ^ 6 := by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ ≤ (106261 ^ 8) ^ 6 := Nat.pow_le_pow_left (by norm_num) 6
    exact Nat.lt_of_mul_lt_mul_left ((lt_of_lt_of_le hchain (Nat.pow_le_pow_left hu106 6)).trans (narrow_band_u_pow_six_lt_two_mul_n hodd hperf P hα1 hm_lt))
  exact ⟨hu78, hu106, lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide)) hn240, hn240, q, hq_mem, hω5, hq43891, hq78541, hu_eq, hd_eq, hp_eq⟩

/-- **[Block 3 — T6]** Direct narrow-band size record: `10 ^ 234 < n`. -/
theorem odd_perfect_narrow_band_10_pow_234
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) : 10 ^ 234 < n :=
  (dris_narrow_band_record_78541_and_10_pow_240 n hodd hperf P hα1 hm_lt).2.2.1

end Strategy.Proofs
