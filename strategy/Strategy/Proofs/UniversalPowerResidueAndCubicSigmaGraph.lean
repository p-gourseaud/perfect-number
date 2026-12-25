module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Universal Maximal Power-Residue Orientation and Pure-`ℤ[ω]` Cubic `σ`-Digraph

100% unconditional, pure-Mathlib (zero `ℂ`, zero `Real`, zero global `instance` [`IMP-06`])
formalization of:
1. **Block 1 — Universal Maximal Power-Residue Orientation on `r ↦ (ZMod r)ˣ`**:
   `exists_pow_eq_of_pow_dvd_and_order`, `geom_sum_maximal_power_residue`,
   `sigma_edge_maximal_power_residue`, `opn_sigma_edge_maximal_power_residue`,
   `opn_cubic_and_quintic_power_residue_orientation`, `opn_euler_preimage_twelve_power_residue`.
2. **Block 2 — Pure-`ℤ[ω]` Cubic Character, Cubic Jacobi Sum, `4 p = L² + 27 M²`, and `p ≥ 61`**:
   `EisensteinRing`, `cubicChar`, `cubicJacobi`, `cubicJacobi_norm_and_mod_three`,
   `prime_four_mul_eq_sq_add_27_sq`, `three_cubic_residue_243_witnesses_below_200`,
   `three_isCube_iff_243_below_200`, `sixtyone_le_of_three_isCube_mod_prime`,
   `opn_euler_prime_ge_61_of_three_in_preimages`.
3. **Block 3 — Anti-Spoof & Canonical `(6, 10)`-Monster Filter**:
   `descartes_and_power_residue_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset Strategy
open scoped sigma

/-! ### Block 1 — Universal Maximal Power-Residue Orientation on `r ↦ (ZMod r)ˣ` -/

/-- **General finite cyclic group maximal root extraction**: in any finite cyclic group `G` of
order `N := Nat.card G`, if `x ^ L = 1`, then `x` is a `(N / Nat.gcd N L)`-th power and a `d`-th
power for every `d ∣ N` coprime to `L`. -/
theorem exists_pow_eq_of_pow_dvd_and_order {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (x : G) (L : ℕ) (hx : x ^ L = 1) :
    (∃ y : G, y ^ (Nat.card G / Nat.gcd (Nat.card G) L) = x) ∧
    (∀ d : ℕ, d ∣ Nat.card G → Nat.Coprime d L → ∃ y : G, y ^ d = x) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (hg x); dsimp only at he
  have hN_dvd : Nat.card G ∣ e * L := hord ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul, he, hx])
  set N := Nat.card G; set g0 := Nat.gcd N L; set D := N / g0
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left L Nat.card_pos
  have hD_dvd_e : D ∣ e := by
    have hmul : g0 * D ∣ g0 * (e * (L / g0)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left N L), ← mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right N L)]
      exact hN_dvd
    exact (Nat.coprime_div_gcd_div_gcd hg0_pos).dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hg0_pos.ne').mp hmul)
  obtain ⟨c, hc⟩ := hD_dvd_e
  have hD_root : ∃ y : G, y ^ D = x := ⟨g ^ c, by rw [← pow_mul, mul_comm, ← hc, he]⟩
  refine ⟨hD_root, fun d hdN hcop => ?_⟩
  obtain ⟨k, hk⟩ : d ∣ D := by
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left N L)] at hdN
    exact (hcop.coprime_dvd_right (Nat.gcd_dvd_right N L)).dvd_of_dvd_mul_left hdN
  obtain ⟨y, hy⟩ := hD_root; exact ⟨y ^ k, by rw [← pow_mul, mul_comm, ← hk, hy]⟩

/-- **Universal geometric-sum maximal power-residue theorem**: for any prime `r` and `q, a : ℕ`
with `r ∣ ∑ i ∈ range (a + 1), q ^ i`, `(q : ZMod r) ≠ 0`, `q` is a `((r - 1) / gcd (r - 1) (a + 1))`-th
power, a `d`-th power for every `d ∣ r - 1` coprime to `a + 1`, and a `ℓ ^ v_ℓ(r - 1)`-th power
mod `r` for every prime `ℓ ∤ a + 1`. -/
theorem geom_sum_maximal_power_residue {r q a : ℕ} (hr : r.Prime)
    (hdvd : r ∣ ∑ i ∈ Finset.range (a + 1), q ^ i) :
    (q : ZMod r) ≠ 0 ∧
    (∃ y : ZMod r, y ^ ((r - 1) / Nat.gcd (r - 1) (a + 1)) = (q : ZMod r)) ∧
    (∀ d : ℕ, d ∣ r - 1 → Nat.Coprime d (a + 1) → ∃ y : ZMod r, y ^ d = (q : ZMod r)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ a + 1) →
      ∃ y : ZMod r, y ^ (ℓ ^ (r - 1).factorization ℓ) = (q : ZMod r)) := by
  have : Fact r.Prime := ⟨hr⟩
  have hsum0 : (∑ i ∈ Finset.range (a + 1), (q : ZMod r) ^ i) = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hqpow : (q : ZMod r) ^ (a + 1) = 1 := by
    have hg := geom_sum_mul (q : ZMod r) (a + 1); rw [hsum0, zero_mul] at hg; exact sub_eq_zero.mp hg.symm
  have hq0 : (q : ZMod r) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (Nat.succ_ne_zero a)] at hqpow; exact zero_ne_one hqpow
  set qu : (ZMod r)ˣ := Units.mk0 (q : ZMod r) hq0
  have hqu_pow : qu ^ (a + 1) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]; exact hqpow)
  obtain ⟨⟨yD, hyD⟩, hroots⟩ := exists_pow_eq_of_pow_dvd_and_order qu (a + 1) hqu_pow
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hyD hroots
  have lift : ∀ {d : ℕ} (y : (ZMod r)ˣ), y ^ d = qu → ∃ z : ZMod r, z ^ d = (q : ZMod r) := fun y hy =>
    ⟨(y : ZMod r), by simpa only [qu, Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hy⟩
  refine ⟨hq0, lift yD hyD, fun d hd hcop => ?_, fun ℓ hℓ hndvd => ?_⟩
  · obtain ⟨y, hy⟩ := hroots d hd hcop; exact lift y hy
  · obtain ⟨y, hy⟩ := hroots (ℓ ^ (r - 1).factorization ℓ) (Nat.ordProj_dvd (r - 1) ℓ)
      ((hℓ.coprime_iff_not_dvd.mpr hndvd).pow_left _)
    exact lift y hy

/-- **Universal `σ`-digraph maximal power-residue theorem**: for any primes `r, q` and `a : ℕ`
with `r ∣ σ 1 (q ^ a)`, `¬ (r ∣ q)` and `q` satisfies the maximal power-residue law modulo `r`. -/
theorem sigma_edge_maximal_power_residue {r q a : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hdvd : r ∣ σ 1 (q ^ a)) :
    ¬ (r ∣ q) ∧
    (∃ y : ZMod r, y ^ ((r - 1) / Nat.gcd (r - 1) (a + 1)) = (q : ZMod r)) ∧
    (∀ d : ℕ, d ∣ r - 1 → Nat.Coprime d (a + 1) → ∃ y : ZMod r, y ^ d = (q : ZMod r)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ a + 1) →
      ∃ y : ZMod r, y ^ (ℓ ^ (r - 1).factorization ℓ) = (q : ZMod r)) := by
  rw [sigma_one_apply_prime_pow hq] at hdvd
  obtain ⟨hq0, h1, h2, h3⟩ := geom_sum_maximal_power_residue hr hdvd
  exact ⟨fun h => hq0 ((ZMod.natCast_eq_zero_iff q r).mpr h), h1, h2, h3⟩

/-- **OPN maximal power-residue orientation** on every non-Euler `σ`-edge `q → r`. -/
theorem opn_sigma_edge_maximal_power_residue {n : ℕ} (P : OddPerfectParams n)
    {q r : ℕ} (hq : q ∈ P.m.primeFactors) (hr : r.Prime)
    (hdvd : r ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    r ≠ q ∧
    (∃ y : ZMod r, y ^ ((r - 1) / Nat.gcd (r - 1) (2 * P.m.factorization q + 1)) = (q : ZMod r)) ∧
    (∀ d : ℕ, d ∣ r - 1 → Nat.Coprime d (2 * P.m.factorization q + 1) → ∃ y : ZMod r, y ^ d = (q : ZMod r)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ 2 * P.m.factorization q + 1) →
      ∃ y : ZMod r, y ^ (ℓ ^ (r - 1).factorization ℓ) = (q : ZMod r)) := by
  obtain ⟨hndvd, h1, h2, h3⟩ := sigma_edge_maximal_power_residue hr (Nat.prime_of_mem_primeFactors hq) hdvd
  exact ⟨fun h => hndvd (h ▸ dvd_refl q), h1, h2, h3⟩

/-- **OPN cubic & quintic power-residue orientation** on every non-Euler `σ`-edge `q → r`. -/
theorem opn_cubic_and_quintic_power_residue_orientation {n : ℕ} (P : OddPerfectParams n)
    {q r : ℕ} (hq : q ∈ P.m.primeFactors) (hr : r.Prime)
    (hdvd : r ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    (r % 3 = 1 → ¬ (3 ∣ 2 * P.m.factorization q + 1) →
      (∃ y : ZMod r, y ^ (3 ^ (r - 1).factorization 3) = (q : ZMod r)) ∧ (∃ y : ZMod r, y ^ 3 = (q : ZMod r))) ∧
    (r % 5 = 1 → ¬ (5 ∣ 2 * P.m.factorization q + 1) →
      (∃ y : ZMod r, y ^ (5 ^ (r - 1).factorization 5) = (q : ZMod r)) ∧ (∃ y : ZMod r, y ^ 5 = (q : ZMod r))) := by
  obtain ⟨-, -, hdiv, hprime⟩ := opn_sigma_edge_maximal_power_residue P hq hr hdvd
  refine ⟨fun hr3 hnd3 => ⟨hprime 3 Nat.prime_three hnd3,
      hdiv 3 ⟨(r - 1) / 3, by omega⟩ (Nat.prime_three.coprime_iff_not_dvd.mpr hnd3)⟩,
    fun hr5 hnd5 => ⟨hprime 5 (by norm_num) hnd5,
      hdiv 5 ⟨(r - 1) / 5, by omega⟩ ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd5)⟩⟩

/-- **Euler-prime `12`-th power bridge**: for every OPN with `P.p % 12 = 1` and every preimage
`q ∈ eulerPreimages P` with `¬ (3 ∣ 2 * P.m.factorization q + 1)`, `q` is both a `12`-th power and
a `(2^{v₂(p-1)} * 3^{v₃(p-1)})`-th power modulo `P.p`. -/
theorem opn_euler_preimage_twelve_power_residue {n : ℕ} (P : OddPerfectParams n)
    (hp12 : P.p % 12 = 1) {q : ℕ} (hq : q ∈ eulerPreimages P)
    (hnd3 : ¬ (3 ∣ 2 * P.m.factorization q + 1)) :
    (∃ y : ZMod P.p, y ^ 12 = (q : ZMod P.p)) ∧
    (∃ y : ZMod P.p, y ^ (2 ^ (P.p - 1).factorization 2 * 3 ^ (P.p - 1).factorization 3) = (q : ZMod P.p)) := by
  obtain ⟨hqm, hdvd⟩ := Finset.mem_filter.mp hq
  obtain ⟨-, -, hdiv, -⟩ := opn_sigma_edge_maximal_power_residue P hqm P.hp_prime hdvd
  set L := 2 * P.m.factorization q + 1
  have hcop2 : Nat.Coprime 2 L := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop3 : Nat.Coprime 3 L := Nat.prime_three.coprime_iff_not_dvd.mpr hnd3
  have hdvd23 : 2 ^ (P.p - 1).factorization 2 * 3 ^ (P.p - 1).factorization 3 ∣ P.p - 1 :=
    ((by decide : Nat.Coprime 2 3).pow _ _).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (P.p - 1) 2) (Nat.ordProj_dvd (P.p - 1) 3)
  have hcop12 : Nat.Coprime 12 L := (show (12 : ℕ) = 2 ^ 2 * 3 by decide) ▸ (hcop2.pow_left 2).mul_left hcop3
  exact ⟨hdiv 12 ⟨(P.p - 1) / 12, by omega⟩ hcop12, hdiv _ hdvd23 ((hcop2.pow_left _).mul_left (hcop3.pow_left _))⟩

/-! ### Block 2 — Pure-`ℤ[ω]` Cubic Character, Cubic Jacobi Sum, `4 p = L² + 27 M²`, and `p ≥ 61` -/

/-- Eisenstein integer ring `ℤ[ω]` (`ω² + ω + 1 = 0`, `norm (a + b ω) = a² - a b + b²`). -/
abbrev EisensteinRing := QuadraticAlgebra ℤ (-1) (-1)

private theorem omega_sq_eis : (QuadraticAlgebra.omega : EisensteinRing) ^ 2 = ⟨-1, -1⟩ := by ext <;> decide
private theorem omega_cube_eis : (QuadraticAlgebra.omega : EisensteinRing) ^ 3 = 1 := by ext <;> decide
private theorem omega_mul_star_eis : (QuadraticAlgebra.omega : EisensteinRing) * star QuadraticAlgebra.omega = 1 := by ext <;> decide
private theorem omega_pow_mod_three_eis (n : ℕ) : (QuadraticAlgebra.omega : EisensteinRing) ^ n = QuadraticAlgebra.omega ^ (n % 3) := by
  (conv_lhs => rw [← Nat.div_add_mod n 3]); rw [pow_add, pow_mul, omega_cube_eis, one_pow, one_mul]
private theorem eis_four_mul_norm (z : EisensteinRing) : 4 * z.norm = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  dsimp only [QuadraticAlgebra.norm, MonoidHom.coe_mk, OneHom.coe_mk]; ring
private theorem prime_ge_seven_of_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) : 7 ≤ p := by
  have h2 := hp.two_le; have h4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide); omega

private noncomputable def zmodUnitGen (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ))
private theorem zmodUnitGen_spec (p : ℕ) [Fact p.Prime] : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers (zmodUnitGen p) :=
  Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod p)ˣ))
private theorem zmodUnitGen_orderOf (p : ℕ) [Fact p.Prime] : orderOf (zmodUnitGen p) = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (zmodUnitGen_spec p), Nat.card_eq_fintype_card, ZMod.card_units]

/-- Primitive cubic character `χ₃ : ZMod p → ℤ[ω]` sending a chosen primitive root `g ↦ ω`, `0 ↦ 0`. -/
noncomputable def cubicChar (p : ℕ) [Fact p.Prime] (x : ZMod p) : EisensteinRing :=
  if hx : x = 0 then 0
  else (QuadraticAlgebra.omega : EisensteinRing) ^
    Classical.choose (mem_powers_iff_mem_zpowers.mpr (zmodUnitGen_spec p (Units.mk0 x hx)))

/-- Cubic Jacobi sum `J(χ₃, χ₃) = ∑ x : ZMod p, χ₃(x) * χ₃(1 - x)` in `ℤ[ω]`. -/
@[expose] noncomputable def cubicJacobi (p : ℕ) [Fact p.Prime] : EisensteinRing :=
  ∑ x : ZMod p, cubicChar p x * cubicChar p (1 - x)

private theorem cubicChar_pow_eq {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) {x : ZMod p}
    (hx : x ≠ 0) {k : ℕ} (hk : zmodUnitGen p ^ k = Units.mk0 x hx) :
    cubicChar p x = (QuadraticAlgebra.omega : EisensteinRing) ^ k := by
  unfold cubicChar; simp only [hx, ↓reduceDIte]
  set e := Classical.choose (mem_powers_iff_mem_zpowers.mpr (zmodUnitGen_spec p (Units.mk0 x hx)))
  have he : zmodUnitGen p ^ e = Units.mk0 x hx :=
    Classical.choose_spec (mem_powers_iff_mem_zpowers.mpr (zmodUnitGen_spec p (Units.mk0 x hx)))
  have hmod : e ≡ k [MOD p - 1] := by rw [← zmodUnitGen_orderOf p]; exact pow_eq_pow_iff_modEq.mp (he.trans hk.symm)
  rw [omega_pow_mod_three_eis e, omega_pow_mod_three_eis k, hmod.of_dvd ⟨(p - 1) / 3, by omega⟩]
private theorem cubicChar_zero {p : ℕ} [Fact p.Prime] : cubicChar p 0 = 0 := by unfold cubicChar; simp only [↓reduceDIte]
private theorem cubicChar_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) : cubicChar p 1 = 1 :=
  (cubicChar_pow_eq hp3 one_ne_zero (k := 0) (by rw [pow_zero]; ext; rfl)).trans (pow_zero _)

/-- Multiplicativity of the pure-`ℤ[ω]` cubic character `cubicChar p` for primes `p ≡ 1 [MOD 3]`. -/
theorem cubicChar_mul {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (x y : ZMod p) :
    cubicChar p (x * y) = cubicChar p x * cubicChar p y := by
  by_cases hx : x = 0; · rw [hx, zero_mul, cubicChar_zero, zero_mul]
  by_cases hy : y = 0; · rw [hy, mul_zero, cubicChar_zero, mul_zero]
  obtain ⟨e₁, he₁⟩ := mem_powers_iff_mem_zpowers.mpr (zmodUnitGen_spec p (Units.mk0 x hx))
  obtain ⟨e₂, he₂⟩ := mem_powers_iff_mem_zpowers.mpr (zmodUnitGen_spec p (Units.mk0 y hy)); dsimp only at he₁ he₂
  rw [cubicChar_pow_eq hp3 (mul_ne_zero hx hy) (k := e₁ + e₂) (by rw [pow_add, he₁, he₂]; ext; rfl),
    cubicChar_pow_eq hp3 hx he₁, cubicChar_pow_eq hp3 hy he₂, pow_add]

private theorem cubicChar_pow_three {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : cubicChar p x ^ 3 = 1 := by
  unfold cubicChar; simp only [hx, ↓reduceDIte]; rw [← pow_mul, mul_comm, pow_mul, omega_cube_eis, one_pow]
private theorem cubicChar_mul_star {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : cubicChar p x * star (cubicChar p x) = 1 := by
  unfold cubicChar; simp only [hx, ↓reduceDIte]; rw [star_pow, ← mul_pow, omega_mul_star_eis, one_pow]
private theorem cubicChar_neg_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) : cubicChar p (-1) = 1 := by
  have hsq : cubicChar p (-1) ^ 2 = 1 := by rw [sq, ← cubicChar_mul hp3, neg_mul_neg, one_mul, cubicChar_one hp3]
  have hcb : cubicChar p (-1) ^ 3 = 1 := cubicChar_pow_three (fun h0 => one_ne_zero (neg_eq_zero.mp h0))
  calc cubicChar p (-1) = cubicChar p (-1) * cubicChar p (-1) ^ 2 := by rw [hsq, mul_one]
    _ = cubicChar p (-1) ^ 3 := by ring
    _ = 1 := hcb

private theorem sum_cubicChar_pow_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) {k : ℕ}
    (hk : k = 1 ∨ k = 2) : ∑ x : ZMod p, cubicChar p x ^ k = 0 := by
  have hg0 : ((zmodUnitGen p : (ZMod p)ˣ) : ZMod p) ≠ 0 := (zmodUnitGen p).ne_zero
  have hχg : cubicChar p (zmodUnitGen p : ZMod p) = QuadraticAlgebra.omega :=
    (cubicChar_pow_eq hp3 hg0 (k := 1) (by rw [pow_one]; ext; rfl)).trans (pow_one _)
  set S := ∑ x : ZMod p, cubicChar p x ^ k
  have hS : (QuadraticAlgebra.omega : EisensteinRing) ^ k * S = S :=
    (by rw [← hχg, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [cubicChar_mul hp3, mul_pow] :
      _ = ∑ x : ZMod p, cubicChar p ((zmodUnitGen p : ZMod p) * x) ^ k).trans
      (Fintype.sum_equiv (Equiv.mulLeft₀ (zmodUnitGen p : ZMod p) hg0) _ _ fun _ => rfl)
  rcases hk with rfl | rfl
  · rw [pow_one] at hS
    have hre := congrArg QuadraticAlgebra.re hS; have him := congrArg QuadraticAlgebra.im hS
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] at hre him
    ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] <;> omega
  · rw [omega_sq_eis] at hS
    have hre := congrArg QuadraticAlgebra.re hS; have him := congrArg QuadraticAlgebra.im hS
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hre him
    ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] <;> omega

/-- Character orthogonality: `∑ x : ZMod p, cubicChar p x = 0` for every prime `p ≡ 1 [MOD 3]`. -/
theorem sum_cubicChar_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∑ x : ZMod p, cubicChar p x = 0 := by
  simpa only [pow_one] using sum_cubicChar_pow_eq_zero hp3 (Or.inl rfl)

/-- Cubic-residue kernel criterion: for `p ≡ 1 [MOD 3]` and `x ≠ 0`, `cubicChar p x = 1 ↔ ∃ y, y ^ 3 = x`. -/
theorem cubicChar_eq_one_iff_isCube {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) {x : ZMod p}
    (hx : x ≠ 0) : cubicChar p x = 1 ↔ ∃ y : ZMod p, y ^ 3 = x := by
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (zmodUnitGen_spec p (Units.mk0 x hx)); dsimp only at he
    rw [cubicChar_pow_eq hp3 hx he, omega_pow_mod_three_eis] at h
    have hdiv3 : e % 3 = 0 := by
      rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with h0 | h1 | h2
      · exact h0
      · rw [h1] at h; exact absurd h (by decide)
      · rw [h2] at h; exact absurd h (by decide)
    exact ⟨((zmodUnitGen p ^ (e / 3) : (ZMod p)ˣ) : ZMod p), by
      have hv := congrArg Units.val he; simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hv
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show e / 3 * 3 = e by omega]; exact hv⟩
  · have hy0 : y ≠ 0 := fun h0 => hx (by rw [← hy, h0, zero_pow (by decide)])
    rw [← hy, show y ^ 3 = y * (y * y) by ring, cubicChar_mul hp3, cubicChar_mul hp3]
    simpa only [show ∀ z : EisensteinRing, z * (z * z) = z ^ 3 from fun _ => by ring] using cubicChar_pow_three hy0

private theorem cubicJacobi_norm_eq {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    (cubicJacobi p).norm = (p : ℤ) := by
  have hp : p.Prime := Fact.out; have hp7 : 7 ≤ p := prime_ge_seven_of_mod_three hp hp3
  have hsum1 := sum_cubicChar_eq_zero hp3; have hsum2 := sum_cubicChar_pow_eq_zero hp3 (Or.inr rfl)
  set J := cubicJacobi p
  set F : ZMod p → EisensteinRing := fun s => ∑ x : ZMod p, cubicChar p x * cubicChar p (s - x)
  have hF0 : F 0 = 0 := by
    rw [show F 0 = ∑ x : ZMod p, cubicChar p (-1) * cubicChar p x ^ 2 from Finset.sum_congr rfl fun x _ => by
      rw [zero_sub, show -x = (-1 : ZMod p) * x by ring, cubicChar_mul hp3]; ring, ← Finset.mul_sum, hsum2, mul_zero]
  have hFs : ∀ {s : ZMod p}, s ≠ 0 → F s = cubicChar p s ^ 2 * J := fun {s} hs => by
    dsimp only [F]
    rw [← Fintype.sum_equiv (Equiv.mulLeft₀ s hs) (fun u => cubicChar p (s * u) * cubicChar p (s - s * u)) _ fun _ => rfl,
      Finset.sum_congr rfl fun u _ => show cubicChar p (s * u) * cubicChar p (s - s * u) =
        cubicChar p s ^ 2 * (cubicChar p u * cubicChar p (1 - u)) by
          rw [show s - s * u = s * (1 - u) by ring, cubicChar_mul hp3, cubicChar_mul hp3]; ring, ← Finset.mul_sum]; rfl
  have hnorm1 : ∑ x : ZMod p, cubicChar p x * star (cubicChar p x) = ((p - 1 : ℕ) : EisensteinRing) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), cubicChar_zero, zero_mul, zero_add,
      Finset.sum_congr rfl fun x hx => cubicChar_mul_star (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hterm : ∀ s ∈ Finset.univ.erase (0 : ZMod p), F s * star (F s) = J * star J := fun s hs => by
    have hs0 := Finset.ne_of_mem_erase hs; rw [hFs hs0, star_mul, star_pow]
    calc cubicChar p s ^ 2 * J * (star J * star (cubicChar p s) ^ 2) = (cubicChar p s * star (cubicChar p s)) ^ 2 * (J * star J) := by ring
      _ = J * star J := by rw [cubicChar_mul_star hs0, one_pow, one_mul]
  have hlhs : ∑ s : ZMod p, F s * star (F s) = ((p - 1 : ℕ) : EisensteinRing) * (J * star J) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hF0, zero_mul, zero_add, Finset.sum_congr rfl hterm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hinner : ∀ x y : ZMod p, ∑ s : ZMod p, cubicChar p (s - x) * star (cubicChar p (s - y)) =
      (if x = y then (p : EisensteinRing) else 0) - 1 := fun x y => by
    rw [Fintype.sum_equiv (Equiv.subRight y) _ (fun u => cubicChar p (u + (y - x)) * star (cubicChar p u))
      fun s => by simp only [Equiv.subRight_apply]; congr 2; ring]
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, add_zero, ↓reduceIte, hnorm1, Nat.cast_sub hp.pos, Nat.cast_one]
    · simp only [hxy, ↓reduceIte, zero_sub]; set d : ZMod p := y - x; have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), cubicChar_zero, star_zero, mul_zero, zero_add]
      have hrew : ∀ u ∈ Finset.univ.erase (0 : ZMod p), cubicChar p (u + d) * star (cubicChar p u) = cubicChar p (1 + d * u⁻¹) := fun u hu => by
        have hu0 := Finset.ne_of_mem_erase hu
        have hinv : cubicChar p u * cubicChar p u⁻¹ = 1 := by rw [← cubicChar_mul hp3, mul_inv_cancel₀ hu0, cubicChar_one hp3]
        rw [show star (cubicChar p u) = cubicChar p u⁻¹ by linear_combination star (cubicChar p u) * hinv.symm + cubicChar_mul_star hu0 * cubicChar p u⁻¹,
          ← cubicChar_mul hp3, add_mul, mul_inv_cancel₀ hu0]
      rw [Finset.sum_congr rfl hrew, Finset.sum_bij (fun (u : ZMod p) _ => 1 + d * u⁻¹)
        (fun u hu => Finset.mem_erase.mpr ⟨by rw [ne_eq, add_eq_left]; exact mul_ne_zero hd (inv_ne_zero (Finset.ne_of_mem_erase hu)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => inv_injective (mul_left_cancel₀ hd (add_left_cancel h)))
        (fun v hv => have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv)
          ⟨d * (v - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hv1), Finset.mem_univ _⟩, by field_simp [hd, hv1]; ring⟩) (fun _ _ => rfl)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), cubicChar_one hp3] at hsum1; exact eq_neg_of_add_eq_zero_right hsum1
  have hrhs : ∑ s : ZMod p, F s * star (F s) = ((p - 1 : ℕ) : EisensteinRing) * (p : EisensteinRing) := by
    calc ∑ s : ZMod p, F s * star (F s)
        = ∑ s : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, cubicChar p x * star (cubicChar p y) * (cubicChar p (s - x) * star (cubicChar p (s - y))) :=
          Finset.sum_congr rfl fun s _ => by
            simp only [F, star_sum]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; rw [star_mul]; ring
      _ = ∑ x : ZMod p, ∑ y : ZMod p, cubicChar p x * star (cubicChar p y) * (∑ s : ZMod p, cubicChar p (s - x) * star (cubicChar p (s - y))) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : ZMod p, ∑ y : ZMod p, cubicChar p x * star (cubicChar p y) * ((if x = y then (p : EisensteinRing) else 0) - 1) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hinner x y]
      _ = (∑ x : ZMod p, cubicChar p x * star (cubicChar p x) * (p : EisensteinRing)) -
            (∑ x : ZMod p, cubicChar p x) * (∑ y : ZMod p, star (cubicChar p y)) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x (fun y _ hne => by simp only [hne.symm, ↓reduceIte, mul_zero]) (fun h => absurd (Finset.mem_univ x) h)]
          simp only [↓reduceIte]
      _ = ((p - 1 : ℕ) : EisensteinRing) * (p : EisensteinRing) := by rw [← Finset.sum_mul, hnorm1, hsum1, zero_mul, sub_zero]
  have heq : ((p - 1 : ℕ) : EisensteinRing) * (J.norm : EisensteinRing) = ((p - 1 : ℕ) : EisensteinRing) * (p : EisensteinRing) := by
    rw [show (J.norm : EisensteinRing) = J * star J from QuadraticAlgebra.algebraMap_norm_eq_mul_star J]; exact hlhs.symm.trans hrhs
  have hre := congrArg QuadraticAlgebra.re heq
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, mul_zero, add_zero] at hre
  exact mul_left_cancel₀ (by exact_mod_cast (by omega : p - 1 ≠ 0) : ((p - 1 : ℕ) : ℤ) ≠ 0) hre

private theorem dvd_three_sum_of_order_three_free {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → α) (t : α → EisensteinRing)
    (hmem : ∀ x ∈ T, f x ∈ T) (h3 : ∀ x ∈ T, f (f (f x)) = x)
    (hne : ∀ x ∈ T, f x ≠ x) (hinv : ∀ x ∈ T, t (f x) = t x) :
    3 ∣ (∑ x ∈ T, t x).re ∧ 3 ∣ (∑ x ∈ T, t x).im := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | ind m ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [Finset.sum_empty, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, dvd_zero, and_self]
    · set x₁ := f x; set x₂ := f x₁
      have hx₁ : x₁ ∈ T := hmem x hx; have hx₂ : x₂ ∈ T := hmem x₁ hx₁
      have h10 : x₁ ≠ x := hne x hx; have h21 : x₂ ≠ x₁ := hne x₁ hx₁
      have h20 : x₂ ≠ x := fun h => h10 (by rw [← h3 x hx]; exact congrArg f h.symm)
      set O : Finset α := {x, x₁, x₂}
      have hOT : O ⊆ T := fun y hy => by
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      set T' : Finset α := T \ O
      have hT'_lt : T'.card < m := hcard ▸ Finset.card_lt_card (Finset.sdiff_ssubset hOT ⟨x, Finset.mem_insert_self _ _⟩)
      have hT'_mem : ∀ y ∈ T', f y ∈ T' := fun y hy => by
        obtain ⟨hyT, hyO⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨hmem y hyT, fun hfyO => hyO ?_⟩
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hfyO ⊢
        rcases hfyO with h | h | h
        · right; right; rw [← h3 y hyT, h]
        · left; rw [← h3 y hyT, h, ← h3 x hx]
        · right; left; rw [← h3 y hyT, h, show f x₂ = x from h3 x hx]
      obtain ⟨hre', him'⟩ := ih T'.card hT'_lt T' hT'_mem (fun y hy => h3 y (Finset.sdiff_subset hy))
        (fun y hy => hne y (Finset.sdiff_subset hy)) (fun y hy => hinv y (Finset.sdiff_subset hy)) rfl
      have hsplit : ∑ y ∈ T, t y = (∑ y ∈ T', t y) + (t x + t x + t x) := by
        rw [← Finset.sdiff_union_of_subset hOT, Finset.sum_union disjoint_sdiff_self_left]; congr 1
        simp only [O]
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h10.symm, h20.symm⟩),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h21.symm), Finset.sum_singleton,
          show t x₂ = t x₁ from hinv x₁ hx₁, show t x₁ = t x from hinv x hx]; ring
      rw [hsplit, QuadraticAlgebra.re_add, QuadraticAlgebra.re_add, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_add, QuadraticAlgebra.im_add]
      exact ⟨dvd_add hre' ⟨(t x).re, by ring⟩, dvd_add him' ⟨(t x).im, by ring⟩⟩

private theorem cubicJacobi_mod_three {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    3 ∣ (cubicJacobi p).re + 1 ∧ 3 ∣ (cubicJacobi p).im := by
  have hp7 : 7 ≤ p := prime_ge_seven_of_mod_three Fact.out hp3
  set u : ZMod p := ((zmodUnitGen p ^ ((p - 1) / 3) : (ZMod p)ˣ) : ZMod p)
  have hu0 : u ≠ 0 := (zmodUnitGen p ^ ((p - 1) / 3)).ne_zero
  have hu1 : u ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by omega) (zmodUnitGen_orderOf p ▸ orderOf_dvd_of_pow_eq_one
      (Units.ext (by simpa only [Units.val_one] using h) : zmodUnitGen p ^ ((p - 1) / 3) = 1)); omega
  have hu3 : u ^ 3 = 1 := by
    rw [show u ^ 3 = ((zmodUnitGen p ^ ((p - 1) / 3 * 3) : (ZMod p)ˣ) : ZMod p) by rw [pow_mul, Units.val_pow_eq_pow_val],
      show (p - 1) / 3 * 3 = p - 1 by omega, ← zmodUnitGen_orderOf p, pow_orderOf_eq_one, Units.val_one]
  have huq : u ^ 2 + u + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hu3 : (u - 1) * (u ^ 2 + u + 1) = 0)).resolve_left (sub_ne_zero.mpr hu1)
  set r₁ : ZMod p := -u; set r₂ : ZMod p := -u ^ 2
  have hr12 : r₁ ≠ r₂ := fun h => hu1 (mul_left_cancel₀ hu0 (by dsimp only [r₁, r₂] at h; linear_combination h : u * u = u * 1))
  have hr1_eq : r₁ * (1 - r₁) = 1 := by dsimp only [r₁]; linear_combination -huq
  have hr2_eq : r₂ * (1 - r₂) = 1 := by dsimp only [r₂]; linear_combination -u * hu3 - huq
  have hfix_iff : ∀ x : ZMod p, x * (1 - x) = 1 ↔ x = r₁ ∨ x = r₂ := fun x => by
    have hfac : (x - r₁) * (x - r₂) = 1 - x * (1 - x) := by dsimp only [r₁, r₂]; linear_combination x * huq + hu3
    rw [eq_comm, ← sub_eq_zero, ← hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hr_ne01 : ∀ r : ZMod p, r * (1 - r) = 1 → r ≠ 0 ∧ r ≠ 1 := fun r hr =>
    ⟨fun h => by rw [h, zero_mul] at hr; exact zero_ne_one hr, fun h => by rw [h, sub_self, mul_zero] at hr; exact zero_ne_one hr⟩
  set S : Finset (ZMod p) := (Finset.univ.erase 0).erase 1
  set T : Finset (ZMod p) := (S.erase r₁).erase r₂
  set f : ZMod p → ZMod p := fun x => (1 - x)⁻¹
  set t : ZMod p → EisensteinRing := fun x => cubicChar p x * cubicChar p (1 - x)
  have hf_S : ∀ x ∈ S, f x ∈ S ∧ f (f (f x)) = x ∧ t (f x) = t x := fun x hx => by
    have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have hfx1 : f x ≠ 1 := fun h => hx0 (by
      have h1 : 1 - x = 1 := by simpa only [f, inv_eq_one] using h
      linear_combination -h1)
    have h1fx : 1 - f x = -x * (1 - x)⁻¹ := by dsimp only [f]; field_simp [h1x]; ring
    have hffx : f (f x) = -(1 - x) * x⁻¹ := by rw [show f (f x) = (1 - f x)⁻¹ from rfl, h1fx]; field_simp [hx0, h1x]
    have hfffx : f (f (f x)) = x := by rw [show f (f (f x)) = (1 - f (f x))⁻¹ from rfl, hffx]; field_simp [hx0, h1x]; ring
    have hinv_inv : cubicChar p (1 - x) * cubicChar p (1 - x)⁻¹ = 1 := by rw [← cubicChar_mul hp3, mul_inv_cancel₀ h1x, cubicChar_one hp3]
    have hsq_inv : cubicChar p (1 - x)⁻¹ ^ 2 = cubicChar p (1 - x) := by
      calc cubicChar p (1 - x)⁻¹ ^ 2 = cubicChar p (1 - x)⁻¹ ^ 2 * cubicChar p (1 - x) ^ 3 := by rw [cubicChar_pow_three h1x, mul_one]
        _ = (cubicChar p (1 - x) * cubicChar p (1 - x)⁻¹) ^ 2 * cubicChar p (1 - x) := by ring
        _ = cubicChar p (1 - x) := by rw [hinv_inv, one_pow, one_mul]
    have ht : t (f x) = t x := by
      dsimp only [t, f]; rw [h1fx, show -x * (1 - x)⁻¹ = (-1 : ZMod p) * (x * (1 - x)⁻¹) by ring,
        cubicChar_mul hp3, cubicChar_neg_one hp3, one_mul, cubicChar_mul hp3]
      calc cubicChar p (1 - x)⁻¹ * (cubicChar p x * cubicChar p (1 - x)⁻¹) = cubicChar p x * cubicChar p (1 - x)⁻¹ ^ 2 := by ring
        _ = cubicChar p x * cubicChar p (1 - x) := by rw [hsq_inv]
    exact ⟨Finset.mem_erase.mpr ⟨hfx1, Finset.mem_erase.mpr ⟨inv_ne_zero h1x, Finset.mem_univ _⟩⟩, hfffx, ht⟩
  have hf_fix : ∀ x ∈ S, f x = x ↔ x = r₁ ∨ x = r₂ := fun x hx => by
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx).1)
    rw [← hfix_iff x]; dsimp only [f]
    exact ⟨fun h => by calc x * (1 - x) = (1 - x)⁻¹ * (1 - x) := by conv_lhs => lhs; rw [← h]
        _ = 1 := inv_mul_cancel₀ h1x, fun h => inv_eq_of_mul_eq_one_right (by rwa [mul_comm])⟩
  have hT_sub_S : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hr1S : r₁ ∈ S := Finset.mem_erase.mpr ⟨(hr_ne01 r₁ hr1_eq).2, Finset.mem_erase.mpr ⟨(hr_ne01 r₁ hr1_eq).1, Finset.mem_univ _⟩⟩
  have hr2S : r₂ ∈ S := Finset.mem_erase.mpr ⟨(hr_ne01 r₂ hr2_eq).2, Finset.mem_erase.mpr ⟨(hr_ne01 r₂ hr2_eq).1, Finset.mem_univ _⟩⟩
  have hT_mem : ∀ x ∈ T, f x ∈ T := fun x hx => by
    have hxS := hT_sub_S hx
    have hfr1 : f r₁ = r₁ := (hf_fix r₁ hr1S).mpr (Or.inl rfl)
    have hfr2 : f r₂ = r₂ := (hf_fix r₂ hr2S).mpr (Or.inr rfl)
    refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 ?_,
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 ?_, (hf_S x hxS).1⟩⟩
    · rw [← (hf_S x hxS).2.1, h, hfr2, hfr2]
    · rw [← (hf_S x hxS).2.1, h, hfr1, hfr1]
  have hT_ne : ∀ x ∈ T, f x ≠ x := fun x hx h => by
    rcases (hf_fix x (hT_sub_S hx)).mp h with rfl | rfl
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 rfl
    · exact (Finset.mem_erase.mp hx).1 rfl
  obtain ⟨hreT, himT⟩ := dvd_three_sum_of_order_three_free T f t hT_mem
    (fun x hx => (hf_S x (hT_sub_S hx)).2.1) hT_ne (fun x hx => (hf_S x (hT_sub_S hx)).2.2)
  have hJ_split : cubicJacobi p = 2 + ∑ x ∈ T, t x := by
    have h1 : cubicJacobi p = t 0 + (t 1 + ∑ x ∈ S, t x) := by
      unfold cubicJacobi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ (1 : ZMod p)⟩)]
    have h2 : ∑ x ∈ S, t x = t r₁ + (t r₂ + ∑ x ∈ T, t x) := by
      rw [← Finset.add_sum_erase _ _ hr1S, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, hr2S⟩)]
    rw [h1, h2, show t 0 = 0 by dsimp only [t]; rw [cubicChar_zero, zero_mul],
      show t 1 = 0 by dsimp only [t]; rw [sub_self, cubicChar_zero, mul_zero],
      show t r₁ = 1 by dsimp only [t]; rw [← cubicChar_mul hp3, hr1_eq, cubicChar_one hp3],
      show t r₂ = 1 by dsimp only [t]; rw [← cubicChar_mul hp3, hr2_eq, cubicChar_one hp3]]; ring
  rw [hJ_split, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    show (2 : EisensteinRing).re = 2 by decide, show (2 : EisensteinRing).im = 0 by decide, zero_add]
  exact ⟨by rw [show 2 + (∑ x ∈ T, t x).re + 1 = 3 + (∑ x ∈ T, t x).re by ring]; exact dvd_add (dvd_refl 3) hreT, himT⟩

/-- **Norm and modulo-3 congruence of `cubicJacobi p`**: `(cubicJacobi p).norm = p`,
`3 ∣ (cubicJacobi p).re + 1`, and `3 ∣ (cubicJacobi p).im`. -/
theorem cubicJacobi_norm_and_mod_three {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    (cubicJacobi p).norm = (p : ℤ) ∧ 3 ∣ (cubicJacobi p).re + 1 ∧ 3 ∣ (cubicJacobi p).im :=
  ⟨cubicJacobi_norm_eq hp3, cubicJacobi_mod_three hp3⟩

/-- **Gauss's cubic representation `4 * p = L ^ 2 + 27 * M ^ 2` (`L % 3 = 1`)** in pure `ℤ[ω]`. -/
theorem prime_four_mul_eq_sq_add_27_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ L M : ℤ, 4 * (p : ℤ) = L ^ 2 + 27 * M ^ 2 ∧ L % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hnorm, ⟨k, hk⟩, ⟨M, hM⟩⟩ := cubicJacobi_norm_and_mod_three (p := p) hp3
  refine ⟨2 * (cubicJacobi p).re - (cubicJacobi p).im, M, ?_, by omega⟩
  have h4 := eis_four_mul_norm (cubicJacobi p); rw [hnorm, hM] at h4; rw [hM]; linarith

private theorem isCube_iff_pow_div_three_eq_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {x : ZMod p} (hx : x ≠ 0) : (∃ y : ZMod p, y ^ 3 = x) ↔ x ^ ((p - 1) / 3) = 1 := by
  have hp7 : 7 ≤ p := prime_ge_seven_of_mod_three Fact.out hp3
  refine ⟨fun ⟨y, hy⟩ => ?_, fun hpow => ?_⟩
  · have hy0 : y ≠ 0 := fun h0 => hx (by rw [← hy, h0, zero_pow (by decide)])
    rw [← hy, ← pow_mul, show 3 * ((p - 1) / 3) = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hy0
  · set xu : (ZMod p)ˣ := Units.mk0 x hx
    have hxu : xu ^ ((p - 1) / 3) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]; exact hpow)
    obtain ⟨⟨y, hy⟩, -⟩ := exists_pow_eq_of_pow_dvd_and_order xu ((p - 1) / 3) hxu
    rw [Nat.card_eq_fintype_card, ZMod.card_units, Nat.gcd_eq_right (⟨3, by omega⟩ : (p - 1) / 3 ∣ p - 1),
      Nat.div_eq_of_eq_mul_left (by omega) (by omega : p - 1 = 3 * ((p - 1) / 3))] at hy
    exact ⟨(y : ZMod p), by simpa only [xu, Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hy⟩

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (hlt : d < p) : p % d ≠ 0 :=
  fun h => by rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> omega

private theorem primes_mod_three_lt_200 :
    ∀ t ∈ Finset.range 67, let p := 3 * t + 1
      2 ≤ p → (2 < p → p % 2 ≠ 0) → (5 < p → p % 5 ≠ 0) → (7 < p → p % 7 ≠ 0) →
      (11 < p → p % 11 ≠ 0) → (13 < p → p % 13 ≠ 0) →
      p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 43 ∨ p = 61 ∨ p = 67 ∨ p = 73 ∨
      p = 79 ∨ p = 97 ∨ p = 103 ∨ p = 109 ∨ p = 127 ∨ p = 139 ∨ p = 151 ∨ p = 157 ∨
      p = 163 ∨ p = 181 ∨ p = 193 ∨ p = 199 := by decide

private theorem four_mul_eq_sq_add_243_lt_200_check :
    ∀ k ∈ Finset.range 25, (k ^ 2 + 243) % 4 = 0 →
      let p := (k ^ 2 + 243) / 4
      (3 < p → p % 3 ≠ 0) → (7 < p → p % 7 ≠ 0) →
      p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 103 ∨ p = 151 ∨ p = 193 := by decide

private theorem pow_three_mod_prime_lt_200 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hp200 : p < 200) :
    (3 : ZMod p) ^ ((p - 1) / 3) = 1 ↔ p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 103 ∨ p = 151 ∨ p = 193 := by
  have hpeq : p = 3 * (p / 3) + 1 := by omega
  have hcases := primes_mod_three_lt_200 (p / 3) (Finset.mem_range.mpr (by omega))
    (hpeq ▸ hp.two_le) (hpeq ▸ prime_mod_ne_zero hp (by decide)) (hpeq ▸ prime_mod_ne_zero hp (by decide))
    (hpeq ▸ prime_mod_ne_zero hp (by decide)) (hpeq ▸ prime_mod_ne_zero hp (by decide))
    (hpeq ▸ prime_mod_ne_zero hp (by decide))
  rw [← hpeq] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Exact `4 * p = L ^ 2 + 243 * N ^ 2` witnesses** for all cubic-residue primes `< 200`. -/
theorem three_cubic_residue_243_witnesses_below_200 :
    4 * (61 : ℤ) = 1 ^ 2 + 243 * 1 ^ 2 ∧ 4 * (67 : ℤ) = 5 ^ 2 + 243 * 1 ^ 2 ∧
    4 * (73 : ℤ) = 7 ^ 2 + 243 * 1 ^ 2 ∧ 4 * (103 : ℤ) = 13 ^ 2 + 243 * 1 ^ 2 ∧
    4 * (151 : ℤ) = 19 ^ 2 + 243 * 1 ^ 2 ∧ 4 * (193 : ℤ) = 23 ^ 2 + 243 * 1 ^ 2 := by decide

/-- **Exact Gauss–Jacobi `3 ∣ M` (`4 p = L² + 243 N²`) verification for all primes `p < 200`
with `p % 3 = 1`**: `3` is a cube mod `p` iff `4 * p = L ^ 2 + 243 * N ^ 2` iff
`p ∈ {61, 67, 73, 103, 151, 193}`. -/
theorem three_isCube_iff_243_below_200 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hp200 : p < 200) :
    ((∃ y : ZMod p, y ^ 3 = (3 : ZMod p)) ↔ ∃ L N : ℤ, 4 * (p : ℤ) = L ^ 2 + 243 * N ^ 2) ∧
    ((∃ y : ZMod p, y ^ 3 = (3 : ZMod p)) ↔ p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 103 ∨ p = 151 ∨ p = 193) := by
  have hcube_iff : (∃ y : ZMod p, y ^ 3 = (3 : ZMod p)) ↔
      p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 103 ∨ p = 151 ∨ p = 193 := by
    have : Fact p.Prime := ⟨hp⟩
    have h30 : (3 : ZMod p) ≠ 0 := fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h0); omega
    exact (isCube_iff_pow_div_three_eq_one hp3 h30).trans (pow_three_mod_prime_lt_200 hp hp3 hp200)
  have h243_iff : (∃ L N : ℤ, 4 * (p : ℤ) = L ^ 2 + 243 * N ^ 2) ↔
      p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 103 ∨ p = 151 ∨ p = 193 := by
    constructor
    · rintro ⟨L, N, hLN⟩
      have hNsq1 : N ^ 2 = 1 := by
        rcases (by omega : N ≤ -2 ∨ N = -1 ∨ N = 0 ∨ N = 1 ∨ 2 ≤ N) with h | rfl | rfl | rfl | h
        · exfalso; nlinarith [sq_nonneg L]
        · decide
        · exfalso
          obtain ⟨k, hk⟩ : 2 ∣ L.natAbs := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * p, by zify; rw [sq_abs]; linarith⟩
          exact hp.not_isSquare ⟨k, by
            have hL : (L.natAbs : ℤ) = 2 * k := by exact_mod_cast hk
            have h4p : (4 * p : ℤ) = (2 * k : ℤ) ^ 2 := by rw [← hL, Int.natAbs_sq]; linarith
            nlinarith⟩
        · decide
        · exfalso; nlinarith [sq_nonneg L]
      have hnat : 4 * p = L.natAbs ^ 2 + 243 := by zify; rw [sq_abs]; linarith
      have hLlt : L.natAbs < 25 := by by_contra hge; nlinarith
      have hdiv : p = (L.natAbs ^ 2 + 243) / 4 := by omega
      have hres := four_mul_eq_sq_add_243_lt_200_check L.natAbs (Finset.mem_range.mpr hLlt) (by omega)
        (hdiv ▸ prime_mod_ne_zero hp (by decide)) (hdiv ▸ prime_mod_ne_zero hp (by decide))
      rwa [← hdiv] at hres
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        [exact ⟨1, 1, by decide⟩; exact ⟨5, 1, by decide⟩; exact ⟨7, 1, by decide⟩;
         exact ⟨13, 1, by decide⟩; exact ⟨19, 1, by decide⟩; exact ⟨23, 1, by decide⟩]
  exact ⟨hcube_iff.trans h243_iff.symm, hcube_iff⟩

/-- **`p ≥ 61` cubic-residue lower bound for `3`**: for every prime `p ≡ 1 [MOD 3]`,
if `3` is a cube modulo `p`, then `61 ≤ p`. -/
theorem sixtyone_le_of_three_isCube_mod_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hcube : ∃ y : ZMod p, y ^ 3 = (3 : ZMod p)) : 61 ≤ p := by
  by_contra hlt
  rcases (three_isCube_iff_243_below_200 hp hp3 (by omega)).2.mp hcube with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Immediate OPN corollary**: for every OPN with `P.p % 3 = 1`, `3 ∈ eulerPreimages P`, and
`¬ (3 ∣ 2 * P.m.factorization 3 + 1)`, we have `61 ≤ P.p`, `3` is a `12`-th power mod `P.p`, and
`4 * P.p = L ^ 2 + 27 * M ^ 2` with `L % 3 = 1`. -/
theorem opn_euler_prime_ge_61_of_three_in_preimages {n : ℕ} (P : OddPerfectParams n)
    (hp3 : P.p % 3 = 1) (h3mem : 3 ∈ eulerPreimages P)
    (hnd3 : ¬ (3 ∣ 2 * P.m.factorization 3 + 1)) :
    61 ≤ P.p ∧ (∃ y : ZMod P.p, y ^ 12 = (3 : ZMod P.p)) ∧
    ∃ L M : ℤ, 4 * (P.p : ℤ) = L ^ 2 + 27 * M ^ 2 ∧ L % 3 = 1 := by
  have hp12 : P.p % 12 = 1 := by have := P.hp4; omega
  obtain ⟨⟨y, hy⟩, -⟩ := opn_euler_preimage_twelve_power_residue P hp12 h3mem hnd3
  exact ⟨sixtyone_le_of_three_isCube_mod_prime P.hp_prime hp3 ⟨y ^ 4, by rw [← pow_mul]; exact hy⟩,
    ⟨y, hy⟩, prime_four_mul_eq_sq_add_27_sq P.hp_prime hp3⟩

/-! ### Block 3 — Anti-Spoof & Canonical `(6, 10)`-Monster Filter -/

private theorem not_isCyclic_of_three_sq_eq_one {G : Type*} [Group G] [Finite G]
    {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) :
    ¬ IsCyclic G := by
  intro hcyc; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  set N := Nat.card G
  have hhalf : ∀ x : G, x ^ 2 = 1 → x = 1 ∨ x = g ^ (N / 2) := fun x hx => by
    obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (hg x); dsimp only at he
    have hNdvd : N ∣ e * 2 := hord ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul, he, hx])
    by_cases h2N : 2 ∣ N
    · obtain ⟨m, hm⟩ := h2N
      obtain ⟨q, hq⟩ : m ∣ e := (mul_dvd_mul_iff_right two_ne_zero).mp (by rwa [mul_comm m 2, ← hm])
      have hgm2 : (g ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hm, ← hord, pow_orderOf_eq_one]
      rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← he, hq, ← two_mul, show m * (2 * k) = m * 2 * k by ring, pow_mul, pow_mul, hgm2, one_pow]
      · right; rw [show N / 2 = m by omega, ← he, hq, show m * (2 * k + 1) = m * 2 * k + m by ring,
          pow_add, pow_mul, pow_mul, hgm2, one_pow, one_mul]
    · left
      obtain ⟨k, hk⟩ := ((Nat.prime_two.coprime_iff_not_dvd.mpr h2N).symm).dvd_of_dvd_mul_right hNdvd
      rw [← he, hk, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  rcases hhalf a ha with h | haeq
  · exact ha1 h
  · rcases hhalf b hb with h | hbeq; · exact hb1 h
    exact hab (haeq.trans hbeq.symm)

/-- **Anti-spoof & canonical `(6, 10)`-monster power-residue filter**:
1. On Descartes's spoof (`D = 198585576189`, formal Euler base `22021 = 19^2 * 61`), `22021` is
   composite, `(ZMod 22021)ˣ` admits an extra involution `13358 ≠ ±1` and is therefore **not
   cyclic**, breaking the Galois functor `r ↦ (ZMod r)ˣ`;
2. Concrete cubic / `12`-th power witnesses at `p = 61`, `p = 193`, and `p = 1093 ∣ σ 1 (3 ^ 6)`;
3. Canonical `(6, 10)`-monster `(397, 29)`: `397 % 12 = 1`, `29 ∣ σ 1 (397 ^ 6)`, `29` is a 4th
   power mod `397`, and `397` is a 4th power mod `29`. -/
theorem descartes_and_power_residue_filter :
    let D := (spoofValue descartesSpoof).natAbs
    (IsSpoofPerfect descartesSpoof ∧ D = 198585576189 ∧ ¬ Nat.Perfect D ∧
      22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
      (∃ x : (ZMod 22021)ˣ, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) ∧
      ¬ IsCyclic (ZMod 22021)ˣ) ∧
    (Nat.Prime 61 ∧ 61 % 12 = 1 ∧ (4 : ZMod 61) ^ 3 = 3 ∧ 4 * (61 : ℤ) = 1 ^ 2 + 243 * 1 ^ 2) ∧
    (Nat.Prime 193 ∧ 193 % 12 = 1 ∧ (11 : ZMod 193) ^ 12 = 3 ∧ 4 * (193 : ℤ) = 23 ^ 2 + 243 * 1 ^ 2) ∧
    (Nat.Prime 1093 ∧ 1093 % 12 = 1 ∧ 1093 ∣ σ 1 (3 ^ 6) ∧ (27 : ZMod 1093) ^ 12 = 3) ∧
    (Nat.Prime 397 ∧ 397 % 12 = 1 ∧ Nat.Prime 29 ∧ 29 ∣ σ 1 (397 ^ 6) ∧
      (26 : ZMod 397) ^ 4 = 29 ∧ (6 : ZMod 29) ^ 4 = 397) := by
  let x₀ : (ZMod 22021)ˣ := ⟨13358, 13358, by decide, by decide⟩
  have hx0_sq : x₀ ^ 2 = 1 := Units.ext (by decide)
  have hx0_ne1 : x₀ ≠ 1 := fun h => absurd (congrArg Units.val h) (by decide)
  have hx0_nem1 : x₀ ≠ -1 := fun h => absurd (congrArg Units.val h) (by decide)
  have hm1_ne1 : (-1 : (ZMod 22021)ˣ) ≠ 1 := fun h => absurd (congrArg Units.val h) (by decide)
  have h1093_dvd : 1093 ∣ σ 1 (3 ^ 6) := by rw [sigma_one_apply_prime_pow Nat.prime_three]; norm_num [sum_range_succ]
  have h29_dvd : 29 ∣ σ 1 (397 ^ 6) := by
    rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 397)]; push_cast; decide
  exact ⟨⟨descartesSpoof_isSpoofPerfect, by unfold descartesSpoof spoofValue; norm_num,
      descartesSpoof_true_radical_eq_and_not_perfect.2, by norm_num, by norm_num, ⟨x₀, hx0_sq, hx0_ne1, hx0_nem1⟩,
      not_isCyclic_of_three_sq_eq_one neg_one_sq hx0_sq hm1_ne1 hx0_ne1 hx0_nem1.symm⟩,
    ⟨by norm_num, by decide, by decide, by decide⟩, ⟨by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, h1093_dvd, by decide⟩, ⟨by norm_num, by decide, by norm_num, h29_dvd, by decide, by decide⟩⟩

end Strategy.Proofs
