module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.LockBFactorization

/-!
# Descente dans l'anneau des entiers d'Eisenstein `ℤ[ω]` pour le Verrou B et `T5`

Inspiré par l'étude des corps quadratiques imaginaires (`ImaginaryQuadraticField.lean` de
`external/riemann-hypothesis`, commit `406bf42fd1aa`, Apache-2.0), mais construit **100 % en
pur Mathlib `v4.37.0`** sans dépendance externe ni instance globale conflictuelle (`IMP-06`).

## Contenu (zéro `sorry`, zéro `axiom`, zéro `native_decide`, zéro `instance` globale)

1. **Bloc 1 — Arithmétique de `ℤ[ω]` (`EisensteinInt`)** :
   - Structure `EisensteinInt` représentant `a + b * ω` (`ω² + ω + 1 = 0`), conjugaison, norme
     `N(a, b) = a² - a b + b²`, multiplicativité exacte `N(z w) = N(z) N(w)` ;
   - **Division euclidienne** `EisensteinInt.exists_div_mod_norm_lt` : pour tout `y ≠ 0`,
     `∃ q r, x = q * y + r ∧ r.norm < y.norm` ;
   - **Théorème de Fermat–Euler** `prime_mod_three_eq_one_exists_eisenstein_norm` : tout premier
     `r ≡ 1 [MOD 3]` (et `r = 3`) est norme d'un entier d'Eisenstein, donc s'écrit
     `r = u² + u v + v²` (`u, v : ℕ`) et `4 r = A² + 3 B²` ;
   - Extension par multiplicativité à tout entier positif `M` dont tous les facteurs premiers sont
     `3` ou `≡ 1 [MOD 3]` (`eisenstein_repr_of_prime_factors`).
2. **Bloc 2 — Application au Verrou B (`hResB_alpha5` & `hResB_alpha_ge17`)** :
   - Factorisation normique `Q² ± Q + 1 = N(Q ∓ ω)` ;
   - `eisenstein_repr_of_dvd_quad_pm_self_add_one` : tout diviseur positif de `Q² ± Q + 1`
     est représentable par `u² + u v + v²` et `4 M = A² + 3 B²` ;
   - `lock_b_alpha_mod_six_eq_five_eisenstein_descent` : dans la 3-factorisation de
     `LockBFactorization` (`P.α % 6 = 5`, couvrant `α = 5` et `17 ≤ α ∧ 3 ∣ k`), les facteurs
     `s₁`, `s₂` et leur produit `s₁ * s₂` sont des normes d'Eisenstein avec dichotomie exacte
     `mod 6` selon `P.p % 3`.
3. **Bloc 3 — Socle cubique `T5` (`σ(q²) = q² + q + 1`) & filtre anti-*spoof*** :
   - `t5_cubic_eisenstein_descent` & `descartesSpoof_and_pell_eisenstein_filter`.
-/

@[expose] public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 1 — Anneau euclidien des entiers d'Eisenstein `ℤ[ω]` -/

/-- Entier d'Eisenstein `a + b * ω` où `ω² + ω + 1 = 0` (`ω² = -ω - 1`). -/
@[ext]
structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace EisensteinInt

/-- Zéro dans `ℤ[ω]`. -/
def zero : EisensteinInt := ⟨0, 0⟩

/-- Unité `1` dans `ℤ[ω]`. -/
def one : EisensteinInt := ⟨1, 0⟩

/-- Opposé dans `ℤ[ω]`. -/
def neg (z : EisensteinInt) : EisensteinInt := ⟨-z.a, -z.b⟩

/-- Addition dans `ℤ[ω]`. -/
def add (z w : EisensteinInt) : EisensteinInt := ⟨z.a + w.a, z.b + w.b⟩

/-- Soustraction dans `ℤ[ω]`. -/
def sub (z w : EisensteinInt) : EisensteinInt := ⟨z.a - w.a, z.b - w.b⟩

/-- Multiplication dans `ℤ[ω]` (`(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`). -/
def mul (z w : EisensteinInt) : EisensteinInt :=
  ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩

/-- Conjugaison `a + b ω̄ = (a - b) - b ω` (car `ω̄ = -1 - ω`). -/
def conj (z : EisensteinInt) : EisensteinInt := ⟨z.a - z.b, -z.b⟩

/-- Norme entière `N(a + b ω) = a² - a b + b²`. -/
def norm (z : EisensteinInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

/-- Norme naturelle `N(z).toNat`. -/
def natNorm (z : EisensteinInt) : ℕ := z.norm.toNat

/-- Plongement de `ℤ` dans `ℤ[ω]`. -/
def ofInt (m : ℤ) : EisensteinInt := ⟨m, 0⟩

theorem norm_nonneg (z : EisensteinInt) : 0 ≤ z.norm := by
  dsimp only [norm]
  have h4 : 4 * (z.a ^ 2 - z.a * z.b + z.b ^ 2) = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]

theorem norm_eq_zero_iff (z : EisensteinInt) : z.norm = 0 ↔ z = zero := by
  constructor
  · intro h
    dsimp only [norm] at h
    have h4 : (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 0 := by linarith
    have hb2 : z.b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
    have hb : z.b = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : (2 * z.a - z.b) ^ 2 = 0 := by linarith
    have ha : z.a = 0 := by
      have := sq_eq_zero_iff.mp ha2
      omega
    exact EisensteinInt.ext ha hb
  · rintro rfl
    rfl

theorem norm_pos_of_ne_zero {z : EisensteinInt} (hz : z ≠ zero) : 0 < z.norm := by
  have h0 := norm_nonneg z
  have hne : z.norm ≠ 0 := fun h ↦ hz ((norm_eq_zero_iff z).mp h)
  omega

theorem natNorm_cast (z : EisensteinInt) : (z.natNorm : ℤ) = z.norm :=
  Int.toNat_of_nonneg (norm_nonneg z)

theorem mul_comm (z w : EisensteinInt) : mul z w = mul w z := by
  ext <;> dsimp only [mul] <;> ring

theorem mul_assoc (x y z : EisensteinInt) : mul (mul x y) z = mul x (mul y z) := by
  ext <;> dsimp only [mul] <;> ring

theorem mul_one (z : EisensteinInt) : mul z one = z := by
  ext <;> dsimp only [mul, one] <;> ring

theorem one_mul (z : EisensteinInt) : mul one z = z := by
  ext <;> dsimp only [mul, one] <;> ring

theorem mul_add (x y z : EisensteinInt) : mul x (add y z) = add (mul x y) (mul x z) := by
  ext <;> dsimp only [mul, add] <;> ring

theorem add_mul (x y z : EisensteinInt) : mul (add x y) z = add (mul x z) (mul y z) := by
  ext <;> dsimp only [mul, add] <;> ring

theorem sub_mul (x y z : EisensteinInt) : mul (sub x y) z = sub (mul x z) (mul y z) := by
  ext <;> dsimp only [mul, sub] <;> ring

theorem sub_add_cancel (x y : EisensteinInt) : add (sub x y) y = x := by
  ext <;> dsimp only [add, sub] <;> ring

theorem mul_conj (z : EisensteinInt) : mul z z.conj = ofInt z.norm := by
  ext <;> dsimp only [mul, conj, ofInt, norm] <;> ring

theorem mul_ofInt (z : EisensteinInt) (m : ℤ) : mul z (ofInt m) = ⟨z.a * m, z.b * m⟩ := by
  ext <;> dsimp only [mul, ofInt] <;> ring

theorem norm_mul (z w : EisensteinInt) : (mul z w).norm = z.norm * w.norm := by
  dsimp only [mul, norm]
  ring

theorem norm_ofInt (m : ℤ) : (ofInt m).norm = m ^ 2 := by
  dsimp only [ofInt, norm]
  ring

/-- Division euclidienne dans `ℤ[ω]` : pour tout `y ≠ 0`, il existe `q, r : EisensteinInt`
tels que `x = q * y + r` et `r.norm < y.norm`. -/
theorem exists_div_mod_norm_lt (x y : EisensteinInt) (hy : y ≠ zero) :
    ∃ q r : EisensteinInt, x = add (mul q y) r ∧ r.norm < y.norm := by
  set N : ℤ := y.norm
  have hN : 0 < N := norm_pos_of_ne_zero hy
  set p := mul x y.conj
  -- Choix des quotients entiers arrondis `q₁, q₂` vérifiant `|2 * (p.a - q₁ * N)| ≤ N`.
  let q₁ : ℤ := (2 * p.a + N) / (2 * N)
  let q₂ : ℤ := (2 * p.b + N) / (2 * N)
  have h2N : 0 < 2 * N := by omega
  have hrem1_lo : 0 ≤ (2 * p.a + N) % (2 * N) := Int.emod_nonneg _ h2N.ne'
  have hrem1_hi : (2 * p.a + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2N
  have hrem2_lo : 0 ≤ (2 * p.b + N) % (2 * N) := Int.emod_nonneg _ h2N.ne'
  have hrem2_hi : (2 * p.b + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2N
  have hdiv1 : 2 * N * q₁ + (2 * p.a + N) % (2 * N) = 2 * p.a + N := by
    linarith [Int.emod_add_mul_ediv (2 * p.a + N) (2 * N)]
  have hdiv2 : 2 * N * q₂ + (2 * p.b + N) % (2 * N) = 2 * p.b + N := by
    linarith [Int.emod_add_mul_ediv (2 * p.b + N) (2 * N)]
  set A : ℤ := p.a - q₁ * N
  set B : ℤ := p.b - q₂ * N
  have hA_lo : -N ≤ 2 * A := by dsimp only [A]; linarith
  have hA_hi : 2 * A ≤ N := by dsimp only [A]; linarith
  have hB_lo : -N ≤ 2 * B := by dsimp only [B]; linarith
  have hB_hi : 2 * B ≤ N := by dsimp only [B]; linarith
  have hA2 : 4 * A ^ 2 ≤ N ^ 2 := by nlinarith
  have hB2 : 4 * B ^ 2 ≤ N ^ 2 := by nlinarith
  have hAB : -N ^ 2 ≤ 4 * A * B ∧ 4 * A * B ≤ N ^ 2 := by
    constructor <;> nlinarith
  let q : EisensteinInt := ⟨q₁, q₂⟩
  let r : EisensteinInt := sub x (mul q y)
  have hrec : x = add (mul q y) r := by
    ext <;> dsimp only [add, sub, r] <;> ring
  have hr_conj : mul r y.conj = ⟨A, B⟩ := by
    have h1 : mul r y.conj = sub p (mul q (ofInt N)) := by
      dsimp only [r, p]
      rw [sub_mul, mul_assoc, mul_conj]
    rw [h1, mul_ofInt]
    ext <;> dsimp only [sub, q, A, B]
  have hnorm_prod : r.norm * N = A ^ 2 - A * B + B ^ 2 := by
    have h2 := congrArg norm hr_conj
    rw [norm_mul] at h2
    have hconj_norm : y.conj.norm = N := by
      dsimp only [conj, norm, N]
      ring
    rw [hconj_norm] at h2
    exact h2
  have hlt_mul : r.norm * N < N * N := by
    nlinarith
  exact ⟨q, r, hrec, by nlinarith⟩

/-- Toute norme entière `a² - a b + b²` d'un entier d'Eisenstein s'écrit `u² + u v + v²`
avec deux entiers **naturels** `u, v : ℕ` et vérifie `4 M = A² + 3 B²`. -/
theorem exists_nat_form_of_norm {M : ℕ} (z : EisensteinInt) (hz : z.norm = (M : ℤ)) :
    (∃ u v : ℕ, M = u ^ 2 + u * v + v ^ 2) ∧ (∃ A B : ℕ, 4 * M = A ^ 2 + 3 * B ^ 2) := by
  have hquad : (M : ℤ) = z.a ^ 2 - z.a * z.b + z.b ^ 2 := hz.symm
  have h4 : 4 * (M : ℤ) = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by linarith
  have hAB : ∃ A B : ℕ, 4 * M = A ^ 2 + 3 * B ^ 2 := by
    refine ⟨(2 * z.a - z.b).natAbs, z.b.natAbs, ?_⟩
    have hcast : ((4 * M : ℕ) : ℤ) =
        (((2 * z.a - z.b).natAbs ^ 2 + 3 * z.b.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact h4
    exact_mod_cast hcast
  have huv : ∃ u v : ℕ, M = u ^ 2 + u * v + v ^ 2 := by
    -- Réduction par signe de `z.a * z.b`.
    by_cases hab : z.a * z.b ≤ 0
    · refine ⟨z.a.natAbs, z.b.natAbs, ?_⟩
      have hab_eq : |z.a| * |z.b| = -(z.a * z.b) := by
        rw [← abs_mul, abs_of_nonpos hab]
      have hcast : (M : ℤ) = ((z.a.natAbs ^ 2 + z.a.natAbs * z.b.natAbs + z.b.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs, hab_eq]
        linarith
      exact_mod_cast hcast
    · push Not at hab
      have hab_eq : |z.a| * |z.b| = z.a * z.b := by
        rw [← abs_mul, abs_of_pos hab]
      set x := z.a.natAbs
      set y := z.b.natAbs
      have hxy_int : (M : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 := by
        have hx : (x : ℤ) = |z.a| := by simp [x]
        have hy : (y : ℤ) = |z.b| := by simp [y]
        rw [hx, hy, sq_abs, sq_abs, hab_eq]
        exact hquad
      by_cases hle : y ≤ x
      · refine ⟨x - y, y, ?_⟩
        have hcast : (M : ℤ) = (((x - y) ^ 2 + (x - y) * y + y ^ 2 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle]
          linarith
        exact_mod_cast hcast
      · have hle' : x ≤ y := by omega
        refine ⟨y - x, x, ?_⟩
        have hcast : (M : ℤ) = (((y - x) ^ 2 + (y - x) * x + x ^ 2 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle']
          linarith
        exact_mod_cast hcast
  exact ⟨huv, hAB⟩

end EisensteinInt

/-! ### Théorème de Fermat–Euler dans `ℤ[ω]` -/

private theorem exists_zmod_quad_root_of_mod_three_eq_one {r : ℕ} (hr : r.Prime)
    (hmod : r % 3 = 1) : ∃ x : ℤ, (r : ℤ) ∣ x ^ 2 + x + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  -- `(ZMod r)ˣ` est cyclique d'ordre `r - 1`, divisible par `3`, donc possède un élément d'ordre `3`.
  have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hg_ord : orderOf g = r - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  let k : ℕ := (r - 1) / 3
  have hk_pos : 0 < k := by
    have := hr.two_le
    omega
  have hk_mul : 3 * k = r - 1 := by omega
  let u : (ZMod r)ˣ := g ^ k
  have hu3 : u ^ 3 = 1 := by
    change (g ^ k) ^ 3 = 1
    rw [← pow_mul, mul_comm k 3, hk_mul, ← hg_ord, pow_orderOf_eq_one]
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one h1
    have hle : r - 1 ≤ k := by
      rw [← hg_ord]
      exact Nat.le_of_dvd hk_pos hdvd
    omega
  let y : ZMod r := (u : ZMod r)
  have hy3 : y ^ 3 = 1 := by
    have h := congrArg Units.val hu3
    simpa [y] using h
  have hy_ne1 : y ≠ 1 := fun h1 ↦ hu_ne1 (Units.ext h1)
  have hy_root : y ^ 2 + y + 1 = 0 := by
    have hfac : (y - 1) * (y ^ 2 + y + 1) = 0 := by
      have : (y - 1) * (y ^ 2 + y + 1) = y ^ 3 - 1 := by ring
      rw [this, hy3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hy_ne1)
  refine ⟨(y.val : ℤ), ?_⟩
  have hzero : (((y.val : ℤ) ^ 2 + (y.val : ℤ) + 1 : ℤ) : ZMod r) = 0 := by
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hy_root
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hzero

/-- **Théorème de Fermat–Euler dans `ℤ[ω]`** : tout nombre premier `r = 3` ou `r ≡ 1 [MOD 3]` est
norme d'un entier d'Eisenstein `z : EisensteinInt`. -/
theorem prime_exists_eisenstein_norm {r : ℕ} (hr : r.Prime) (hmod : r = 3 ∨ r % 3 = 1) :
    ∃ z : EisensteinInt, z.norm = (r : ℤ) := by
  rcases hmod with rfl | hmod1
  · exact ⟨⟨2, 1⟩, by decide⟩
  obtain ⟨x, hx_dvd⟩ := exists_zmod_quad_root_of_mod_three_eq_one hr hmod1
  obtain ⟨k, hk⟩ := hx_dvd
  -- Idéal engendré par `r` et `x - ω = ⟨x, -1⟩` dans `ℤ[ω]`.
  let R : EisensteinInt := EisensteinInt.ofInt (r : ℤ)
  let α : EisensteinInt := ⟨x, -1⟩
  let InIdeal : EisensteinInt → Prop := fun z ↦
    ∃ u v : EisensteinInt, z = EisensteinInt.add (EisensteinInt.mul u R) (EisensteinInt.mul v α)
  have hR_in : InIdeal R := ⟨EisensteinInt.one, EisensteinInt.zero, by
    ext <;> dsimp [R, EisensteinInt.add, EisensteinInt.mul, EisensteinInt.one,
      EisensteinInt.zero] <;> ring⟩
  have hα_in : InIdeal α := ⟨EisensteinInt.zero, EisensteinInt.one, by
    ext <;> dsimp [α, EisensteinInt.add, EisensteinInt.mul, EisensteinInt.one,
      EisensteinInt.zero] <;> ring⟩
  have hsub_in : ∀ {z w : EisensteinInt}, InIdeal z → InIdeal w →
      InIdeal (EisensteinInt.sub z w) := by
    rintro z w ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
    refine ⟨EisensteinInt.sub u₁ u₂, EisensteinInt.sub v₁ v₂, ?_⟩
    ext <;> dsimp [EisensteinInt.sub, EisensteinInt.add, EisensteinInt.mul] <;> ring
  have hmul_in : ∀ (c : EisensteinInt) {z : EisensteinInt}, InIdeal z →
      InIdeal (EisensteinInt.mul c z) := by
    rintro c z ⟨u, v, rfl⟩
    refine ⟨EisensteinInt.mul c u, EisensteinInt.mul c v, ?_⟩
    ext <;> dsimp [EisensteinInt.add, EisensteinInt.mul] <;> ring
  -- Existence d'un élément non nul de norme minimale dans l'idéal.
  have hex_nat : ∃ m : ℕ, 0 < m ∧ ∃ z : EisensteinInt, InIdeal z ∧ z.natNorm = m := by
    refine ⟨R.natNorm, ?_, R, hR_in, rfl⟩
    have hpos : 0 < R.norm := by
      rw [EisensteinInt.norm_ofInt]
      exact pow_pos (by exact_mod_cast hr.pos) 2
    have hcast := EisensteinInt.natNorm_cast R
    omega
  classical
  let m₀ := Nat.find hex_nat
  have hm₀_spec := Nat.find_spec hex_nat
  obtain ⟨hm₀_pos, g, hg_in, hg_norm⟩ := hm₀_spec
  have hg_ne : g ≠ EisensteinInt.zero := fun h0 ↦ by
    have hzero : (0 : ℕ) = Nat.find hex_nat := by
      rw [← hg_norm, h0]
      rfl
    omega
  -- Tout élément de l'idéal est divisible par `g` (par division euclidienne et minimalité).
  have hg_dvd : ∀ z : EisensteinInt, InIdeal z → ∃ q : EisensteinInt, z = EisensteinInt.mul q g := by
    intro z hz_in
    obtain ⟨q, rem, hdiv, hlt⟩ := EisensteinInt.exists_div_mod_norm_lt z g hg_ne
    have hrem_eq : rem = EisensteinInt.sub z (EisensteinInt.mul q g) := by
      rw [hdiv]
      ext <;> dsimp [EisensteinInt.sub, EisensteinInt.add] <;> ring
    have hrem_in : InIdeal rem := by
      rw [hrem_eq]
      exact hsub_in hz_in (hmul_in q hg_in)
    have hrem_zero : rem = EisensteinInt.zero := by
      by_contra hrem_ne
      have hrem_pos : 0 < rem.norm := EisensteinInt.norm_pos_of_ne_zero hrem_ne
      have hrem_nat_pos : 0 < rem.natNorm := by
        have := EisensteinInt.natNorm_cast rem
        omega
      have hrem_lt : rem.natNorm < m₀ := by
        have h1 := EisensteinInt.natNorm_cast rem
        have h2 := EisensteinInt.natNorm_cast g
        omega
      exact Nat.find_min hex_nat hrem_lt ⟨hrem_nat_pos, rem, hrem_in, rfl⟩
    refine ⟨q, ?_⟩
    rw [hdiv, hrem_zero]
    ext <;> dsimp [EisensteinInt.add, EisensteinInt.zero] <;> ring
  -- `g.natNorm ∣ r ^ 2` car `g ∣ R`.
  obtain ⟨qR, hqR⟩ := hg_dvd R hR_in
  have hnorm_dvd_r2 : g.natNorm ∣ r ^ 2 := by
    have h1 := congrArg EisensteinInt.norm hqR
    rw [EisensteinInt.norm_mul, EisensteinInt.norm_ofInt] at h1
    have hcast : ((r ^ 2 : ℕ) : ℤ) = (qR.natNorm : ℤ) * (g.natNorm : ℤ) := by
      rw [EisensteinInt.natNorm_cast, EisensteinInt.natNorm_cast]
      simpa only [Nat.cast_pow] using h1
    have hnat : r ^ 2 = qR.natNorm * g.natNorm := by exact_mod_cast hcast
    exact ⟨qR.natNorm, by rw [hnat, mul_comm]⟩
  -- Exclure `g.natNorm = 1` : sinon `1 ∈ I`, d'où `r ∣ 1` (en multipliant par `α.conj`).
  have hg_ne1 : g.natNorm ≠ 1 := by
    intro hg1
    have hg_norm1 : g.norm = 1 := by
      have := EisensteinInt.natNorm_cast g
      omega
    have hone_in : InIdeal EisensteinInt.one := by
      have h1 : EisensteinInt.mul g.conj g = EisensteinInt.one := by
        rw [EisensteinInt.mul_comm, EisensteinInt.mul_conj, hg_norm1]
        rfl
      rw [← h1]
      exact hmul_in g.conj hg_in
    obtain ⟨u, v, huv⟩ := hone_in
    -- Multiplier par `α.conj` : `α.conj = u * α.conj * r + v * (x^2 + x + 1) = r * (...)`.
    have hαnorm : α.norm = (r : ℤ) * k := by
      dsimp only [α, EisensteinInt.norm]
      linarith
    have hmul_αc : EisensteinInt.mul EisensteinInt.one α.conj =
        EisensteinInt.add (EisensteinInt.mul (EisensteinInt.mul u α.conj) R)
          (EisensteinInt.mul v (EisensteinInt.ofInt ((r : ℤ) * k))) := by
      have h0 := congrArg (fun t ↦ EisensteinInt.mul t α.conj) huv
      rw [EisensteinInt.add_mul] at h0
      have hL : EisensteinInt.mul (EisensteinInt.mul u R) α.conj =
          EisensteinInt.mul (EisensteinInt.mul u α.conj) R := by
        rw [EisensteinInt.mul_assoc, EisensteinInt.mul_comm R α.conj, ← EisensteinInt.mul_assoc]
      have hR' : EisensteinInt.mul (EisensteinInt.mul v α) α.conj =
          EisensteinInt.mul v (EisensteinInt.ofInt ((r : ℤ) * k)) := by
        rw [EisensteinInt.mul_assoc, EisensteinInt.mul_conj, hαnorm]
      rw [hL, hR'] at h0
      exact h0
    -- Regarder la composante `b` : `α.conj.b = 1` est multiple de `r`.
    have hb_eq := congrArg EisensteinInt.b hmul_αc
    rw [EisensteinInt.one_mul, EisensteinInt.mul_ofInt, EisensteinInt.mul_ofInt] at hb_eq
    dsimp only [α, EisensteinInt.conj, EisensteinInt.add] at hb_eq
    have hr_dvd_1 : (r : ℤ) ∣ 1 := ⟨(EisensteinInt.mul u ⟨x + 1, 1⟩).b + v.b * k, by
      dsimp only [EisensteinInt.mul] at hb_eq ⊢
      linarith⟩
    have hr_dvd_1_nat : r ∣ 1 := Int.natCast_dvd_natCast.mp hr_dvd_1
    exact hr.not_dvd_one hr_dvd_1_nat
  -- Exclure `g.natNorm = r ^ 2` : sinon `qR.natNorm = 1`, donc `R ∣ α`, d'où `r ∣ -1`.
  have hg_ne_r2 : g.natNorm ≠ r ^ 2 := by
    intro hgr2
    have hqR_norm1 : qR.norm = 1 := by
      have h1 := congrArg EisensteinInt.norm hqR
      rw [EisensteinInt.norm_mul, EisensteinInt.norm_ofInt] at h1
      have hg_int : g.norm = ((r ^ 2 : ℕ) : ℤ) := by
        rw [← EisensteinInt.natNorm_cast, hgr2]
      have hr2_pos : (0 : ℤ) < (r : ℤ) ^ 2 := pow_pos (by exact_mod_cast hr.pos) 2
      push_cast at hg_int
      nlinarith
    obtain ⟨qα, hqα⟩ := hg_dvd α hα_in
    -- `α = qα * g = qα * (qR.conj * qR * g) = (qα * qR.conj) * R`.
    have hα_mul_R : α = EisensteinInt.mul (EisensteinInt.mul qα qR.conj) R := by
      rw [hqR, EisensteinInt.mul_assoc, ← EisensteinInt.mul_assoc qR.conj qR g,
        EisensteinInt.mul_comm qR.conj qR, EisensteinInt.mul_conj, hqR_norm1]
      change α = EisensteinInt.mul qα (EisensteinInt.mul EisensteinInt.one g)
      rw [EisensteinInt.one_mul]
      exact hqα
    have hb_eq := congrArg EisensteinInt.b hα_mul_R
    rw [EisensteinInt.mul_ofInt] at hb_eq
    dsimp only [α] at hb_eq
    have hr_dvd_1 : (r : ℤ) ∣ 1 := ⟨-(EisensteinInt.mul qα qR.conj).b, by linarith⟩
    exact hr.not_dvd_one (Int.natCast_dvd_natCast.mp hr_dvd_1)
  -- Comme `r` est premier et `g.natNorm ∣ r ^ 2` avec `g.natNorm ≠ 1` et `≠ r ^ 2`, `g.natNorm = r`.
  obtain ⟨k', hk'le, hk'eq⟩ := (Nat.dvd_prime_pow hr).mp hnorm_dvd_r2
  have hk'1 : k' = 1 := by
    have : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp at hk'eq; exact absurd hk'eq hg_ne1
    · rfl
    · exact absurd hk'eq hg_ne_r2
  rw [hk'1, pow_one] at hk'eq
  refine ⟨g, ?_⟩
  rw [← EisensteinInt.natNorm_cast, hk'eq]

/-- Tout entier positif `M` dont tous les facteurs premiers vérifient `r = 3 ∨ r % 3 = 1` est norme
d'un entier d'Eisenstein, donc s'écrit `M = u² + u v + v²` (`u, v : ℕ`) et `4 M = A² + 3 B²`. -/
theorem eisenstein_repr_of_prime_factors {M : ℕ} (hM : 0 < M)
    (hpf : ∀ r : ℕ, r.Prime → r ∣ M → r = 3 ∨ r % 3 = 1) :
    (∃ z : EisensteinInt, z.norm = (M : ℤ)) ∧
    (∃ u v : ℕ, M = u ^ 2 + u * v + v ^ 2) ∧
    (∃ A B : ℕ, 4 * M = A ^ 2 + 3 * B ^ 2) := by
  have hex : ∃ z : EisensteinInt, z.norm = (M : ℤ) := by
    induction M using Nat.strongRecOn with
    | ind M ih =>
      by_cases hM1 : M = 1
      · subst hM1
        exact ⟨EisensteinInt.one, rfl⟩
      · have hmf_prime : M.minFac.Prime := Nat.minFac_prime hM1
        have hmf_dvd : M.minFac ∣ M := Nat.minFac_dvd M
        have hmf_mod : M.minFac = 3 ∨ M.minFac % 3 = 1 := hpf M.minFac hmf_prime hmf_dvd
        obtain ⟨z₁, hz₁⟩ := prime_exists_eisenstein_norm hmf_prime hmf_mod
        have hq_pos : 0 < M / M.minFac :=
          Nat.div_pos (Nat.le_of_dvd hM hmf_dvd) hmf_prime.pos
        have hq_lt : M / M.minFac < M := Nat.div_lt_self hM hmf_prime.one_lt
        obtain ⟨z₂, hz₂⟩ := ih (M / M.minFac) hq_lt hq_pos fun r hr hd ↦
          hpf r hr (dvd_trans hd (Nat.div_dvd_of_dvd hmf_dvd))
        refine ⟨EisensteinInt.mul z₁ z₂, ?_⟩
        rw [EisensteinInt.norm_mul, hz₁, hz₂]
        have hmul : M.minFac * (M / M.minFac) = M := Nat.mul_div_cancel' hmf_dvd
        exact_mod_cast hmul
  obtain ⟨z, hz⟩ := hex
  obtain ⟨huv, hAB⟩ := EisensteinInt.exists_nat_form_of_norm z hz
  exact ⟨⟨z, hz⟩, huv, hAB⟩

/-! ### Bloc 2 — Descente dans `ℤ[ω]` sur `Q² ± Q + 1` et le Verrou B (`hResB_alpha5` / `hResB_alpha_ge17`) -/

/-- Factorisations normiques exactes : `Q² + Q + 1 = N(Q - ω)` et `Q² - Q + 1 = N(Q + ω)`. -/
theorem quad_pm_self_add_one_eq_eisenstein_norm (Q : ℤ) :
    Q ^ 2 + Q + 1 = (⟨Q, -1⟩ : EisensteinInt).norm ∧
    Q ^ 2 - Q + 1 = (⟨Q, 1⟩ : EisensteinInt).norm := by
  constructor <;> dsimp only [EisensteinInt.norm] <;> ring

private theorem prime_dvd_quad_pm_self_add_one_mod_three {Q r : ℕ} (hQ : 1 ≤ Q) (hr : r.Prime)
    (hdvd : r ∣ Q ^ 2 - Q + 1 ∨ r ∣ Q ^ 2 + Q + 1) : r = 3 ∨ r % 6 = 1 := by
  by_cases hr3 : r = 3
  · exact Or.inl hr3
  right
  have hQ_le : Q ≤ Q ^ 2 := by
    calc Q = Q * 1 := (mul_one Q).symm
      _ ≤ Q * Q := Nat.mul_le_mul_left Q hQ
      _ = Q ^ 2 := (sq Q).symm
  have hodd1 : Odd (Q ^ 2 - Q + 1) := by
    rcases Nat.even_or_odd Q with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨2 * t ^ 2 - t, ?_⟩
      have ht_le : t ≤ 2 * t ^ 2 := by nlinarith
      zify [hQ_le, ht_le]; ring
    · refine ⟨2 * t ^ 2 + t, ?_⟩
      zify [hQ_le]; ring
  have hodd2 : Odd (Q ^ 2 + Q + 1) := by
    rcases Nat.even_or_odd Q with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨2 * t ^ 2 + t, by ring⟩
    · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hr_ne2 : r ≠ 2 := fun h2 ↦ by
    rw [h2] at hdvd
    rcases hdvd with h1 | h2'
    · exact (Nat.not_even_iff_odd.mpr hodd1) (even_iff_two_dvd.mpr h1)
    · exact (Nat.not_even_iff_odd.mpr hodd2) (even_iff_two_dvd.mpr h2')
  have hr_odd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left hr_ne2
  have : Fact r.Prime := ⟨hr⟩
  have h3_dvd : 3 ∣ r - 1 := by
    have hroot : ∃ y : ZMod r, y ^ 2 + y + 1 = 0 := by
      rcases hdvd with h1 | h2'
      · refine ⟨-(Q : ZMod r), ?_⟩
        have hz : ((Q ^ 2 - Q + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr h1
        rw [Nat.cast_add, Nat.cast_sub hQ_le, Nat.cast_pow, Nat.cast_one] at hz
        linear_combination hz
      · refine ⟨(Q : ZMod r), ?_⟩
        have hz : ((Q ^ 2 + Q + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr h2'
        push_cast at hz
        exact hz
    obtain ⟨y, hy⟩ := hroot
    have hy_ne0 : y ≠ 0 := by
      intro h0; rw [h0] at hy; norm_num at hy
    have hy3 : y ^ 3 = 1 := by
      have : y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
      rw [hy, mul_zero] at this
      exact sub_eq_zero.mp this
    have hfermat : y ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne0
    have h3_ne0 : (3 : ZMod r) ≠ 0 := fun h30 ↦
      hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 r).mp h30))
    have hcases : (r - 1) % 3 = 0 ∨ (r - 1) % 3 = 1 ∨ (r - 1) % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2'
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hdecomp : r - 1 = 3 * ((r - 1) / 3) + 1 := by omega
      rw [hdecomp, pow_add, pow_mul, hy3, one_pow, one_mul, pow_one] at hfermat
      rw [hfermat] at hy
      exact h3_ne0 (by linear_combination hy)
    · exfalso
      have hdecomp : r - 1 = 3 * ((r - 1) / 3) + 2 := by omega
      rw [hdecomp, pow_add, pow_mul, hy3, one_pow, one_mul] at hfermat
      have hy_eq : y = -2 := by linear_combination hy - hfermat
      rw [hy_eq] at hy
      exact h3_ne0 (by linear_combination hy)
  obtain ⟨t, ht⟩ := h3_dvd
  have := hr.two_le
  omega

/-- Tout diviseur positif `M` de `Q² - Q + 1` ou `Q² + Q + 1` (`1 ≤ Q`) est une norme d'Eisenstein,
s'écrit `M = u² + u v + v²` (`u, v : ℕ`) et `4 M = A² + 3 B²`, et vérifie `M % 6 = 1` dès que
`¬ (3 ∣ M)`. -/
theorem eisenstein_repr_of_dvd_quad_pm_self_add_one {Q M : ℕ} (hQ : 1 ≤ Q) (hM : 0 < M)
    (hdvd : M ∣ Q ^ 2 - Q + 1 ∨ M ∣ Q ^ 2 + Q + 1) :
    (∀ r : ℕ, r.Prime → r ∣ M → r = 3 ∨ r % 6 = 1) ∧
    (∃ z : EisensteinInt, z.norm = (M : ℤ)) ∧
    (∃ u v : ℕ, M = u ^ 2 + u * v + v ^ 2) ∧
    (∃ A B : ℕ, 4 * M = A ^ 2 + 3 * B ^ 2) ∧
    (¬ 3 ∣ M → M % 6 = 1) := by
  have hpf6 : ∀ r : ℕ, r.Prime → r ∣ M → r = 3 ∨ r % 6 = 1 := fun r hr hrM ↦
    prime_dvd_quad_pm_self_add_one_mod_three hQ hr
      (hdvd.elim (fun h ↦ Or.inl (dvd_trans hrM h)) (fun h ↦ Or.inr (dvd_trans hrM h)))
  have hpf3 : ∀ r : ℕ, r.Prime → r ∣ M → r = 3 ∨ r % 3 = 1 := fun r hr hrM ↦
    (hpf6 r hr hrM).elim Or.inl (fun h6 ↦ Or.inr (by omega))
  obtain ⟨hz, huv, hAB⟩ := eisenstein_repr_of_prime_factors hM hpf3
  have hmod6 : ¬ 3 ∣ M → M % 6 = 1 := by
    clear hz huv hAB hpf3 hdvd
    intro hndvd3
    induction M using Nat.strongRecOn with
    | ind M ih =>
      by_cases hM1 : M = 1
      · subst hM1; decide
      · have hmf_prime : M.minFac.Prime := Nat.minFac_prime hM1
        have hmf_dvd : M.minFac ∣ M := Nat.minFac_dvd M
        have hmf_ne3 : M.minFac ≠ 3 := fun h3 ↦ hndvd3 (h3 ▸ hmf_dvd)
        have hmf_mod6 : M.minFac % 6 = 1 := (hpf6 M.minFac hmf_prime hmf_dvd).resolve_left hmf_ne3
        have hq_pos : 0 < M / M.minFac := Nat.div_pos (Nat.le_of_dvd hM hmf_dvd) hmf_prime.pos
        have hq_lt : M / M.minFac < M := Nat.div_lt_self hM hmf_prime.one_lt
        have hq_ndvd3 : ¬ 3 ∣ M / M.minFac := fun h3 ↦
          hndvd3 (dvd_trans h3 (Nat.div_dvd_of_dvd hmf_dvd))
        have hq_mod6 : (M / M.minFac) % 6 = 1 :=
          ih (M / M.minFac) hq_lt hq_pos
            (fun r hr hrq ↦ hpf6 r hr (dvd_trans hrq (Nat.div_dvd_of_dvd hmf_dvd)))
            hq_ndvd3
        have hM_eq : M = M.minFac * (M / M.minFac) := (Nat.mul_div_cancel' hmf_dvd).symm
        rw [hM_eq, Nat.mul_mod, hmf_mod6, hq_mod6]
  exact ⟨hpf6, hz, huv, hAB, hmod6⟩

/-- **Descente d'Eisenstein sur le Verrou B (`hResB_alpha5` & `hResB_alpha_ge17`, `P.α % 6 = 5`)** :
dans la 3-factorisation `Q² - Q + 1 = s₁ * z₁²`, `Q² + Q + 1 = s₂ * z₂²` (`Q = P.p ^ ((P.α + 1) / 6)`),
les facteurs sans facteur carré `s₁`, `s₂` et leur produit `s₁ * s₂` sont tous représentables
par la forme normique d'Eisenstein `u² + u v + v²` (et `4 * · = A² + 3 B²`), avec dichotomie
exacte `mod 6` :
- `P.p % 3 = 1 → ¬ 3 ∣ s₁ ∧ s₁ % 6 = 1 ∧ 3 ∣ s₂ ∧ s₂ % 6 = 3` ;
- `P.p % 3 = 2 → 3 ∣ s₁ ∧ s₁ % 6 = 3 ∧ ¬ 3 ∣ s₂ ∧ s₂ % 6 = 1`. -/
theorem lock_b_alpha_mod_six_eq_five_eisenstein_descent {n : ℕ} (P : OddPerfectParams n)
    (hα6 : P.α % 6 = 5)
    {s₁ z₁ s₂ z₂ : ℕ} (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂)
    (hF1 : (P.p ^ ((P.α + 1) / 6)) ^ 2 - P.p ^ ((P.α + 1) / 6) + 1 = s₁ * z₁ ^ 2)
    (hF2 : (P.p ^ ((P.α + 1) / 6)) ^ 2 + P.p ^ ((P.α + 1) / 6) + 1 = s₂ * z₂ ^ 2) :
    (∃ u₁ v₁ : ℕ, s₁ = u₁ ^ 2 + u₁ * v₁ + v₁ ^ 2) ∧
    (∃ A₁ B₁ : ℕ, 4 * s₁ = A₁ ^ 2 + 3 * B₁ ^ 2) ∧
    (∃ u₂ v₂ : ℕ, s₂ = u₂ ^ 2 + u₂ * v₂ + v₂ ^ 2) ∧
    (∃ A₂ B₂ : ℕ, 4 * s₂ = A₂ ^ 2 + 3 * B₂ ^ 2) ∧
    (∃ u v : ℕ, s₁ * s₂ = u ^ 2 + u * v + v ^ 2) ∧
    (∃ A B : ℕ, 4 * (s₁ * s₂) = A ^ 2 + 3 * B ^ 2) ∧
    (P.p % 3 = 1 → ¬ 3 ∣ s₁ ∧ s₁ % 6 = 1 ∧ 3 ∣ s₂ ∧ s₂ % 6 = 3) ∧
    (P.p % 3 = 2 → 3 ∣ s₁ ∧ s₁ % 6 = 3 ∧ ¬ 3 ∣ s₂ ∧ s₂ % 6 = 1) := by
  set r := (P.α + 1) / 6
  set Q := P.p ^ r
  have hQ_ge1 : 1 ≤ Q := one_le_pow₀ P.hp_prime.one_le
  have hr_odd : Odd r := by
    have hα4 := P.hα4
    have hmod12 : P.α % 12 = 5 := by omega
    exact ⟨P.α / 12, by omega⟩
  have hs₁_dvd : s₁ ∣ Q ^ 2 - Q + 1 := ⟨z₁ ^ 2, hF1⟩
  have hs₂_dvd : s₂ ∣ Q ^ 2 + Q + 1 := ⟨z₂ ^ 2, hF2⟩
  obtain ⟨hpf1, ⟨w₁, hw₁⟩, huv₁, hAB₁, hmod6_1⟩ :=
    eisenstein_repr_of_dvd_quad_pm_self_add_one hQ_ge1 hs₁_pos (Or.inl hs₁_dvd)
  obtain ⟨hpf2, ⟨w₂, hw₂⟩, huv₂, hAB₂, hmod6_2⟩ :=
    eisenstein_repr_of_dvd_quad_pm_self_add_one hQ_ge1 hs₂_pos (Or.inr hs₂_dvd)
  have hprod_norm : (EisensteinInt.mul w₁ w₂).norm = ((s₁ * s₂ : ℕ) : ℤ) := by
    rw [EisensteinInt.norm_mul, hw₁, hw₂, Nat.cast_mul]
  obtain ⟨huv_prod, hAB_prod⟩ := EisensteinInt.exists_nat_form_of_norm _ hprod_norm
  have hQ_mod3 : ∀ m : ℕ, P.p % 3 = m → m ≠ 0 → Q % 3 = m % 3 := by
    intro m hm hm0
    have hp2_mod3 : P.p ^ 2 % 3 = 1 := by
      have : P.p % 3 = 1 ∨ P.p % 3 = 2 := by omega
      rw [sq, Nat.mul_mod]
      rcases this with h | h <;> rw [h]
    rcases hr_odd with ⟨t, ht⟩
    have hpow : ∀ k : ℕ, P.p ^ (2 * k + 1) % 3 = P.p % 3 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hp2_mod3,
          mul_one, Nat.mod_mod]
    dsimp only [Q]
    rw [ht, hpow t, hm]
    have : m % 3 = m := Nat.mod_eq_of_lt (by omega)
    omega
  have hQ_le_sq : Q ≤ Q ^ 2 := by
    calc Q = Q * 1 := (mul_one Q).symm
      _ ≤ Q * Q := Nat.mul_le_mul_left Q hQ_ge1
      _ = Q ^ 2 := (sq Q).symm
  have hthree_mod6 : ∀ {s : ℕ}, 0 < s → (∀ q, q.Prime → q ∣ s → q = 3 ∨ q % 6 = 1) →
      3 ∣ s → s % 6 = 3 := by
    intro s hs_pos hpf h3s
    obtain ⟨t, rfl⟩ := h3s
    have ht_odd : Odd t := by
      by_contra hev
      have h2t : 2 ∣ t := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
      have h2_3t : 2 ∣ 3 * t := dvd_mul_of_dvd_right h2t 3
      rcases hpf 2 Nat.prime_two h2_3t with h | h <;> omega
    have h2 : t % 2 = 1 := Nat.odd_iff.mp ht_odd
    omega
  have hcase1 : P.p % 3 = 1 → ¬ 3 ∣ s₁ ∧ s₁ % 6 = 1 ∧ 3 ∣ s₂ ∧ s₂ % 6 = 3 := by
    intro hp3
    have hQ3 : Q % 3 = 1 := by simpa using hQ_mod3 1 hp3 (by decide)
    obtain ⟨t3, ht3⟩ : ∃ t3, Q = 3 * t3 + 1 := ⟨Q / 3, by omega⟩
    have hF1_mod3 : (Q ^ 2 - Q + 1) % 3 = 1 := by
      have hid : Q ^ 2 - Q + 1 = 1 + 3 * (3 * t3 ^ 2 + t3) := by
        zify [hQ_le_sq]; rw [ht3]; push_cast; ring
      rw [hid, Nat.add_mul_mod_self_left]
    have hF2_mod9 : (Q ^ 2 + Q + 1) % 9 = 3 := by
      have hid : Q ^ 2 + Q + 1 = 3 + 9 * (t3 ^ 2 + t3) := by rw [ht3]; ring
      rw [hid, Nat.add_mul_mod_self_left]
    have hndvd3_1 : ¬ 3 ∣ s₁ := fun h3 ↦ by
      have := dvd_trans h3 hs₁_dvd
      omega
    have hdvd3_2 : 3 ∣ s₂ := by
      have h3F2 : 3 ∣ s₂ * z₂ ^ 2 := by rw [← hF2]; omega
      have hnot9 : ¬ 9 ∣ s₂ * z₂ ^ 2 := by rw [← hF2]; omega
      rcases Nat.prime_three.dvd_mul.mp h3F2 with h3s | h3z2
      · exact h3s
      · exfalso
        have h3z : 3 ∣ z₂ := Nat.prime_three.dvd_of_dvd_pow h3z2
        have h9z2 : 9 ∣ z₂ ^ 2 := by simpa only [sq] using Nat.mul_dvd_mul h3z h3z
        exact hnot9 (dvd_mul_of_dvd_right h9z2 s₂)
    exact ⟨hndvd3_1, hmod6_1 hndvd3_1, hdvd3_2, hthree_mod6 hs₂_pos hpf2 hdvd3_2⟩
  have hcase2 : P.p % 3 = 2 → 3 ∣ s₁ ∧ s₁ % 6 = 3 ∧ ¬ 3 ∣ s₂ ∧ s₂ % 6 = 1 := by
    intro hp3
    have hQ3 : Q % 3 = 2 := by simpa using hQ_mod3 2 hp3 (by decide)
    obtain ⟨t3, ht3⟩ : ∃ t3, Q = 3 * t3 + 2 := ⟨Q / 3, by omega⟩
    have hF2_mod3 : (Q ^ 2 + Q + 1) % 3 = 1 := by
      have hid : Q ^ 2 + Q + 1 = 1 + 3 * (3 * t3 ^ 2 + 5 * t3 + 2) := by rw [ht3]; ring
      rw [hid, Nat.add_mul_mod_self_left]
    have hF1_mod9 : (Q ^ 2 - Q + 1) % 9 = 3 := by
      have hid : Q ^ 2 - Q + 1 = 3 + 9 * (t3 ^ 2 + t3) := by
        zify [hQ_le_sq]; rw [ht3]; push_cast; ring
      rw [hid, Nat.add_mul_mod_self_left]
    have hndvd3_2 : ¬ 3 ∣ s₂ := fun h3 ↦ by
      have := dvd_trans h3 hs₂_dvd
      omega
    have hdvd3_1 : 3 ∣ s₁ := by
      have h3F1 : 3 ∣ s₁ * z₁ ^ 2 := by rw [← hF1]; omega
      have hnot9 : ¬ 9 ∣ s₁ * z₁ ^ 2 := by rw [← hF1]; omega
      rcases Nat.prime_three.dvd_mul.mp h3F1 with h3s | h3z1
      · exact h3s
      · exfalso
        have h3z : 3 ∣ z₁ := Nat.prime_three.dvd_of_dvd_pow h3z1
        have h9z1 : 9 ∣ z₁ ^ 2 := by simpa only [sq] using Nat.mul_dvd_mul h3z h3z
        exact hnot9 (dvd_mul_of_dvd_right h9z1 s₁)
    exact ⟨hdvd3_1, hthree_mod6 hs₁_pos hpf1 hdvd3_1, hndvd3_2, hmod6_2 hndvd3_2⟩
  exact ⟨huv₁, hAB₁, huv₂, hAB₂, huv_prod, hAB_prod, hcase1, hcase2⟩

/-! ### Bloc 3 — Socle cubique `T5` (`σ(q²) = q² + q + 1`) & filtre anti-*spoof* -/

/-- **Descente cubique d'Eisenstein (`T5`)** : pour tout premier `q`, `σ 1 (q ^ 2) = q ^ 2 + q + 1` ;
tout diviseur positif `M ∣ σ 1 (q ^ 2)` est représentable par `u² + u v + v²` et `4 M = A² + 3 B²`.
En particulier, si `q % 3 = 1`, alors `3 ∣ σ 1 (q ^ 2)`, `¬ 9 ∣ σ 1 (q ^ 2)`, et le cofacteur
`M := σ 1 (q ^ 2) / 3` vérifie `M % 6 = 1`, `∃ u v, M = u² + u v + v²` et `∃ A B, 4 M = A² + 3 B²`. -/
theorem t5_cubic_eisenstein_descent {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 ∧
    (∀ M : ℕ, 0 < M → M ∣ σ 1 (q ^ 2) →
      (∃ u v : ℕ, M = u ^ 2 + u * v + v ^ 2) ∧ (∃ A B : ℕ, 4 * M = A ^ 2 + 3 * B ^ 2)) ∧
    (q % 3 = 1 →
      3 ∣ σ 1 (q ^ 2) ∧ ¬ 9 ∣ σ 1 (q ^ 2) ∧
      (σ 1 (q ^ 2) / 3) % 6 = 1 ∧
      (∃ u v : ℕ, σ 1 (q ^ 2) / 3 = u ^ 2 + u * v + v ^ 2) ∧
      (∃ A B : ℕ, 4 * (σ 1 (q ^ 2) / 3) = A ^ 2 + 3 * B ^ 2)) := by
  have hσ : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add]
    ring
  have hdiv : ∀ M : ℕ, 0 < M → M ∣ σ 1 (q ^ 2) →
      (∃ u v : ℕ, M = u ^ 2 + u * v + v ^ 2) ∧ (∃ A B : ℕ, 4 * M = A ^ 2 + 3 * B ^ 2) := by
    intro M hM hd
    rw [hσ] at hd
    obtain ⟨-, -, huv, hAB, -⟩ :=
      eisenstein_repr_of_dvd_quad_pm_self_add_one hq.one_le hM (Or.inr hd)
    exact ⟨huv, hAB⟩
  refine ⟨hσ, hdiv, fun hq3 ↦ ?_⟩
  obtain ⟨t3, ht3⟩ : ∃ t3, q = 3 * t3 + 1 := ⟨q / 3, by omega⟩
  have hmod9 : σ 1 (q ^ 2) % 9 = 3 := by
    rw [hσ, show q ^ 2 + q + 1 = 3 + 9 * (t3 ^ 2 + t3) by rw [ht3]; ring,
      Nat.add_mul_mod_self_left]
  have h3dvd : 3 ∣ σ 1 (q ^ 2) := by omega
  have hnot9 : ¬ 9 ∣ σ 1 (q ^ 2) := by omega
  set M := σ 1 (q ^ 2) / 3
  have hM_eq : 3 * M = σ 1 (q ^ 2) := Nat.mul_div_cancel' h3dvd
  have hM_pos : 0 < M := by
    have hpos : 0 < σ 1 (q ^ 2) := by rw [hσ]; positivity
    omega
  have hM_dvd : M ∣ q ^ 2 + q + 1 := ⟨3, by rw [← hσ, ← hM_eq, mul_comm]⟩
  have hM_ndvd3 : ¬ 3 ∣ M := fun h3M ↦ by
    obtain ⟨k, hk⟩ := h3M
    have : 9 ∣ σ 1 (q ^ 2) := ⟨k, by rw [← hM_eq, hk]; ring⟩
    exact hnot9 this
  obtain ⟨-, -, huv, hAB, hmod6⟩ :=
    eisenstein_repr_of_dvd_quad_pm_self_add_one hq.one_le hM_pos (Or.inr hM_dvd)
  exact ⟨h3dvd, hnot9, hmod6 hM_ndvd3, huv, hAB⟩

/-- Certification symbolique dans `ℤ[ω]` sur les témoins Verrou B (`p = 313`, `s₁ * s₂ ≥ 219`,
`73`, `181`) et sur `descartesSpoof` (`σ(7²) = 3 * 19`, `σ(13²) = 3 * 61`). -/
theorem descartesSpoof_and_pell_eisenstein_filter :
    -- Témoins Verrou B : `3`, `73`, `219`, `181` en forme normique `u² + u v + v²` et `4 M = A² + 3 B²`
    (3 = 1 ^ 2 + 1 * 1 + 1 ^ 2 ∧
      73 = 8 ^ 2 + 8 * 1 + 1 ^ 2 ∧
      219 = 7 ^ 2 + 7 * 10 + 10 ^ 2 ∧
      181 = 11 ^ 2 + 11 * 4 + 4 ^ 2 ∧
      4 * 181 = 26 ^ 2 + 3 * 4 ^ 2 ∧
      313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
    -- Témoins `descartesSpoof` (`7² + 7 + 1 = 3 * 19`, `13² + 13 + 1 = 3 * 61`)
    (7 ^ 2 + 7 + 1 = 3 * 19 ∧ 19 = 3 ^ 2 + 3 * 2 + 2 ^ 2 ∧
      13 ^ 2 + 13 + 1 = 3 * 61 ∧ 61 = 5 ^ 2 + 5 * 4 + 4 ^ 2) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end Strategy.Proofs
