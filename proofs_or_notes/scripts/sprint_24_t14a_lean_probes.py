#!/usr/bin/env python3
"""
Sprint 22 (Cycle 48) — Track B (`T14a`) : 4 sondes Lean v4.37.0 lecture seule
(`lake env lean --stdin -DwarningAsError=true`), zéro `sorry`, zéro `axiom`, `#print axioms` vérifié.
NE LANCE JAMAIS `lake build` !

  - Sonde A : Percée 3D cœur (`R_joint` + `JointRadicalBoundStmt` à `η = 1 / 6` sur `Fin (r + 1)`
              pour `P.α = 5 ∧ P.m < P.p ^ 5`, bornant `P.p` et `n`, indépendant de `ω(d)`).
  - Sonde B : Candidat A cœur (Volet A, 0 `Poly = 0` : `EffectiveABCConjectureStmt K` à `ε = 1 / 24`
              pour `(a = 5, 1 ≤ e)` et `(3 ≤ a, 2 ≤ e)` uniforme en `e ≥ 2`).
  - Sonde C : Percée 3E+ / 1B.2 cœur (`JointRadicalBoundStmt` + `EffectiveABCConjectureStmt K`
              à `η = ε = 1 / 44` pour tout `k ≥ 2, e₀ ≥ 3, g ≥ 1, e_j ≥ 1, q₀` ⇒ `rad(d) < M ^ 6`).
  - Sonde D : Pur `ℕ` (zéro `ℝ`) : fermeture `e₀ = 3, e₂ = 2, e₁ = 1, b = 1, 1 < g_unram, q₂ = Φ₃(q₁) → False`
              + filtre anti-*spoof* `descartesSpoof` 3D/3E+.
"""

from __future__ import annotations

import re
import subprocess
import sys
import time


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(stdout: str) -> tuple[bool, list[str]]:
    """Vérifie que chaque ligne `#print axioms` ne contient que les 3 axiomes standards Lean."""
    lines = [ln.strip() for ln in stdout.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    if not lines:
        return False, ["AUCUNE sortie #print axioms détectée !"]
    ok = True
    for ln in lines:
        if "does not depend on any axioms" in ln:
            continue
        m = re.search(r"\[([^\]]*)\]", ln)
        if not m:
            ok = False
            continue
        axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if not axs.issubset(ALLOWED_AXIOMS):
            ok = False
    return ok, lines


def run_lean_probe(name: str, code: str, timeout_s: int = 90) -> tuple[bool, float, str, str, list[str]]:
    cmd = ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"]
    t0 = time.monotonic()
    try:
        proc = subprocess.run(cmd, input=code, text=True, capture_output=True, timeout=timeout_s)
        dt = time.monotonic() - t0
        rc = proc.returncode
        stdout, stderr = proc.stdout, proc.stderr
    except subprocess.TimeoutExpired:
        dt = time.monotonic() - t0
        print("=" * 90)
        print(f"[{name}] TIMEOUT after {dt:.2f}s (limit {timeout_s}s) | status=KO")
        return False, dt, "", f"TIMEOUT > {timeout_s}s", []

    ax_ok, ax_lines = check_axioms(stdout)
    ok = (rc == 0) and ax_ok
    print("=" * 90)
    print(f"[{name}] rc={rc} | time={dt:.2f}s | axioms_ok={ax_ok} | status={'OK' if ok else 'KO'}")
    if stdout.strip():
        print("  stdout:")
        for line in stdout.strip().splitlines():
            print("    " + line)
    if stderr.strip():
        print("  stderr:")
        for line in stderr.strip().splitlines():
            print("    " + line)
    return ok, dt, stdout, stderr, ax_lines


SONDE_A = r"""module

public import Strategy.Proofs.LockCJointRadicalTight

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

private theorem m_pos_a {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_pp_pos_a {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem odd_of_dvd_odd_a {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_prime_pow_dvd_sigma_m_sq_a {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_a P).ne'
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hfact : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by rw [Nat.factorization_pow]; simp
  have hdvd : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
    rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hsplit : P.m ^ 2 = q ^ (2 * P.m.factorization q) * ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (q ^ (2 * P.m.factorization q)) ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    rw [← hfact]; exact (Nat.coprime_ordCompl hq_p hm2_ne).pow_left _
  have hσ_mul : σ 1 (P.m ^ 2) =
      σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    conv_lhs => rw [hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq, hσ_mul]; exact dvd_mul_right _ _

private theorem prime_dvd_prod_iff_a {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_a {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 := by simp
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

/-- **Percée 3D (Cœur — Sonde A)** : sous `JointRadicalBoundStmt` à `η = 1 / 6` sur `Fin (r + 1)`
(équation de `P.p^5` + les `r` équations de `S_p`), pour tout nombre parfait impair à `P.α = 5`
et `P.m < P.p ^ 5`, indépendamment de `ω(d)` :
`16 * (P.p : ℝ) ^ 7 < C ^ 4` et `16 ^ 15 * (n : ℝ) ^ 7 < C ^ 60` ! -/
theorem persee_3d_alpha_five_joint_radical_bound
    (hJ : JointRadicalBoundStmt) (r : ℕ) :
    ∃ (Poly : MvPolynomial (Fin (r + 1)) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n) (q : Fin r → ℕ),
        P.α = 5 →
        P.m < P.p ^ 5 →
        (∀ i : Fin r, q i ∈ P.m.primeFactors) →
        P.p ^ 5 ∣ ∏ i : Fin r, σ 1 ((q i) ^ (2 * P.m.factorization (q i))) →
        let e : Fin r → ℕ := fun i ↦ P.m.factorization (q i)
        MvPolynomial.aeval (Fin.cases ((1 : ℚ) / (P.p : ℚ) ^ 6)
          (fun i ↦ (1 : ℚ) / (q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        16 * (P.p : ℝ) ^ 7 < C ^ 4 ∧ (16 : ℝ) ^ 15 * (n : ℝ) ^ 7 < C ^ 60 := by
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ (r + 1) (1 / 6) (by norm_num)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd P q hα5 hm_lt hq_mem hp5_dvd hne ↦ ?_⟩
  let e : Fin r → ℕ := fun i ↦ P.m.factorization (q i)
  have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h2_dvd_halfp : 2 ∣ (P.p - 1) / 2 := by have := P.hp4; omega
  have hp1_eq : P.p - 1 = 2 * ((P.p - 1) / 2) := by have := P.hp4; omega
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hq_odd : ∀ i, Odd (q i) := fun i ↦ by
    have hqn : q i ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors (hq_mem i)) (by decide)) _
    exact odd_of_dvd_odd_a hodd hqn
  have hq_ge3 : ∀ i, 3 ≤ q i := fun i ↦ by
    have := (hq_p i).two_le; have := Nat.odd_iff.mp (hq_odd i); omega
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦
    ((hq_p i).dvd_iff_one_le_factorization (m_pos_a P).ne').mp (Nat.dvd_of_mem_primeFactors (hq_mem i))
  -- Construire les `r + 1` triplets sur `Fin (r + 1)`
  let a : Fin (r + 1) → ℕ := fun _ ↦ 1
  let b : Fin (r + 1) → ℕ := Fin.cases ((P.p - 1) * σ 1 (P.p ^ 5))
    (fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i)))
  let c : Fin (r + 1) → ℕ := Fin.cases (P.p ^ 6) (fun i ↦ (q i) ^ (2 * e i + 1))
  have htriplets : ∀ j, 0 < a j ∧ 0 < b j ∧ a j + b j = c j ∧ Nat.Coprime (a j) (b j) := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [a, b, c, Fin.cases_zero]
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_a P.hp_prime 5),
        one_add_pred_mul_sigma_one_prime_pow P.hp_prime 5, Nat.coprime_one_left _⟩
    · intro i
      simp only [a, b, c, Fin.cases_succ]
      have hqi3 := hq_ge3 i
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_a (hq_p i) (2 * e i)),
        one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
  -- Borne fine `R_joint ≤ M_tight` avec `2 ^ (r + 1) * M_tight < P.p ^ 2 * q_prod * P.m`
  set M_tight : ℕ := P.p * ((P.p - 1) / 2) * (∏ i : Fin r, (q i - 1) / 2) * radical P.m
  have hrad_m_pos : 0 < radical P.m := by
    unfold radical; exact Finset.prod_pos fun x hx ↦ (Nat.prime_of_mem_primeFactors hx).pos
  have hM_tight_pos : 0 < M_tight :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega))
      (Finset.prod_pos fun i _ ↦ by have := hq_ge3 i; omega)) hrad_m_pos
  have hr_radm : ∀ {x : ℕ}, x.Prime → x ∣ P.m → x ∣ radical P.m := fun hx hxm ↦ by
    unfold radical
    exact Finset.dvd_prod_of_mem (fun t ↦ t) (Nat.mem_primeFactors.mpr ⟨hx, hxm, (m_pos_a P).ne'⟩)
  have hR_le_M : radical (∏ j : Fin (r + 1), a j * b j * c j) ≤ M_tight := by
    refine radical_le_of_prime_dvd_a hM_tight_pos fun x hx hx_prod ↦ ?_
    obtain ⟨j, -, hx_j⟩ := (prime_dvd_prod_iff_a Finset.univ _ hx).mp hx_prod
    dsimp only [a] at hx_j; rw [one_mul] at hx_j
    refine Fin.cases ?_ ?_ j hx_j
    · intro hx0
      simp only [b, c, Fin.cases_zero] at hx0
      rcases hx.dvd_mul.mp hx0 with hxb | hxc
      · rcases hx.dvd_mul.mp hxb with hxp1 | hxσ
        · rw [hp1_eq] at hxp1
          rcases hx.dvd_mul.mp hxp1 with hx2 | hx_half
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hx2 h2_dvd_halfp) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx_half _) _) _
        · rw [← hα5, P.hsigma_p] at hxσ
          rcases hx.dvd_mul.mp hxσ with hx2s | hxv2
          · rcases hx.dvd_mul.mp hx2s with hx2 | hxs
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (dvd_trans hx2 h2_dvd_halfp) _) _) _
            · exact dvd_mul_of_dvd_right (hr_radm hx (dvd_trans hxs ⟨P.u * P.v, by dsimp [OddPerfectParams.m]; ring⟩)) _
          · exact dvd_mul_of_dvd_right (hr_radm hx (dvd_trans (hx.dvd_of_dvd_pow hxv2)
              ⟨P.s * P.u, by dsimp [OddPerfectParams.m]; ring⟩)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (hx.dvd_of_dvd_pow hxc) _) _) _
    · intro i hxi
      simp only [b, c, Fin.cases_succ] at hxi
      rcases hx.dvd_mul.mp hxi with hxb | hxc
      · rcases hx.dvd_mul.mp hxb with hxq1 | hxσ
        · have hqi_eq : q i - 1 = 2 * ((q i - 1) / 2) := by
            have := Nat.odd_iff.mp (hq_odd i); omega
          rw [hqi_eq] at hxq1
          rcases hx.dvd_mul.mp hxq1 with hx2 | hx_half
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hx2 h2_dvd_halfp) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hx_half (Finset.dvd_prod_of_mem (fun t ↦ (q t - 1) / 2) (Finset.mem_univ i))) _) _
        · have hσ_dvd := sigma_prime_pow_dvd_sigma_m_sq_a P (hq_mem i)
          rcases hx.dvd_mul.mp (dvd_trans hxσ hσ_dvd) with hxp | hxd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (hx.dvd_of_dvd_pow hxp) _) _) _
          · have hd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            exact dvd_mul_of_dvd_right (hr_radm hx (hx.dvd_of_dvd_pow (dvd_trans hxd hd_m2))) _
      · exact dvd_mul_of_dvd_right (hr_radm hx (dvd_trans (hx.dvd_of_dvd_pow hxc)
          (Nat.dvd_of_mem_primeFactors (hq_mem i)))) _
  set q_prod : ℕ := ∏ i : Fin r, q i
  set Q : ℕ := ∏ i : Fin r, (q i) ^ (2 * e i)
  have hq_prod_pos : 0 < q_prod := Finset.prod_pos fun i _ ↦ (hq_p i).pos
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ pow_pos (hq_p i).pos _
  have h2R_lt : 2 ^ (r + 1) * radical (∏ j : Fin (r + 1), a j * b j * c j) <
      P.p ^ 2 * q_prod * P.m := by
    have hrad_le_m : radical P.m ≤ P.m :=
      radical_le_of_prime_dvd_a (m_pos_a P) fun x _ hxd ↦ hxd
    have h2_prod : 2 ^ r * ∏ i : Fin r, (q i - 1) / 2 ≤ q_prod := by
      have hcard : 2 ^ r = ∏ _i : Fin r, (2 : ℕ) := by simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun i _ ↦ ?_
      have := Nat.odd_iff.mp (hq_odd i); omega
    have h2_p : 2 * ((P.p - 1) / 2) < P.p := by omega
    calc
      2 ^ (r + 1) * radical (∏ j : Fin (r + 1), a j * b j * c j)
          ≤ 2 ^ (r + 1) * M_tight := Nat.mul_le_mul_left _ hR_le_M
      _ = P.p * (2 * ((P.p - 1) / 2)) * (2 ^ r * ∏ i : Fin r, (q i - 1) / 2) * radical P.m := by
          dsimp only [M_tight]; rw [pow_succ]; ring
      _ < P.p * P.p * (2 ^ r * ∏ i : Fin r, (q i - 1) / 2) * radical P.m := by
          refine Nat.mul_lt_mul_of_pos_right ?_ hrad_m_pos
          refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.mul_pos (pow_pos (by decide) r)
            (Finset.prod_pos fun i _ ↦ by have := hq_ge3 i; omega))
          exact Nat.mul_lt_mul_of_pos_left h2_p P.hp_prime.pos
      _ ≤ P.p ^ 2 * q_prod * P.m := by
          rw [sq]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2_prod) hrad_le_m
  -- Relation `q_prod ^ 2 ≤ Q` et `2 ^ r * P.p ^ 5 ≤ 3 ^ r * Q`
  have hqp2_le_Q : q_prod ^ 2 ≤ Q := by
    dsimp only [q_prod, Q]
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_right (hq_p i).pos (by have := he_pos i; omega)
  have h2p5_le_3Q : 2 ^ r * P.p ^ 5 ≤ 3 ^ r * Q := by
    have hp5_le : P.p ^ 5 ≤ ∏ i : Fin r, σ 1 ((q i) ^ (2 * e i)) :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ sigma_pp_pos_a (hq_p i) (2 * e i)) hp5_dvd
    have h2σ_le : ∀ i : Fin r, 2 * σ 1 ((q i) ^ (2 * e i)) ≤ 3 * (q i) ^ (2 * e i) := by
      intro i
      have h1 := one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i)
      have hqi3 := hq_ge3 i
      have hmul : (q i - 1) * (2 * σ 1 ((q i) ^ (2 * e i))) ≤ (q i - 1) * (3 * (q i) ^ (2 * e i)) := by
        have hL : (q i - 1) * (2 * σ 1 ((q i) ^ (2 * e i))) = 2 * ((q i) ^ (2 * e i + 1) - 1) := by
          have : (q i - 1) * σ 1 ((q i) ^ (2 * e i)) = (q i) ^ (2 * e i + 1) - 1 := by omega
          calc
            (q i - 1) * (2 * σ 1 ((q i) ^ (2 * e i))) = 2 * ((q i - 1) * σ 1 ((q i) ^ (2 * e i))) := by ring
            _ = 2 * ((q i) ^ (2 * e i + 1) - 1) := by rw [this]
        rw [hL, pow_succ]
        have hqe_pos : 1 ≤ (q i) ^ (2 * e i) := Nat.one_le_pow _ _ (hq_p i).pos
        have h2q : 2 * q i ≤ 3 * (q i - 1) := by omega
        calc
          2 * ((q i) ^ (2 * e i) * q i - 1) ≤ 2 * ((q i) ^ (2 * e i) * q i) :=
              Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)
          _ = (q i) ^ (2 * e i) * (2 * q i) := by ring
          _ ≤ (q i) ^ (2 * e i) * (3 * (q i - 1)) := Nat.mul_le_mul_left _ h2q
          _ = (q i - 1) * (3 * (q i) ^ (2 * e i)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc
      2 ^ r * P.p ^ 5 ≤ 2 ^ r * ∏ i : Fin r, σ 1 ((q i) ^ (2 * e i)) := Nat.mul_le_mul_left _ hp5_le
      _ = ∏ i : Fin r, (2 * σ 1 ((q i) ^ (2 * e i))) := by
          rw [Finset.prod_mul_distrib]; simp
      _ ≤ ∏ i : Fin r, (3 * (q i) ^ (2 * e i)) := Finset.prod_le_prod fun i _ ↦ h2σ_le i
      _ = 3 ^ r * Q := by rw [Finset.prod_mul_distrib]; simp [Q]
  -- Appliquer `hbound` à `η = 1 / 6` et élever à la puissance 12 (exposants 100 % entiers !)
  have hne' : MvPolynomial.aeval (fun j ↦ (a j : ℚ) / (c j : ℚ)) Poly ≠ 0 := by
    convert hne using 2
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [a, c]
    · intro i; simp [a, c, e]
  have hmain := hbound a b c (fun j ↦ (htriplets j).1) (fun j ↦ (htriplets j).2.1)
    (fun j ↦ (htriplets j).2.2.1) (fun j ↦ (htriplets j).2.2.2) hne'
  have hc_prod : (∏ j : Fin (r + 1), (c j : ℝ)) = (P.p : ℝ) ^ 6 * (Q : ℝ) * (q_prod : ℝ) := by
    rw [Fin.prod_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, Nat.cast_pow]
    have hsplit : (∏ i : Fin r, ((q i : ℝ) ^ (2 * e i + 1))) = (Q : ℝ) * (q_prod : ℝ) := by
      dsimp only [Q, q_prod]
      push_cast
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ pow_succ (q i : ℝ) (2 * e i)
    rw [hsplit]; ring
  rw [hc_prod] at hmain
  have h2R_r : (2 : ℝ) ^ (r + 1) * (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ) <
      (P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ) := by exact_mod_cast h2R_lt
  have hstep1 : (2 : ℝ) ^ (r + 1) * ((P.p : ℝ) ^ 6 * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 6) <
      C * ((P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ)) := by
    calc
      (2 : ℝ) ^ (r + 1) * ((P.p : ℝ) ^ 6 * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 6)
          ≤ (2 : ℝ) ^ (r + 1) * (C * (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ)) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = C * ((2 : ℝ) ^ (r + 1) * (radical (∏ j : Fin (r + 1), a j * b j * c j) : ℝ)) := by ring
      _ < C * ((P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ)) := mul_lt_mul_of_pos_left h2R_r hC_pos
  have hpow12 := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 12 ≠ 0)
  have hL12 : ((2 : ℝ) ^ (r + 1) * ((P.p : ℝ) ^ 6 * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 6)) ^ 12 =
      (2 : ℝ) ^ (12 * r + 12) * (P.p : ℝ) ^ 60 * (Q : ℝ) ^ 10 * (q_prod : ℝ) ^ 10 := by
    rw [mul_pow]
    have h2pow : ((2 : ℝ) ^ (r + 1)) ^ 12 = (2 : ℝ) ^ (12 * r + 12) := by
      rw [← pow_mul]; congr 1; ring
    have hrpow : (((P.p : ℝ) ^ 6 * (Q : ℝ) * (q_prod : ℝ)) ^ (1 - (1 : ℝ) / 6)) ^ (12 : ℕ) =
        (P.p : ℝ) ^ 60 * (Q : ℝ) ^ 10 * (q_prod : ℝ) ^ 10 := by
      rw [← Real.rpow_natCast (_ ^ _) 12, ← Real.rpow_mul (by positivity),
        show (1 - (1 : ℝ) / 6) * ((12 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [h2pow, hrpow]; ring
  have hR12 : (C * ((P.p : ℝ) ^ 2 * (q_prod : ℝ) * (P.m : ℝ))) ^ 12 =
      C ^ 12 * (P.p : ℝ) ^ 24 * (q_prod : ℝ) ^ 12 * (P.m : ℝ) ^ 12 := by ring
  rw [hL12, hR12] at hpow12
  have hqp2_r : (q_prod : ℝ) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast hqp2_le_Q
  have h3_le_2 : (3 : ℝ) ^ (9 * r) ≤ (2 : ℝ) ^ (21 * r) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have h2p5_r : (2 : ℝ) ^ (9 * r) * (P.p : ℝ) ^ 45 ≤ (3 : ℝ) ^ (9 * r) * (Q : ℝ) ^ 9 := by
    have hnat : (2 ^ r * P.p ^ 5) ^ 9 ≤ (3 ^ r * Q) ^ 9 := Nat.pow_le_pow_left h2p5_le_3Q 9
    have hreal : ((2 : ℝ) ^ r * (P.p : ℝ) ^ 5) ^ 9 ≤ ((3 : ℝ) ^ r * (Q : ℝ)) ^ 9 := by exact_mod_cast hnat
    simpa only [mul_pow, ← pow_mul, mul_comm r 9] using hreal
  have hpm_r : (P.m : ℝ) < (P.p : ℝ) ^ 5 := by exact_mod_cast hm_lt
  have hfinal_21 : (2 : ℝ) ^ 12 * (P.p : ℝ) ^ 21 < C ^ 12 := by
    have h1 : (3 : ℝ) ^ (9 * r) * ((2 : ℝ) ^ 12 * (P.p : ℝ) ^ 21) * ((P.p : ℝ) ^ 84 * (q_prod : ℝ) ^ 12) <
        (3 : ℝ) ^ (9 * r) * (C ^ 12) * ((P.p : ℝ) ^ 84 * (q_prod : ℝ) ^ 12) := by
      have hA : (3 : ℝ) ^ (9 * r) * ((2 : ℝ) ^ 12 * (P.p : ℝ) ^ 21) * ((P.p : ℝ) ^ 84 * (q_prod : ℝ) ^ 12) ≤
          (3 : ℝ) ^ (9 * r) * ((2 : ℝ) ^ (12 * r + 12) * (P.p : ℝ) ^ 60 * (Q : ℝ) ^ 10 * (q_prod : ℝ) ^ 10) := by
        have hstep_qp : (q_prod : ℝ) ^ 12 ≤ (Q : ℝ) * (q_prod : ℝ) ^ 10 := by
          calc
            (q_prod : ℝ) ^ 12 = (q_prod : ℝ) ^ 2 * (q_prod : ℝ) ^ 10 := by ring
            _ ≤ (Q : ℝ) * (q_prod : ℝ) ^ 10 := mul_le_mul_of_nonneg_right hqp2_r (by positivity)
        have hstep_pow : (2 : ℝ) ^ 12 * (3 : ℝ) ^ (9 * r) * (P.p : ℝ) ^ 45 ≤
            (2 : ℝ) ^ (12 * r + 12) * (3 : ℝ) ^ (9 * r) * (Q : ℝ) ^ 9 := by
          have h21 : (2 : ℝ) ^ 12 * (3 : ℝ) ^ (9 * r) ≤ (2 : ℝ) ^ (12 * r + 12) * (2 : ℝ) ^ (9 * r) := by
            have hpow_eq : (2 : ℝ) ^ (12 * r + 12) * (2 : ℝ) ^ (9 * r) = (2 : ℝ) ^ 12 * (2 : ℝ) ^ (21 * r) := by
              rw [← pow_add, show 12 * r + 12 + 9 * r = 12 + 21 * r by ring]
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_left h3_le_2 (by positivity)
          calc
            (2 : ℝ) ^ 12 * (3 : ℝ) ^ (9 * r) * (P.p : ℝ) ^ 45
                ≤ (2 : ℝ) ^ (12 * r + 12) * (2 : ℝ) ^ (9 * r) * (P.p : ℝ) ^ 45 :=
                  mul_le_mul_of_nonneg_right h21 (by positivity)
            _ = (2 : ℝ) ^ (12 * r + 12) * ((2 : ℝ) ^ (9 * r) * (P.p : ℝ) ^ 45) := by ring
            _ ≤ (2 : ℝ) ^ (12 * r + 12) * ((3 : ℝ) ^ (9 * r) * (Q : ℝ) ^ 9) :=
                  mul_le_mul_of_nonneg_left h2p5_r (by positivity)
            _ = (2 : ℝ) ^ (12 * r + 12) * (3 : ℝ) ^ (9 * r) * (Q : ℝ) ^ 9 := by ring
        calc
          (3 : ℝ) ^ (9 * r) * ((2 : ℝ) ^ 12 * (P.p : ℝ) ^ 21) * ((P.p : ℝ) ^ 84 * (q_prod : ℝ) ^ 12)
              = ((2 : ℝ) ^ 12 * (3 : ℝ) ^ (9 * r) * (P.p : ℝ) ^ 45) * ((P.p : ℝ) ^ 60 * (q_prod : ℝ) ^ 12) := by ring
          _ ≤ ((2 : ℝ) ^ (12 * r + 12) * (3 : ℝ) ^ (9 * r) * (Q : ℝ) ^ 9) * ((P.p : ℝ) ^ 60 * ((Q : ℝ) * (q_prod : ℝ) ^ 10)) := by
                exact mul_le_mul hstep_pow (mul_le_mul_of_nonneg_left hstep_qp (by positivity))
                  (by positivity) (by positivity)
          _ = (3 : ℝ) ^ (9 * r) * ((2 : ℝ) ^ (12 * r + 12) * (P.p : ℝ) ^ 60 * (Q : ℝ) ^ 10 * (q_prod : ℝ) ^ 10) := by ring
      have hB : (3 : ℝ) ^ (9 * r) * (C ^ 12 * (P.p : ℝ) ^ 24 * (q_prod : ℝ) ^ 12 * (P.m : ℝ) ^ 12) <
          (3 : ℝ) ^ (9 * r) * (C ^ 12) * ((P.p : ℝ) ^ 84 * (q_prod : ℝ) ^ 12) := by
        have hm12 : (P.m : ℝ) ^ 12 < ((P.p : ℝ) ^ 5) ^ 12 := pow_lt_pow_left₀ hpm_r (Nat.cast_nonneg _) (by decide)
        have hpos_f : (0 : ℝ) < (3 : ℝ) ^ (9 * r) * C ^ 12 * (P.p : ℝ) ^ 24 * (q_prod : ℝ) ^ 12 := by
          have : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
          have : (0 : ℝ) < (q_prod : ℝ) := Nat.cast_pos.mpr hq_prod_pos
          positivity
        calc
          (3 : ℝ) ^ (9 * r) * (C ^ 12 * (P.p : ℝ) ^ 24 * (q_prod : ℝ) ^ 12 * (P.m : ℝ) ^ 12)
              = ((3 : ℝ) ^ (9 * r) * C ^ 12 * (P.p : ℝ) ^ 24 * (q_prod : ℝ) ^ 12) * (P.m : ℝ) ^ 12 := by ring
          _ < ((3 : ℝ) ^ (9 * r) * C ^ 12 * (P.p : ℝ) ^ 24 * (q_prod : ℝ) ^ 12) * ((P.p : ℝ) ^ 5) ^ 12 :=
              mul_lt_mul_of_pos_left hm12 hpos_f
          _ = (3 : ℝ) ^ (9 * r) * (C ^ 12) * ((P.p : ℝ) ^ 84 * (q_prod : ℝ) ^ 12) := by ring
      exact lt_trans (lt_of_le_of_lt hA (mul_lt_mul_of_pos_left hpow12 (by positivity))) hB
    have hpos_r : (0 : ℝ) < (P.p : ℝ) ^ 84 * (q_prod : ℝ) ^ 12 := by
      have : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
      have : (0 : ℝ) < (q_prod : ℝ) := Nat.cast_pos.mpr hq_prod_pos
      positivity
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h1 hpos_r.le) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (9 * r))
  have hp7 : 16 * (P.p : ℝ) ^ 7 < C ^ 4 := by
    have h3 : (16 * (P.p : ℝ) ^ 7) ^ 3 < (C ^ 4) ^ 3 := by
      calc
        (16 * (P.p : ℝ) ^ 7) ^ 3 = (2 : ℝ) ^ 12 * (P.p : ℝ) ^ 21 := by ring
        _ < C ^ 12 := hfinal_21
        _ = (C ^ 4) ^ 3 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h3
  have hn_lt_p15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have hn_nat : n < P.p ^ 15 := by
      have hm2 : P.m ^ 2 < (P.p ^ 5) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc
        n = P.p ^ 5 * P.m ^ 2 := P.hn_eq.trans (by rw [hα5])
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by ring
    exact_mod_cast hn_nat
  have hn7 : (16 : ℝ) ^ 15 * (n : ℝ) ^ 7 < C ^ 60 := by
    have h1 : (n : ℝ) ^ 7 < ((P.p : ℝ) ^ 15) ^ 7 := pow_lt_pow_left₀ hn_lt_p15 (Nat.cast_nonneg _) (by decide)
    have h2 : (16 * (P.p : ℝ) ^ 7) ^ 15 < (C ^ 4) ^ 15 := pow_lt_pow_left₀ hp7 (by positivity) (by decide)
    calc
      (16 : ℝ) ^ 15 * (n : ℝ) ^ 7 < (16 : ℝ) ^ 15 * ((P.p : ℝ) ^ 15) ^ 7 :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (16 * (P.p : ℝ) ^ 7) ^ 15 := by ring
      _ < (C ^ 4) ^ 15 := h2
      _ = C ^ 60 := by ring
  exact ⟨hp7, hn7⟩

end

#print axioms persee_3d_alpha_five_joint_radical_bound
"""


SONDE_B = r"""module

public import Strategy.Proofs.LockCJointRadicalTight

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

private theorem m_pos_b {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_pp_pos_b {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem radical_le_of_prime_dvd_b {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 := by simp
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem sigma_prime_pow_dvd_sigma_m_sq_b {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_b P).ne'
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hfact : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by rw [Nat.factorization_pow]; simp
  have hdvd : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := by
    rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hsplit : P.m ^ 2 = q ^ (2 * P.m.factorization q) * ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime (q ^ (2 * P.m.factorization q)) ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    rw [← hfact]; exact (Nat.coprime_ordCompl hq_p hm2_ne).pow_left _
  have hσ_mul : σ 1 (P.m ^ 2) =
      σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) := by
    conv_lhs => rw [hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq, hσ_mul]; exact dvd_mul_right _ _

/-- **Candidat A (Volet A, 0 `Poly = 0` — Sonde B)** : sous `EffectiveABCConjectureStmt K` à `ε = 1 / 24`,
pour tout nombre parfait impair à `P.α = 5 ∧ P.m < P.p ^ 5`, `q ∈ P.m.primeFactors`, `e = v_q(m)`
et `P.p ^ a ∣ σ 1 (q ^ (2 * e))`, en posant `M := max (K (1 / 24)) 1` :
1. si `a = 5` (et tout `1 ≤ e`), alors `(P.p : ℝ) ^ 5 < M ^ 18` ;
2. si `3 ≤ a` et `2 ≤ e` (uniforme en `e ≥ 2` !), alors `(P.p : ℝ) ^ 5 < M ^ 12`. -/
theorem candidat_a_alpha_five_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (P : OddPerfectParams n) (_hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5)
    (q a : ℕ) (hq : q ∈ P.m.primeFactors)
    (ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    let M := max (K (1 / 24)) 1
    (a = 5 → (P.p : ℝ) ^ 5 < M ^ 18) ∧
    (3 ≤ a → 2 ≤ e → (P.p : ℝ) ^ 5 < M ^ 12) := by
  intro e M
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : 2 ≤ q := hq_p.two_le
  have he_pos : 1 ≤ e :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_b P).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_pp_pos_b hq_p (2 * e)
  obtain ⟨D, hD_eq⟩ := ha_dvd
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [mul_zero] at hD_eq
      have h0 : σ 1 (q ^ (2 * e)) = 0 := hD_eq
      omega
    · exact hD
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 24) (by norm_num)
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hKM : K (1 / 24) ≤ M := le_max_left _ _
  have heq : 1 + (q - 1) * (P.p ^ a * D) = q ^ (2 * e + 1) := by
    rw [← hD_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_p (2 * e)
  have hb_pos : 0 < (q - 1) * (P.p ^ a * D) := Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos P.hp_prime.pos a) hD_pos)
  have habc := hbound 1 ((q - 1) * (P.p ^ a * D)) (q ^ (2 * e + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((q - 1) * (P.p ^ a * D)) * q ^ (2 * e + 1))
  -- Borne 1 : `P.p ^ (a - 1) * R < q ^ (2 * e + 2)` (dès `1 ≤ a`)
  have hR_le_1 : R ≤ (q - 1) * P.p * D * q := by
    refine radical_le_of_prime_dvd_b (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hD_pos) hq_p.pos)
      fun r hr hr_d ↦ ?_
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) D) q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) D) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrD ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  -- Borne 2a : `q ^ e * R < q ^ 2 * P.p ^ 6` via `M' = P.m / q ^ e`
  set M' : ℕ := P.m / q ^ e
  have hqe_dvd_m : q ^ e ∣ P.m := Nat.ordProj_dvd P.m q
  have hm_split : q ^ e * M' = P.m := Nat.mul_div_cancel' hqe_dvd_m
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd (m_pos_b P) hqe_dvd_m) (pow_pos hq_p.pos e)
  have hcop_qM' : Nat.Coprime q M' := Nat.coprime_ordCompl hq_p (m_pos_b P).ne'
  have hR_le_2 : R ≤ (q - 1) * P.p * M' * q := by
    refine radical_le_of_prime_dvd_b (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hM'_pos) hq_p.pos)
      fun r hr hr_d ↦ ?_
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) M') q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
        · have hr_σ : r ∣ σ 1 (q ^ (2 * e)) := by rw [hD_eq]; exact dvd_mul_of_dvd_right hrD _
          have hr_p_or_d := hr.dvd_mul.mp (dvd_trans hr_σ (sigma_prime_pow_dvd_sigma_m_sq_b P hq))
          rcases hr_p_or_d with hrp | hrd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
          · have hd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            have hr_m : r ∣ P.m := hr.dvd_of_dvd_pow (dvd_trans hrd hd_m2)
            have hr_ne_q : r ≠ q := fun heq_rq ↦ by
              have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * e)
              exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (heq_rq ▸ dvd_rfl) hr_σ)
            have hr_M' : r ∣ M' :=
              (((Nat.coprime_primes hr hq_p).mpr hr_ne_q).pow_right e).dvd_of_dvd_mul_left (hm_split.symm ▸ hr_m)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_M' ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  -- Élever `habc` à la puissance 24 : `(q : ℝ) ^ (48 * e + 24) < M ^ 24 * (R : ℝ) ^ 25`
  have habc24 : (q : ℝ) ^ (48 * e + 24) < M ^ 24 * (R : ℝ) ^ 25 := by
    have h1 : (q : ℝ) ^ (2 * e + 1) < M * (R : ℝ) ^ (1 + (1 : ℝ) / 24) := by
      have hcast : ((q ^ (2 * e + 1) : ℕ) : ℝ) = (q : ℝ) ^ (2 * e + 1) := by push_cast; rfl
      rw [hcast] at habc
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h24 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
    have hL : ((q : ℝ) ^ (2 * e + 1)) ^ 24 = (q : ℝ) ^ (48 * e + 24) := by
      rw [← pow_mul]; congr 1; ring
    have hR : (M * (R : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 24 = M ^ 24 * (R : ℝ) ^ 25 := by
      rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg R),
        show (1 + (1 : ℝ) / 24) * ((24 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [hL, hR] at h24
  -- (B2') : `(q : ℝ) ^ (73 * e - 26) < M ^ 24 * (P.p : ℝ) ^ 150`
  have hB2 : (q : ℝ) ^ (73 * e - 26) < M ^ 24 * (P.p : ℝ) ^ 150 := by
    have hqR_nat : q ^ e * R < q ^ 2 * P.p ^ 6 := by
      have hq1_lt : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq_p.pos
      calc
        q ^ e * R ≤ q ^ e * ((q - 1) * P.p * M' * q) := Nat.mul_le_mul_left _ hR_le_2
        _ = ((q - 1) * q) * (P.p * (q ^ e * M')) := by ring
        _ = ((q - 1) * q) * (P.p * P.m) := by rw [hm_split]
        _ < q ^ 2 * (P.p * P.p ^ 5) :=
            Nat.mul_lt_mul_of_lt_of_lt hq1_lt (Nat.mul_lt_mul_of_pos_left hm_lt P.hp_prime.pos)
        _ = q ^ 2 * P.p ^ 6 := by ring
    have hqR_r : ((q : ℝ) ^ e * (R : ℝ)) ^ 25 < ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 :=
      pow_lt_pow_left₀ (by exact_mod_cast hqR_nat) (by positivity) (by decide)
    have hmul := mul_lt_mul_of_pos_left habc24 (by positivity : (0 : ℝ) < ((q : ℝ) ^ e) ^ 25)
    have hcomb : ((q : ℝ) ^ e) ^ 25 * (q : ℝ) ^ (48 * e + 24) <
        M ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 := by
      calc
        ((q : ℝ) ^ e) ^ 25 * (q : ℝ) ^ (48 * e + 24)
            < ((q : ℝ) ^ e) ^ 25 * (M ^ 24 * (R : ℝ) ^ 25) := hmul
        _ = M ^ 24 * ((q : ℝ) ^ e * (R : ℝ)) ^ 25 := by ring
        _ < M ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 := mul_lt_mul_of_pos_left hqR_r (by positivity)
    have hL_eq : ((q : ℝ) ^ e) ^ 25 * (q : ℝ) ^ (48 * e + 24) = (q : ℝ) ^ (73 * e - 26) * (q : ℝ) ^ 50 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hR_eq : M ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ 6) ^ 25 = (M ^ 24 * (P.p : ℝ) ^ 150) * (q : ℝ) ^ 50 := by ring
    rw [hL_eq, hR_eq] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- Helper combinant (B1') et (B2') dès `1 ≤ a` :
  have hcombine : 1 ≤ a →
      (P.p : ℝ) ^ (25 * (a - 1) * (73 * e - 26)) <
        M ^ (1800 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26)) := by
    intro ha1
    have hpR_nat : P.p ^ (a - 1) * R < q ^ (2 * e + 2) := by
      have hpa_eq : P.p ^ (a - 1) * P.p = P.p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha1]
      have hsub_lt : (q - 1) * (P.p ^ a * D) < q ^ (2 * e + 1) := by omega
      calc
        P.p ^ (a - 1) * R ≤ P.p ^ (a - 1) * ((q - 1) * P.p * D * q) := Nat.mul_le_mul_left _ hR_le_1
        _ = (q - 1) * ((P.p ^ (a - 1) * P.p) * D) * q := by ring
        _ = (q - 1) * (P.p ^ a * D) * q := by rw [hpa_eq]
        _ < q ^ (2 * e + 1) * q := Nat.mul_lt_mul_of_pos_right hsub_lt hq_p.pos
        _ = q ^ (2 * e + 2) := by rw [← pow_succ]
    have hpR_r : ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ 25 < ((q : ℝ) ^ (2 * e + 2)) ^ 25 :=
      pow_lt_pow_left₀ (by exact_mod_cast hpR_nat) (by positivity) (by decide)
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hmul := mul_lt_mul_of_pos_left habc24 (by positivity : (0 : ℝ) < ((P.p : ℝ) ^ (a - 1)) ^ 25)
    have hB1 : (P.p : ℝ) ^ (25 * (a - 1)) < M ^ 24 * (q : ℝ) ^ (2 * e + 26) := by
      have hcomb : ((P.p : ℝ) ^ (a - 1)) ^ 25 * (q : ℝ) ^ (48 * e + 24) <
          M ^ 24 * ((q : ℝ) ^ (2 * e + 2)) ^ 25 := by
        calc
          ((P.p : ℝ) ^ (a - 1)) ^ 25 * (q : ℝ) ^ (48 * e + 24)
              < ((P.p : ℝ) ^ (a - 1)) ^ 25 * (M ^ 24 * (R : ℝ) ^ 25) := hmul
          _ = M ^ 24 * ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ 25 := by ring
          _ < M ^ 24 * ((q : ℝ) ^ (2 * e + 2)) ^ 25 := mul_lt_mul_of_pos_left hpR_r (by positivity)
      have hL_eq : ((P.p : ℝ) ^ (a - 1)) ^ 25 * (q : ℝ) ^ (48 * e + 24) =
          (P.p : ℝ) ^ (25 * (a - 1)) * (q : ℝ) ^ (48 * e + 24) := by
        rw [← pow_mul, show (a - 1) * 25 = 25 * (a - 1) by ring]
      have hR_eq : M ^ 24 * ((q : ℝ) ^ (2 * e + 2)) ^ 25 =
          (M ^ 24 * (q : ℝ) ^ (2 * e + 26)) * (q : ℝ) ^ (48 * e + 24) := by
        rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
      rw [hL_eq, hR_eq] at hcomb
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hB1_pow := pow_lt_pow_left₀ hB1 (by positivity) (by omega : 73 * e - 26 ≠ 0)
    have hB2_pow := pow_lt_pow_left₀ hB2 (by positivity) (by omega : 2 * e + 26 ≠ 0)
    have hprod := mul_lt_mul'' hB1_pow hB2_pow (by positivity) (by positivity)
    have hL : ((P.p : ℝ) ^ (25 * (a - 1))) ^ (73 * e - 26) * ((q : ℝ) ^ (73 * e - 26)) ^ (2 * e + 26) =
        (P.p : ℝ) ^ (25 * (a - 1) * (73 * e - 26)) * (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by
      rw [← pow_mul, ← pow_mul]
    have hR : (M ^ 24 * (q : ℝ) ^ (2 * e + 26)) ^ (73 * e - 26) *
        (M ^ 24 * (P.p : ℝ) ^ 150) ^ (2 * e + 26) =
        (M ^ (1800 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26))) *
          (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have hM_exp : M ^ (24 * (73 * e - 26)) * M ^ (24 * (2 * e + 26)) = M ^ (1800 * e) := by
        rw [← pow_add]; congr 1; omega
      have hq_exp : (q : ℝ) ^ ((2 * e + 26) * (73 * e - 26)) = (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by
        rw [mul_comm]
      calc
        M ^ (24 * (73 * e - 26)) * (q : ℝ) ^ ((2 * e + 26) * (73 * e - 26)) *
            (M ^ (24 * (2 * e + 26)) * (P.p : ℝ) ^ (150 * (2 * e + 26)))
            = (M ^ (24 * (73 * e - 26)) * M ^ (24 * (2 * e + 26))) * (P.p : ℝ) ^ (150 * (2 * e + 26)) *
                (q : ℝ) ^ ((2 * e + 26) * (73 * e - 26)) := by ring
        _ = (M ^ (1800 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26))) *
              (q : ℝ) ^ ((73 * e - 26) * (2 * e + 26)) := by rw [hM_exp, hq_exp]
    rw [hL, hR] at hprod
    exact lt_of_mul_lt_mul_right hprod (by positivity)
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  refine ⟨fun ha5 ↦ ?_, fun ha3 he2 ↦ ?_⟩
  · have hc := hcombine (by omega)
    rw [ha5] at hc
    have hexp_ge : 500 * e + 150 * (2 * e + 26) ≤ 25 * (5 - 1) * (73 * e - 26) := by omega
    have hL : (P.p : ℝ) ^ (500 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26)) ≤
        (P.p : ℝ) ^ (25 * (5 - 1) * (73 * e - 26)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r hexp_ge
    have hp500 : (P.p : ℝ) ^ (500 * e) < M ^ (1800 * e) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hc) (by positivity)
    have hpow : ((P.p : ℝ) ^ 5) ^ (100 * e) < (M ^ 18) ^ (100 * e) := by
      rw [← pow_mul, ← pow_mul]
      simpa only [show 5 * (100 * e) = 500 * e by ring, show 18 * (100 * e) = 1800 * e by ring] using hp500
    exact lt_of_pow_lt_pow_left₀ (100 * e) (by positivity) hpow
  · have hc := hcombine (by omega)
    have hexp_ge : 750 * e + 150 * (2 * e + 26) ≤ 25 * (a - 1) * (73 * e - 26) := by
      have h2_le : 2 ≤ a - 1 := by omega
      have hmul : 25 * 2 * (73 * e - 26) ≤ 25 * (a - 1) * (73 * e - 26) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 h2_le)
      omega
    have hL : (P.p : ℝ) ^ (750 * e) * (P.p : ℝ) ^ (150 * (2 * e + 26)) ≤
        (P.p : ℝ) ^ (25 * (a - 1) * (73 * e - 26)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hp1_r hexp_ge
    have hp750 : (P.p : ℝ) ^ (750 * e) < M ^ (1800 * e) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hc) (by positivity)
    have hpow : ((P.p : ℝ) ^ 5) ^ (150 * e) < (M ^ 12) ^ (150 * e) := by
      rw [← pow_mul, ← pow_mul]
      simpa only [show 5 * (150 * e) = 750 * e by ring, show 12 * (150 * e) = 1800 * e by ring] using hp750
    exact lt_of_pow_lt_pow_left₀ (150 * e) (by positivity) hpow

end

#print axioms candidat_a_alpha_five_effective_abc
"""


SONDE_C = r"""module

public import Strategy.Proofs.LockCOmegaGeThreeTight
public import Assumptions.ExternalConjectures

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

private theorem m_pos_c {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_c {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_c {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_c {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_dvd_prod_iff_c {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_c {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 := by simp
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem prime_mem_m_of_mem_index_c {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_c P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_c P).ne').mp hq_m⟩

private theorem sigma_other_dvd_index_c {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_c P).ne'
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  set a₀ := 2 * P.m.factorization q₀
  set a := 2 * P.m.factorization q
  have hfact₀ : (P.m ^ 2).factorization q₀ = a₀ := by rw [Nat.factorization_pow]; simp [a₀]
  have hfact : (P.m ^ 2).factorization q = a := by rw [Nat.factorization_pow]; simp [a]
  have hdvd₀ : q₀ ^ a₀ ∣ P.m ^ 2 := by rw [← hfact₀]; exact Nat.ordProj_dvd (P.m ^ 2) q₀
  have hdvd : q ^ a ∣ P.m ^ 2 := by rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hcop_qq₀ : Nat.Coprime (q₀ ^ a₀) (q ^ a) :=
    ((Nat.coprime_primes hq₀_p hq_p).mpr hne.symm).pow _ _
  have hprod_dvd : q₀ ^ a₀ * q ^ a ∣ P.m ^ 2 := hcop_qq₀.mul_dvd_of_dvd_of_dvd hdvd₀ hdvd
  set rest := (P.m ^ 2) / (q₀ ^ a₀ * q ^ a)
  have hsplit : P.m ^ 2 = (q₀ ^ a₀ * q ^ a) * rest := (Nat.mul_div_cancel' hprod_dvd).symm
  have hcop_rest : Nat.Coprime (q₀ ^ a₀ * q ^ a) rest := by
    have hcop0 : Nat.Coprime q₀ rest := by
      refine hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q₀ ^ (a₀ + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q ^ a * t, by rw [ht]; ring⟩
      have hle := (hq₀_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    have hcopq : Nat.Coprime q rest := by
      refine hq_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q ^ (a + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q₀ ^ a₀ * t, by rw [ht]; ring⟩
      have hle := (hq_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    exact (hcop0.pow_left a₀).mul_left (hcopq.pow_left a)
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ a₀) * σ 1 (q ^ a) * σ 1 rest := by
    conv_lhs => rw [hsplit]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_rest,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qq₀]
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  rcases hp_dvd with ⟨k₀, hk₀⟩
  have hmul_eq : P.p * (k₀ * σ 1 (q ^ a) * σ 1 rest) = P.p * P.index := by
    rw [← hσ_eq, hσ_mul, hk₀]; ring
  have hdvd_d : k₀ * σ 1 (q ^ a) * σ 1 rest = P.index :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul_eq
  exact ⟨k₀ * σ 1 rest, by rw [← hdvd_d]; ring⟩

/-- Borne `Eq1` à `ε = 1 / 44` en exposants entiers :
`(g : ℝ) ^ 44 < K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46)`. -/
private theorem eq1_pow44_c
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ e₀ g R' : ℕ} (P : OddPerfectParams n)
    (hq₀_p : q₀.Prime) (hq₀_ge3 : 3 ≤ q₀) (hg_pos : 0 < g) (hR'_pos : 0 < R')
    (hσ_eq_gp : σ 1 (q₀ ^ (2 * e₀)) = g * P.p)
    (hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R') :
    (g : ℝ) ^ 44 < K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46) := by
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC (1 / 44) (by norm_num)
  have heq1 : 1 + (q₀ - 1) * (g * P.p) = q₀ ^ (2 * e₀ + 1) := by
    rw [← hσ_eq_gp]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
  have hb1_pos : 0 < (q₀ - 1) * (g * P.p) := Nat.mul_pos (by omega) (Nat.mul_pos hg_pos P.hp_prime.pos)
  have habc1 := hABC_ineq 1 ((q₀ - 1) * (g * P.p)) (q₀ ^ (2 * e₀ + 1))
    Nat.zero_lt_one hb1_pos heq1 (Nat.coprime_one_left _)
  set R₁ : ℕ := (q₀ - 1) * R' * P.p * q₀
  have hR₁_pos : 0 < R₁ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hR'_pos) P.hp_prime.pos) hq₀_p.pos
  have hrad1 : radical (1 * ((q₀ - 1) * (g * P.p)) * q₀ ^ (2 * e₀ + 1)) ≤ R₁ := by
    refine radical_le_of_prime_dvd_c hR₁_pos fun r hr hr_d ↦ ?_
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrgp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 R') P.p) q₀
      · rcases hr.dvd_mul.mp hrgp with hrg | hrp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hrad_g_dvd r hr hrg) (q₀ - 1)) P.p) q₀
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrp ((q₀ - 1) * R')) q₀
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  have hgR1_lt : g * R₁ < R' * q₀ ^ (2 * e₀ + 2) := by
    have hgp_lt : (q₀ - 1) * (g * P.p) < q₀ ^ (2 * e₀ + 1) := by omega
    calc
      g * R₁ = ((q₀ - 1) * (g * P.p)) * (R' * q₀) := by dsimp only [R₁]; ring
      _ < q₀ ^ (2 * e₀ + 1) * (R' * q₀) := Nat.mul_lt_mul_of_pos_right hgp_lt (Nat.mul_pos hR'_pos hq₀_p.pos)
      _ = R' * q₀ ^ (2 * e₀ + 2) := by rw [pow_succ]; ring
  have hc1_lt : (q₀ : ℝ) ^ (2 * e₀ + 1) < K (1 / 44) * (R₁ : ℝ) ^ (1 + (1 : ℝ) / 44) := by
    have h1 := lt_of_lt_of_le habc1 (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hrad1 : (radical _ : ℝ) ≤ (R₁ : ℝ)) (by norm_num)) hK_pos.le)
    simpa only [Nat.cast_pow] using h1
  have h44 := pow_lt_pow_left₀ hc1_lt (by positivity) (by decide : 44 ≠ 0)
  have hL44 : ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 44 = (q₀ : ℝ) ^ (44 * (2 * e₀ + 1)) := by rw [← pow_mul, mul_comm]
  have hR44 : (K (1 / 44) * (R₁ : ℝ) ^ (1 + (1 : ℝ) / 44)) ^ 44 = K (1 / 44) ^ 44 * (R₁ : ℝ) ^ 45 := by
    rw [mul_pow, ← Real.rpow_natCast ((R₁ : ℝ) ^ _) 44, ← Real.rpow_mul (Nat.cast_nonneg R₁),
      show (1 + (1 : ℝ) / 44) * ((44 : ℕ) : ℝ) = ((45 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL44, hR44] at h44
  have hgR1_45 : ((g : ℝ) * (R₁ : ℝ)) ^ 45 < ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ 45 :=
    pow_lt_pow_left₀ (by exact_mod_cast hgR1_lt) (by positivity) (by decide)
  have hg45 : (g : ℝ) ^ 45 < K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46) := by
    have hmul := mul_lt_mul_of_pos_left h44 (by positivity : (0 : ℝ) < (g : ℝ) ^ 45)
    have hcomb : (g : ℝ) ^ 45 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 1)) <
        K (1 / 44) ^ 44 * ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ 45 := by
      calc
        (g : ℝ) ^ 45 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 1))
            < (g : ℝ) ^ 45 * (K (1 / 44) ^ 44 * (R₁ : ℝ) ^ 45) := hmul
        _ = K (1 / 44) ^ 44 * ((g : ℝ) * (R₁ : ℝ)) ^ 45 := by ring
        _ < K (1 / 44) ^ 44 * ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ 45 :=
            mul_lt_mul_of_pos_left hgR1_45 (by positivity)
    have hR_eq : K (1 / 44) ^ 44 * ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ 45 =
        (K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46)) * (q₀ : ℝ) ^ (44 * (2 * e₀ + 1)) := by
      rw [mul_pow, ← pow_mul]
      have hq_exp : (q₀ : ℝ) ^ ((2 * e₀ + 2) * 45) =
          (q₀ : ℝ) ^ (2 * e₀ + 46) * (q₀ : ℝ) ^ (44 * (2 * e₀ + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [hq_exp]; ring
    rw [hR_eq] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  exact lt_of_le_of_lt (pow_le_pow_right₀ hg1 (by decide : 44 ≤ 45)) hg45

private theorem gr_sq_lt_c
    {A₀ B₀ C₀ G a₀' R_joint R_bd g q₀ e₀ R' s v : ℕ}
    (hg_pos : 0 < g) (hq₀_pos : 0 < q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hR'_pos : 0 < R') (hs_pos : 0 < s) (hv_pos : 0 < v)
    (hA0_def : A₀ = g * (q₀ - 1) - 1)
    (hB0_def : B₀ = q₀ ^ (2 * e₀ + 1))
    (hC0_def : C₀ = 2 * g * (q₀ - 1) * s * v ^ 2)
    (hRbd_def : R_bd = a₀' * (q₀ - 1) * q₀ * R' ^ 2 * v)
    (h3g_lt : 3 * g < q₀ ^ (2 * e₀))
    (habc2_eq : A₀ + B₀ = C₀)
    (hA_eq : G * a₀' = A₀)
    (hR_joint_le : R_joint ≤ R_bd) :
    G ^ 2 * R_joint ^ 2 < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) := by
  have hB₀_pos : 0 < B₀ := by rw [hB0_def]; exact pow_pos hq₀_pos _
  have hA_lt : A₀ < g * (q₀ - 1) := by
    have h1 : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega)
    omega
  have hgv2_lt : g * (q₀ - 1) * v ^ 2 < B₀ := by
    have hC_lt2B : C₀ < 2 * B₀ := by
      have hgb : g * (q₀ - 1) < B₀ := by
        have h1 : g * (q₀ - 1) < 3 * g * q₀ := by
          have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
          have h1b : g * q₀ ≤ 3 * g * q₀ := by nlinarith
          exact lt_of_lt_of_le h1a h1b
        have h2 : 3 * g * q₀ < q₀ ^ (2 * e₀ + 1) := by
          rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_pos
        rw [hB0_def]; exact lt_trans h1 h2
      omega
    have h1 : 2 * (g * (q₀ - 1) * v ^ 2) ≤ C₀ := by
      rw [hC0_def]
      calc
        2 * (g * (q₀ - 1) * v ^ 2) = 2 * g * (q₀ - 1) * 1 * v ^ 2 := by ring
        _ ≤ 2 * g * (q₀ - 1) * s * v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_pos)
    omega
  have hGa'_sq : G ^ 2 * a₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
    rw [show G ^ 2 * a₀' ^ 2 = (G * a₀') ^ 2 by ring, hA_eq, ← mul_pow]
    exact Nat.pow_lt_pow_left hA_lt (by decide)
  have hq1_pos : 0 < q₀ - 1 := by omega
  calc
    G ^ 2 * R_joint ^ 2 ≤ G ^ 2 * R_bd ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR_joint_le 2)
    _ = (G ^ 2 * a₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 := by rw [hRbd_def]; ring
    _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hv_pos 2)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_right hGa'_sq (pow_pos hq1_pos 2)
    _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * (g * (q₀ - 1) * v ^ 2) := by ring
    _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ :=
        Nat.mul_lt_mul_of_pos_left hgv2_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_pos
          (pow_pos hq1_pos 3)) (pow_pos hq₀_pos 2)) (pow_pos hR'_pos 4))
    _ < g * q₀ ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ := by
        refine Nat.mul_lt_mul_of_pos_right ?_ hB₀_pos
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
    _ = g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) := by
        rw [hB0_def, show q₀ ^ (2 * e₀ + 6) = q₀ ^ 3 * q₀ ^ 2 * q₀ ^ (2 * e₀ + 1) by
          rw [← pow_add, ← pow_add]; congr 1; omega]; ring

/-- **Percée 3E+ / 1B.2 (Cœur — Sonde C)** : sous `JointRadicalBoundStmt` + `EffectiveABCConjectureStmt K`
à `η = ε = 1 / 44`, pour **tout `k ≥ 2`, tout `e₀ ≥ 3`, tout `g ≥ 1`, tous `e_j ≥ 1`, tout `q₀`**
(sans supposer `q₀ = q_max` !), en posant `M := max (max C (K (1 / 44))) 1` :
**`(radical P.index : ℝ) < M ^ 6`** (hors `Poly(z_3E) = 0` sur `Fin k`). -/
theorem persee_3e_plus_universal_e0_ge_three
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (k : ℕ) (_hk2 : 2 ≤ k) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
        (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        3 ≤ e i₀ →
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        let g : ℕ := eulerGeneratorCofactor P (q i₀)
        let z_3E : Fin k → ℚ := fun i ↦
          if i = i₀ then ((g * (q i₀ - 1) - 1 : ℕ) : ℚ) / ((2 * g * (q i₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℚ)
          else (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))
        MvPolynomial.aeval z_3E Poly ≠ 0 →
        (radical P.index : ℝ) < (max (max C (K (1 / 44))) 1) ^ 6 := by
  classical
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ k (1 / 44) (by norm_num)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q i₀ hα1 hq_inj hq_img he0 hp_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  change 3 ≤ e i₀ at he0
  change P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) at hp_dvd
  set q₀ : ℕ := q i₀
  set e₀ : ℕ := e i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set M : ℝ := max (max C (K (1 / 44))) 1
  have hK_pos : 0 < K (1 / 44) := (hABC (1 / 44) (by norm_num)).1
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 44) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_c P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_c hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  -- Structure du cofacteur `g` et équation `Eq2`
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  -- Produit `R' = ∏_{j ≠ i₀} q j` et `q₀ * R' = radical P.index`
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R' := by
    intro r hr hrg
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrg hg_dvd_d, (index_pos_c P).ne'⟩
    have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
    have hr_ne : r ≠ q₀ := fun heq ↦ hr.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hrg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hr hq₀_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad
  -- Triplet primitif `a₀' + b₀' = c₀'` à l'indice `i₀`
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hB₀_pos : 0 < B₀ := pow_pos hq₀_p.pos (2 * e₀ + 1)
  set G : ℕ := Nat.gcd A₀ B₀
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ ha_ge1
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := by rw [← habc2_eq]; exact dvd_add hG_dvd_A hG_dvd_B
  set a₀' : ℕ := A₀ / G
  set b₀' : ℕ := B₀ / G
  set c₀' : ℕ := C₀ / G
  have hA_eq : G * a₀' = A₀ := Nat.mul_div_cancel' hG_dvd_A
  have hB_eq : G * b₀' = B₀ := Nat.mul_div_cancel' hG_dvd_B
  have hC_eq : G * c₀' = C₀ := Nat.mul_div_cancel' hG_dvd_C
  have ha₀'_pos : 0 < a₀' := Nat.div_pos (Nat.le_of_dvd ha_ge1 hG_dvd_A) hG_pos
  have hb₀'_pos : 0 < b₀' := Nat.div_pos (Nat.le_of_dvd hB₀_pos hG_dvd_B) hG_pos
  have habc'_eq : a₀' + b₀' = c₀' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact habc2_eq)
  have hcop' : Nat.Coprime a₀' b₀' := Nat.coprime_div_gcd_div_gcd hG_pos
  -- Famille sur `Fin k`
  let a : Fin k → ℕ := fun i ↦ if i = i₀ then a₀' else 1
  let b : Fin k → ℕ := fun i ↦ if i = i₀ then b₀' else (q i - 1) * σ 1 ((q i) ^ (2 * e i))
  let c : Fin k → ℕ := fun i ↦ if i = i₀ then c₀' else (q i) ^ (2 * e i + 1)
  have htriplets : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp only [a, b, c, ↓reduceIte]
      exact ⟨ha₀'_pos, hb₀'_pos, habc'_eq, hcop'⟩
    · simp only [a, b, c, hi, ↓reduceIte]
      have hqi2 := (hq_p i).two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_c (hq_p i) (2 * e i)),
        one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
  have hne' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
    have hpt : (fun i ↦ (a i : ℚ) / (c i : ℚ)) =
        fun i ↦ if i = i₀ then ((g * (q i₀ - 1) - 1 : ℕ) : ℚ) / ((2 * g * (q i₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℚ)
          else (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)) := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp only [a, c]
        have hG_q : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
        have hAq : (A₀ : ℚ) = (G : ℚ) * (a₀' : ℚ) := by exact_mod_cast hA_eq.symm
        have hCq : (C₀ : ℚ) = (G : ℚ) * (c₀' : ℚ) := by exact_mod_cast hC_eq.symm
        change (a₀' : ℚ) / (c₀' : ℚ) = (A₀ : ℚ) / (C₀ : ℚ)
        rw [hAq, hCq, mul_div_mul_left _ _ hG_q]
      · simp only [a, c, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Nat.cast_one, Nat.cast_pow]
    rw [hpt]
    exact hne
  -- Borne du radical joint `R_joint ≤ a₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v`
  set R_joint : ℕ := radical (∏ i : Fin k, a i * b i * c i)
  set R_bd : ℕ := a₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v
  have hR_bd_pos : 0 < R_bd :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha₀'_pos (by omega)) hq₀_p.pos) (pow_pos hR'_pos 2)) P.hv_pos
  have hR_joint_le : R_joint ≤ R_bd := by
    set M_rad : ℕ := a₀' * (q₀ - 1) * (∏ j ∈ Finset.univ.erase i₀, (q j - 1)) * (q₀ * R') * P.v
    have hM_rad_pos : 0 < M_rad :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha₀'_pos (by omega))
        (Finset.prod_pos fun j _ ↦ by have := (hq_p j).two_le; omega)) (Nat.mul_pos hq₀_p.pos hR'_pos)) P.hv_pos
    have h1 : R_joint ≤ M_rad := by
      refine radical_le_of_prime_dvd_c hM_rad_pos fun r hr hr_prod ↦ ?_
      obtain ⟨i, -, hr_i⟩ := (prime_dvd_prod_iff_c Finset.univ _ hr).mp hr_prod
      by_cases hi : i = i₀
      · subst hi; simp only [a, b, c, ↓reduceIte] at hr_i
        rcases hr.dvd_mul.mp hr_i with hrab | hrc'
        · rcases hr.dvd_mul.mp hrab with hra' | hrb'
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left hra' _) _) _) _
          · have hrb : r ∣ B₀ := dvd_trans hrb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrb) R') _) _
        · have hrc : r ∣ C₀ := dvd_trans hrc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
          dsimp only [C₀] at hrc
          rcases hr.dvd_mul.mp hrc with hrc1 | hrv2
          · rcases hr.dvd_mul.mp hrc1 with hrc2 | hrs
            · rcases hr.dvd_mul.mp hrc2 with hr2g | hrq1
              · rcases hr.dvd_mul.mp hr2g with hr2 | hrg
                · have h2_q1 : 2 ∣ q₀ - 1 := by have := Nat.odd_iff.mp hq₀_odd; omega
                  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                    (dvd_mul_of_dvd_right (dvd_trans hr2 h2_q1) _) _) _) _
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                    (dvd_mul_of_dvd_right (hrad_g_dvd r hr hrg) q₀) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right hrq1 _) _) _) _
            · have hr_d : r ∈ P.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_left hrs (P.u ^ 2), (index_pos_c P).ne'⟩
              have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrv2) _
      · simp only [a, b, c, hi, ↓reduceIte, one_mul] at hr_i
        rcases hr.dvd_mul.mp hr_i with hrb | hrc
        · rcases hr.dvd_mul.mp hrb with hrq1 | hrσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hrq1 (Finset.dvd_prod_of_mem (fun j ↦ q j - 1)
                (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))) _) _) _
          · have hσ_d := sigma_other_dvd_index_c P hα1 (hq_m i₀) (hq_m i) (fun h ↦ hi (hq_inj h)) hp_dvd
            have hr_d : r ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_d, (index_pos_c P).ne'⟩
            have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
        · have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x)
            (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans (hr.dvd_of_dvd_pow hrc)
              (Nat.dvd_of_mem_primeFactors (hq_d i)), (index_pos_c P).ne'⟩)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
    have hpred_le : ∏ j ∈ Finset.univ.erase i₀, (q j - 1) ≤ R' :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le (q j) 1
    calc
      R_joint ≤ M_rad := h1
      _ ≤ a₀' * (q₀ - 1) * R' * (q₀ * R') * P.v := by
          dsimp only [M_rad]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpred_le))
      _ = R_bd := by dsimp only [R_bd]; ring
  -- Borne carrée `G ^ 2 * R_joint ^ 2 < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6)`
  have hGR_sq : G ^ 2 * R_joint ^ 2 < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) :=
    gr_sq_lt_c hg_pos hq₀_p.pos hq₀_ge3 hR'_pos P.hs_pos P.hv_pos
      rfl rfl rfl rfl h3g_lt habc2_eq hA_eq hR_joint_le
  -- Appliquer `hbound` à `η = 1 / 44` et élever à la puissance `88` (zéro `rpow` ensuite !)
  have hmain := hbound a b c (fun i ↦ (htriplets i).1) (fun i ↦ (htriplets i).2.1)
    (fun i ↦ (htriplets i).2.2.1) (fun i ↦ (htriplets i).2.2.2) hne'
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hP_rest_pos : 0 < P_rest := Finset.prod_pos fun j _ ↦ pow_pos (Nat.cast_pos.mpr (hq_p j).pos) _
  have hc_split : (∏ i : Fin k, (c i : ℝ)) = (c₀' : ℝ) * P_rest := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (c i : ℝ)) (Finset.mem_univ i₀)]
    simp only [c, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    simp only [hne_j, ↓reduceIte, Nat.cast_pow]
  rw [hc_split] at hmain
  have hb_lt_c : (b₀' : ℝ) * P_rest < (c₀' : ℝ) * P_rest :=
    mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : b₀' < c₀')) hP_rest_pos
  have hstep_b : ((b₀' : ℝ) * P_rest) ^ (1 - (1 : ℝ) / 44) < C * (R_joint : ℝ) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow (by positivity) hb_lt_c (by norm_num)) hmain
  have hpow88 := pow_lt_pow_left₀ hstep_b (by positivity) (by decide : 88 ≠ 0)
  have hL88 : (((b₀' : ℝ) * P_rest) ^ (1 - (1 : ℝ) / 44)) ^ 88 = (b₀' : ℝ) ^ 86 * P_rest ^ 86 := by
    rw [← Real.rpow_natCast (_ ^ _) 88, ← Real.rpow_mul (by positivity),
      show (1 - (1 : ℝ) / 44) * ((88 : ℕ) : ℝ) = ((86 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
  rw [hL88, mul_pow] at hpow88
  have hG86_88 : (G : ℝ) ^ 86 ≤ (G : ℝ) ^ 88 := pow_le_pow_right₀ (by exact_mod_cast hG_pos) (by decide)
  have hGR_44 : ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2) ^ 44 <
      ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6)) ^ 44 :=
    pow_lt_pow_left₀ (by exact_mod_cast hGR_sq) (by positivity) (by decide)
  have hEq2_88 : (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 <
      C ^ 88 * (g : ℝ) ^ 44 * (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) := by
    have hG_b : (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) = (G : ℝ) ^ 86 * (b₀' : ℝ) ^ 86 := by
      have hnat : q₀ ^ (86 * (2 * e₀ + 1)) = G ^ 86 * b₀' ^ 86 := by
        rw [← mul_pow, hB_eq]; dsimp only [B₀]; rw [← pow_mul, mul_comm]
      exact_mod_cast hnat
    have hmul := mul_lt_mul_of_pos_left hpow88 (by positivity : (0 : ℝ) < (G : ℝ) ^ 88)
    calc
      (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86
          = (G : ℝ) ^ 86 * ((b₀' : ℝ) ^ 86 * P_rest ^ 86) := by rw [hG_b]; ring
      _ ≤ (G : ℝ) ^ 88 * ((b₀' : ℝ) ^ 86 * P_rest ^ 86) :=
          mul_le_mul_of_nonneg_right hG86_88 (by positivity)
      _ < (G : ℝ) ^ 88 * (C ^ 88 * (R_joint : ℝ) ^ 88) := hmul
      _ = C ^ 88 * ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2) ^ 44 := by ring
      _ < C ^ 88 * ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6)) ^ 44 :=
          mul_lt_mul_of_pos_left hGR_44 (by positivity)
      _ = C ^ 88 * (g : ℝ) ^ 44 * (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  -- Combiner avec `Eq1` (`eq1_pow44_c`) :
  have hEq1 := eq1_pow44_c K hABC P hq₀_p hq₀_ge3 hg_pos hR'_pos hσ_eq_gp hrad_g_dvd
  have hcomb : (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 <
      M ^ 132 * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
    have hC88K44 : C ^ 88 * K (1 / 44) ^ 44 ≤ M ^ 132 := by
      calc
        C ^ 88 * K (1 / 44) ^ 44 ≤ M ^ 88 * M ^ 44 :=
          mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM 88) (pow_le_pow_left₀ hK_pos.le hKM 44)
            (by positivity) (by positivity)
        _ = M ^ 132 := by rw [← pow_add]
    calc
      (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86
          < C ^ 88 * (g : ℝ) ^ 44 * (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) := hEq2_88
      _ < C ^ 88 * (K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46)) *
            (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hEq1 (by positivity)) (by positivity)) (by positivity)
      _ = (C ^ 88 * K (1 / 44) ^ 44) * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
          have hR_exp : (R' : ℝ) ^ 45 * (R' : ℝ) ^ 176 = (R' : ℝ) ^ 221 := by rw [← pow_add]
          have hq_exp : (q₀ : ℝ) ^ (2 * e₀ + 46) * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) = (q₀ : ℝ) ^ (90 * e₀ + 310) := by
            rw [← pow_add, show (2 * e₀ + 46) + 44 * (2 * e₀ + 6) = 90 * e₀ + 310 by ring]
          calc
            C ^ 88 * (K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46)) *
                (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6))
                = (C ^ 88 * K (1 / 44) ^ 44) * ((R' : ℝ) ^ 45 * (R' : ℝ) ^ 176) *
                    ((q₀ : ℝ) ^ (2 * e₀ + 46) * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6))) := by ring
            _ = (C ^ 88 * K (1 / 44) ^ 44) * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
                rw [hR_exp, hq_exp]
      _ ≤ M ^ 132 * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC88K44 (by positivity)) (by positivity)
  -- Minorations : `22 + (90 e₀ + 310) ≤ 86 (2 e₀ + 1)` (car `e₀ ≥ 3`) et `22 + 221 = 243 ≤ 86 (2 e_j + 1)` (car `e_j ≥ 1`) !
  have hq0_low : (q₀ : ℝ) ^ 22 * (q₀ : ℝ) ^ (90 * e₀ + 310) ≤ (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast hq₀_p.one_le) (by omega)
  have hR'_low : (R' : ℝ) ^ 22 * (R' : ℝ) ^ 221 ≤ P_rest ^ 86 := by
    rw [← pow_add]
    dsimp only [R', P_rest]
    push_cast
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (hq_p j).one_le) (by have := he_pos j; omega)
  have hrad22 : (radical P.index : ℝ) ^ 22 < (M ^ 6) ^ 22 := by
    have hL : (radical P.index : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) ≤
        (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 := by
      have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
      rw [hrad_r, mul_pow]
      calc
        (q₀ : ℝ) ^ 22 * (R' : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310))
            = ((q₀ : ℝ) ^ 22 * (q₀ : ℝ) ^ (90 * e₀ + 310)) * ((R' : ℝ) ^ 22 * (R' : ℝ) ^ 221) := by ring
        _ ≤ (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 :=
            mul_le_mul hq0_low hR'_low (by positivity) (by positivity)
    have hlt : (radical P.index : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) <
        (M ^ 6) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) := by
      have hM_eq : (M ^ 6) ^ 22 = M ^ 132 := by ring
      rw [hM_eq]
      exact lt_of_le_of_lt hL (by simpa only [mul_assoc] using hcomb)
    have hpos_f : (0 : ℝ) < (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
      have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      positivity
    exact lt_of_mul_lt_mul_right hlt hpos_f.le
  exact lt_of_pow_lt_pow_left₀ 22 (by positivity) hrad22

end

#print axioms persee_3e_plus_universal_e0_ge_three
"""


SONDE_D = r"""module

public import Assumptions.Helpers
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Assumptions

public section

/-- **Fermeture pure `ℕ` (zéro `ℝ`) — Branche 1 (`q₂ = Φ₃(q₁)`) de `e₀ = 3, e₂ = 2, e₁ = 1, b = 1, 1 < g_unram`** :
- si `1 ≤ c`, alors `q₁ ∣ 5 ⇒ q₁ = 5, q₂ = 31`, aucun n'est `≡ 1 [MOD 7]` ;
- si `c = 0`, alors `q₀ ≡ 1 [MOD q₂] ⇒ q₂ ≥ 13 ∤ σ(q₀⁶)` et `q₀ ≡ 5 [MOD q₁] ⇒ q₁ ∣ σ(5⁶) = 19531` (premier!),
  d'où `q₁ = 19531` et `3 ∣ q₂ = 19531² + 19531 + 1 = 381479493`, contredisant `q₂.Prime` ! -/
theorem e0_three_e2_two_e1_one_b1_phi3_impossible
    {q₁ q₂ q₀ c : ℕ}
    (hq₁ : q₁.Prime) (hq₁_odd : Odd q₁)
    (hq₂ : q₂.Prime) (_hq₀ : q₀.Prime)
    (hq₂_eq : q₂ = q₁ ^ 2 + q₁ + 1)
    (hσ₂ : q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 = q₁ ^ c * q₀)
    (hunram : (q₁ % 7 = 1 ∧ q₁ ∣ q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) ∨
              (q₂ % 7 = 1 ∧ q₂ ∣ q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)) :
    False := by
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have hq₂_mod : q₂ ≡ 1 [MOD q₁] := by
    rw [hq₂_eq, show q₁ ^ 2 + q₁ + 1 = q₁ * (q₁ + 1) + 1 by ring]
    exact Nat.modEq_iff_dvd.mpr ⟨-((q₁ + 1 : ℤ)), by push_cast; ring⟩
  have hσ₂_mod : q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 ≡ 5 [MOD q₁] := by
    have h4 : q₂ ^ 4 ≡ 1 ^ 4 [MOD q₁] := hq₂_mod.pow 4
    have h3 : q₂ ^ 3 ≡ 1 ^ 3 [MOD q₁] := hq₂_mod.pow 3
    have h2 : q₂ ^ 2 ≡ 1 ^ 2 [MOD q₁] := hq₂_mod.pow 2
    have hsum := (((h4.add h3).add h2).add hq₂_mod).add_right 1
    exact hsum.trans (by rw [show 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 = 5 by decide])
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · -- Cas `c = 0` : `q₀ = q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1`
    have hq₀_eq : q₀ = q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 := by
      simpa only [pow_zero, one_mul] using hσ₂.symm
    have hq₀_mod_q₂ : q₀ ≡ 1 [MOD q₂] := by
      rw [hq₀_eq, show q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 = q₂ * (q₂ ^ 3 + q₂ ^ 2 + q₂ + 1) + 1 by ring]
      exact Nat.modEq_iff_dvd.mpr ⟨-((q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 : ℤ)), by push_cast; ring⟩
    have hσ₀_mod_q₂ : q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≡ 7 [MOD q₂] := by
      have h6 := hq₀_mod_q₂.pow 6
      have h5 := hq₀_mod_q₂.pow 5
      have h4 := hq₀_mod_q₂.pow 4
      have h3 := hq₀_mod_q₂.pow 3
      have h2 := hq₀_mod_q₂.pow 2
      have hsum := (((((h6.add h5).add h4).add h3).add h2).add hq₀_mod_q₂).add_right 1
      exact hsum.trans (by rw [show 1 ^ 6 + 1 ^ 5 + 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 = 7 by decide])
    rcases hunram with ⟨_, hq₁_dvd⟩ | ⟨_, hq₂_dvd⟩
    · have hq₀_mod_q₁ : q₀ ≡ 5 [MOD q₁] := hq₀_eq ▸ hσ₂_mod
      have hσ₀_mod_q₁ : q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≡ 19531 [MOD q₁] := by
        have h6 := hq₀_mod_q₁.pow 6
        have h5 := hq₀_mod_q₁.pow 5
        have h4 := hq₀_mod_q₁.pow 4
        have h3 := hq₀_mod_q₁.pow 3
        have h2 := hq₀_mod_q₁.pow 2
        have hsum := (((((h6.add h5).add h4).add h3).add h2).add hq₀_mod_q₁).add_right 1
        simpa only [show 5 ^ 6 + 5 ^ 5 + 5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1 = 19531 by decide] using hsum
      have hq₁_dvd_19531 : q₁ ∣ 19531 :=
        Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hσ₀_mod_q₁]; exact Nat.dvd_iff_mod_eq_zero.mp hq₁_dvd)
      have h19531_prime : Nat.Prime 19531 := by norm_num
      have hq₁_eq : q₁ = 19531 := (h19531_prime.eq_one_or_self_of_dvd q₁ hq₁_dvd_19531).resolve_left hq₁.ne_one
      have hq₂_val : q₂ = 381479493 := by rw [hq₂_eq, hq₁_eq]; decide
      have hnot_p : ¬ Nat.Prime 381479493 := by
        intro hp
        have h3_dvd : 3 ∣ 381479493 := by decide
        have := (hp.eq_one_or_self_of_dvd 3 h3_dvd).resolve_left (by decide)
        omega
      exact hnot_p (hq₂_val ▸ hq₂)
    · have hq₂_dvd_7 : q₂ ∣ 7 :=
        Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hσ₀_mod_q₂]; exact Nat.dvd_iff_mod_eq_zero.mp hq₂_dvd)
      have hq₂_le7 : q₂ ≤ 7 := Nat.le_of_dvd (by decide) hq₂_dvd_7
      have hq₂_ge13 : 13 ≤ q₂ := by nlinarith
      omega
  · -- Cas `1 ≤ c` : `q₁ ∣ 5 ⇒ q₁ = 5, q₂ = 31` (aucun ≡ 1 mod 7)
    have hq₁_dvd_σ₂ : q₁ ∣ q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 := by
      rw [hσ₂]; exact dvd_mul_of_dvd_left (dvd_pow_self q₁ hc_pos.ne') q₀
    have hq₁_dvd_5 : q₁ ∣ 5 :=
      Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hσ₂_mod]; exact Nat.dvd_iff_mod_eq_zero.mp hq₁_dvd_σ₂)
    have h5_prime : Nat.Prime 5 := by decide
    have hq₁_eq5 : q₁ = 5 := (h5_prime.eq_one_or_self_of_dvd q₁ hq₁_dvd_5).resolve_left hq₁.ne_one
    have hq₂_eq31 : q₂ = 31 := by rw [hq₂_eq, hq₁_eq5]; decide
    rcases hunram with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega

/-- **Filtre anti-*spoof* pur `ℕ` (Percées 3D & 3E+)** : certifie sur `descartesSpoof`
(`198585576189 = 22021 * 3003 ^ 2`, `22021 = 19 ^ 2 * 61`, `3003 = 3 * 7 * 11 * 13`)
qu'il viole simultanément les hypothèses de Percée 3D (`p` composite, `S_p = ∅`) et de Percée 3E+
(tous les exposants `e_q = 1 < 3`), ainsi que le spoof synthétique `p = 21` à `α = 5`. -/
theorem descartesSpoof_3D_3Ep_filter :
    (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ q ^ 2 + q + 1)) ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), (3003 : ℕ).factorization q = 1) ∧
    (¬ Nat.Prime 21 ∧ 1 + 20 * 7137312 ≠ 21 ^ 6) := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, by decide⟩
  · intro hp
    have h19 : 19 ∣ 22021 := by decide
    have := (hp.eq_one_or_self_of_dvd 19 h19).resolve_left (by decide)
    omega
  · intro q hq
    have h3003 : (3003 : ℕ) = 3 * 7 * 11 * 13 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · have h1 : (3 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((3 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 3 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 3) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    · have h1 : (7 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((7 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 7 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 7) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    · have h1 : (11 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((11 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 11 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 11) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    · have h1 : (13 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((13 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 13 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 13) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
  · intro hp
    have h3 : 3 ∣ 21 := by decide
    have := (hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)
    omega

end

#print axioms e0_three_e2_two_e1_one_b1_phi3_impossible
#print axioms descartesSpoof_3D_3Ep_filter
"""


def main() -> None:
    t0 = time.monotonic()
    probes = [
        ("Sonde A — Percée 3D cœur (JRB η=1/6, Fin (r+1))", SONDE_A),
        ("Sonde B — Candidat A cœur (EffectiveABC ε=1/24, 0 Poly=0)", SONDE_B),
        ("Sonde C — Percée 3E+/1B.2 cœur (JRB+ABC η=ε=1/44, Fin k)", SONDE_C),
        ("Sonde D — Pur ℕ (e₂=2 b=1 e₁=1 Φ₃ + anti-spoof 3D/3E+)", SONDE_D),
    ]
    results = []
    for name, code in probes:
        ok, dt, _, _, ax = run_lean_probe(name, code, timeout_s=90)
        results.append((name, ok, dt, ax))

    print("\n" + "=" * 90)
    print(f"RÉSUMÉ 4 SONDES LEAN v4.37.0 (-DwarningAsError=true, lecture seule) — total : {time.monotonic() - t0:.2f}s")
    for name, ok, dt, ax in results:
        print(f"  [{'OK' if ok else 'KO'}] {name:58s} ({dt:.2f}s)")
        for a in ax:
            print(f"       {a}")
    print("=" * 90)
    sys.exit(0 if all(ok for _, ok, _, _ in results) else 1)


if __name__ == "__main__":
    main()
