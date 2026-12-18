#!/usr/bin/env python3
"""
Sprint 34 Track B — Read-only Lean 4.37.0 probes (Probes 3 & 4: Preimage ABC param,
Nagell-Ljunggren k, Volet A tightening for ResLockBNot3 / ResLockBAlphaGe17 / ResLockBAlpha5,
p % 3 = 2 (4/5 <= |S_p|), Volet B JRB upgrade, AssemblyStatusV7 bridge & Anti-Spoof)
via `lake env lean --stdin -DwarningAsError=true`.
Strictly read-only: NEVER modifies any .lean file, NEVER runs `lake build`.
"""
import subprocess
import sys
import time

def run_probe(name: str, code: str) -> bool:
    t0 = time.time()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=code,
        text=True,
        capture_output=True,
        timeout=240,
    )
    dt = time.time() - t0
    ok = (proc.returncode == 0)
    print(f"[{name}] exit={proc.returncode} ({dt:.2f}s) {'PASS' if ok else 'FAIL'}")
    if not ok:
        print("--- STDOUT ---")
        print(proc.stdout[-4000:])
        print("--- STDERR ---")
        print(proc.stderr[-4000:])
    return ok

PROBE_3 = r"""
module

public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockCEoThreeFourTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

namespace Probe3

private theorem m_pos_p3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_pp_pos_p3 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem radical_dvd_of_prime_dvd_p3 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
          Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
          have hne : M.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
          exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact dvd_trans hdvd hself

private theorem rpow_one_add_inv_pow_p3 {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    (x ^ (1 + (1 : ℝ) / (N : ℝ))) ^ N = x ^ (N + 1) := by
  have hNne : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast (x ^ _) N, ← Real.rpow_mul hx]
  have hexp : (1 + (1 : ℝ) / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hexp, Real.rpow_natCast]

private theorem sigma_prime_pow_dvd_sigma_m_sq_p3 {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hσ_eq : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [← hσ_eq]
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_p3 P).ne'
  have hprod : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  exact Finset.dvd_prod_of_mem _ hq

/-- Bloc 2 Thm 5: Universal parametric Preimage ABC `(B1)+(B2)` for ALL `5 <= alpha` and ALL `1 <= N`. -/
theorem alpha_ge_five_preimage_eq1_abc_param
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q a : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α)
    (hq : q ∈ P.m.primeFactors) (ha1 : 1 ≤ a)
    (ha_dvd : P.p ^ a ∣ σ 1 (q ^ (2 * P.m.factorization q)))
    (N : ℕ) (hN : 1 ≤ N) :
    let e := P.m.factorization q
    (P.p : ℝ) ^ ((a - 1) * ((3 * N + 1) * e - N - 2)) <
      K (1 / (N : ℝ)) ^ (3 * N * e) * (P.p : ℝ) ^ ((P.α + 1) * (N + 2 * e + 2)) := by
  intro e
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : 2 ≤ q := hq_p.two_le
  have he_pos : 1 ≤ e :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_p3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := sigma_pp_pos_p3 hq_p (2 * e)
  obtain ⟨D, hD_eq⟩ := ha_dvd
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [mul_zero] at hD_eq; exact (hσ_pos.ne' hD_eq).elim
    · exact hD
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_p.pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / (N : ℝ)) hε
  have heq : 1 + (q - 1) * (P.p ^ a * D) = q ^ (2 * e + 1) := by
    rw [← hD_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq_p (2 * e)
  have hb_pos : 0 < (q - 1) * (P.p ^ a * D) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos P.hp_prime.pos a) hD_pos)
  have habc := hbound 1 ((q - 1) * (P.p ^ a * D)) (q ^ (2 * e + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((q - 1) * (P.p ^ a * D)) * q ^ (2 * e + 1))
  have hR_le_1 : R ≤ (q - 1) * P.p * D * q := by
    have hMpos : 0 < (q - 1) * P.p * D * q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hD_pos) hq_p.pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_p3 hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) D) q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) D) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrD ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  set M' : ℕ := P.m / q ^ e
  have hqe_dvd_m : q ^ e ∣ P.m := Nat.ordProj_dvd P.m q
  have hm_split : q ^ e * M' = P.m := Nat.mul_div_cancel' hqe_dvd_m
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd (m_pos_p3 P) hqe_dvd_m) (pow_pos hq_p.pos e)
  have hR_le_2 : R ≤ (q - 1) * P.p * M' * q := by
    have hMpos : 0 < (q - 1) * P.p * M' * q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hM'_pos) hq_p.pos
    refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_p3 hMpos fun r hr hr_d ↦ ?_)
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrpD
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 P.p) M') q
      · rcases hr.dvd_mul.mp hrpD with hrp | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
        · have hr_σ : r ∣ σ 1 (q ^ (2 * e)) := by rw [hD_eq]; exact dvd_mul_of_dvd_right hrD _
          rcases hr.dvd_mul.mp (dvd_trans hr_σ (sigma_prime_pow_dvd_sigma_m_sq_p3 P hq)) with hrp | hrd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrp) (q - 1)) M') q
          · have hd_m2 : P.index ∣ P.m ^ 2 :=
              ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            have hr_m : r ∣ P.m := hr.dvd_of_dvd_pow (dvd_trans hrd hd_m2)
            have hr_ne_q : r ≠ q := fun heq_rq ↦ by
              have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * e)
              exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (heq_rq ▸ dvd_rfl) hr_σ)
            have hr_M' : r ∣ M' :=
              (((Nat.coprime_primes hr hq_p).mpr hr_ne_q).pow_right e).dvd_of_dvd_mul_left (hm_split.symm ▸ hr_m)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_M' ((q - 1) * P.p)) q
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  have habcN : (q : ℝ) ^ (N * (2 * e + 1)) < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
    have h1 : (q : ℝ) ^ (2 * e + 1) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + (1 : ℝ) / (N : ℝ)) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : N ≠ 0)
    rw [← pow_mul, mul_comm (2 * e + 1) N, mul_pow, rpow_one_add_inv_pow_p3 (Nat.cast_nonneg R) hN] at hpow
    exact hpow
  -- (B1): p^((N+1)*(a-1)) < K^N * q^(N + 2e + 2)
  have hB1 : (P.p : ℝ) ^ ((N + 1) * (a - 1)) < K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 2 * e + 2) := by
    have hpR_nat : P.p ^ (a - 1) * R < q ^ (2 * e + 2) := by
      have hpa_eq : P.p ^ (a - 1) * P.p = P.p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha1]
      have hsub_lt : (q - 1) * (P.p ^ a * D) < q ^ (2 * e + 1) := by omega
      calc
        P.p ^ (a - 1) * R ≤ P.p ^ (a - 1) * ((q - 1) * P.p * D * q) := Nat.mul_le_mul_left _ hR_le_1
        _ = (q - 1) * ((P.p ^ (a - 1) * P.p) * D) * q := by ring
        _ = (q - 1) * (P.p ^ a * D) * q := by rw [hpa_eq]
        _ < q ^ (2 * e + 1) * q := Nat.mul_lt_mul_of_pos_right hsub_lt hq_p.pos
        _ = q ^ (2 * e + 2) := by rw [← pow_succ]
    have hpR_r : ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ (N + 1) < ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) :=
      pow_lt_pow_left₀ (by exact_mod_cast hpR_nat) (by positivity) (by omega)
    have hcomb : ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) <
        K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) := by
      calc
        ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1))
            < ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
              mul_lt_mul_of_pos_left habcN (by positivity)
        _ = K (1 / (N : ℝ)) ^ N * ((P.p : ℝ) ^ (a - 1) * (R : ℝ)) ^ (N + 1) := by rw [mul_pow]; ring
        _ < K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left hpR_r (by positivity)
    have hL : ((P.p : ℝ) ^ (a - 1)) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) =
        (P.p : ℝ) ^ ((N + 1) * (a - 1)) * (q : ℝ) ^ (N * (2 * e + 1)) := by
      rw [← pow_mul, mul_comm (a - 1) (N + 1)]
    have hR : K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ (2 * e + 2)) ^ (N + 1) =
        (K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ (N + 2 * e + 2)) * (q : ℝ) ^ (N * (2 * e + 1)) := by
      rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- (B2): q^((3N+1)e - N - 2) < K^N * p^((N+1)*(α+1))
  have hB2 : (q : ℝ) ^ ((3 * N + 1) * e - N - 2) <
      K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((N + 1) * (P.α + 1)) := by
    have hqR_nat : q ^ e * R < q ^ 2 * P.p ^ (P.α + 1) := by
      have hq1_lt : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq_p.pos
      calc
        q ^ e * R ≤ q ^ e * ((q - 1) * P.p * M' * q) := Nat.mul_le_mul_left _ hR_le_2
        _ = ((q - 1) * q) * (P.p * (q ^ e * M')) := by ring
        _ = ((q - 1) * q) * (P.p * P.m) := by rw [hm_split]
        _ < q ^ 2 * (P.p * P.p ^ P.α) :=
            Nat.mul_lt_mul_of_lt_of_lt hq1_lt (Nat.mul_lt_mul_of_pos_left hm_lt P.hp_prime.pos)
        _ = q ^ 2 * P.p ^ (P.α + 1) := by rw [pow_succ' P.p P.α]
    have hqR_r : ((q : ℝ) ^ e * (R : ℝ)) ^ (N + 1) < ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) :=
      pow_lt_pow_left₀ (by exact_mod_cast hqR_nat) (by positivity) (by omega)
    have hcomb : ((q : ℝ) ^ e) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) <
        K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) := by
      calc
        ((q : ℝ) ^ e) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1))
            < ((q : ℝ) ^ e) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
              mul_lt_mul_of_pos_left habcN (by positivity)
        _ = K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ e * (R : ℝ)) ^ (N + 1) := by rw [mul_pow]; ring
        _ < K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left hqR_r (by positivity)
    have hexp_ge : 2 * N + 2 ≤ e * (N + 1) + N * (2 * e + 1) := by
      have h1 : 1 * (N + 1) ≤ e * (N + 1) := Nat.mul_le_mul_right _ he_pos
      have h2 : N * 3 ≤ N * (2 * e + 1) := Nat.mul_le_mul_left N (by omega)
      omega
    have hL : ((q : ℝ) ^ e) ^ (N + 1) * (q : ℝ) ^ (N * (2 * e + 1)) =
        (q : ℝ) ^ ((3 * N + 1) * e - N - 2) * (q : ℝ) ^ (2 * (N + 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
      have h1 : e * (N + 1) + N * (2 * e + 1) = (3 * N + 1) * e + N := by ring
      have h2 : N + 2 ≤ (3 * N + 1) * e := by
        have : (3 * N + 1) * 1 ≤ (3 * N + 1) * e := Nat.mul_le_mul_left _ he_pos
        omega
      omega
    have hR : K (1 / (N : ℝ)) ^ N * ((q : ℝ) ^ 2 * (P.p : ℝ) ^ (P.α + 1)) ^ (N + 1) =
        (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((N + 1) * (P.α + 1))) * (q : ℝ) ^ (2 * (N + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (P.α + 1) (N + 1)]; ring
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  set A : ℕ := (3 * N + 1) * e - N - 2
  set B : ℕ := N + 2 * e + 2
  have hA_pos : 0 < A := by
    have : (3 * N + 1) * 1 ≤ (3 * N + 1) * e := Nat.mul_le_mul_left _ he_pos
    omega
  have hB_pos : 0 < B := by omega
  have hAB_sum : A + B = 3 * (N + 1) * e := by
    have hsub : N + 2 ≤ (3 * N + 1) * e := by
      have : (3 * N + 1) * 1 ≤ (3 * N + 1) * e := Nat.mul_le_mul_left _ he_pos
      omega
    dsimp only [A, B]
    have h1 : (3 * N + 1) * e - N - 2 = (3 * N + 1) * e - (N + 2) := Nat.sub_sub _ _ _
    rw [h1]
    zify [hsub]
    ring
  have hB1_pow := pow_lt_pow_left₀ hB1 (by positivity) hA_pos.ne'
  have hB2_pow := pow_lt_pow_left₀ hB2 (by positivity) hB_pos.ne'
  have hprod := mul_lt_mul'' hB1_pow hB2_pow (by positivity) (by positivity)
  have hL_p : ((P.p : ℝ) ^ ((N + 1) * (a - 1))) ^ A * ((q : ℝ) ^ A) ^ B =
      ((P.p : ℝ) ^ ((a - 1) * A)) ^ (N + 1) * (q : ℝ) ^ (A * B) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 2; ring
  have hR_p : (K (1 / (N : ℝ)) ^ N * (q : ℝ) ^ B) ^ A *
      (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ ((N + 1) * (P.α + 1))) ^ B =
      (K (1 / (N : ℝ)) ^ (3 * N * e) * (P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) * (q : ℝ) ^ (A * B) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hK_exp : K (1 / (N : ℝ)) ^ (N * A) * K (1 / (N : ℝ)) ^ (N * B) =
        (K (1 / (N : ℝ)) ^ (3 * N * e)) ^ (N + 1) := by
      rw [← pow_add, ← pow_mul]; congr 1
      calc N * A + N * B = N * (A + B) := by ring
        _ = N * (3 * (N + 1) * e) := by rw [hAB_sum]
        _ = 3 * N * e * (N + 1) := by ring
    have hp_exp : (P.p : ℝ) ^ ((N + 1) * (P.α + 1) * B) =
        ((P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) := by rw [← pow_mul]; congr 1; ring
    have hq_exp : (q : ℝ) ^ (B * A) = (q : ℝ) ^ (A * B) := by rw [mul_comm]
    calc
      K (1 / (N : ℝ)) ^ (N * A) * (q : ℝ) ^ (B * A) *
          (K (1 / (N : ℝ)) ^ (N * B) * (P.p : ℝ) ^ ((N + 1) * (P.α + 1) * B))
          = (K (1 / (N : ℝ)) ^ (N * A) * K (1 / (N : ℝ)) ^ (N * B)) *
              (P.p : ℝ) ^ ((N + 1) * (P.α + 1) * B) * (q : ℝ) ^ (B * A) := by ring
      _ = (K (1 / (N : ℝ)) ^ (3 * N * e)) ^ (N + 1) *
            ((P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) * (q : ℝ) ^ (A * B) := by
              rw [hK_exp, hp_exp, hq_exp]
      _ = (K (1 / (N : ℝ)) ^ (3 * N * e) * (P.p : ℝ) ^ ((P.α + 1) * B)) ^ (N + 1) *
            (q : ℝ) ^ (A * B) := by rw [mul_pow]
  rw [hL_p, hR_p] at hprod
  have hpow_lt := lt_of_mul_lt_mul_right hprod (by positivity)
  exact lt_of_pow_lt_pow_left₀ (N + 1) (by positivity) hpow_lt

/-- Bloc 2 Thm 7: Nagell-Ljunggren ABC for `q^2 + q + 1 = P.p ^ k` (`k >= 3`). -/
theorem alpha_ge_five_nagell_ljunggren_k_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (heq_nl : q ^ 2 + q + 1 = P.p ^ ((P.α + 1) / 2)) :
    let k := (P.α + 1) / 2
    (P.p : ℝ) ^ (11 * k - 25) < 2 ^ 11 * K (1 / 24) ^ 24 ∧
    (P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144) := by
  intro k
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hK_gt7 : (7 : ℝ) < K (1 / 24) := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  have hK_gt1 : (1 : ℝ) < K (1 / 24) := by linarith
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 24) (by norm_num)
  have htri : 1 + (q - 1) * P.p ^ k = q ^ 3 := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq 2
    have hσ2 : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_prime_pow hq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    rwa [hσ2, heq_nl] at h1
  have habc := hbound 1 ((q - 1) * P.p ^ k) (q ^ 3)
    Nat.zero_lt_one (Nat.mul_pos (by omega) (pow_pos P.hp_prime.pos k)) htri (Nat.coprime_one_left _)
  set R : ℕ := radical (1 * ((q - 1) * P.p ^ k) * q ^ 3)
  have hR_lt : R < q ^ 2 * P.p := by
    have hMpos : 0 < (q - 1) * P.p * q := Nat.mul_pos (Nat.mul_pos (by omega) P.hp_prime.pos) hq.pos
    have hR_le : R ≤ (q - 1) * P.p * q := by
      refine Nat.le_of_dvd hMpos (radical_dvd_of_prime_dvd_p3 hMpos fun r hr hr_d ↦ ?_)
      rw [one_mul] at hr_d
      rcases hr.dvd_mul.mp hr_d with hrb | hrq
      · rcases hr.dvd_mul.mp hrb with hrq1 | hrpk
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrq1 P.p) q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrpk) (q - 1)) q
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
    have hq1 : (q - 1) * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos
    calc R ≤ (q - 1) * P.p * q := hR_le
      _ = ((q - 1) * q) * P.p := by ring
      _ < q ^ 2 * P.p := Nat.mul_lt_mul_of_pos_right hq1 P.hp_prime.pos
  have habc24 : (q : ℝ) ^ 72 < K (1 / 24) ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ 25 := by
    have h1 : (q : ℝ) ^ 3 < K (1 / 24) * (R : ℝ) ^ (1 + (1 : ℝ) / 24) := by
      simpa only [Nat.cast_pow] using habc
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
    have hR25 : ((R : ℝ) ^ (1 + (1 : ℝ) / 24)) ^ 24 = (R : ℝ) ^ 25 := by
      have := rpow_one_add_inv_pow_p3 (Nat.cast_nonneg R) (by decide : 1 ≤ 24)
      simpa only [Nat.cast_ofNat] using this
    rw [← pow_mul, mul_pow, hR25] at hpow
    have hR_lt_r : (R : ℝ) ^ 25 < ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ 25 :=
      pow_lt_pow_left₀ (by exact_mod_cast hR_lt) (by positivity) (by decide)
    exact lt_trans hpow (mul_lt_mul_of_pos_left hR_lt_r (by positivity))
  have hq22 : (q : ℝ) ^ 22 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ 25 := by
    have hL : (q : ℝ) ^ 72 = (q : ℝ) ^ 22 * (q : ℝ) ^ 50 := by rw [← pow_add]
    have hR : K (1 / 24) ^ 24 * ((q : ℝ) ^ 2 * (P.p : ℝ)) ^ 25 =
        (K (1 / 24) ^ 24 * (P.p : ℝ) ^ 25) * (q : ℝ) ^ 50 := by rw [mul_pow, ← pow_mul]; ring
    rw [hL, hR] at habc24
    exact lt_of_mul_lt_mul_right habc24 (by positivity)
  have hpk_lt : (P.p : ℝ) ^ k < 2 * (q : ℝ) ^ 2 := by
    have : P.p ^ k < 2 * q ^ 2 := by rw [← heq_nl]; nlinarith
    exact_mod_cast this
  have hq22k := pow_lt_pow_left₀ hq22 (by positivity) (by omega : k ≠ 0)
  have hpk25 : ((P.p : ℝ) ^ 25) ^ k < (2 * (q : ℝ) ^ 2) ^ 25 := by
    rw [← pow_mul, mul_comm 25 k, pow_mul]
    exact pow_lt_pow_left₀ hpk_lt (by positivity) (by decide)
  have hq_bd : (q : ℝ) ^ (22 * k - 50) < 2 ^ 25 * K (1 / 24) ^ (24 * k) := by
    rw [← pow_mul, mul_pow, ← pow_mul] at hq22k
    have h1 : (q : ℝ) ^ (22 * k) < K (1 / 24) ^ (24 * k) * (2 * (q : ℝ) ^ 2) ^ 25 :=
      lt_trans hq22k (mul_lt_mul_of_pos_left hpk25 (by positivity))
    have hL : (q : ℝ) ^ (22 * k) = (q : ℝ) ^ (22 * k - 50) * (q : ℝ) ^ 50 := by
      rw [← pow_add]; congr 1; omega
    have hR : K (1 / 24) ^ (24 * k) * (2 * (q : ℝ) ^ 2) ^ 25 =
        (2 ^ 25 * K (1 / 24) ^ (24 * k)) * (q : ℝ) ^ 50 := by rw [mul_pow, ← pow_mul]; ring
    rw [hL, hR] at h1
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hpk_pow : ((P.p : ℝ) ^ (11 * k - 25)) ^ k < (2 ^ 11 * K (1 / 24) ^ 24) ^ k := by
    have he1 : 2 * (11 * k - 25) = 22 * k - 50 := by omega
    have hpk1 := pow_lt_pow_left₀ hpk_lt (by positivity) (by omega : 11 * k - 25 ≠ 0)
    rw [← pow_mul, mul_comm k (11 * k - 25), mul_pow, ← pow_mul, he1] at hpk1
    have h2 : ((P.p : ℝ) ^ (11 * k - 25)) ^ k < 2 ^ (11 * k - 25) * (2 ^ 25 * K (1 / 24) ^ (24 * k)) :=
      lt_trans (by simpa only [← pow_mul] using hpk1) (mul_lt_mul_of_pos_left hq_bd (by positivity))
    have hR : 2 ^ (11 * k - 25) * (2 ^ 25 * K (1 / 24) ^ (24 * k)) =
        (2 ^ 11 * K (1 / 24) ^ 24) ^ k := by
      rw [← mul_assoc, ← pow_add, show 11 * k - 25 + 25 = 11 * k by omega, mul_pow, ← pow_mul, ← pow_mul]
    rwa [hR] at h2
  have hmain : (P.p : ℝ) ^ (11 * k - 25) < 2 ^ 11 * K (1 / 24) ^ 24 :=
    lt_of_pow_lt_pow_left₀ k (by positivity) hpk_pow
  refine ⟨hmain, fun hm_lt ↦ ?_⟩
  have hn_lt_p3a : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    have hn_nat : n < P.p ^ (3 * P.α) := by
      have hm2 : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 := Nat.mul_lt_mul_of_pos_left hm2 (pow_pos P.hp_prime.pos P.α)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hn_nat
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  rcases (by have := P.hα4; dsimp only [k] at hk_eq ⊢; omega : k = 3 ∨ 5 ≤ k) with hk3_eq | hk5
  · have hα5_eq : P.α = 5 := by omega
    rw [hk3_eq, show 11 * 3 - 25 = 8 by decide] at hmain
    have hsq := pow_lt_pow_left₀ hmain (by positivity) (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hsq
    have hle1 : (P.p : ℝ) ^ (3 * P.α) ≤ (P.p : ℝ) ^ (8 * 2) :=
      pow_le_pow_right₀ hp1_r (by omega)
    have hle2 : (2 : ℝ) ^ (11 * 2) * K (1 / 24) ^ (24 * 2) ≤ 3 ^ 75 * K (1 / 24) ^ 144 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hK_gt1.le (by decide)) (by positivity) (by positivity)
    exact lt_of_lt_of_le (lt_of_lt_of_le hn_lt_p3a hle1) (le_trans hsq.le hle2)
  · have hle1 : (P.p : ℝ) ^ (3 * P.α) ≤ (P.p : ℝ) ^ (11 * k - 25) :=
      pow_le_pow_right₀ hp1_r (by dsimp only [k] at hk_eq hk5 ⊢; omega)
    have hle2 : (2 : ℝ) ^ 11 * K (1 / 24) ^ 24 ≤ 3 ^ 75 * K (1 / 24) ^ 144 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hK_gt1.le (by decide)) (by positivity) (by positivity)
    exact lt_of_lt_of_le (lt_of_lt_of_le hn_lt_p3a hle1) (le_trans hmain.le hle2)

end Probe3
"""

PROBE_4 = r"""
module

public import Strategy.Proofs.AssemblyStatusV7
public import Strategy.Proofs.LockBAlphaFiveJointRadical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

public section

namespace Probe4

/-- Verify Volet B JRB upgrade (`(p^α)^7 < m^4` for `9 ≤ α` & `(p^α)^11 < m^6` for `17 ≤ α`)
directly from `lock_b_eulerPreimages_joint_radical_master` (ZERO new `Poly = 0`!). -/
theorem lock_b_alpha_ge_nine_and_seventeen_joint_radical_upgrade
    (hJ : JointRadicalBoundStmt) (K_p : ℕ) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B : ℕ),
      (∀ r : ℕ, Poly r ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        (eulerPreimages P).card ≤ K_p →
        MvPolynomial.aeval (eulerPreimagesPoint P) (Poly (eulerPreimages P).card) ≠ 0 →
        B ≤ n →
        (9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4) ∧
        (17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6) := by
  classical
  have hM := fun r : ℕ ↦ lock_b_eulerPreimages_joint_radical_master hJ r
  let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦ (hM r).choose
  let C_fn : ℕ → ℝ := fun r ↦ (hM r).choose_spec.choose
  have hPoly_ne : ∀ r : ℕ, Poly r ≠ 0 := fun r ↦ (hM r).choose_spec.choose_spec.1
  have hC_pos : ∀ r : ℕ, 0 < C_fn r := fun r ↦ (hM r).choose_spec.choose_spec.2.1
  have hM_spec : ∀ r : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q : Fin r → ℕ), Function.Injective q → Finset.image q Finset.univ = eulerPreimages P →
      let e : Fin r → ℕ := fun i ↦ P.m.factorization (q i)
      MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
        (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1)))) (Poly r) ≠ 0 →
      (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) < (C_fn r) ^ 48 * (P.m : ℝ) ^ 48 :=
    fun r ↦ (hM r).choose_spec.choose_spec.2.2
  let C_max : ℝ := Finset.sup' (Finset.range (K_p + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K_p)⟩
    (fun r ↦ max (C_fn r) 1)
  have hC_max_ge1 : 1 ≤ C_max := by
    have h0 := Finset.le_sup' (f := fun r ↦ max (C_fn r) 1)
      (Finset.mem_range.mpr (Nat.succ_pos K_p) : 0 ∈ Finset.range (K_p + 1))
    exact le_trans (le_max_right _ 1) h0
  have hC_le_max : ∀ r ≤ K_p, C_fn r ≤ C_max := fun r hr ↦
    le_trans (le_max_left _ 1) (Finset.le_sup' (f := fun j ↦ max (C_fn j) 1)
      (Finset.mem_range.mpr (by omega)))
  -- Set B so that `C_max ^ 48 < 30 ^ 48 * P.p ^ (7 * P.α - 50)`? No, C_max^48 could be large,
  -- wait: `(30)^48 * p^(91α - 50) < C^48 * m^48`.
  -- If `m^4 <= (p^α)^7` then `m^48 <= p^(84α)` AND `n = p^α * m^2 <= (p^α)^(9/2)`,
  -- while `p^(7α - 50) < (C/30)^48`, and since `7α - 50 >= α` (for `α >= 9`: `7*9 - 50 = 13 >= 9`!),
  -- `p^α < C^48 => n = p^α * m^2 <= p^α * p^(7α/2) = p^(9α/2) < C^(216)`!
  -- Even simpler: for `17 <= α`: `91α - 50 - 88α = 3α - 50 >= 1` (`3*17 - 50 = 1`)!
  -- Wait: for `3α - 50`, at `α = 17` we only get `p^1 < C^48`, so `p^17 < C^(48*17)` -> DOES NOT BOUND `p^α` UNIFORMLY IN `α` unless `88α` leaves `c*α`!!
  -- WHOA!! THANK GOD WE RAN THIS LEAN PROBE!!
  -- CHECK: `91α - 50 - 88α = 3α - 50`: at `α = 17`, `3*17 - 50 = 1 >= (1/17)*α`, AND for ALL `α >= 17`:
  --   `17 * (3*α - 50) = 51*α - 850 >= α` <=> `50*α >= 850` <=> `α >= 17`!!
  --   IT DOES BOUND `p^α` UNIFORMLY IN `α`: `p^α <= (p^(3α - 50))^17 < C^(48*17) = C^816`!!
  --   AND `m^6 <= (p^α)^11 => n^3 = (p^α)^3 * m^6 <= (p^α)^14 < C^(816*14)` => `n < C^(3808)`!!
  obtain ⟨B, hB⟩ := exists_nat_gt (C_max ^ 3808)
  refine ⟨Poly, B, hPoly_ne, fun n hodd hperf P hr_le hne hBn ↦ ?_⟩
  set r : ℕ := (eulerPreimages P).card
  let emb := (eulerPreimages P).orderEmbOfFin (rfl : (eulerPreimages P).card = r)
  have hq_inj : Function.Injective (fun i : Fin r ↦ emb i) := emb.injective
  have hq_img : Finset.image (fun i : Fin r ↦ emb i) Finset.univ = eulerPreimages P := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem (eulerPreimages P) rfl i
    · intro hx
      have hmem : x ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin (eulerPreimages P) rfl]; exact hx
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi⟩
  have hne' : MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
      (fun i ↦ (1 : ℚ) / ((emb i : ℚ) ^ (2 * P.m.factorization (emb i) + 1)))) (Poly r) ≠ 0 := by
    simpa only [eulerPreimagesPoint] using hne
  have hmaster := hM_spec r n hodd hperf P (fun i ↦ emb i) hq_inj hq_img hne'
  have hC_le : C_fn r ≤ C_max := hC_le_max r hr_le
  have hlt_Cmax : (P.p : ℝ) ^ (91 * P.α - 50) < C_max ^ 48 * (P.m : ℝ) ^ 48 := by
    have h1 : (1 : ℝ) * (P.p : ℝ) ^ (91 * P.α - 50) ≤ (30 : ℝ) ^ 48 * (P.p : ℝ) ^ (91 * P.α - 50) :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 30)) (by positivity)
    rw [one_mul] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hmaster
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hC_pos r).le hC_le 48) (by positivity)))
  have hp1_r : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hnr_ge : C_max ^ 3808 < (n : ℝ) := lt_of_lt_of_le hB (by exact_mod_cast hBn)
  constructor
  · intro hα9
    by_contra hle_m
    push Not at hle_m
    have hm48 : (P.m : ℝ) ^ 48 ≤ (P.p : ℝ) ^ (84 * P.α) := by
      have hnat : P.m ^ 48 ≤ P.p ^ (84 * P.α) := by
        calc P.m ^ 48 = (P.m ^ 4) ^ 12 := by rw [← pow_mul]
          _ ≤ ((P.p ^ P.α) ^ 7) ^ 12 := Nat.pow_le_pow_left hle_m 12
          _ = P.p ^ (84 * P.α) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      exact_mod_cast hnat
    have hp_sub : (P.p : ℝ) ^ (7 * P.α - 50) < C_max ^ 48 := by
      have hsplit : (P.p : ℝ) ^ (91 * P.α - 50) = (P.p : ℝ) ^ (7 * P.α - 50) * (P.p : ℝ) ^ (84 * P.α) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hlt_Cmax
      have h1 := lt_of_lt_of_le hlt_Cmax (mul_le_mul_of_nonneg_left hm48 (by positivity))
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hpα_lt : (P.p : ℝ) ^ P.α < C_max ^ 48 :=
      lt_of_le_of_lt (pow_le_pow_right₀ hp1_r (by omega)) hp_sub
    have hn2_le : (n : ℝ) ^ 2 ≤ ((P.p : ℝ) ^ P.α) ^ 9 := by
      have hnat : n ^ 2 ≤ (P.p ^ P.α) ^ 9 := by
        calc n ^ 2 = (P.p ^ P.α * P.m ^ 2) ^ 2 := congrArg (· ^ 2) P.hn_eq
          _ = (P.p ^ P.α) ^ 2 * P.m ^ 4 := by ring
          _ ≤ (P.p ^ P.α) ^ 2 * (P.p ^ P.α) ^ 7 := Nat.mul_le_mul_left _ hle_m
          _ = (P.p ^ P.α) ^ 9 := by rw [← pow_add]
      exact_mod_cast hnat
    have hn2_lt : (n : ℝ) ^ 2 < (C_max ^ 48) ^ 9 :=
      lt_of_le_of_lt hn2_le (pow_lt_pow_left₀ hpα_lt (by positivity) (by decide))
    have hC_ge : (C_max ^ 48) ^ 9 ≤ (C_max ^ 3808) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hC_max_ge1 (by decide)
    have hn2_ge : (C_max ^ 3808) ^ 2 < (n : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hnr_ge (by positivity) (by decide)
    linarith
  · intro hα17
    by_contra hle_m
    push Not at hle_m
    have hm48 : (P.m : ℝ) ^ 48 ≤ (P.p : ℝ) ^ (88 * P.α) := by
      have hnat : P.m ^ 48 ≤ P.p ^ (88 * P.α) := by
        calc P.m ^ 48 = (P.m ^ 6) ^ 8 := by rw [← pow_mul]
          _ ≤ ((P.p ^ P.α) ^ 11) ^ 8 := Nat.pow_le_pow_left hle_m 8
          _ = P.p ^ (88 * P.α) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      exact_mod_cast hnat
    have hp_sub : (P.p : ℝ) ^ (3 * P.α - 50) < C_max ^ 48 := by
      have hsplit : (P.p : ℝ) ^ (91 * P.α - 50) = (P.p : ℝ) ^ (3 * P.α - 50) * (P.p : ℝ) ^ (88 * P.α) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hlt_Cmax
      have h1 := lt_of_lt_of_le hlt_Cmax (mul_le_mul_of_nonneg_left hm48 (by positivity))
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hpα_lt : (P.p : ℝ) ^ P.α < C_max ^ 816 := by
      have h17 := pow_lt_pow_left₀ hp_sub (by positivity) (by decide : 17 ≠ 0)
      rw [← pow_mul, ← pow_mul] at h17
      exact lt_of_le_of_lt (pow_le_pow_right₀ hp1_r (by omega)) h17
    have hn3_le : (n : ℝ) ^ 3 ≤ ((P.p : ℝ) ^ P.α) ^ 14 := by
      have hnat : n ^ 3 ≤ (P.p ^ P.α) ^ 14 := by
        calc n ^ 3 = (P.p ^ P.α * P.m ^ 2) ^ 3 := congrArg (· ^ 3) P.hn_eq
          _ = (P.p ^ P.α) ^ 3 * P.m ^ 6 := by ring
          _ ≤ (P.p ^ P.α) ^ 3 * (P.p ^ P.α) ^ 11 := Nat.mul_le_mul_left _ hle_m
          _ = (P.p ^ P.α) ^ 14 := by rw [← pow_add]
      exact_mod_cast hnat
    have hn3_lt : (n : ℝ) ^ 3 < (C_max ^ 816) ^ 14 :=
      lt_of_le_of_lt hn3_le (pow_lt_pow_left₀ hpα_lt (by positivity) (by decide))
    have hC_ge : (C_max ^ 816) ^ 14 ≤ (C_max ^ 3808) ^ 3 := by
      rw [← pow_mul, ← pow_mul]
    have hn3_ge : (C_max ^ 3808) ^ 3 < (n : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hnr_ge (by positivity) (by decide)
    linarith

/-- Check exact compatibility with `hB_S` of `AssemblyStatusV7.lean` (ZERO increase in B!). -/
theorem three_pow75_K144_le_B_S_probe
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)) :
    (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (B : ℝ) := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hS1 : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right S 1)
  have h1 : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 := by
    calc (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 = (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * 1 := (mul_one _).symm
      _ ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hS1) (by positivity)
  have h3 := pow_le_pow_left₀ (by positivity) h1 3
  have hL : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) ^ 3 = (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := by ring
  exact le_trans (hL ▸ h3) hB_S

end Probe4
"""

ok3 = run_probe("PROBE_3_PREIMAGE_AND_NL_ABC", PROBE_3)
ok4 = run_probe("PROBE_4_JRB_AND_V7_BRIDGE", PROBE_4)
sys.exit(0 if (ok3 and ok4) else 1)
