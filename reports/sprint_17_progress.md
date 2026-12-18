# Rapport d'avancement — Sprint 17 (Cycle 43)

- **Horodatage** : `2026-12-18T02:40:00+01:00`
- **Branche** : `exp/swarm-oddperfect-run6` (base `e335dc3`)
- **Voies actives** : Track A (Lean `xhigh`, **T9 — `LockCOmegaGeThreeDeep.lean` Passe 2**, code de retour runner = `1` en fin de cycle malgré build Lean 100 % vert) | Track B (Math+SymPy `xhigh`, **T10 — `LockCOmegaTwoComplete.lean` DAG + sondes Lean D–F**)
- **Statut compilation Lean** : **`lake build` re-vérifié en consolidation (`7 621` jobs, `exit 0`, `0` `sorry` nouveau — uniquement `PerfectNumber/OddPerfect.lean:17` et `PerfectNumber/EvenPerfect.lean:71`, `lake env lean -DwarningAsError=true` `exit 0` sur 5/5 fichiers vérifiés dont `LockCOmegaGeThreeDeep.lean`, `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur 8/8 théorèmes publics)**.

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **T9 COMPLET (Passe 2 — Blocs 2b, 3 et 4 achevés) — Verrou C résiduel `3 ≤ ω(d)` & `5 ≤ α ∧ p^α < m` (`strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean`, `4 169` lignes au total dont `+1 893` lignes nettes en Passe 2, `@[expose] def IsLockCOmegaThreeCaptured` + `8` théorèmes publics `T1–T8`, `0` `instance` [`IMP-06`], `0` `sorry`, déjà exporté dans `strategy/Strategy/Proofs.lean`, Gate 1 `PASS` & Gate 2 `proof-auditor` `PASS`) — `[PROUVÉ LEAN]`** :
  - **Passe 1 préservée (lignes `1–2275`, `T1–T3`)** : `nielsen_bridge_and_alpha_ge_five_small_euler_bounds` (`T1`), `alpha_one_universal_m0_and_omega_ge_three_radical_bounds` (`T2`), `alpha_one_cofactor_lte_decomposition_and_small_rigidity` (`T3`).
  - **Passe 2a (lignes `2276–3788`, `T4`, `IsLockCOmegaThreeCaptured`, `T5`)** :
    - Auxiliaires privés (`_lc3`) : `cube_linear_le_lc3`, `rpow_div_nat_pow_lc3`, `le_pow_self_of_prime_pow_lt_lc3`, `n_lt_of_alpha_one_radical_bound_lc3`, `s_div_gcd_le_prod_erase_lc3` ;
    - **`Strategy.Proofs.alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds`** (`T4` — raffinement *abc* `R₀'` absorbant `s₂ ∣ q₀*g*(q₀-1)*v`, borne maître paramétrique `(c, j, E₀ = (m+6)/2)` absorbant `(2e₀+1)^3`, et Nagell–Ljunggren *abc* à `ε = 1/24` exact à `e = 1`) ;
    - **`@[expose] def Strategy.Proofs.IsLockCOmegaThreeCaptured`** (dépliage `rfl` aval validé) ;
    - **`Strategy.Proofs.alpha_one_omega_three_and_parametric_k_effective_abc_bounds`** (`T5` — enveloppe `rad(d) < 9^21 * M₀^17 ∧ n < B` + `g = 1` sur `IsLockCOmegaThreeCaptured`, et fermeture paramétrique pour tout `ω(d) = k ≥ 2` dès `k + 4 ≤ 2 * e₀`).
  - **Passe 2b (lignes `3789–4169`, `T6–T8`)** :
    - `private theorem exists_effective_abc_of_abc_lc3` ;
    - **`Strategy.Proofs.lock_c_omega_ge_three_captured_finite_of_abc`** (`T6` — finitude 4-variantes sous `EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC` de la réunion `CapturedT9`) ;
    - **`Strategy.Proofs.close_lock_c_residual_strata_of_effective_abc`** (`T7` — réduction effective strictement anti-`IMP-12` à unique borne `GoalNoOddPerfectBelowStmt B` sur les 3 verrous résiduels resserrés `hResC_alpha_ge5_tight`, `hResC_omega_ge3_g1_tight`, `hResC_omega_ge3_g_gt1_tight`) ;
    - **`Strategy.Proofs.descartesSpoof_and_lte_counterexamples_lock_c_omega_ge_three_filter`** (`T8` — certification `100 % ℕ` symbolique anti-`IMP-04` sur `198585576189`, `rad(819) = 273 < 345`, `3003 < 3315`, témoins LTE `(11, 10, 7)` / `(37, 10, 7)`, rigidité `g ∈ {3, 5}` vs `{7, 13}`).
  - **Vérifications indépendantes (Gate 1 + Gate 2 `proof-auditor`)** : `lake build` (`7 621` jobs, `exit 0`), `lake env lean -DwarningAsError=true` (`exit 0` sur 5/5 fichiers), `grep` (`0` primitive interdite hors les 2 conjectures ouvertes, `0` tactique interactive, `0` `simp` nu, cloisonnement Lake respecté, fichiers protégés intacts), `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur **8/8** théorèmes publics, dépliage `rfl` de `IsLockCOmegaThreeCaptured` et `inferInstance` multi-modules sans collision.

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **Track A (`T9`) — `[VÉRIFIÉ NUMÉRIQUEMENT]`** : re-exécution exacte de `proofs_or_notes/scripts/sprint_15_trackB_t9_falsify.py` (`exit 0` en `0.70 s`, arithmétique exacte `int`/`Fraction`/`sympy`, zéro `float`) et `proofs_or_notes/scripts/sprint_15_trackB_t9_lean_probes.py` (`exit 0` en `30.39 s`, `header=True, sigs_batch=True, bench=True`).
- **Track B (`T10`) — `[VÉRIFIÉ NUMÉRIQUEMENT]` & `[PROUVÉ LEAN (sondes A–F, 6/6 vertes)]`** :
  - Arithmétique exacte (zéro `float`) : `proofs_or_notes/scripts/sprint_16_trackB_t10_falsify.py` (`0.27 s`, `exit 0`) + `proofs_or_notes/scripts/sprint_17_trackB_t10_full_verify.py` (`0.05 s`, `exit 0`, pigeonhole `3 060` quadruplets, `2 716` configs S1, `1 621` bords S2 Cas 2, coupe S2 Cas 2b `M = 40, ε = 1/239` sans `1 ≤ K(1/239)`).
  - Sondes Lean `v4.37.0` (`lake env lean --stdin -DwarningAsError=true`, `0 sorry`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`) : Sondes **A–C** dans `proofs_or_notes/scripts/sprint_16_trackB_t10_lean_probes.py` (`31.28 s`, `exit 0` : header `19` symboles, `goormaghtigh_prime_abc_bound`, `s2_small_w_prime_abc_bound`) + Sondes **D–F** dans `proofs_or_notes/scripts/sprint_17_trackB_t10_lean_probes.py` (`29.85 s`, `exit 0` : `s1_e_star_eq_one_nat_bound`, `s1_e_star_ge_two_abc_bound`, `s2_large_w_primes_nat_bound`, `s2_case2b_three_in_sv_abc_bound`).
- **Contre-exemples & pièges filtrés en Track B (`T10`, `sprint_17_trackB_dag.md` §3) — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
  1. `σ 1 (90^2) = 8191` : **réfuté** (`90 = 2·3²·5` composé $\implies \sigma(90^2) = 26257 \neq 8191$ ; corrigé en `90^2 + 90 + 1 = 8191 ∧ ¬ Nat.Prime 90`) ;
  2. Goormaghtigh 3-termes dès `3 ≤ S_v.card` : **réfuté** (triplets `{3, 5, 7}` et `{3, 5, p}`, `E(5,3) = 2`, `E(7,5) = 13/12`, `E(9,5) = 1` $\implies$ exiger `4 ≤ S_v.card` et `7 ≤ n₂ < n₁ ∧ 11 ≤ n₁`) ;
  3. `v₀ * r* < q₀` et `v < q₀^2` sans `3 ≤ q₀` : **réfuté** à `q₀ = 2` (`2·2² = 8`, `2·4² = 32`) ;
  4. `Nat.Coprime 7 ((2 q₀ + 1)^2)` sans `¬(7 ∣ P.v)` : **réfuté** à `q₀ = 3` (`gcd(7, 49) = 7`) ;
  5. `3 R^3 ≤ 4 (R - 1)^3` / `2 R^3 ≤ 3 (R - 1)^3` pour `R ≤ 10` : **réfuté** (`R = 10` donne `3000 > 2916`, `R = 7` donne `686 > 648` $\implies$ seuil `11 ≤ R`, acquis via `17 ≤ R` en S2 Cas 2) ;
  6. `s2_large_w_primes_nat_bound` sans `q₁.Prime` : **réfuté** à `q₁ = 15` (`1 + 14·24 = 337 ≠ 225`) ;
  7. Pièges techniques Lean `v4.37.0` captés en sondes : `push_cast` sur `3^240` (`IMP-04`, expansion 115 chiffres $\implies$ `Nat.cast_*`) et `push_neg` déprécié (`-DwarningAsError=true` $\implies$ `Nat.lt_of_not_ge` / `push Not`).

## 3. Avancées exploratoires en parallèle (Track B / Track C)
- **T9 (`LockCOmegaGeThreeDeep.lean`)** : promue de `in-progress` (Passe 1) à **`[PROUVÉ LEAN]` complet (`proved`)** au Sprint 17.
- **T10 (`LockCOmegaTwoComplete.lean`) — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[PROUVÉ LEAN (sondes A–F)]`** :
  - DAG complet livré sur disque par Track B : `proofs_or_notes/track_b/sprint_17_trackB_dag.md` (`375` lignes, `6` maillons, `11` théorèmes prévus en `2` passes atomiques `~730 l. + ~670 l.`, `0 instance` [`IMP-06`], strict anti-`IMP-12`), visant l'élimination totale des deux survivants `S1, S2` (`LockCOmegaTwoDeep.lean`) sous *abc* (fermant **100 %** de `P.α = 1 ∧ omega P.index = 2`, ramenant `AssemblyStatusV3` de 7 à 6 verrous résiduels).
- **Verrous demeurant `[CONJECTURE / NON PROUVÉ]`** :
  - Les 2 conjectures ouvertes du dépôt (`PerfectNumber.no_odd_perfect`, `PerfectNumber.infinite_even_perfect`) ;
  - Les survivants `S1, S2` de `ω(d) = 2` (non encore formalisés en module complet : **T10** prêt pour Sprint 18) ;
  - Les strates résiduelles hors `T9` (`hResC_alpha_ge5` à `K_d < ω(d)` ou tous `sB, sA, s₀, s₁, s₂ > S`, `α = 1 ∧ ω(d) = 3` à `q₀ < max(d.pf)` / `1 < g_unram` / `e₀ ∈ {1, 2}` / sous-cas `e₀ = 3, g = 1, P.s = q₁ q₂`, et `4 ≤ ω(d)` à `2 e₀ < ω(d) + 4`) ;
  - **T5** (`EvenExponentsTight.lean`, maintenue `blocked`).

## 4. Gain réel par rapport au sprint précédent
- **Track A (`[PROUVÉ LEAN]`)** : achèvement complet et audité de **T9** (`LockCOmegaGeThreeDeep.lean`, `4 169` l., `+1 893` l. en Passe 2, `IsLockCOmegaThreeCaptured` + `8` théorèmes publics `T1–T8`), fermant sous *abc* `IsLockCOmegaThreeCaptured`, tout `ω(d) = k ≥ 2` à `k + 4 ≤ 2 * e₀`, tout `α = 1 ∧ ω(d) ≤ K_d ∧ 3 ≤ e₀ ∧ g * P.s ≤ M` (via Nielsen), tout `5 ≤ α ∧ ω(d) ≤ K_d` capturé (via Nielsen sans borner `rad(d)`), et resserrant les 3 verrous résiduels du Verrou C sans `IMP-12`.
- **Track B (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** : livraison complète du DAG **T10** (`sprint_17_trackB_dag.md`) avec sondes Lean A–F vertes pour éliminer `S1` et `S2` sous *abc* dès le Sprint 18.

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 18)** : **T10 (`strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean`) — Passe 1 (`~730` l.)** depuis `proofs_or_notes/track_b/sprint_17_trackB_dag.md` (fermeture complète de `S1` et base Goormaghtigh + Nagell–Ljunggren `Thm 1–4`, puis export dans `Strategy/Proofs.lean`).
- **Track B (Sprint 18)** : préparer **T11** (`AssemblyStatusV4.lean` intégrant `T8 + T9 + T10` ou attaque des strates résiduelles `ω(d) = 3` à `q₀ < max(d.pf)` / `1 < g_unram` / `Verrou B α = 5`).
