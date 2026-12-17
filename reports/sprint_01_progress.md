# Rapport d'avancement — Sprint 01 (Cycle 27)

- **Horodatage** : `2026-12-17T17:32:00Z`
- **Branche** : `exp/swarm-oddperfect-run4`
- **Voies actives** : Track A (Lean `xhigh`, T1a) | Track B & Track C (parallèle hôte — scripts en `proofs_or_notes/scripts/`)
- **Statut compilation Lean** : `lake build Strategy.Proofs` OK (`7 579` jobs), `lake env lean -DwarningAsError=true` OK (code `0`), `0 sorry` nouveau, audit `proof-auditor` / `lake build` global en cours de finalisation dans `GATE_RESULT.md`

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **`strategy/Strategy/Proofs/OmegaSixBase.lean`** (**Bloc A complet**, `1 168` lignes, 100 % `ℕ`/`ℤ`, zéro `ℝ`, zéro `sorry`, zéro `instance` [`IMP-06`]) + export **`public import Strategy.Proofs.OmegaSixBase`** dans **`strategy/Strategy/Proofs.lean`** :
  - **Bloc A.1–A.2 (`_k6` arithmétique, factorisation d'Euler, abondance & graphe des successeurs)** : `odd_perfect_factorization_spec_k6`, `sigma_even_exp_factors_in_n_k6`, `sigma_pow_sub_one_dvd_sigma_pow_k6`, `abundancy_upper_bound_k6`, `abundancy_upper_bound_exact_one_k6`, `abundancy_upper_bound_exact_two_k6`, `abundancy_exact_mono_contra_k6`, `abundancy_upper_bound_five_k6`, `abundancy_lower_bound_subset_k6`, `abundancy_bound_three_k6`, `abundancy_bound_four_k6`, `non_euler_has_killer_successor_k6`, `euler_succ_mem_k6`.
  - **Bloc A.3 (Identité cyclotomique, `Φ₅` non carré, valuations mod `9`/`25`)** : `div_sigma_prime_pow_cyclotomic_k6` (`σ(p^{2r-1}) = (p+1)*A*B` avec `Odd A`, `Odd B`, `1 < A`, `1 < B`, `Nat.Coprime A B`), `sigma_two_mul_sub_one_dvd_of_dvd_k6`, `sigma_two_mul_sub_one_dvd_of_dvd_half_k6`, `phi5_not_square_k6` (`(2q²+q)² < 4 Φ₅(q) < (2q²+q+1)²`), `v_mod_three_lt_k6`, `v_mod_five_lt_k6`.
  - **Bloc A.4 (Checkers `@[expose] def` dirigés par `fuel : ℕ` + preuves `sound`, `IMP-14`)** : `powModFuelK6` / `powModK6` (`powModK6_eq`), `hasDivWheelFuelK6` / `isPrimeK6` (`isPrimeK6_sound`, testé `decide` jusqu'à `49999`), `stripPowK6` / `smoothListK6` (`smoothListK6_eq_true_of_primes_mem`, `smoothListK6_sound`), `stripUpToFuelK6` / `smoothUpToK6` (`smoothUpToK6_eq_true_of_primes_le`, `smoothUpToK6_sound`).
  - **Statut `Bloc B`** : non encore formalisé en Lean (coupure volontaire `IMP-11` afin de préserver la marge d'audit de ≥ 5 min ; les bornes et paires exactes restent `[VÉRIFIÉ NUMÉRIQUEMENT]` tant que Bloc B n'est pas compilé).

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **`proofs_or_notes/scripts/kuhnel_190_verify.py`** (arithmétique exacte `int` / `fractions.Fraction`, code retour `0`) :
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]` (Découverte critique Stage-1 sur la liste de Cycle 25)** : l'hypothèse que les `190` paires suffisent pour `q₃ ∈ {11, 13}` néglige `q₅` petit et omet **`+30` paires bornées** :
    - **`q₃ = 11` (`+20` paires bornées `101 ≤ q₄ ≤ 197`, `q₅ ≤ 9999` sous `P.p = 5 ∧ P.α = 1`)** : ex. `(11, 101, 103)` donne `99*101*103 / (100*100*102) = 1030095/510000 > 2`.
    - **`q₃ = 13` (`+10` paires bornées `47 ≤ q₄ ≤ 89`, `q₅ ≤ 1370` sous `v₃(n) = 2`)** : ex. `(13, 47, 53)` donne `845*47*53 / (864*46*52) = 2104895/1033344 > 2`.
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : `190` paires (`98` non bornées + `92` bornées, dont `4` sans premier `q₅`) + `30` paires supplémentaires = **`220` paires** ; fermeture complète des Régimes 1, 2, 3 (incluant `p ∈ {61, 509}` vacueux, `v₅ = 4` via `11 * 71`, `r ≥ 7` via `q² ∤ A_r, B_r` et `(p^r+1)/(p+1) > q_other`) et Régime 4 sur les 10 paires `(13, 47..89)` ; `descartesSpoof` (`22021 = 19²·61`).

## 3. Avancées exploratoires en parallèle (Track B / Track C)
- Scripts parallèles actifs sur disque (`proofs_or_notes/scripts/sprint_01_trackB_lowerbound_probe.py`, `sprint_01_trackC_probe1.py`) ; leurs conclusions restent `[CONJECTURE / NON PROUVÉ]` / `[VÉRIFIÉ NUMÉRIQUEMENT]` côté hôte jusqu'à consolidation dans `proofs_or_notes/track_b/`.
- **Track A (`SPEC.md` Stage-1 révisé)** : `[ESQUISSE COMPLÈTE]` pour **T1a Bloc B** (`220` paires et Régimes 1–3) prêt à formaliser directement au Sprint 02 en continuant `OmegaSixBase.lean`.

## 4. Gain réel par rapport au sprint précédent
- **`+1` nouveau module Lean compilé et exporté (`OmegaSixBase.lean` Bloc A, `1 168` lignes, 0 `sorry`)** établissant tout le socle arithmétique, cyclotomique et les vérificateurs `fuel : ℕ` (`powModK6`, `isPrimeK6`, `smoothListK6`, `smoothUpToK6`) réutilisables dans T1a Bloc B et T1b.
- **Élimination préventive d'un défaut de complétude de `+30` paires bornées** (`q₃ = 11, 13`) détecté par `teamwork_spec_reviewer` et confirmé par contre-exemples exacts dans `kuhnel_190_verify.py` avant toute écriture de Bloc B.

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 02)** : **CONTINUER `T1a` (`OmegaSixBase.lean` — Bloc B)** (ne pas réécrire les `1 168` lignes de Bloc A ; ajouter la classification des `190 + 30 = 220` paires et les Régimes 1–3, puis enchaîner sur `T1b` `OmegaSixComplete.lean` si marge temps suffisante).
- **Track B (Sprint 02)** : poursuivre selon consolidation hôte (`T2` Relèvement `GoalNoOddPerfectBelow` / `T3` Verrou C).
