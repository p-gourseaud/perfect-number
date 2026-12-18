# Rapport d'avancement — Sprint 26 (Cycle 52 — Consolidation Track A + Track B)

- **Horodatage** : `2026-12-18T20:31+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = 5b22eb0`)
- **Voies actives** : Track A (Lean `xhigh` — `T13a` Passe 2 `KanoldUniformExponents.lean`) | Track B (Math+SymPy+Sondes Lean lecture seule `xhigh` — `T15a` `LockCEoTwoComplete.lean` & tremplin `T17`)
- **Statut compilation Lean** : **`statut Lean = 1` (SUCCÈS)** — `lake build` (**`7 819` jobs, `exit 0`**, `-DwarningAsError=true` **`exit 0`**, **`53` modules** dans `Strategy.Proofs`, `0` `sorry` nouveau hors les 2 conjectures ouvertes, `0` `instance` dans le nouveau module, **`16/16` `#print axioms` = `[propext, Classical.choice, Quot.sound]`**, Gate 1 & Gate 2 `proof-auditor` **`PASS`**)

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Jalon clôturé (`T13a` Passe 2)** : [KanoldUniformExponents.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/KanoldUniformExponents.lean) (**`1 311` lignes**, **`16` théorèmes publics**, 100 % `ℕ / ℤ / ZMod`, zéro `ℝ`, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0 instance` [`IMP-06`]), exporté à [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean#L55) (`public import Strategy.Proofs.KanoldUniformExponents`), verdict Gate 1 & Gate 2 `proof-auditor` : **`PASS`**.
  - **Bloc 0 (Auxiliaires & moteur Pocklington)** : certificats sans facteur carré `powModFuelK6 40` pour `1806113` (`a = 2, L = [7, 11, 733]`), `52009301` (`a = 2, L = [7, 191, 389]`) et `211677855071` (`a = 2, L = [52009301]`, `< 2 ^ 40`), et lemme modulaire `prime_dvd_sigma_ten_of_powMod_kue`.
  - **Bloc 1 (Théorèmes maîtres de Kanold–Fermat & séparation `P.p ≠ ℓ`)** :
    1. `not_prime_dvd_sigma_of_coprime_pred` (non-divisibilité générale Fermat / `(ZMod s)ˣ`) ;
    2. `dvd_n_of_all_two_mul_e_add_one_eq_prime_pow` (`∀ q ∈ P.m.primeFactors, ∃ w ≥ 1, 2 * e_q + 1 = ℓ ^ w → ℓ ∣ n`) ;
    3. `mem_m_primeFactors_of_all_two_mul_e_add_one_eq_prime_pow_of_mod_four_eq_three` (`ℓ % 4 = 3 → ℓ ∈ P.m.primeFactors`) ;
    4. `mem_m_primeFactors_of_all_two_mul_e_add_one_eq_five_pow` (`5 ∣ n ∧ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5`, via `sylvester_not_dvd_105`) ;
    5. `mem_m_primeFactors_of_all_two_mul_e_add_one_eq_seventeen_pow` (`17 ∣ n ∧ 17 ∈ P.m.primeFactors ∧ P.p ≠ 17`, via `abundancy_bound_four_k6` sur `(3, 7, 13, 17)` à exposants `(6, 6, 6, 1)`) ;
    6. `mem_m_primeFactors_of_all_two_mul_e_add_one_eq_twenty_nine_pow` (`29 ∣ n ∧ 29 ∈ P.m.primeFactors ∧ P.p ≠ 29`, via `abundancy_bound_four_k6` sur `(3, 5, 11, 29)` à exposants `(2, 2, 2, 1)`).
  - **Bloc 2 (Conséquences uniformes pour `e_q ∈ {6, 8, 9, 10, 11, 12, 14, 15}`)** :
    7. `thirteen_dvd_of_all_m_factorization_eq_six` (`e_q = 6 → 13 ∣ n`) ;
    8. `seventeen_mem_m_of_all_m_factorization_eq_eight` (`e_q = 8 → 17 ∣ n ∧ 17 ∈ P.m.primeFactors ∧ P.p ≠ 17`) ;
    9. `nineteen_mem_m_of_all_m_factorization_eq_nine` (`e_q = 9 → 19 ∣ n ∧ 19 ∈ P.m.primeFactors`) ;
    10. `three_mem_m_pow_twenty_dvd_of_all_m_factorization_eq_ten` (`e_q = 10 → 3 ∣ n ∧ 3 ∈ P.m.primeFactors ∧ 3 ^ 20 ∣ n`) ;
    11. `twenty_three_mem_m_of_all_m_factorization_eq_eleven` (`e_q = 11 → 23 ∣ n ∧ 23 ∈ P.m.primeFactors`) ;
    12. `five_mem_m_of_all_m_factorization_eq_twelve` (`e_q = 12 → 5 ∣ n ∧ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5`) ;
    13. `twenty_nine_mem_m_of_all_m_factorization_eq_fourteen` (`e_q = 14 → 29 ∣ n ∧ 29 ∈ P.m.primeFactors ∧ P.p ≠ 29`) ;
    14. `thirty_one_mem_m_of_all_m_factorization_eq_fifteen` (`e_q = 15 → 31 ∣ n ∧ 31 ∈ P.m.primeFactors`).
  - **Bloc 3 (Contradiction complète pour `e_q = 5`, soit `M^{10}`)** :
    15. `no_odd_perfect_all_m_factorization_eq_five` (`11 ∈ P.m.primeFactors`, `|S₁₁| ≤ 10`, Branche 1 `15797 ∈ S₁₁` en 6 étapes / 12 premiers / certificats Pocklington `< 2 ^ 40` via `powModFuelK6 40`, Branche 2 `P.p = 15797` en 8 étapes / `max_prime = 99859`).
  - **Bloc 4 (Filtre anti-*spoof*)** :
    16. `descartesSpoof_kanold_uniform_exponents_filter` (13 conjonctions vérifiées sur `198585576189`).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

### Track A (`T13a` Passe 2)
- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : [sprint_26_trackA_kanold_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackA_kanold_verify.py) exécuté avec `PYTHONDONTWRITEBYTECODE=1` (`exit 0`, temps mesurés `14 754 ms` / `11 578 ms`, **zéro `float`**, arithmétique exacte `int` / `Fraction` / `SymPy`) :
  - validation des hypothèses des théorèmes maîtres (`49 680` triplets testés) ;
  - validation des témoins Pocklington (`1806113`, `52009301`, `211677855071`) et de la branche `e_q = 5` (Branche 1 & Branche 2) ;
  - validation des bornes d'abondance explicites pour `ℓ = 17` (`(3, 7, 13, 17)`, exposants `(6, 6, 6, 1)`) et `ℓ = 29` (`(3, 5, 11, 29)`, exposants `(2, 2, 2, 1)`) ;
  - validation de l'obstruction résiduelle `P.p = 13` en `e_q = 6` (`abundancy < 2`) et du filtre `descartesSpoof`.

### Track B (`T15a` & tremplin `T17`)
- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : [sprint_26_trackB_e0_two_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py) (`969` l., **`exit 0` en `0.46 s`**, **zéro `float`**, arithmétique exacte `int` / `Fraction` / `SymPy`, **4/4 batteries PASS**) :
  - **Batterie 1A (Cas A — Percée 3F `Fin (k + 1)`)** : identité uniforme `∀ e_r ≥ 1`, `N_min = 20`, à **`N = 38`** (`3 * 38 = 6 * 19` exact) donne **`radical P.index < 16 * M ^ 6`** ; `30` témoins premiers vérifiés (`0` échec), plein rang exact sur `ℚ` `10/10` (`Fin 3`) et `15/15` (`Fin 4`).
  - **Batterie 1B (Cas B unifié `Fin k` à `N = 336`, zéro facteur `4^(k - 1)`)** : couvre les 5 sous-cas **B.0 (`g = 1`)**, **B.1 (`v_{q₀}(d) = 1 ⇒ q₀^3 < 2 g`, `N_min = 37`)**, **B.2 (`∃ j₀, 2 ≤ e_{j₀}`)**, **B.3.b (astuce `g³`, zéro `Finset S₂`, `N_min = 49`)**, **B.3.c (3F-Mod : `25 ∤ Φ₅(x)` mod `25`, `q_j ∣ Φ₅(t_j)`, `q₀^(4 a_j) < 32 q_j^7`, `N_min = 169`)** → à `N = 336`, **`q₀ < 2^20 M^42`**, **`B < 2^22 M^48`**, **`rad(d) < 2^42 M^90`** (`0` échec `< 5000`).
  - **Batterie 2 corrigée (`e₀ = 1, g = 1`)** : correctif de l'assertion ligne 755 de `sprint_24_trackB_verify.py` ; **`402/402` (`100 %`)** premiers `q₀ ∈ (5, 50000)` avec `Φ₃(q₀)` premier vérifient `q₀ ≡ 2 [3]` ; test exhaustif `q₀ ∈ (5, 500), q₀ ≡ 2 [3]` : `∀ r, q₀ ∤ r² + r + 1` ; `28` témoins `3G.2-J`, plein rang `10/10` et `15/15`, unification Br1 (`N_min = 14`) + Br2 (`N_min = 13`, `N = 48`).
  - **Batterie 3 (LP exact `Fraction` sur `e₀ = 1, 1 < g`)** : identités modulaires `< 5000` (`9 ∤ Φ₃`, `q₀ ≥ 13`, kill pur `ℕ` `a₁ = a₂ = 1, q₁² q₂ ∣ g → False`) ; **`ω(d) = 3`** : `12` fermés LP (dont `8/8` `+Eq_ex`) + `1` pur `ℕ` / `14` survivants ; **`ω(d) = 4`** : `6` fermés LP (dont `3/3` `+Eq_ex`) / `5` survivants.
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** :
  - Inégalité candidate `10 * q_j^7 > q₀^4` (`e₀ = 2, a_j = 1`) : **réfutée** à `(q_j = 5, q₀ = 31, t_j = 1)` (`781 250 < 923 521`), remplacée par `q₀^(4 a_j) < 32 * q_j^7` via `25 ∤ Φ₅(q₀) ⇒ q_j ≠ 5 ⇒ 2 ≤ t_j`.
  - Assertion arbitraire `len(g1_primes_gt3) > 500` (`sprint_24_trackB_verify.py:755`) : **réfutée** (compte exact sur `(5, 50000)` = `402`).
  - Survivant Pell Sprint 23 `(q₀ = 181, q₁ = 313, t₁ = 3)` : **tué** (`313 ∤ 3^5 - 1 = 242` et `313 ∤ Φ₅(181)`).
  - Usage de `by ring` sur `(2 : ℝ) ^ k` avec `k > 256` (`N = 336`) : **rejeté par Lean `v4.37.0`** (`IMP-04`, remplacé par `simp only [mul_assoc]` / `rw [← pow_add]`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **DAG prêt-à-formaliser (`T15a` — `LockCEoTwoComplete.lean`)** : [sprint_26_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_26_trackB_dag.md) (`252` l.) — statut **`[ESQUISSE COMPLÈTE]`** *(non encore `[PROUVÉ LEAN]` tant que Track A n'a pas écrit le fichier `.lean` et exécuté `lake build` + `#print axioms`)* :
  - **4/4 sondes Lean `v4.37.0` lecture seule PASS (`lake env lean --stdin -DwarningAsError=true`, `0 sorry`, `0 warning`)** :
    * [sprint_26_trackB_e0_two_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_lean_probes.py) (`1 050` l.) : **SONDE 1 PASS (`6.42 s`)** (Bloc 1 `25 ∤ Φ₅`, `prime_dvd_phi5_t`, `q₀^3 < 2g`, vacuité `T17` `not_dvd_phi3_of_prime_mod_three_eq_two`, `descartesSpoof`) & **SONDE 2 PASS (`7.83 s`)** (Bloc 2 Cas A `Fin (k + 1)` `N = 38`, `rad < 16 M^6 ∧ n < B_fin`).
    * [sprint_26_trackB_e0_two_lean_probes_34.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_lean_probes_34.py) (`993` l.) : **SONDE 3 PASS (`20.81 s`)** (Bloc 3 Cas B unifié `Fin k` `N = 336`, tous les 5 sous-cas B.0–B.3.c réutilisant `LockCEoGeThreeComplete.lean`) & **SONDE 4 PASS (`4.07 s`)** (pont `V7-Bridge` abaissant le plafond Volet B d'`AssemblyStatusV7` à `P.m.factorization q₀ = 1`).
  - Architecture complète de `strategy/Strategy/Proofs/LockCEoTwoComplete.lean` (~980 l., Blocs 0–4, `10` théorèmes publics, `0 instance`), avec 6 pièges API Lean `v4.37.0` captés et documentés pour Track A.
- **Tremplin `T17` (`LockCEoOneDeep.lean`)** :
  - `e₀ = 1, g = 1` (tous `k ≥ 2`) : **`[ESQUISSE COMPLÈTE]`** (vacuité pure `ℕ` validée en Sonde 1, cas `q₀ = 3` pur `ℕ` via `Nielsen`, unification Br1+Br2 à `N_min = 14 / 13`).
  - Frontière `e₀ = 1, 1 < g` (`14` survivants LP `ω(d) = 3`, `5` survivants `ω(d) = 4`) et suppression de la borne `K_d` / `K_p` dans `JointRadicalBoundStmt` : **`[CONJECTURE / NON PROUVÉ]`**.
- **Track C** : non activé séparément sur ce sprint (aucun fichier `sprint_26_trackC*` ; `T15b` reste prêt pour Track B au Sprint 27).

---

## 4. Gain réel par rapport au sprint précédent

- **Rebond complet après l'échec technique du Sprint 25 (`statut Lean = 0` → `1`)** et **clôture complète de `T13a` (`status = proved`, Passes 1 & 2)** : passage de `52` à **`53` modules** dans `Strategy.Proofs` et de `7 817` à **`7 819` jobs** `lake build` (`+1 311` lignes Lean, `+16` théorèmes publics `100 %` prouvés sans `sorry` ni `instance`).
- **Avancée majeure sur l'Axe 3 (Kanold uniforme)** : élimination complète de `e_q = 5` (`n = p ^ α * M^{10}`), Théorèmes Maîtres de Kanold–Fermat avec séparation `P.p ≠ ℓ` (`ℓ ∈ {5, 17, 29}`), et conséquences uniformes pour **8 nouveaux exposants** `e_q ∈ {6, 8, 9, 10, 11, 12, 14, 15}`.
- **Déblocage clé-en-main de `T15a` (`LockCEoTwoComplete.lean`)** : le code Lean des Blocs 1–3 et du pont V7 est déjà vérifié par 4/4 sondes `lake env lean --stdin -DwarningAsError=true` (`0 sorry`, `0 warning`), ouvrant dès le Sprint 27 l'élimination 100 % de `e₀ = 2` (plafond Volet B abaissé à **`e₀ = 1` exact**) et le déclenchement immédiat de **`T16` (`AssemblyStatusV7.lean`)**.
- **Déblocage des Batteries 2–3 de `T17`** : correctif l. 755 appliqué, découverte pure `ℕ` `q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r² + r + 1` compilée en sonde, et cartographie LP exacte de `e₀ = 1, 1 < g` achevée.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 27)** : **`T15a`** — formaliser directement `strategy/Strategy/Proofs/LockCEoTwoComplete.lean` (~980 l., Blocs 0–4 depuis [sprint_26_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_26_trackB_dag.md) et Sondes 1–3) + export `Strategy/Proofs.lean` + `lake build` + `#print axioms`, abaissant définitivement le plafond Volet B à **`e₀ = 1`** et débloquant **`T16` (`AssemblyStatusV7.lean`)** (`2/3` pré-requis atteints).
- **Track B (Sprint 27)** : **`T15b`** — vérifier numériquement (Python/SymPy exact + sondes Lean `--stdin`) et produire le DAG prêt-à-formaliser de `strategy/Strategy/Proofs/RadicalRegimeTightV3.lean` (`403`, `116467`, `161 * rad(n)^18 < n^11`, `1024 * rad(n)^8 < n^5`, seuil optimal `8128 < n`, mur LP `5/8`) afin d'alimenter `AssemblyStatusV7.lean` (`T16`) ; en cible secondaire, préparer le DAG de **`T17`** (`LockCEoOneDeep.lean`, fermeture 100 % de `e₀ = 1, g = 1` + 13 sous-cas `1 < g`).
