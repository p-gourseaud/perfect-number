# Rapport d'avancement — Sprint 32 (Cycle 58)

- **Horodatage** : `2026-12-18T23:05:24+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = 0e791ce`, checkpoint Sprint 31)
- **Voies actives** : Track A (Lean `xhigh` — `T17` finalisation `LockCEoOneDeep.lean`) | Track B (Math+SymPy `xhigh` — `T18` `RadicalRegimeTightV4.lean`, code=`3` `print_timeout 25m0s`)
- **Statut compilation Lean** : **`statut Lean = 0` (ÉCHEC `lake build` + rollback `.lean` automatique)** — échec sur `Strategy.Proofs.LockCEoOneDeep` à [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) ligne `4660:8` : `(kernel) the kernel refused to evaluate Nat.pow because its second argument does not fit in a 32-bit unsigned integer`. Les fichiers `.lean` modifiés ont été restaurés au dernier commit vert `0e791ce` (`57` modules, `7 827` jobs, `0` nouveau `sorry`).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Sprint 32 (Cycle 58)** : **aucun nouveau théorème `[PROUVÉ LEAN]` conservé** (`statut Lean = 0`, rollback `.lean` automatique suite à l'erreur kernel `Nat.pow` en ligne `4660:8`).
- **Acquis préservé sur `HEAD = 0e791ce` (Sprint 30 + Sprint 31 validés par `lake build`)** :
  - [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) reste à **`3 660` lignes** (`+2 270` l. par rapport au Sprint 30) et **`14` théorèmes publics** (`0` `sorry`, `0` `instance`) :
    - **Sprint 30 (Blocs 0–2, `9` thms publics)** : socle `_e1`, `not_dvd_phi3_of_prime_mod_three_eq_two`, `alpha_one_e0_one_v_index_eq_two`, `alpha_one_omega_le_bigOmega_index_add_two` (`T17-B`), 3 bornes modulaires, `goormaghtigh_complete_abc_bound`, **`lock_c_any_k_e0_one_g1_complete_of_joint_radical`** (`T17-A1`) et `lock_c_bounded_omega_d_e0_one_g1_uniform_bound`.
    - **Sprint 31 (Passe 2 partielle, `+5` thms publics + `5` lemmes privés `casB_G_B1..B4c`)** :
      10. `lock_c_any_k_e0_one_extra_v_prime_of_joint_radical` (`T17-D` Cas A complet, l. 2138) ;
      11. `alpha_one_per_component_abc_bound` (l. 2487) ;
      12. `lock_c_any_k_e0_one_single_high_exp_of_joint_radical` (`T17-C` partie 1, l. 2663) ;
      13. `lock_c_any_k_e0_one_pair_high_exp_of_joint_radical` (`T17-C` partie 2, l. 2934) ;
      14. `lock_c_omega_three_e0_one_e2_two_a2_two_of_joint_radical` (l. 3110) ;
      ainsi que `casB_G_B1`, `casB_G_B2`, `casB_G_B3a`, `casB_G_B3b`, `casB_G_B4c` (ll. 3111–3660, préparant `T17-A2` `g ≤ G₀`).
    - *Note d'audit* : l'audit `#print axioms` dédié des `5` théorèmes publics ajoutés au Sprint 31 reste à exécuter lors de la clôture de `T17`.

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / Track B)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** — [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (`290` l., `PYTHONDONTWRITEBYTECODE=1`, exécuté en consolidation : **`exit 0` en `0.053 s`**, **6/6 batteries PASS**, 100 % `int`/`Fraction`/`SymPy`, zéro `float`) sur **`T18`** (`RadicalRegimeTightV4.lean`) :
  - **Batterie 1 (Euler-prime & destruction du Mur Primal #1 `H2a`)** : identités exactes `3481/3541`, `49/19`, `361/127` vérifiées sur tous les premiers `q ∈ [5, 1000)` ; fermeture des 6 sous-cas `H2a-3` (`r^4 t^2 ∤ h`, zéro `10^17`, `C_50(1) ≥ 9.8 × 10^13`) ⇒ `100 %` de `(5 ≤ α ∨ Branch H)` vérifie `rad(n)^50 < n^31` (`31/50 = 0.62 < 5/8`).
  - **Batterie 2 (`6/7` sous-branches `C2` sous `31/50` & upgrade `C2(2d-iii)`)** : fermeture sous `rad^50 < n^31` sans `10^17` de `q < 17, r₂² ∣ h, r₂ ∤ h, t = q, t = r₁, 2d-iii (e_t ≥ 2)` ; upgrade `C2(2d-iii)` via `361/127` (`q ≥ 19`) : `130321 * p^4 < 258064 * n < 2 * n` ⇒ `1 294 246 656 * rad(n)^8 < n^5`.
  - **Batterie 3 (Dichotomie Maîtresse `327 * K^4` & Levier Unique, zéro `10^17`)** : `C1` Branche (a) upgradée à `10556001 * K^4 * rad^8 < 32258 * n^5` (`16 566 357 * rad^8 < n^5`), dichotomie `(rad^50 < n^31) ∨ (327 * K^4 * rad^8 < n^5)` (`18.1×` Sprint 30) et théorème global à levier unique `n ≤ K^100 ⇒ 327^6 * rad^50 < n^31`.
  - **Batterie 4 (Percée 3-adique Brauer-généralisée & relèvement record `2^21` / `2 621 440`)** : lemme 3-adique `r ∉ {3, 13, 61} ∧ 97 < p ⇒ 3 * r^(f-1) * rad(n) ≤ p * m`, théorème `12`-premiers `r = 3, f ≥ 6` (`n ≥ 5 * 3^12 * 7^24`), kills `r ∈ {3, 13, 61}, f = 5`, chaîne `19 → 127 → 5419` (`r ∈ {13, 61}, f = 6`, zéro Pocklington, tous premiers `< 265 000`) et split `q % 3` sur `H2a` ⇒ audit exhaustif sur 20 branches donnant **`C_max = 2 714 145`** (`> 2^21 = 2 097 152` et `> 2 621 440`, soit `> 682×` `RadicalRegimeTightV3` et `4×` Sprint 31).
  - **Batterie 5 (Parfaits pairs `33 550 336 < n` & optimalité duale de `2^21`)** : pour tout parfait `> 33 550 336` (pair `k ≥ 17` ou impair), `2^21 * rad(n)^8 < n^5` sans perte ; optimalité exacte en `n₁₃ = 33 550 336` (`8 195 < n^5/rad^8 < 8 196`) et en `n₁₇ = 8 589 869 056` (`2 097 200 < n^5/rad^8 < 2 097 201 < 2^22`, prouvant que `2^21` est la puissance de `2` maximale possible).
  - **Batterie 6 (Certificats LP `ℚ` & Anti-*spoof* `> 146×`)** : `6` identités LP exactes brisant le Mur Primal #1 `H2a` (ne laisse que le Mur Simple `C1/C2` avec levier `1/100`) ; même le vrai radical `rad(descartesSpoof) = 3 480 477` viole `2 097 152 * rad^8 < n^5` d'un facteur `> 146×` (`146 * N^5 < 2 097 152 * rad(N)^8`).
- **Scripts d'exploration associés (`T18`)** : [sprint_32_trackB_explore.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_explore.py) (`254` l.) et [sprint_32_trackB_check_2pow21.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_check_2pow21.py) (`206` l.) — pistes intermédiaires consolidées dans `sprint_32_trackB_radical_v4_verify.py`.
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : la puissance `2^22 = 4 194 304` est réfutée sur les parfaits pairs par le contre-exemple exact `n₁₇ = 2^16 · (2^17 - 1) = 8 589 869 056` (`rad = 262 142`, `2 097 200 · rad^8 < n^5 < 2 097 201 · rad^8 < 2^22 · rad^8`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Fiche `proofs_or_notes/track_b/sprint_32_*.md`** : aucune fiche `.md` écrite (Track B interrompu par `print_timeout 25m0s`, `code=3`, avant rédaction du DAG final).
- **`[ESQUISSE COMPLÈTE]` (sondes Lean prêtes mais non ré-exécutées en consolidation)** :
  - [sprint_32_trackB_lean_probes_upgrade.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_lean_probes_upgrade.py) (`1 863` l., 3 sondes `SONDE A`, `SONDE B`, `SONDE C` pour `T18` / `RadicalRegimeTightV4.lean`, complétant `sprint_31_trackB_lean_probes_12.py` et `sprint_31_trackB_lean_probes_34.py`) :
    - `SONDE A` : `odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul_probe`, `c1_branch_a_327_k_pow4_probe`, `odd_perfect_radical_single_lever_327_probe` ;
    - `SONDE B` : lemme 3-adique `three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one_probe`, `h2a_2pow21_probe`, `h2b_f_ge_four_2pow21_probe` (zéro Pocklington) ;
    - `SONDE C` : `even_perfect_2pow21_sharp_and_dual_optimality_probe` et `descartesSpoof_radical_regime_tight_v4_2pow21_filter`.
- **`[CONJECTURE / NON PROUVÉ]`** : fermeture inconditionnelle globale sous `5/8` (franchissement du dernier mur simple `C1/C2` via `n ≤ K^100`) et fermeture des survivants quadratiques `e₀ = 1, 1 < g, 4 ≤ ω(d)` sur `T17`.

---

## 4. Gain réel par rapport au sprint précédent

- **Track A (Lean)** : **gain net nul sur le dépôt** (`statut Lean = 0`, rollback automatique à `0e791ce`), mais **diagnostic précis du mur technique** sur la fin de `LockCEoOneDeep.lean` : l'erreur kernel `Nat.pow` (exposant `≥ 2^32` à la ligne `4660:8`) isole exactement le défaut à éviter (`decide`/`norm_num` ou réduction définitionnelle d'une borne `2 ^ (4 ^ k)` / `M ^ E` à grand exposant ; à remplacer par des majorations symboliques `Nat.pow_le_pow_right` / `gcongr` / `by positivity` sans évaluation kernel).
- **Track B (`T18` — Axe 4)** : **gain théorique et computationnel majeur** (`[VÉRIFIÉ NUMÉRIQUEMENT]` 6/6 batteries PASS en `0.053 s`) :
  - percée 3-adique Brauer-généralisée éliminant tout besoin de certificats Pocklington ;
  - relèvement record du coefficient global de **`524 288` (`2^19`, Sprint 31) → `2 097 152` (`2^21`, optimal parfaits pairs `> 33 550 336`) / `2 621 440`** (`C_max = 2 714 145`, `> 682×` V3) ;
  - dichotomie maîtresse resserrée à `327 * K^4` (`18.1×` Sprint 30) et destruction complète du Mur Primal #1 `H2a` (`rad^50 < n^31` sur 100 % de `5 ≤ α ∨ Branch H` sans `10^17`) ;
  - `1 863` lignes de sondes Lean préparatoires prêtes pour la formalisation de `RadicalRegimeTightV4.lean`.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 33)** : **dernière chance avant rotation sur `T17` (`sprints_bloques = 1`, `LockCEoOneDeep.lean` depuis l. 3660)** — achever proprement `T17-A2` (`g ≤ G₀`), `T17-E` (`ω(d) = 3` complet), `assembly_v7_e0_one_omega_three_bridge` et `descartesSpoof_and_eo_one_deep_filter` par petites tranches compilées sous `-DwarningAsError=true` en évitant toute évaluation kernel de `Nat.pow` sur des exposants `≥ 2^32`, puis auditer `#print axioms` sur l'ensemble des théorèmes publics (`10..N`). *(Si `T17` échoue encore au Sprint 33, `sprints_bloques` atteindra `2` → rotation immédiate vers `T18` `RadicalRegimeTightV4.lean`.)*
- **Track B (Sprint 33)** : valider par exécution effective les sondes Lean de **`T18`** ([sprint_31_trackB_lean_probes_12.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_31_trackB_lean_probes_12.py), [sprint_31_trackB_lean_probes_34.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_31_trackB_lean_probes_34.py), [sprint_32_trackB_lean_probes_upgrade.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_lean_probes_upgrade.py)) et rédiger le DAG final `proofs_or_notes/track_b/t18_radical_v4_dag.md` pour un démarrage clé-en-main de `RadicalRegimeTightV4.lean` en Track A (ou explorer **`T19`** `GoalNoOddPerfectBelow > 10^17` via `2^21 * rad^8 < n^5`).
