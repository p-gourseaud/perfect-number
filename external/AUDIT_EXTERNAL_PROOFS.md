# Audit des preuves externes Lean 4 (`external/`)

- **Date de l'audit** : `18 décembre 2026`
- **Objectif** : épingler en **git submodules isolés** les preuves Lean 4 externes des conjectures majeures utilisées dans [assumptions/Assumptions/ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) (RH, GRH, ERH + Hecke/Artin, *abc*, *abc* effectif, `SharpHigherABC`, `MinimalFourTermException`, pont `NTermABC` `k = 4` et pont `JointRadicalBound`), vérifier leur compilation et leur pureté axiomatique (`#print axioms`) dans leurs toolchains respectives, et documenter factuellement la correspondance exacte de signatures — y compris les écarts théoriques résiduels — sans perturber le `lake build` racine (`v4.37.0`).

---

## 1. Architecture isolée (zéro régression sur `perfect-number`)

Les fichiers racines [`lakefile.toml`](../lakefile.toml) et [`lean-toolchain`](../lean-toolchain) (`v4.37.0`) restent **strictement inchangés** : `lake build` à la racine passe intégralement (**7 795 jobs**, `0 sorry` hors les 2 conjectures ouvertes `no_odd_perfect` et `infinite_even_perfect`).

| Composant | Rôle | Empreinte / Politique Git |
| :--- | :--- | :--- |
| `external/riemann-hypothesis` | Submodule Git de `leanprover-community/riemann-hypothesis` (`v4.37.0`) | `shallow = true` (~43 Mo sources, ~16 Go avec `.lake/` + caches Mathlib/TauCeti/grh) |
| `external/openai-math` | Submodule Git de `openai/math` (`v4.34.1`, 226 390 fichiers en amont) | `shallow = true`, **`update = none`** (initialisation *opt-in* en clone blobless + sparse-checkout ciblé : ~61 Mo pour les 1 894 modules étendus) |
| `external/verify-abc/` | Harnais Lake `v4.34.1` isolé (`lakefile.toml`, `lake-manifest.json`, `topo_build.py`, listes `abc_`, `four_term_`, `higher_abc_`, `erh_sparse_paths.txt`) | Compile les sources **non modifiées** de `external/openai-math/lean` contre le **même** commit Mathlib (`d13f23b723b8`) sans cloner/patcher les 32 dépendances tierces inutilisées par Families 383 & 384 |
| `external/bridges/CheckRH_GRH.lean` | Pont de signatures Lean `v4.37.0` : `Main.{riemannHypothesis, LFunction_eq_zero_re}` $\to$ `Assumptions.{RiemannHypothesisStmt, GeneralizedRiemannHypothesisStmt}` | Vérifié par `lake env lean` + `#print axioms` |
| `external/bridges/CheckABC.lean` | Pont de signatures Lean `v4.34.1` : `OAI.NumberTheory.ABC.{Main, Effective.Main}` $\to$ `Assumptions.{ABCConjectureStmt, EffectiveABCConjectureStmt}` | Vérifié par `lake env lean` + `#print axioms` |
| `external/bridges/CheckHigherABC.lean` | Pont complet Lean `v4.34.1` (`1 769` lignes, `0 sorry`) : Brownawell–Masser (`g ≤ 1`) par wronskien `3 × 3` + `minimal_four_term_exception` $\to$ correspondance définitionnelle exacte vers `Assumptions.FourTermABCConjectureStmt` (`k = 4`, `3 + ε`), **+ pont `LinearForms.jointRadicalBound` $\to$ `Assumptions.JointRadicalBoundStmt`** + audit `sharp_higher_abc` | Vérifié par `lake env lean` + `#print axioms` (`5/5` pures) |
| `external/bridges/CheckERH.lean` | Pont de signatures Lean `v4.34.1` : `OAI.NumberTheory.ExtendedRiemannHypothesis.{Main, FormalConjectures}` $\to$ RH, GRH primitif, ERH sur tout corps de nombres `K`, Hecke & Artin `L`-functions | Vérifié par `lake env lean` + `#print axioms` |
| [`scripts/verify_external_proofs.sh`](../scripts/verify_external_proofs.sh) | Script reproductible (`--rh`, `--abc`, `--four-term`, `--higher-abc`, `--erh`, `--all`, `--all-extended`, `--from-source`, `--batch-size`) | Protège la RAM via compilation par vagues topologiques (`topo_build.py`) et contrôle `#print axioms` multi-lignes |

---

## 2. Inventaire exact des dépôts épinglés et vérifications locales

### A. `external/riemann-hypothesis` — RH & GRH (Alpöge / Anthropic, édition `grh-lean`)

- **Dépôt** : <https://github.com/leanprover-community/riemann-hypothesis>
- **Commit épinglé** : `406bf42fd1aadbe53b8eb5dc31d6796bfd4dd0e6`
- **Toolchain** : `leanprover/lean4:v4.37.0` (**identique à `perfect-number`**)
- **Commit Mathlib** : `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (**identique bit à bit au `lake-manifest.json` de `perfect-number`** !)
- **Dépendances amont** : `mathlib` (`b19a33db3379`), `TauCeti` (`v4.37.0` / `8da081f38942`, 5 966 modules avec cache public), `literature-links` (`330833d6e53f`).
- **Volume** : **827 fichiers `.lean`** (`489 727` lignes, `43 Mo` de sources ; `0` occurrence non commentée de `sorry`, `axiom`, `admit`, `unsafe` ou `native_decide` dans `src/`).
- **Prérequis technique** : `scripts/lake-cache-get.py` exige **Python $\ge$ 3.11** (`tomllib`) ; sur un hôte en Python 3.10, `scripts/verify_external_proofs.sh` bascule automatiquement sur `uv run --python 3.12`.

#### Résultat de vérification locale (18 décembre 2026)

1. **Restauration des caches publics (`3 min 44 s`, exit `0`)** :
   - Mathlib `v4.37.0` (`b19a33db3379`) : `9 210` fichiers réutilisés localement (`0` téléchargement grâce au commit Mathlib identique à `perfect-number`).
   - TauCeti (`8da081f38942`) : `5 966` modules restaurés depuis `cache.taucetiproject.org`.
   - `grh-lean` (`406bf42fd1aa`) : `819/819` artefacts téléchargés avec `0` erreur SHA-256 et décompressés ; `lake build --no-build` validé (exit `0`).
2. **Retypage local de `src/Main.lean`** : `lake env lean src/Main.lean` — exit `0` en `18,2 s`.
3. **Pont de signatures et `#print axioms`** (`external/bridges/CheckRH_GRH.lean` — exit `0` en `11 s` en mode `module`, et confirmé en `2 min 27 s` par traversée complète hors-`module` des `.olean.private`) :
   ```text
   'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.RH.bridge_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.RH.bridge_generalizedRiemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

> **Note de sécurité importante (`CACHE.md`) :** télécharger et restaurer les `.olean` précompilés valide la correspondance cryptographique SHA-256 avec le build CI publié par la communauté Lean FRO / TauCeti, mais **ne constitue pas une recompilation indépendante depuis les sources**. Pour une vérification indépendante complète sur cette machine, lancer `./scripts/verify_external_proofs.sh --rh --from-source` (dans `tmux`, plusieurs heures).

---

### B. `external/openai-math` — Conjecture *abc*, *abc* effectif, `MinimalFourTermException`, `SharpHigherABC` (Family 383) & ERH / Hecke / Artin (Family 384)

- **Dépôt** : <https://github.com/openai/math>
- **Commit épinglé** : `d8a83e95f2784780115951f4e26343f0de305676`
- **Toolchain** : `leanprover/lean4:v4.34.1` (**incompatible avec `v4.37.0` → isolation stricte obligatoire**)
- **Commit Mathlib** : `d13f23b723b8a846827a245b89c10fc7d3f11612` (`8 908` fichiers Mathlib en cache officiel)
- **Structure amont** : monorepo géant de **226 390 fichiers** (`213 049` sous `lean/`, `13 341` sous `preprints/`), dont le `lean/lakefile.lean` déclare **33 dépendances Git externes** avec 16 patches automatiques (`post_update`).
- **Audit de clôture transitive (0 dépendance externe hors Mathlib, 0 primitive interdite)** :
  - **Family 383 — Classical & Effective *abc*** (`abc_sparse_paths.txt`) : **585 modules `OAI.*`** (`118 884` lignes).
  - **Family 383 étendue — `MinimalFourTermException`** (`four_term_sparse_paths.txt`) : **850 modules `OAI.*`** (`177 368` lignes).
  - **Family 383 étendue — `SharpHigherAbc`** (`higher_abc_sparse_paths.txt`) : **883 modules `OAI.*`** (`192 941` lignes) ; union `MinimalFourTermException ∪ SharpHigherAbc` = **1 075 modules `OAI.*`** uniques.
  - **Family 384 — ERH, GRH, RH & Hecke/Artin** (`erh_sparse_paths.txt`) : **1 081 modules `OAI.*`** (`199 784` lignes, dont `262` partagés avec `Vojta.Unbounded`).
  - **Scan anti-primitives interdites** : `0` occurrence non commentée de `sorry`, `axiom`, `admit`, `unsafe` ou `native_decide` sur la totalité des modules vérifiés (`585` modules *abc* + `1 894` modules uniques de l'extension `Four ∪ HigherAbc ∪ ERH`).
- **Garde-fou mémoire découvert empiriquement** : sur un hôte WSL à 32 cœurs / 19 Go RAM, un `lake build` direct lance 32 processus `lean` simultanés (risque OOM). Le harnais isolé [`external/verify-abc/topo_build.py`](verify-abc/topo_build.py) compile le DAG par **vagues topologiques bornées** (`--batch-size 4` ou `6`, avec `moreLeanArgs = ["-j", "1"]`), maintenant la RAM disponible autour de `13–14 Go / 19 Go`.

#### 1) Vague 1 — *abc* & *Effective abc* (`OAI.NumberTheory.ABC.{Main, Effective.Main}`) — **Compilé 100 % depuis les sources**

1. **Compilation intégrale (`batch_size = 6`, zéro cache projet)** : **585/585 modules `OAI.*`** (`118 884` lignes) compilés par le noyau Lean `v4.34.1` en **15 min 17 s** (`9 508` jobs Lake, exit `0` ; empreinte `8,7 Go` dont `7,7 Go` Mathlib).
2. **Pont de signatures et `#print axioms`** (`external/bridges/CheckABC.lean` — exit `0` en `10,9 s`, `0` avertissement) :
   ```text
   'OAI.NumberTheory.ABC.abc' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ABC.Effective.explicit_abc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ABC.bridge_classicalABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ABC.bridge_effectiveABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

#### 2) Vague 2 — `MinimalFourTermException` & `SharpHigherAbc` (`OAI.NumberTheory.Vojta.Unbounded`) — **Compilé 100 % depuis les sources**

1. **Compilation intégrale (`batch_size = 6`, zéro cache projet)** : **1 075/1 075 modules `OAI.*`** (union des 850 modules `Four.MinimalException` et 883 modules `SharpHigherAbc`) compilés par le noyau Lean `v4.34.1` en **34 min 16 s** (`5 765` jobs Lake, exit `0`).
2. **Ponts complets `k = 4` & `JointRadicalBound` et `#print axioms`** (`external/bridges/CheckHigherABC.lean`, `1 769` lignes — exit `0` en `21 s`, **`0` avertissement**, **`0 sorry`**) :
   - **Bloc 1 (`WronskianEngine`)** : moteur wronskien `3 × 3` et preuve formelle du **théorème de Brownawell–Masser** sur toute courbe plane irréductible non linéaire (`2 ≤ s.m`) de genre `g ≤ 1` (`s.m ≤ 3(s.r - 2)` si `s.g = 0`, `s.m ≤ 3 s.r` si `s.g = 1`).
   - **Bloc 2 (`exceptional_gt_three_imp_subsum`)** : pour tout `c > 3`, toute courbe de `Box c` est une droite (`s.m = 1`, `s.r ≤ 2`), donc le lieu exceptionnel `exceptional (3 + ε)` est **exclusivement contenu dans les 3 droites de sous-sommes nulles** (`1 + x₀ = 0`, `1 + x₁ = 0`, `x₀ + x₁ = 0`).
   - **Bloc 3 (`bridge_fourTermABC`)** : descente de hauteur projective `hgt` (via Bézout sur `Fin 4`) et du radical `rad` sur le sous-corps minimal `(⊥ : Num) ≃ ℚ` (`𝓞 (⊥ : Num) ≃+* ℤ`), établissant la spécialisation exacte **`k = 4` (exposant `2·4 - 5 + ε = 3 + ε`)** de `Assumptions.NTermABCConjectureStmt`.
   - **Bloc 4 (`bridge_jointRadicalBound`)** : spécialisation rationnelle de `OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` à `ι = Fin k`, `K = ℚ`, `u = 1` (minoration `log c_i ≤ height (a_i / c_i)` par Bézout, majoration `Gauge.mean (jointRad z) ≤ log (rad(∏ a_i b_i c_i))` via `radical_smul` et `𝓞 ℚ ≃+* ℤ`, et cas trivial `1 ≤ η`), établissant exactement `Assumptions.JointRadicalBoundStmt` :
   ```text
   'OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.HigherABC.bridge_fourTermABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.HigherABC.bridge_jointRadicalBound' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

#### 3) Vague 3 — ERH, GRH, RH & Hecke/Artin (`OAI.NumberTheory.ExtendedRiemannHypothesis.{Main, FormalConjectures}`) — **Compilé 100 % depuis les sources**

1. **Compilation intégrale (`batch_size = 6`, zéro cache projet)** : **1 081/1 081 modules `OAI.*`** (`199 784` lignes ; `262` réutilisés de Vague 2 + `819` nouveaux) compilés par le noyau Lean `v4.34.1` en **33 min 49 s** (`10 004` jobs Lake, exit `0` ; empreinte totale des Vagues 2 + 3 dans le harnais temporaire : `12 Go`, dont `7,3 Go` Mathlib `v4.34.1` et `4,1 Go` `.lake/build` `OAI.*`).
2. **Pont de signatures et `#print axioms`** (`external/bridges/CheckERH.lean` — exit `0` en `12 s`, **`0` avertissement**, **`0 sorry`**) :
   ```text
   'OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.GRH.generalized_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ERH.extended_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ERH.bridge_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ERH.bridge_primitiveGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ERH.bridge_dedekindERH' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

> **Note de prudence (*specification gap*) :** la compilation intégrale des 3 vagues ci-dessus prouve **sans recourir à aucun cache projet** que le noyau Lean `v4.34.1` accepte intégralement toutes les preuves et ponts ci-dessus sans axiome non standard. L'audit sémantique humain de l'architecture interne de `openai/math` reste néanmoins en cours dans la communauté mathématique ; c'est pourquoi les énoncés restent exposés comme hypothèses explicites (`Assume...`) dans `Assumptions`.

---

## 3. Matrice de couverture des 9 hypothèses de `ExternalConjectures.lean`

| Énoncé dans `assumptions/Assumptions/ExternalConjectures.lean` | Usage réel dans `strategy/` | Source externe | Correspondance formelle | Vérification locale |
| :--- | :--- | :--- | :--- | :--- |
| **`RiemannHypothesisStmt`** (`RiemannHypothesis`) | Hypothèse analytique (référence) | `external/riemann-hypothesis` (`Main.riemannHypothesis`) + `openai/math` (Family 384) | **Égalité définitionnelle (`rfl`)** via `CheckRH_GRH.lean` **et** `CheckERH.lean` | ✅ Vérifié sur **2 preuves indépendantes** (`v4.37.0` + `v4.34.1` 100 % sources) + `#print axioms` |
| **`GeneralizedRiemannHypothesisStmt`** (`DirichletCharacter.LFunction`) | Hypothèse analytique (référence) | `external/riemann-hypothesis` (`Main.LFunction_eq_zero_re`) + `openai/math` (caractères primitifs) | **Égalité définitionnelle (`rfl`)** via `CheckRH_GRH.lean` (+ `bridge_primitiveGRH` dans `CheckERH.lean`) | ✅ Vérifié sur `v4.37.0` + `v4.34.1` (100 % sources) + `#print axioms` |
| **`ABCConjectureStmt`** | Utilisé partout (Axes 1–5, `AssemblyStatusV4.lean`) | `external/openai-math` (`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`) | **Implication directe prouvée** (`CheckABC.lean`, `radical` égal par `rfl`) | ✅ **Compilé 100 % depuis les sources** (585 modules, 15 min 17 s) + `CheckABC.lean` + `#print axioms` |
| **`EffectiveABCConjectureStmt K`** | Hypothèse maîtresse de `AssemblyStatusV4.lean` | `external/openai-math` (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`) | **Implication directe prouvée** pour `K ε := (cutoff ε : ℝ) + 1` (`CheckABC.lean`, `cutoff` en tour d'exponentielles) | ✅ **Compilé 100 % depuis les sources** (585 modules, 15 min 17 s) + `CheckABC.lean` + `#print axioms` |
| **`FourTermABCConjectureStmt K4`** (spécialisation `k = 4`, `3 + ε`) | Consommé directement par `dris_narrow_band_four_term_abc_bounds` et `no_odd_perfect_alpha_one_of_four_term_abc_and_below` (`DrisNarrowBandTight.lean`) | `external/openai-math` (`MinimalFourTermException`) | **Égalité définitionnelle exacte** (`PerfectNumber_FourTermABCStmt`) prouvée par Brownawell–Masser (`g ≤ 1`) + `minimal_four_term_exception` dans `CheckHigherABC.lean` (`bridge_fourTermABC`) | ✅ **Compilé 100 % depuis les sources** (1 075 modules) + `CheckHigherABC.lean` (`0 sorry`, `0` warning) + `#print axioms` |
| **`JointRadicalBoundStmt`** (borne de radical joint sur `ℚ`, tout `k`) | Consommé directement par `Strategy.Proofs.LockCJointRadical` (fermeture Verrou C sur `d` indépendant de $\omega(v)$ dont `k = 3, e₀ ≤ 3, e₁ = e₂ = 1`, + borne polynomiale `K + 1` équations) | `external/openai-math` (`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound`) | **Égalité définitionnelle exacte** (`PerfectNumber_JointRadicalBoundStmt`) prouvée dans `CheckHigherABC.lean` (`bridge_jointRadicalBound`, `0 sorry`) | ✅ **Compilé 100 % depuis les sources** (1 075 modules) + `CheckHigherABC.lean` (`21 s`, `0` warning) + `#print axioms` (`5/5` pures) |
| **`NTermABCConjectureStmt K`** (Browkin–Brzeziński, `k ≥ 3`) | Uniquement spécialisé à `k = 3` (`effective_abc_of_nterm_abc`) et `k = 4` (`fourTermABC_of_nTermABC`) dans `DrisNarrowBandTight.lean` — **jamais `k ≥ 5`** | `external/openai-math` (`MinimalFourTermException` + `SharpHigherAbc`) | **✅ 100 % des usages dans `strategy/` prouvés :** `k = 3` via `CheckABC.lean` et `k = 4` via `CheckHigherABC.lean` (`FourTermABCConjectureStmt`). Pour `k ≥ 5`, `sharp_higher_abc` conserve une hypersurface exceptionnelle `P = 0` de dim $\ge 2$ (non réductible aux seules sous-sommes nulles sans un théorème de type Vojta/Schmidt complet). | ✅ **Compilé 100 % depuis les sources** (1 075 modules, 34 min 16 s) + `CheckHigherABC.lean` (`0 sorry`, `0` warning) + `#print axioms` |
| **`EffectiveLinnikERHStmt`** ($p \le C (\varphi(q)\log q)^2$) | **0 consommateur** dans `strategy/` (1 seule mention en commentaire dans `AlphaGeFiveStructure.lean`) | `external/openai-math` (Family 384 : `ERH` + `GRH` + `Hecke/Artin`) | **⚠️ Pont partiel (hypothèse ERH/GRH prouvée, déduction analytique manquante)** : `CheckERH.lean` vérifie `ERH` pour tout corps de nombres `K` et `GRH` primitif, mais ni `openai/math`, ni `riemann-hypothesis`, ni `PrimeNumberTheoremAnd` ne formalise la déduction analytique uniforme `GRH ⇒ p ≤ C (φ(q) log q)²` (produit de Hadamard + formule explicite lissée sur tous les caractères mod `q`, ~1 500–3 000 lignes). | ✅ **ERH + Hecke/Artin compilé 100 % depuis les sources** (1 081 modules, 33 min 49 s) + `CheckERH.lean` + `#print axioms` ; écart ERH $\to$ Linnik documenté |
| **`BakerExplicitABCStmt`** ($C \varepsilon^{-\omega(abc)}$) | Variante optionnelle uniquement (doublée partout par `EffectiveABC` dans `AssemblyStatusV4.lean`) | **Aucune preuve publique** (non impliqué par `openai/math`) | **❌ Conjecture strictement plus forte que *abc*** : `Effective.cutoff` de `openai/math` croît en tour d'exponentielles, pas en $\varepsilon^{-\omega(abc)}$. Aucune formalisation Lean 4 publique ne couvre Baker (2004). | ❌ Reste hypothèse ouverte dans `Assumptions` |

---

## 4. Commandes reproductibles et notes sur une intégration directe future

### Reproduire les vérifications localement

```bash
./scripts/verify_external_proofs.sh --rh                            # RH & GRH (v4.37.0, cache CI)
./scripts/verify_external_proofs.sh --abc --batch-size 6            # abc & Effective abc (v4.34.1, 585 modules)
./scripts/verify_external_proofs.sh --four-term --higher-abc --batch-size 6  # MinimalFourTermException + SharpHigherAbc + pont k=4 (1 075 modules)
./scripts/verify_external_proofs.sh --erh --batch-size 6            # ERH + GRH + Hecke/Artin (1 081 modules)
./scripts/verify_external_proofs.sh --all-extended --batch-size 6   # Suite complète (RH + abc + FourTerm + HigherABC + ERH)
```

### Note sur une intégration directe future (optionnelle)

- **Pour RH / GRH (`v4.37.0`)** : puisque `external/riemann-hypothesis` partage **exactement** Lean `v4.37.0` et le **même commit Mathlib `b19a33db3379`** que `perfect-number`, un branchement `[[require]]` dans `lakefile.toml` pour décharger `instance : AssumeRiemannHypothesis` et `instance : AssumeGeneralizedRiemannHypothesis` est **techniquement faisable dès aujourd'hui**, au prix d'ajouter ~16 Go de dépendances (`TauCeti` + `grh-lean`) au build de tout contributeur. Le choix actuel (submodule isolé) préserve volontairement la légèreté du dépôt principal.
- **Pour `openai/math` (`v4.34.1`)** : un branchement direct en `[[require]]` dans `perfect-number` (`v4.37.0`) nécessiterait soit de porter les modules concernés de Lean `v4.34.1` vers `v4.37.0`, soit d'attendre une édition communautaire portée en `v4.37.0` (analogue à `leanprover-community/riemann-hypothesis`), tout en tenant compte de l'audit sémantique humain en cours (*specification gap*).
- **Vérification alternative *upstream* via `comparator`** : si l'on souhaite exécuter `comparator` + `nanoda` directement dans `external/openai-math/lean` sur `ComparatorChallenges/{ClassicalABC,EffectiveABC,MinimalFourTermException,SharpHigherABC,ERH,HeckeArtin}.json`, suivre `external/openai-math/lean/ComparatorChallenges/README.md` (attention : `lake update` y clone et patche les 33 dépendances du monorepo et requiert `GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1` sur des builds très larges).
- **Analyse des techniques mathématiques et théorèmes intermédiaires réexploitables** : pour une cartographie détaillée des moteurs internes, théorèmes portables (`JointRadicalBound`, `PadicLogarithms`, `GaussValuation`, `ImaginaryQuadraticField`, `AlgHeight`), outils tactiques (`HasLogBound` / `scale_arith`, `Speed.lean`) et fausses pistes face aux 6 verrous résiduels d'`OddPerfect`, voir [`litterature/2026_Analyse-techniques-RH-abc-pour-OddPerfect.md`](../litterature/2026_Analyse-techniques-RH-abc-pour-OddPerfect.md).
