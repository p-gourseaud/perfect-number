# Audit des preuves externes Lean 4 (`external/`)

- **Date de l'audit** : `18 décembre 2026`
- **Objectif** : épingler en **git submodules isolés** les preuves Lean 4 externes des conjectures majeures utilisées dans [assumptions/Assumptions/ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) (RH, GRH, *abc*, *abc* effectif), vérifier leur compilation et leur pureté axiomatique (`#print axioms`) dans leurs toolchains respectives, et documenter factuellement la correspondance exacte de signatures sans perturber le `lake build` racine (`v4.37.0`).

---

## 1. Architecture isolée (zéro régression sur `perfect-number`)

Les fichiers racines [`lakefile.toml`](../lakefile.toml) et [`lean-toolchain`](../lean-toolchain) (`v4.37.0`) restent **strictement inchangés** : `lake build` à la racine conserve exactement ses **7 625 jobs** (~7 s avec cache, `0 sorry` hors les 2 conjectures ouvertes `no_odd_perfect` et `infinite_even_perfect`).

| Composant | Rôle | Empreinte / Politique Git |
| :--- | :--- | :--- |
| `external/riemann-hypothesis` | Submodule Git de `leanprover-community/riemann-hypothesis` (`v4.37.0`) | `shallow = true` (~43 Mo sources, ~16 Go avec `.lake/` + caches Mathlib/TauCeti/grh) |
| `external/openai-math` | Submodule Git de `openai/math` (`v4.34.1`, 226 390 fichiers en amont) | `shallow = true`, **`update = none`** (initialisation *opt-in* en clone blobless + sparse-checkout ciblé : ~68 Mo pour les 585 modules *abc* + 1 081 modules ERH) |
| `external/verify-abc/` | Harnais Lake `v4.34.1` isolé (`lakefile.toml`, `lake-manifest.json`, `topo_build.py`, listes `*_sparse_paths.txt`) | Compile les sources **non modifiées** de `external/openai-math/lean` contre le **même** commit Mathlib (`d13f23b723b8`) sans cloner/patcher les 32 dépendances tierces inutilisées par Family 383 |
| `external/bridges/CheckRH_GRH.lean` | Pont de signatures Lean `v4.37.0` : `Main.{riemannHypothesis, LFunction_eq_zero_re}` $\to$ `Assumptions.{RiemannHypothesisStmt, GeneralizedRiemannHypothesisStmt}` | Vérifié par `lake env lean` + `#print axioms` |
| `external/bridges/CheckABC.lean` | Pont de signatures Lean `v4.34.1` : `OAI.NumberTheory.ABC.{Main, Effective.Main}` $\to$ `Assumptions.{ABCConjectureStmt, EffectiveABCConjectureStmt}` | Vérifié par `lake env lean` + `#print axioms` |
| [`scripts/verify_external_proofs.sh`](../scripts/verify_external_proofs.sh) | Script reproductible (`--rh`, `--abc`, `--erh`, `--all`, `--from-source`, `--batch-size`) | Protège la RAM via compilation par vagues topologiques (`topo_build.py`) |

---

## 2. Inventaire exact des dépôts épinglés

### A. `external/riemann-hypothesis` — RH & GRH (Alpöge / Anthropic, édition `grh-lean`)

- **Dépôt** : <https://github.com/leanprover-community/riemann-hypothesis>
- **Commit épinglé** : `406bf42fd1aadbe53b8eb5dc31d6796bfd4dd0e6`
- **Toolchain** : `leanprover/lean4:v4.37.0` (**identique à `perfect-number`**)
- **Commit Mathlib** : `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (**identique bit à bit au `lake-manifest.json` de `perfect-number`** !)
- **Dépendances amont** : `mathlib` (`b19a33db3379`), `TauCeti` (`v4.37.0` / `8da081f38942`, 5 966 modules avec cache public), `literature-links` (`330833d6e53f`).
- **Volume** : **827 fichiers `.lean`** (`489 727` lignes, `43 Mo` de sources ; `0` occurrence non commentée de `sorry`, `axiom`, `admit`, `unsafe` ou `native_decide` dans `src/`).
- **Prérequis technique** : `scripts/lake-cache-get.py` exige **Python $\ge$ 3.11** (`tomllib`) ; sur un hôte en Python 3.10, `scripts/verify_external_proofs.sh` bascule automatiquement sur `uv run --python 3.12`.

#### Résultat de vérification locale (18 décembre 2026)

1. **Restauration des caches publics (3 min 44 s, exit 0)** :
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

### B. `external/openai-math` — Conjecture *abc*, *abc* effectif (Family 383) et ERH (Family 384)

- **Dépôt** : <https://github.com/openai/math>
- **Commit épinglé** : `d8a83e95f2784780115951f4e26343f0de305676`
- **Toolchain** : `leanprover/lean4:v4.34.1` (**incompatible avec `v4.37.0` → isolation stricte obligatoire**)
- **Commit Mathlib** : `d13f23b723b8a846827a245b89c10fc7d3f11612` (`8 908` fichiers Mathlib en cache officiel)
- **Structure amont** : monorepo géant de **226 390 fichiers** (`213 049` sous `lean/`, `13 341` sous `preprints/`), dont le `lean/lakefile.lean` déclare **33 dépendances Git externes** avec 16 patches automatiques (`post_update`).
- **Découverte clé de l'audit de clôture transitive** :
  - **Family 383 (`OAI.NumberTheory.ABC.Main` + `OAI.NumberTheory.ABC.Effective.Main`)** : exactement **585 modules `OAI.*`** (`118 884` lignes ; `0` occurrence non commentée de `sorry`/`axiom`/`admit`/`unsafe`/`native_decide`) et **0 dépendance externe hors Mathlib** !
  - **Family 384 (`OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`)** : exactement **1 081 modules `OAI.*`** (`199 784` lignes) et **0 dépendance externe hors Mathlib** !
  - L'union des deux représente seulement **1 414 fichiers** (`0,66 %` du dépôt `lean/`, `68 Mo` en sparse-checkout blobless).
- **Garde-fou mémoire découvert empiriquement** : sur un hôte WSL à 32 cœurs / 19 Go RAM, un `lake build` direct lance 32 processus `lean` simultanés (risque OOM). Le harnais isolé [`external/verify-abc/topo_build.py`](verify-abc/topo_build.py) compile le DAG par **vagues topologiques bornées** (`--batch-size 4` ou `6`, avec `moreLeanArgs = ["-j", "1"]`), maintenant la RAM utilisée autour de ~5–6 Go.

#### Résultat de vérification locale (18 décembre 2026) — **Compilé 100 % depuis les sources**

1. **Préparation Mathlib `v4.34.1` (`d13f23b723b8`)** : `lake exe cache get` dans le harnais `verify-abc/` — `8 908/8 908` fichiers Mathlib décompressés en `2 min 40 s`.
2. **Compilation intégrale depuis les sources de Family 383** (`OAI.NumberTheory.ABC.Main` + `OAI.NumberTheory.ABC.Effective.Main`, **zéro cache projet**) par vagues topologiques (`batch_size = 6`, `moreLeanArgs = ["-j", "1"]`) :
   - **585/585 modules `OAI.*`** (`118 884` lignes) compilés localement par le noyau Lean `v4.34.1` en **15 min 17 s** (`9 508` jobs Lake, exit `0`, pic RAM maîtrisé à ~5–6 Go / 19 Go disponibles).
   - Empreinte disque du harnais compilé : `8,7 Go` au total (`7,7 Go` Mathlib `v4.34.1` + `1,1 Go` d'artefacts `OAI.NumberTheory.ABC`).
3. **Pont de signatures et `#print axioms`** (`external/bridges/CheckABC.lean` — exit `0` en `10,9 s`, zéro avertissement) :
   ```text
   'OAI.NumberTheory.ABC.abc' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
   'OAI.NumberTheory.ABC.Effective.explicit_abc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ABC.bridge_classicalABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   'ExternalBridge.ABC.bridge_effectiveABC' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

> **Note de prudence (*specification gap*) :** la compilation intégrale ci-dessus prouve **sans recourir à aucun cache projet** que le noyau Lean `v4.34.1` accepte intégralement les preuves de `abc.variants.lt_constant_mul` et `Effective.explicit_abc_bound`, que `OAI.NumberTheory.ABC.radical` coïncide définitionnellement (`rfl`) avec `Assumptions.radical`, et qu'aucun axiome non standard n'intervient. L'audit sémantique humain de l'architecture interne de `openai/math` reste néanmoins en cours dans la communauté mathématique ; c'est pourquoi les énoncés restent exposés comme hypothèses explicites (`Assume...`) dans `Assumptions`.

---

## 3. Matrice de couverture des 7 hypothèses de `ExternalConjectures.lean`

| Énoncé dans `assumptions/Assumptions/ExternalConjectures.lean` | Source externe | Correspondance formelle | Vérification locale |
| :--- | :--- | :--- | :--- |
| **`RiemannHypothesisStmt`** (`RiemannHypothesis`) | `external/riemann-hypothesis` (`Main.riemannHypothesis`) | **Égalité définitionnelle (`rfl`)** via `CheckRH_GRH.lean` | ✅ Cache CI + retypage `Main.lean` + `#print axioms` (`[propext, Classical.choice, Quot.sound]`) |
| **`GeneralizedRiemannHypothesisStmt`** (`DirichletCharacter.LFunction`) | `external/riemann-hypothesis` (`Main.LFunction_eq_zero_re`) | **Égalité définitionnelle (`rfl`)** via `CheckRH_GRH.lean` | ✅ Cache CI + retypage `Main.lean` + `#print axioms` (`[propext, Classical.choice, Quot.sound]`) |
| **`ABCConjectureStmt`** | `external/openai-math` (`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`) | **Implication directe prouvée** (`CheckABC.lean`, `radical` égal par `rfl`) | ✅ **Compilé 100 % depuis les sources** (585 modules, 15 min 17 s) + `CheckABC.lean` + `#print axioms` (`[propext, Classical.choice, Quot.sound]`) |
| **`EffectiveABCConjectureStmt K`** | `external/openai-math` (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`) | **Implication directe prouvée** pour `K ε := (cutoff ε : ℝ) + 1` (`CheckABC.lean`, `cutoff` en tour d'exponentielles) | ✅ **Compilé 100 % depuis les sources** (585 modules, 15 min 17 s) + `CheckABC.lean` + `#print axioms` (`[propext, Classical.choice, Quot.sound]`) |
| **`BakerExplicitABCStmt`** ($C \varepsilon^{-\omega(abc)}$) | Non couvert par `openai/math` | **Écart mathématique** : `Effective.cutoff` est une tour d'exponentielles, non une borne polynomiale en $\varepsilon^{-\omega}$ | ❌ Reste hypothèse ouverte dans `Assumptions` |
| **`NTermABCConjectureStmt`** (Browkin–Brzeziński sans sous-somme nulle) | `openai/math` (`SharpHigherABC.lean` / `Vojta.Unbounded.sharp_higher_abc`) | **Écart de signature** : `sharp_higher_abc` exclut une **hypersurface homogène existentielle** `P ≠ 0` (`MvPolynomial.aeval a P ≠ 0`, `P = 1` seulement pour `n = 2`), strictement plus faible que l'exclusion des seules sous-sommes nulles | ❌ Non impliqué directement ; reste hypothèse dans `Assumptions` |
| **`EffectiveLinnikERHStmt`** ($p \le C (\varphi(q)\log q)^2$) | `openai/math` (`OAI.NumberTheory.ERH.extended_riemann_hypothesis`) | **Écart de signature** : `openai/math` prouve l'annulation sur $\operatorname{Re}(s) = 1/2$ de tout prolongement analytique `IsDedekindZeta K Z`, pas directement la borne explicite de Linnik–Bach–Lagarias–Odlyzko | ⚠️ ERH compilable via `--erh` (1 081 modules), mais la déduction analytique ERH $\Rightarrow$ Linnik effectif reste à formaliser |

---

## 4. Note sur une intégration directe future (optionnelle)

- **Pour RH / GRH (`v4.37.0`)** : puisque `external/riemann-hypothesis` partage **exactement** Lean `v4.37.0` et le **même commit Mathlib `b19a33db3379`** que `perfect-number`, un branchement `[[require]]` dans `lakefile.toml` pour décharger `instance : AssumeRiemannHypothesis` et `instance : AssumeGeneralizedRiemannHypothesis` est **techniquement faisable dès aujourd'hui**, au prix d'ajouter ~16 Go de dépendances (`TauCeti` + `grh-lean`) au build de tout contributeur. Le choix actuel (submodule isolé) préserve volontairement la légèreté du dépôt principal.
- **Pour *abc* / *Effective abc* (`v4.34.1`)** : un branchement direct en `[[require]]` dans `perfect-number` (`v4.37.0`) nécessiterait soit de porter les 585 modules de Family 383 de Lean `v4.34.1` vers `v4.37.0`, soit d'attendre une édition communautaire portée en `v4.37.0` (analogue à `leanprover-community/riemann-hypothesis`), tout en tenant compte de l'audit sémantique humain en cours sur `openai/math` (*specification gap*).
- **Vérification alternative *upstream* via `comparator`** : si l'on souhaite exécuter `comparator` + `nanoda` directement dans `external/openai-math/lean` sur `ComparatorChallenges/{ClassicalABC,EffectiveABC}.json`, suivre `external/openai-math/lean/ComparatorChallenges/README.md` (attention : `lake update` y clone et patche les 33 dépendances du monorepo et requiert `GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1` sur des builds très larges).
