# 01 — Projet Lean 4, Lake et système de modules (`v4.37.0`)

Ce guide décrit l'organisation technique du dépôt `perfect-number` avec **Lean `v4.37.0`**, **Lake** et **Mathlib `v4.37.0`**.

---

## 1. Fichiers de configuration clés

| Fichier | Rôle | Règle |
| :--- | :--- | :--- |
| `lean-toolchain` | Fixe la version exacte du compilateur Lean (`leanprover/lean4:v4.37.0`) | Toujours garder synchronisé avec la révision de `mathlib` dans `lakefile.toml` |
| `lakefile.toml` | Déclare le package, la bibliothèque `PerfectNumber` et la dépendance `mathlib` | Format TOML déclaratif ; ne pas dupliquer avec un `lakefile.lean` |
| `lake-manifest.json` | Verrouille les commits exacts de toutes les dépendances transitives | Toujours versionner dans Git pour la reproductibilité |
| `.gitignore` | Ignore `/.lake` | Ne jamais commiter `.lake/` (cache et artefacts compilés) |

---

## 2. Commandes Lake essentielles

### Récupérer le cache Mathlib précompilé
Toujours exécuter après un `git clone` ou une mise à jour de Mathlib pour éviter de recompiler Mathlib localement :
```bash
lake exe cache get
```

### Compiler tout le projet
```bash
lake build
```

### Compiler un module précis (itération rapide)
Lors du développement d'une preuve, cibler le module modifié plutôt que tout le projet :
```bash
lake build PerfectNumber.Basic
lake build PerfectNumber.OddPerfect
lake build PerfectNumber.EvenPerfect
```

### Vérifier un fichier isolé
Pour un contrôle rapide sans reconstruire d'autres cibles :
```bash
lake env lean PerfectNumber/OddPerfect.lean
```

---

## 3. Système de modules Lean `v4.37.0`

Mathlib `v4.37.0` utilise le système de modules de Lean 4. Tout fichier Lean du projet **doit** activer ce mode pour éviter les avertissements de compatibilité et bénéficier d'une compilation incrémentale propre.

### Structure obligatoire d'un fichier `.lean`

```lean
module

public import Mathlib.NumberTheory.Divisors
public import PerfectNumber.Basic

/-!
# Titre du module
Description courte.
-/

public section

namespace PerfectNumber

-- Déclarations publiques (théorèmes, définitions exportées)

private theorem helper_lemma : ... := ...

end PerfectNumber
```

### Bonnes pratiques sur les imports et la visibilité
- Placer `module` en **première ligne** du fichier.
- Utiliser `public import` pour les dépendances exposées dans les signatures publiques, et `import` (privé) si une dépendance n'est utilisée que dans le corps des preuves.
- Encadrer les déclarations exportées par `public section` (ou marquer explicitement `public theorem` / `public def`).
- Marquer `private` les lemmes strictement internes afin de ne pas polluer l'espace de noms `PerfectNumber`.
- Importer les modules Mathlib **les plus spécifiques possibles** (ex. `Mathlib.NumberTheory.Divisors` plutôt que `import Mathlib`) pour préserver des temps de compilation courts.

---

## 4. Mettre à jour Lean et Mathlib proprement

1. Mettre à jour `elan` si besoin : `elan self update`.
2. Vérifier la version de `lean-toolchain` utilisée par la révision cible de `mathlib4`.
3. Mettre à jour `lean-toolchain` et `rev = "..."` dans `lakefile.toml`.
4. Exécuter :
   ```bash
   lake update mathlib
   lake exe cache get
   lake build
   ```
5. Corriger les éventuelles dépréciations signalées par le compilateur avant de commiter `lean-toolchain`, `lakefile.toml` et `lake-manifest.json`.
