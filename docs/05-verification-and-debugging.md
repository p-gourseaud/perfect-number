# 05 — Vérification, débogage et workflow Git

Ce guide détaille comment auditer la validité formelle des preuves, diagnostiquer les erreurs Lean et maintenir un historique Git propre.

---

## 1. Audit d'intégrité des preuves

### Compilation complète
Avant toute validation finale ou commit :
```bash
lake build
```
Vérifier que :
- Le code de retour est `0`.
- Aucun avertissement inattendu (dépréciation, variable inutilisée, module sans `module`) n'apparaît.
- Les seuls avertissements `declaration uses 'sorry'` concernent explicitement `PerfectNumber.no_odd_perfect` et `PerfectNumber.infinite_even_perfect`.

### Vérification des axiomes (`#print axioms`)
Un théorème entièrement prouvé ne doit dépendre que des trois axiomes standards de Lean/Mathlib :
- `propext`
- `Classical.choice`
- `Quot.sound`

Si `sorryAx` apparaît, la preuve dépend (directement ou transitivement) d'un `sorry`. Si `Lean.ofReduceBool` apparaît, elle utilise `native_decide`.

Pour auditer un théorème sans modifier les fichiers suivis :
```bash
lake env lean --stdin <<'EOF'
import PerfectNumber
#print axioms PerfectNumber.euclid_euler
#print axioms PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes
EOF
```

### Inventaire rapide des `sorry`
```bash
grep -rn "\bsorry\b" PerfectNumber.lean PerfectNumber/
```

---

## 2. Débogage et diagnostic de performances

### Erreurs de types et d'unification
- Utiliser temporairement `show <but attendu>` pour vérifier que le but courant correspond à votre intuition.
- Activer temporairement les notations explicites si une coercition (`↑`) masque un problème :
  ```lean
  set_option pp.coercions true in
  set_option pp.explicit true in
  ```
- Inspecter le type exact d'un lemme Mathlib via `#check @NomDuLemme` dans une commande `lake env lean --stdin` (sans laisser `#check` dans les fichiers du dépôt).

### Diagnostic de tactiques lentes ou qui échouent
- Profiler une déclaration lente :
  ```lean
  set_option profiler true in
  theorem ...
  ```
- Comprendre ce que fait `simp` :
  ```lean
  set_option trace.Meta.Tactic.simp.rewrite true in
  ```
- Si une preuve approche la limite `maxHeartbeats`, ne pas augmenter `maxHeartbeats` par réflexe : **découper la preuve** en lemmes intermédiaires plus petits.

---

## 3. Workflow Git et Conventional Commits

Utiliser systématiquement le format **Conventional Commits** :
- `feat:` ajout d'un nouveau théorème, lemme significatif ou module (ex. `feat(odd): prove Euler's form for odd perfect numbers`).
- `fix:` correction d'une preuve, d'un import ou d'un avertissement.
- `docs:` ajout ou mise à jour de `README.md`, `docs/`, `AGENTS.md` ou docstrings.
- `refactor:` simplification ou découpage de preuves existantes sans changer les énoncés.
- `chore:` mise à jour de `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` ou outillage.

Ne jamais commiter `.lake/` ni de fichiers temporaires de test.
