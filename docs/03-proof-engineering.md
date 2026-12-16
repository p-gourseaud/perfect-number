# 03 — Ingénierie de preuves en Lean 4

Ce guide rassemble les stratégies et tactiques recommandées pour écrire des preuves robustes, rapides et maintenables en Lean `v4.37.0` + Mathlib `v4.37.0`.

---

## 1. Méthode générale de développement d'une preuve

Le principe directeur est de **faire du compilateur Lean un juge déterministe** : seule une preuve qui compile sans `sorry` ni axiome non standard est validée.

1. **Séparer l'exploration informelle de la formalisation** : établir d'abord la stratégie mathématique complète sur papier (cas limites `n = 0`, `n = 1`, `c = 0`, types `ℕ` vs `ℤ`, test anti-*spoof* sur `descartesSpoof`) avant de toucher aux tactiques Lean.
2. **Découper en lemmes atomiques** : ne pas attaquer un théorème complexe d'un seul bloc ; le décomposer en sous-lemmes autonomes (`have`, lemmes `private` ou publics) compilables indépendamment.
3. **Chercher d'abord dans Mathlib** avant d'écrire un lemme générique (voir le skill `mathlib-search`).
4. **Compiler à chaque étape** (`lake build <Bibliotheque>.<Module>` ou `lake env lean <fichier>.lean`) pour valider chaque sous-but dès qu'il est écrit.
5. **Ne pas tourner en boucle** : si une tactique échoue après 3 essais raisonnés, inspecter l'état exact des buts (`goals`), reformuler le lemme intermédiaire ou demander un angle mathématique alternatif.
6. **Nettoyer** la preuve une fois verte : remplacer les `simp` larges non terminaux par `simp only [...]` ou `rw [...]`, supprimer toute tactique interactive (`exact?`, `apply?`, `simp?`, `#check`).

Pour l'orchestration multi-agents (`proof-planner`, `math-strategist`, `lean-prover`, `proof-auditor`) et l'isolation des pistes risquées, voir [docs/06-multi-agent-lean-workflow.md](06-multi-agent-lean-workflow.md).

---

## 2. Boîte à outils des tactiques modernes

| Besoin | Tactiques recommandées | Notes |
| :--- | :--- | :--- |
| Arithmétique linéaire (`ℕ`, `ℤ`) | `omega`, `lia` | `omega` gère très bien les inégalités, `Nat.sub`, modulos constants et disjonctions linéaires |
| Calcul numérique concret | `norm_num`, `decide` | `decide` pour des prédicats décidables finis (`Nat.Prime 7`, `Nat.Perfect 6`) |
| Identités algébriques | `ring`, `ring_nf` | Ne pas oublier les cast éventuels vers `ℤ` / `ℚ` avant `ring` si soustraction présente |
| Positivité / non-nullité | `positivity` | Ferme automatiquement `0 < 2 ^ k`, `0 < mersenne (k + 1)`, `a ≠ 0`, etc. |
| Réécriture ciblée | `rw [...]`, `simp only [...]` | Plus rapide et plus stable aux mises à jour Mathlib qu'un `simp` nu |
| Preuves par chaînes d'égalités / inégalités | `calc` | Rend les manipulations algébriques lisibles et faciles à déboguer |
| Automatisation générale | `grind`, `aesop` | Utiles pour fermer des buts logiques/congruences simples sans boilerplate |
| Décomposition d'hypothèses | `rcases`, `obtain`, `rintro` | Préférer `obtain ⟨k, hk, rfl⟩ := h` pour nommer clairement les témoins |

---

## 3. Pièges classiques et comment les éviter

### `simp` non terminal
- **Mauvais** : utiliser `simp` au milieu d'une preuve puis continuer avec d'autres tactiques. Une mise à jour de Mathlib peut changer le but intermédiaire et casser la preuve.
- **Bon** : n'utiliser `simp` nu que comme tactique **terminale** (qui ferme le but), ou utiliser `simp only [...]` / `rw [...]` en cours de preuve.

### Soustraction tronquée sur `ℕ`
- En Lean, `(a - b : ℕ) = 0` dès que `a ≤ b`. Cela bloque `ring` et complique `rw`.
- **Solutions** :
  - Utiliser `Nat.sub_add_cancel` (avec une preuve `b ≤ a`) pour éliminer les soustractions.
  - Travailler avec `k + 1` plutôt que `p - 1` (comme dans `mersenne (k + 1)` et `2 ^ k`).
  - Passer temporairement dans `ℤ` via `zify` quand des différences algébriques apparaissent.

### Preuves par contradiction ou contraposée
- Utiliser `by_contra h` ou `contrapose! h` pour transformer une négation complexe en hypothèse exploitable.
- Utiliser `absurd h₁ h₂` ou `exact h_not h` pour conclure proprement.

### Éviter les régressions de performance et les dépassements de `maxHeartbeats`
- Ne pas empiler `simp [*]` sur un contexte contenant de nombreuses hypothèses lourdes.
- Éviter `nlinarith` et `omega` dans un long bloc saturé de `let`-bindings (ex. `k := σ 1 (...) / p`) : extraire un lemme arithmétique pur ou conclure via `calc` + `Nat.mul_le_mul`.
- Ne jamais déclencher d'évaluation dans le noyau sur de grands entiers (`10 ^ 1500`, `σ 1 198585576189`, `decide` sur de grands `Nat.Coprime`, exposants littéraux $> 256$ dans `pow_mul`).
- Sur les buts contenant un type dépendant comme `P : OddPerfectParams n`, cibler la réécriture avec `conv_lhs => rw [P.hn_eq]` ou `conv_rhs => rw [P.hn_eq]`.
- Fermer rapidement les sous-buts triviaux (`by positivity`, `by omega`, `by decide`) pour éviter d'invoquer des tactiques coûteuses.
