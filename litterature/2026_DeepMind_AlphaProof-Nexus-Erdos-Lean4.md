# Avancée IA + Lean 4 (DeepMind, oct. 2026) — AlphaProof Nexus et résolution formelle de problèmes ouverts d'Erdős

- **Date :** Octobre 2026 (*Science*) ; preprint mai 2026 (arXiv)
- **Auteurs :** Équipe Google DeepMind (AlphaProof Nexus)
- **Volet :** Méthodologie IA + Lean 4 en théorie des nombres et combinatoire
- **Statut de validation :** **Validé** (publication à comité de lecture dans *Science* + vérification intégrale par le noyau Lean 4)

---

## Descriptif

Publié dans *Science* en octobre 2026 (après un preprint arXiv de mai 2026), **AlphaProof Nexus** constitue la première étude évaluée par les pairs démontrant la résolution systématique de problèmes mathématiques ouverts par recherche de preuves guidée par IA en boucle fermée avec **Lean 4**.

Sur un banc de **353 problèmes ouverts d'Erdős** préalablement formalisés en Lean 4, le système a trouvé et formellement certifié des preuves complètes pour **9 problèmes ouverts** (dont deux restés sans solution pendant 56 ans, notamment des variantes du problème d'Erdős #12), compilant sans `sorry` dans le noyau Lean 4.

**Exploitabilité pour notre projet :**
- Ce travail ne porte pas directement sur les nombres parfaits, mais valide une **méthodologie opérationnelle directement transposable** à notre dépôt : décomposer des objectifs ouverts en sous-problèmes formalisés en Lean 4 (forme d'Euler, Touchard/Holdener, Sylvester, Acquaah–Konyagin, puis variantes conditionnelles sous *abc*/GRH) et itérer en boucle fermée contre `lake build` et `#print axioms` pour éliminer toute hallucination logique.

---

## Énoncé formel (LaTeX)

$$
\text{Bilan expérimental certifié en Lean 4 :}\qquad
9 \text{ problèmes ouverts d'Erdős résolus et vérifiés} \;/\; 353 \text{ problèmes formalisés évalués},
$$

avec vérification complète par le noyau Lean 4 (zéro `sorry`, axiomes standards uniquement).

---

## Chaîne des preuves

- **Dépendances amont :** Écosystème Lean 4 / Mathlib ; apprentissage par renforcement et recherche arborescente guidée par le compilateur.
- **Résultats aval :** Cadre méthodologique de référence pour les formalisations assistées par IA dans `PerfectNumber/`.

---

## Références bibliographiques

1. Google DeepMind (2026, octobre). *AlphaProof Nexus* (étude publiée dans *Science*). DOI : <https://doi.org/10.1126/science.aej2213>
2. Google DeepMind (2026, mai). *Advancing Mathematics Research with AI-Driven Formal Proof Search*. Preprint arXiv:2605.22763. DOI : <https://doi.org/10.48550/arXiv.2605.22763>
