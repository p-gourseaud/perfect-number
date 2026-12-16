# Théorème 03 — Test de primalité de Lucas–Lehmer pour les nombres de Mersenne

- **Date :** 1878 (Édouard Lucas) ; 1930 (Derrick Henry Lehmer, preuve complète et formulation moderne)
- **Auteurs :** Édouard Lucas ; Derrick Henry Lehmer
- **Volet :** Nombres parfaits pairs (nombres premiers de Mersenne)
- **Statut dans ce dépôt Lean :** Déjà disponible dans Mathlib (`Mathlib.NumberTheory.LucasLehmer`)

---

## Descriptif

Le test de Lucas–Lehmer fournit un critère déterministe, nécessaire et suffisant, de primalité pour les nombres de Mersenne $M_p = 2^p - 1$ (avec $p$ premier impair), en $O(p)$ opérations de mise au carré modulo $M_p$.

Via le théorème d'Euclide–Euler ([1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md)), ce test est l'outil central qui a permis de découvrir la quasi-totalité des grands nombres parfaits pairs connus (52 connus à ce jour, le plus grand étant issu de $M_{136\,279\,841}$ découvert en octobre 2024).

**Exploitabilité :** Très utile pour certifier en Lean 4 de nouveaux exemples concrets de nombres parfaits pairs (grâce à `Mathlib.NumberTheory.LucasLehmer`), mais purement algorithmique : il ne fournit pas d'argument d'infinité pour `infinite_even_perfect`.

---

## Énoncé formel (LaTeX)

$$
\text{Soit } p \in \mathbb{P} \text{ un nombre premier impair } (p \ge 3) \text{ et } M_p = 2^p - 1.
\text{ On définit la suite } (s_k)_{k \ge 0} \text{ par :}
$$

$$
s_0 = 4, \qquad s_{k+1} = s_k^2 - 2.
$$

$$
\text{Alors :} \qquad
M_p \in \mathbb{P} \;\Longleftrightarrow\; M_p \mid s_{p-2}.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md) (lien avec les nombres parfaits pairs) ; arithmétique de l'anneau $\mathbb{Z}[\sqrt{3}]$ et suites de Lucas.
- **Résultats aval :** Certification computationnelle des nombres premiers de Mersenne et des nombres parfaits pairs.

---

## Références bibliographiques

1. Lucas, É. (1878). Théorie des fonctions numériques simplement périodiques. *American Journal of Mathematics*, 1(2–4), 184–240 et 289–321. DOI (partie 1) : <https://doi.org/10.2307/2369308> ; DOI (partie 2) : <https://doi.org/10.2307/2369311>
2. Lehmer, D. H. (1930). An extended theory of Lucas' functions. *Annals of Mathematics*, 31(3), 419–448. DOI : <https://doi.org/10.2307/1968235>
