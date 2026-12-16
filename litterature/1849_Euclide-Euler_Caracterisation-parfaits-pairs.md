# Théorème 01 — Caractérisation des nombres parfaits pairs (Euclide–Euler)

- **Date :** v. 300 av. J.-C. (Euclide, sens suffisant) ; ~1747, publié en 1849 (Euler, sens nécessaire)
- **Auteurs :** Euclide d'Alexandrie ; Leonhard Euler
- **Volet :** Nombres parfaits pairs
- **Statut dans ce dépôt Lean :** Prouvé (`PerfectNumber.euclid_euler` dans [PerfectNumber/Basic.lean](../PerfectNumber/Basic.lean))

---

## Descriptif

Ce théorème fondateur caractérise entièrement l'ensemble des nombres parfaits pairs en les mettant en bijection avec les **nombres premiers de Mersenne** $M_p = 2^p - 1$.

- **Sens suffisant (Euclide)** : si $2^p - 1$ est premier, alors $\sigma(2^{p-1}(2^p - 1)) = \sigma(2^{p-1})\sigma(2^p - 1) = (2^p - 1) \cdot 2^p = 2 \cdot 2^{p-1}(2^p - 1)$.
- **Sens nécessaire (Euler)** : en écrivant tout nombre parfait pair sous la forme $n = 2^k m$ avec $k \ge 1$ et $m$ impair, la multiplicativité de $\sigma$ donne $(2^{k+1} - 1)\sigma(m) = 2^{k+1} m$, ce qui force $m = (2^{k+1}-1)j$ puis $j = 1$ et la primalité de $m = 2^{k+1} - 1$.

**Exploitabilité :** Ce résultat réduit intégralement la conjecture de l'infinité des nombres parfaits pairs (`PerfectNumber.infinite_even_perfect`) à l'infinité des nombres premiers de Mersenne (équivalence déjà formalisée dans `PerfectNumber/EvenPerfect.lean`).

---

## Énoncé formel (LaTeX)

$$
\forall n \in \mathbb{N}^*,\quad
\Bigl(2 \mid n \;\land\; \sigma(n) = 2n\Bigr)
\;\Longleftrightarrow\;
\exists p \in \mathbb{N}^*,\;
\Bigl(p \ge 2 \;\land\; (2^p - 1) \in \mathbb{P} \;\land\; n = 2^{p-1}(2^p - 1)\Bigr).
$$

---

## Chaîne des preuves

- **Dépendances amont :** Multiplicativité de la fonction somme des diviseurs $\sigma$ ; lemme d'Euclide sur les diviseurs premiers.
- **Résultats aval :** [1878_Lucas-Lehmer_Test-primalite-Mersenne.md](1878_Lucas-Lehmer_Test-primalite-Mersenne.md) (Lucas–Lehmer), [1983_Wagstaff_Heuristique-premiers-Mersenne.md](1983_Wagstaff_Heuristique-premiers-Mersenne.md) (heuristique de Wagstaff).

---

## Références bibliographiques

1. Euclide, *Éléments*, Livre IX, Proposition 36 (v. 300 av. J.-C.).
2. Euler, L. (1849 [rédigé v. 1747–1750]). *Tractatus de numerorum doctrina capita sedecim, quae supersunt* (Eneström E792). In *Commentationes arithmeticae collectae*, Vol. 2, pp. 503–575, Saint-Pétersbourg : Académie Impériale des Sciences. URL (Euler Archive) : <https://scholarlycommons.pacific.edu/euler-works/792/>
