# Théorème 13 — Borne supérieure d'Acquaah–Konyagin sur le plus grand facteur premier

- **Date :** 2012
- **Auteurs :** Peter Acquaah ; Sergei Konyagin
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** **Prouvé** (`Assumptions.Proofs.acquaah_konyagin_upper_bound` et `instance : AssumeAcquaahKonyaginUpperBound` dans [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean), 0 `sorry`)

---

## Descriptif

Alors que la plupart des travaux cherchent des bornes *inférieures* sur les facteurs premiers d'un nombre parfait impair, Acquaah et Konyagin démontrent une **borne supérieure** remarquablement simple et élégante sur le plus grand facteur premier $P_1(N)$ en fonction de $N$ : $P_1(N) < (3N)^{1/3}$.

La preuve, longue de seulement quatre pages et entièrement élémentaire (sans ordinateur), distingue deux cas selon que $P_1(N)$ est ou non le premier d'Euler $p$ dans la décomposition $N = p^\alpha m^2$ ([1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md)), et exploite des estimations fines sur la divisibilité de $\sigma(N) = 2N$ combinées à l'inégalité $p \nmid m$.

**Exploitabilité :** Excellent candidat pour une formalisation complète en Lean 4 dans `PerfectNumber/OddPerfect.lean` (après la forme d'Euler [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md)). C'est aussi un exemple d'approche structurelle pure (borne supérieure sur $P_1(N)$) qui complète les bornes inférieures comme Goto–Ohno ([2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md](2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md)).

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors son plus grand facteur premier } P_1(N) \text{ vérifie :}
$$

$$
P_1(N) < (3N)^{1/3}.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler $N = p^\alpha m^2$).
- **Résultats aval :** Raffinements ultérieurs sur les bornes supérieures des composantes primaires (ex. $p^\alpha$, $P_2(N)$, $P_3(N)$) en fonction de $N$.

---

## Référence bibliographique

- Acquaah, P., & Konyagin, S. (2012). On prime factors of odd perfect numbers. *International Journal of Number Theory*, 8(6), 1537–1540. DOI : <https://doi.org/10.1142/S1793042112500935>
