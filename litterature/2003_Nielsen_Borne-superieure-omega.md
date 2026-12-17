# Théorème 10 — Borne supérieure explicite de Nielsen en fonction de $\omega(N)$

- **Date :** 2003
- **Auteur :** Pace P. Nielsen
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** **Prouvé** (`Assumptions.Proofs.nielsen_upper_bound` et `instance : AssumeNielsenUpperBound` dans [Nielsen.lean](../assumptions/Assumptions/Proofs/Nielsen.lean), preuve 100 % sur `ℕ`, 0 `sorry`)

---

## Descriptif

Cet article rend **effectif** le théorème de finitude de Dickson ([1913_Dickson_Finitude-parfaits-impairs.md](1913_Dickson_Finitude-parfaits-impairs.md)) en améliorant la borne antérieure de Heath-Brown ($N < 4^{4^k}$) : tout nombre parfait impair $N$ possédant exactement $k = \omega(N)$ facteurs premiers distincts est strictement inférieur à $2^{4^k}$.

La preuve, d'à peine 9 pages et entièrement analytique/élémentaire, contrôle récursivement la taille de chaque facteur premier (et de son exposant) en exploitant l'écart entre $2$ et les produits partiels $\prod_{i=1}^{r} \frac{\sigma(p_i^{e_i})}{p_i^{e_i}}$.

**Exploitabilité :** C'est un résultat remarquablement propre et **formalisable en Lean 4 sans calcul massif**. Combiné aux bornes inférieures sur $N$ ([2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md)), il montre que tout nombre parfait impair doit avoir un nombre de facteurs premiers distincts qui croît au moins doublement logarithmiquement avec la borne inférieure sur $N$ (bien que les méthodes directes comme [2015_Nielsen_Borne-inferieure-omega-10.md](2015_Nielsen_Borne-inferieure-omega-10.md) donnent des bornes plus fortes sur $\omega(N)$).

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair, } \sigma(N) = 2N, \text{ et } k = \omega(N) \text{ désigne le nombre de ses facteurs premiers distincts, alors :}
$$

$$
N < 2^{4^k}.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1913_Dickson_Finitude-parfaits-impairs.md](1913_Dickson_Finitude-parfaits-impairs.md) (finitude de Dickson) ; inégalités élémentaires sur les produits $\prod \frac{p_i}{p_i - 1}$.
- **Résultats aval :** [2015_Nielsen_Borne-inferieure-omega-10.md](2015_Nielsen_Borne-inferieure-omega-10.md) (raffinements des bornes supérieures et étude des équations diophantiennes associées par Nielsen 2015).

---

## Référence bibliographique

- Nielsen, P. P. (2003). An upper bound for odd perfect numbers. *Integers: Electronic Journal of Combinatorial Number Theory*, 3, Paper A14, 9 pp. URL (EuDML) : <https://eudml.org/doc/125856>
