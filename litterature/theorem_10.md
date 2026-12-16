# Théorème 10 — Borne supérieure explicite de Nielsen en fonction de $\omega(N)$

- **Date :** 2003
- **Auteur :** Pace P. Nielsen
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** Non encore formalisé — **Priorité 2** (preuve purement théorique, courte et sans ordinateur)

---

## Descriptif

Cet article rend **effectif** le théorème de finitude de Dickson ([theorem_05.md](theorem_05.md)) en améliorant la borne antérieure de Heath-Brown ($N < 4^{4^k}$) : tout nombre parfait impair $N$ possédant exactement $k = \omega(N)$ facteurs premiers distincts est strictement inférieur à $2^{4^k}$.

La preuve, d'à peine 9 pages et entièrement analytique/élémentaire, contrôle récursivement la taille de chaque facteur premier (et de son exposant) en exploitant l'écart entre $2$ et les produits partiels $\prod_{i=1}^{r} \frac{\sigma(p_i^{e_i})}{p_i^{e_i}}$.

**Exploitabilité :** C'est un résultat remarquablement propre et **formalisable en Lean 4 sans calcul massif**. Combiné aux bornes inférieures sur $N$ ([theorem_12.md](theorem_12.md)), il montre que tout nombre parfait impair doit avoir un nombre de facteurs premiers distincts qui croît au moins doublement logarithmiquement avec la borne inférieure sur $N$ (bien que les méthodes directes comme [theorem_14.md](theorem_14.md) donnent des bornes plus fortes sur $\omega(N)$).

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

- **Dépendances amont :** [theorem_05.md](theorem_05.md) (finitude de Dickson) ; inégalités élémentaires sur les produits $\prod \frac{p_i}{p_i - 1}$.
- **Résultats aval :** [theorem_14.md](theorem_14.md) (raffinements des bornes supérieures et étude des équations diophantiennes associées par Nielsen 2015).

---

## Référence bibliographique

- Nielsen, P. P. (2003). An upper bound for odd perfect numbers. *Integers: Electronic Journal of Combinatorial Number Theory*, 3, Paper A14, 9 pp. URL (EuDML) : <https://eudml.org/doc/125856>
