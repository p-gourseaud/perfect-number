# Théorème 14 — Nombre minimal de facteurs premiers distincts ($\omega(N) \ge 10$)

- **Date :** 2015
- **Auteur :** Pace P. Nielsen
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** Non formalisé (preuve combinant analyse diophantienne et recherche assistée par ordinateur)

---

## Descriptif

Pace P. Nielsen démontre qu'un éventuel nombre parfait impair possède au moins **10 facteurs premiers distincts** ($\omega(N) \ge 10$), améliorant sa propre borne antérieure $\omega(N) \ge 9$ (2007) ainsi que toute la lignée remontant à Sylvester (1888, [1888_Sylvester_Facteurs-premiers-parfaits-impairs.md](1888_Sylvester_Facteurs-premiers-parfaits-impairs.md)).

La preuve combine une étude approfondie des équations diophantiennes en fractions unitaires issues de $\sigma(N)/N = 2$, des améliorations des bornes supérieures à $\omega(N)$ fixé ([2003_Nielsen_Borne-superieure-omega.md](2003_Nielsen_Borne-superieure-omega.md)), et une exploration systématique d'arbres de factorisations par ordinateur.

**Exploitabilité :** Meilleure borne inférieure publiée à ce jour sur $\omega(N)$. Elle resserre les contraintes sur un éventuel contre-exemple mais, comme les bornes d'Ochem–Rao ([2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md)), ne fournit pas à elle seule de contradiction globale pour `PerfectNumber.no_odd_perfect`.

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors :}
$$

$$
\omega(N) \ge 10,
$$

où $\omega(N)$ désigne le nombre de facteurs premiers distincts de $N$.

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler), [1888_Sylvester_Facteurs-premiers-parfaits-impairs.md](1888_Sylvester_Facteurs-premiers-parfaits-impairs.md) (Sylvester), [2003_Nielsen_Borne-superieure-omega.md](2003_Nielsen_Borne-superieure-omega.md) (Nielsen 2003).
- **Résultats aval :** [2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md) (étude des *spoofs* et barrière d'obstruction).

---

## Référence bibliographique

- Nielsen, P. P. (2015). Odd perfect numbers, Diophantine equations, and upper bounds. *Mathematics of Computation*, 84(295), 2549–2567. DOI : <https://doi.org/10.1090/S0025-5718-2015-02941-X>
