# Théorème 14 — Nombre minimal de facteurs premiers distincts ($\omega(N) \ge 10$)

- **Date :** 2015
- **Auteur :** Pace P. Nielsen
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** Non formalisé (preuve combinant analyse diophantienne et recherche assistée par ordinateur)

---

## Descriptif

Pace P. Nielsen démontre qu'un éventuel nombre parfait impair possède au moins **10 facteurs premiers distincts** ($\omega(N) \ge 10$), améliorant sa propre borne antérieure $\omega(N) \ge 9$ (2007) ainsi que toute la lignée remontant à Sylvester (1888, [theorem_04.md](theorem_04.md)).

La preuve combine une étude approfondie des équations diophantiennes en fractions unitaires issues de $\sigma(N)/N = 2$, des améliorations des bornes supérieures à $\omega(N)$ fixé ([theorem_10.md](theorem_10.md)), et une exploration systématique d'arbres de factorisations par ordinateur.

**Exploitabilité :** Meilleure borne inférieure publiée à ce jour sur $\omega(N)$. Elle resserre les contraintes sur un éventuel contre-exemple mais, comme les bornes d'Ochem–Rao ([theorem_12.md](theorem_12.md)), ne fournit pas à elle seule de contradiction globale pour `PerfectNumber.no_odd_perfect`.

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

- **Dépendances amont :** [theorem_02.md](theorem_02.md) (forme d'Euler), [theorem_04.md](theorem_04.md) (Sylvester), [theorem_10.md](theorem_10.md) (Nielsen 2003).
- **Résultats aval :** [theorem_15.md](theorem_15.md) (étude des *spoofs* et barrière d'obstruction).

---

## Référence bibliographique

- Nielsen, P. P. (2015). Odd perfect numbers, Diophantine equations, and upper bounds. *Mathematics of Computation*, 84(295), 2549–2567. DOI : <https://doi.org/10.1090/S0025-5718-2015-02941-X>
