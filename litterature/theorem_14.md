# Théorème 14 — Nombre minimal de facteurs premiers distincts ($\omega(N) \ge 10$) et barrière des « spoofs »

- **Date :** 2015 (Pace P. Nielsen, $\omega(N) \ge 10$) ; 2022 (Andersen, Nielsen et al., *spoof perfect factorizations*)
- **Auteurs :** Pace P. Nielsen (2015) ; Nickolas Andersen, Spencer Durham, Michael J. Griffin, Jonathan Hales, Paul Jenkins, Ryan Keck, Hankun Ko, Grant Molnar, Eric Moss, Pace P. Nielsen et al. (2022)
- **Volet :** Nombres parfaits impairs (état de l'art et obstruction fondamentale)
- **Statut dans ce dépôt Lean :** Non formalisé (preuve assistée par ordinateur + analyse structurelle)

---

## Descriptif

Ce couple de publications résume à la fois l'**état de l'art** sur le nombre minimal de facteurs premiers distincts et l'**obstruction conceptuelle majeure** à la résolution du problème :

1. **Nielsen (2015)** prouve qu'un nombre parfait impair possède au moins **10 facteurs premiers distincts** ($\omega(N) \ge 10$, améliorant sa propre borne $\omega(N) \ge 9$ de 2007), en combinant des bornes diophantiennes sur les fractions unitaires avec une analyse exhaustive de cas.
2. **Andersen, Nielsen et al. (2022)** généralisent la notion historique de **nombre parfait « spoof »** (découverte par Descartes avec $198\,585\,576\,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$, où $22021 = 19^2 \cdot 61$ est traité *comme s'il était premier* dans la formule multiplicative $\tilde{\sigma}$). Ils exhibent **21 nouvelles factorisations *spoof* impaires** (dont des familles avec facteurs négatifs ou répétés) qui satisfont la quasi-totalité des contraintes connues sur les nombres parfaits impairs (forme d'Euler, Touchard, Sylvester, etc.).

**Exploitabilité (enseignement capital) :** L'existence des *spoofs* constitue une **barrière d'obstruction** analogue à la barrière de relativisation en complexité : **aucune preuve reposant uniquement sur la multiplicativité formelle de $\sigma$, les polynômes cyclotomiques ou les congruences locales ne peut démontrer `no_odd_perfect`**, car ces arguments restent valides pour les *spoofs* qui, eux, existent ! Toute preuve finale devra exploiter de manière essentielle la **primalité réelle** des facteurs (et leur non-factorisabilité).

---

## Énoncé formel (LaTeX)

**1. Borne sur $\omega(N)$ (Nielsen, 2015) :**

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors :}
$$

$$
\omega(N) \ge 10.
$$

**2. Existence de factorisations *spoof* impaires (Descartes ; Andersen–Nielsen et al., 2022) :**

Soit une factorisation formelle $F = \prod_{i=1}^{k} b_i^{e_i}$ d'entiers impairs (où les bases $b_i$ ne sont pas supposées premières ni distinctes) et $\tilde{\sigma}(F) = \prod_{i=1}^{k} \frac{b_i^{e_i + 1} - 1}{b_i - 1}$. Il existe des factorisations *spoof* non triviales satisfaisant :

$$
\tilde{\sigma}(F) = 2 \prod_{i=1}^{k} b_i^{e_i},
$$

par exemple le *spoof* de Descartes $F = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$ ($22021 = 19^2 \cdot 61$).

---

## Chaîne des preuves

- **Dépendances amont :** [theorem_02.md](theorem_02.md) (Euler), [theorem_04.md](theorem_04.md) (Sylvester), [theorem_10.md](theorem_10.md) (Nielsen 2003).
- **Résultats aval :** Définit la frontière actuelle de la recherche et les critères nécessaires à toute tentative sérieuse sur `PerfectNumber.no_odd_perfect`.

---

## Références bibliographiques

1. Nielsen, P. P. (2015). Odd perfect numbers, Diophantine equations, and upper bounds. *Mathematics of Computation*, 84(295), 2549–2567. DOI : <https://doi.org/10.1090/S0025-5718-2015-02941-X>
2. Andersen, N., Durham, S., Griffin, M. J., Hales, J., Jenkins, P., Keck, R., Ko, H., Molnar, G., Moss, E., Nielsen, P. P., et al. (2022). Odd, spoof perfect factorizations. *Journal of Number Theory*, 234, 31–47. DOI : <https://doi.org/10.1016/j.jnt.2021.07.028>
