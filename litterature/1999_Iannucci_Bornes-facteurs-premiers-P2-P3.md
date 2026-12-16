# Théorème 09 — Bornes d'Iannucci sur les deuxième et troisième plus grands facteurs premiers

- **Date :** 1999 (deuxième plus grand facteur premier) ; 2000 (troisième plus grand facteur premier)
- **Auteur :** Douglas E. Iannucci
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** Non formalisé (preuve assistée par ordinateur)

---

## Descriptif

Soient $P_1(N) > P_2(N) > P_3(N)$ les trois plus grands facteurs premiers distincts d'un éventuel nombre parfait impair $N$. Dans deux articles consécutifs publiés dans *Mathematics of Computation*, Iannucci établit que le deuxième plus grand facteur premier dépasse $10^4$ et que le troisième dépasse $100$ (améliorant les bornes antérieures de Pomerance et Hagis).

La méthode exploite les facteurs premiers des polynômes cyclotomiques $\Phi_d(q)$ divisant $\sigma(q^e)$ : supposer que $P_2(N)$ ou $P_3(N)$ est petit force une cascade de petits facteurs premiers dans $\sigma(N) = 2N$ qui aboutit à une contradiction d'abondance ($\sigma(N)/N > 2$) ou à une contradiction de divisibilité après exploration exhaustive d'un arbre de cas par ordinateur.

**Exploitabilité :** Ces bornes sont réutilisées comme briques de base dans les résultats ultérieurs de Goto–Ohno ([2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md](2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md)) et d'Ochem–Rao ([2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md)). En Lean 4, la structure combinatoire (arbre de cas fini) est théoriquement certifiable mais exige un gros effort de calcul formel.

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,
\text{ et si } P_1(N) > P_2(N) > P_3(N) \text{ désignent ses trois plus grands facteurs premiers distincts, alors :}
$$

$$
P_2(N) > 10^4
\qquad \text{et} \qquad
P_3(N) > 100.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler) ; factorisation des polynômes cyclotomiques $\Phi_d(q)$.
- **Résultats aval :** [2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md](2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md) (Goto–Ohno, $P_1(N) > 10^8$), [2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md) (Ochem–Rao, $N > 10^{1500}$).

---

## Références bibliographiques

1. Iannucci, D. E. (1999). The second largest prime divisor of an odd perfect number exceeds ten thousand. *Mathematics of Computation*, 68(228), 1749–1760. DOI : <https://doi.org/10.1090/S0025-5718-99-01126-6>
2. Iannucci, D. E. (2000). The third largest prime divisor of an odd perfect number exceeds one hundred. *Mathematics of Computation*, 69(230), 867–879. DOI : <https://doi.org/10.1090/S0025-5718-99-01127-8>
