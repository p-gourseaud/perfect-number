# Théorème 15 — Classification des factorisations « spoof » impaires et barrière d'obstruction

- **Date :** 2022
- **Auteurs :** Nickolas Andersen, Spencer Durham, Michael J. Griffin, Jonathan Hales, Paul Jenkins, Ryan Keck, Hankun Ko, Grant Molnar, Eric Moss, Pace P. Nielsen et al. (BYU Computational Number Theory Group)
- **Volet :** Nombres parfaits impairs (obstruction fondamentale)
- **Statut dans ce dépôt Lean :** Non formalisé (classification computationnelle + cadre conceptuel)

---

## Descriptif

En 1638, René Descartes remarqua que le nombre impair $198\,585\,576\,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$ serait parfait si son facteur composé $22021 = 19^2 \cdot 61$ était premier : en appliquant formellement la formule multiplicative $\tilde{\sigma}$ à cette factorisation, on obtient $\tilde{\sigma}(F) = 2F$. Un tel objet est appelé une **factorisation parfaite « spoof »** (*spoof perfect factorization*).

Andersen, Nielsen et al. (2022) formalisent rigoureusement cette notion (en autorisant des bases impaires non premières, éventuellement répétées ou négatives) et classifient exhaustivement **toutes les factorisations *spoof* impaires, primitives et non triviales ayant strictement moins de 7 bases** : il en existe exactement **21 au total** (incluant l'exemple historique de Descartes et celui de Voight à base négative, soit **19 nouvelles**).

**Exploitabilité (enseignement capital) :** L'existence de ces 21 *spoofs* constitue une **barrière d'obstruction** méthodologique majeure : ils satisfont la quasi-totalité des contraintes multiplicatives, cyclotomiques et de congruence connues sur les nombres parfaits impairs (forme d'Euler, Touchard, Sylvester, etc.). **Conséquence :** aucune preuve reposant uniquement sur la multiplicativité formelle de $\sigma$ et des congruences locales ne peut démontrer `PerfectNumber.no_odd_perfect` ; toute démonstration devra exploiter de manière essentielle la **primalité véritable** (et la non-factorisabilité) des facteurs.

---

## Énoncé formel (LaTeX)

Soit une factorisation formelle $F = \prod_{i=1}^{k} b_i^{e_i}$ de bases entières impaires (non supposées premières, distinctes ni positives) et la fonction multiplicative formelle associée :

$$
\tilde{\sigma}(F) = \prod_{i=1}^{k} \sum_{j=0}^{e_i} b_i^j.
$$

$$
\text{Il existe exactement } 21 \text{ factorisations spoof impaires, primitives et non triviales vérifiant }
\tilde{\sigma}(F) = 2\prod_{i=1}^{k} b_i^{e_i} \text{ avec } k < 7,
$$

parmi lesquelles l'exemple de Descartes $F = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$ ($22021 = 19^2 \cdot 61$).

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler), [2015_Nielsen_Borne-inferieure-omega-10.md](2015_Nielsen_Borne-inferieure-omega-10.md) (méthodes de Nielsen sur les équations diophantiennes).
- **Résultats aval :** Définit la barrière méthodologique actuelle pour toute tentative de preuve de `PerfectNumber.no_odd_perfect`.

---

## Référence bibliographique

- Andersen, N., Durham, S., Griffin, M. J., Hales, J., Jenkins, P., Keck, R., Ko, H., Molnar, G., Moss, E., Nielsen, P. P., et al. (2022). Odd, spoof perfect factorizations. *Journal of Number Theory*, 234, 31–47. DOI : <https://doi.org/10.1016/j.jnt.2021.07.028>
