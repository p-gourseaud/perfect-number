# Théorème 02 — Forme d'Euler des nombres parfaits impairs

- **Date :** 23 février 1747 (lu à l'Académie de Berlin ; publié à titre posthume en 1849, réédité en 1862)
- **Auteur :** Leonhard Euler
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** **Prouvé** (`Assumptions.Proofs.euler_odd_perfect` dans [assumptions/Assumptions/Proofs/Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean), décharge `AssumeEulerOddPerfect`)

---

## Descriptif

Le théorème d'Euler constitue le **point de départ incontournable** de presque toute la littérature sur les nombres parfaits impairs. En analysant la valuation $2$-adique de $\sigma(N) = 2N$ sur la décomposition en facteurs premiers d'un nombre parfait impair $N$, Euler montre que $v_2(\sigma(N)) = 1$, ce qui impose qu'un **unique** facteur premier $p$ (appelé *premier d'Euler* ou *special prime*) apparaisse avec un exposant impair $\alpha$, tous les autres facteurs premiers apparaissant avec des exposants pairs.

L'étude modulo $4$ de $\sigma(p^\alpha) = 1 + p + p^2 + \dots + p^\alpha$ impose en outre $p \equiv 1 \pmod 4$ et $\alpha \equiv 1 \pmod 4$.

**Exploitabilité :** Directement formalisable en Lean 4 à l'aide de `Nat.factorization` et `isMultiplicative_sigma`. Il fonde l'ensemble des résultats ultérieurs (Sylvester, Touchard, Dickson, Nielsen, Goto–Ohno, Ochem–Rao, Acquaah–Konyagin).

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors il existe }
p \in \mathbb{P},\; \alpha \in \mathbb{N}^*,\; m \in \mathbb{N}^*
\text{ tels que :}
$$

$$
N = p^{\alpha} m^2, \qquad
\gcd(p, m) = 1, \qquad
p \equiv 1 \pmod{4}, \qquad
\alpha \equiv 1 \pmod{4}.
$$

---

## Chaîne des preuves

- **Dépendances amont :** Multiplicativité de $\sigma$, parité de $\sigma(q^e) = \sum_{i=0}^{e} q^i$ pour $q$ premier impair.
- **Résultats aval :** [1888_Sylvester_Facteurs-premiers-parfaits-impairs.md](1888_Sylvester_Facteurs-premiers-parfaits-impairs.md) (Sylvester), [1913_Dickson_Finitude-parfaits-impairs.md](1913_Dickson_Finitude-parfaits-impairs.md) (Dickson), [1953_Touchard-Holdener_Congruences-parfaits-impairs.md](1953_Touchard-Holdener_Congruences-parfaits-impairs.md) (Touchard), [1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md](1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md) (Iannucci), [2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md](2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md) (Goto–Ohno), [2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md) (Ochem–Rao), [2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md](2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md) (Acquaah–Konyagin), [2015_Nielsen_Borne-inferieure-omega-10.md](2015_Nielsen_Borne-inferieure-omega-10.md) (Nielsen), [2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md) (Andersen et al.).

---

## Références bibliographiques

1. Euler, L. (1849 [rédigé v. 1747–1750]). *Tractatus de numerorum doctrina capita sedecim, quae supersunt* (Eneström E792). In *Commentationes arithmeticae collectae*, Vol. 2, pp. 503–575, Saint-Pétersbourg : Académie Impériale des Sciences. URL (Euler Archive) : <https://scholarlycommons.pacific.edu/euler-works/792/>
2. Euler, L. (1849 / 1862 [rédigé le 23 février 1747]). *De numeris amicibilibus* (Eneström E798). Première publication dans *Commentationes arithmeticae collectae*, Vol. 2, pp. 627–636 (1849) ; réédité dans *Opera postuma mathematica et physica*, éd. P.-H. Fuss, Vol. 1, pp. 85–100 (1862). URL (Euler Archive) : <https://scholarlycommons.pacific.edu/euler-works/798/>
