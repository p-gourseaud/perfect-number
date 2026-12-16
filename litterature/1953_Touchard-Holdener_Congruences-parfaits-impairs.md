# Théorème 06 — Congruence de Touchard (et preuve élémentaire de Holdener)

- **Date :** 1953 (Jacques Touchard) ; 2002 (Judy A. Holdener, preuve élémentaire courte)
- **Auteurs :** Jacques Touchard ; Judy A. Holdener
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** **Prouvé** (`Assumptions.Proofs.touchard_congruence` dans [assumptions/Assumptions/Proofs/Touchard.lean](../assumptions/Assumptions/Proofs/Touchard.lean), décharge `AssumeTouchardCongruence`)

---

## Descriptif

Alors que le théorème d'Euler ([1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md)) implique immédiatement $N \equiv 1 \pmod 4$, Touchard démontre en 1953 (à l'aide d'identités de convolution sur $\sigma$ issues de la théorie des fonctions elliptiques) une congruence nettement plus forte modulo $12$ et modulo $36$ : tout nombre parfait impair vérifie soit $N \equiv 1 \pmod{12}$, soit $N \equiv 9 \pmod{36}$.

En 2002, Judy A. Holdener a publié une preuve élémentaire de deux pages déduisant directement le théorème de Touchard de la forme d'Euler par simple analyse des résidus modulo $3$ et modulo $4$.

**Exploitabilité :** La preuve de Holdener (2002) est l'un des meilleurs candidats immédiats pour une formalisation complète dans `PerfectNumber/OddPerfect.lean` dès que le théorème d'Euler ([1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md)) y sera prouvé. Elle contraint la classe de congruence de $N$ mais ne suffit pas à elle seule à prouver l'inexistence.

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors :}
$$

$$
N \equiv 1 \pmod{12}
\qquad \text{ou} \qquad
N \equiv 9 \pmod{36}.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler $N = p^\alpha m^2$ avec $p \equiv \alpha \equiv 1 \pmod 4$).
- **Résultats aval :** Utilisé dans les raffinements de congruences sur $N$ (ex. $N \equiv 1 \pmod{12}$, $N \equiv 117 \pmod{468}$ ou $N \equiv 81 \pmod{324}$).

---

## Références bibliographiques

1. Touchard, J. (1953). On prime numbers and perfect numbers. *Scripta Mathematica*, 19, 35–39. *(Revue historique sans DOI Crossref ; preuve élémentaire moderne accessible via la référence 2.)*
2. Holdener, J. A. (2002). A theorem of Touchard on the form of odd perfect numbers. *The American Mathematical Monthly*, 109(7), 661–663. DOI : <https://doi.org/10.1080/00029890.2002.11919899>
