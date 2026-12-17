# Théorème 04 — Contraintes de Sylvester sur les facteurs premiers ($105 \nmid N$ et $\omega(N) \ge 5$)

- **Date :** 1888
- **Auteur :** James Joseph Sylvester
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** **Prouvé intégralement** (`105 ∤ N` prouvé dans [Sylvester.lean](../assumptions/Assumptions/Proofs/Sylvester.lean) → `AssumeSylvesterNotDvd105` ; `ω(N) ≥ 5` prouvé dans [SylvesterOmega.lean](../assumptions/Assumptions/Proofs/SylvesterOmega.lean) → `AssumeSylvesterOmegaGeFive`, 0 `sorry`)

---

## Descriptif

Dans une série de notes célèbres publiées en 1888 aux *Comptes rendus de l'Académie des sciences*, Sylvester exploite la borne sur l'indice d'abondance :

$$
2 = \frac{\sigma(N)}{N} = \prod_{q^e \parallel N} \frac{\sigma(q^e)}{q^e} < \prod_{q \mid N} \frac{q}{q - 1}.
$$

Par analyse fine des facteurs premiers forcés par $\sigma(3^{2a})$, $\sigma(5^{2b})$ et $\sigma(7^{2c})$ combinée à la forme d'Euler ([1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md)), Sylvester établit notamment qu'aucun nombre parfait impair n'est divisible par $105 = 3 \cdot 5 \cdot 7$, et qu'un nombre parfait impair possède au moins $4$ (résultat établi indépendamment la même année par Clément Servais), puis au moins $5$ facteurs premiers distincts (au moins $8$ s'il n'est pas divisible par $3$).

**Exploitabilité :** La démonstration de $105 \nmid N$ (et de $\omega(N) \ge 4$) repose sur des arguments élémentaires d'abondance et de divisibilité, excellents jalons à formaliser dans `PerfectNumber/OddPerfect.lean`. C'est également l'ancêtre direct de toute la lignée des bornes inférieures sur $\omega(N)$ culminant avec Nielsen (2015, [2015_Nielsen_Borne-inferieure-omega-10.md](2015_Nielsen_Borne-inferieure-omega-10.md)).

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors :}
$$

$$
105 \nmid N
\qquad \text{et} \qquad
\omega(N) \ge 5,
$$

où $\omega(N)$ désigne le nombre de facteurs premiers distincts de $N$.

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler) ; majoration $\frac{\sigma(N)}{N} < \prod_{q \mid N} \frac{q}{q-1}$.
- **Résultats aval :** [2015_Nielsen_Borne-inferieure-omega-10.md](2015_Nielsen_Borne-inferieure-omega-10.md) (améliorations successives jusqu'à $\omega(N) \ge 10$ par Nielsen 2015).

---

## Références bibliographiques

1. Sylvester, J. J. (1888). Sur les nombres parfaits. *Comptes rendus hebdomadaires des séances de l'Académie des sciences*, 106, 403–405. URL (Gallica, BnF) : <https://gallica.bnf.fr/ark:/12148/bpt6k3062v>
2. Sylvester, J. J. (1888). Sur l'impossibilité de l'existence d'un nombre parfait impair qui ne contient pas au moins 5 diviseurs premiers distincts. *Comptes rendus hebdomadaires des séances de l'Académie des sciences*, 106, 522–526. URL (Gallica, BnF) : <https://gallica.bnf.fr/ark:/12148/bpt6k3062v>
