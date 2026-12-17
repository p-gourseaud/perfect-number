# Théorème 05 — Finitude de Dickson à nombre de facteurs premiers fixé

- **Date :** 1913
- **Auteur :** Leonard Eugene Dickson
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** **Prouvé** (`Assumptions.Proofs.dickson_finite` et `instance : AssumeDicksonFinite` dans [Dickson.lean](../assumptions/Assumptions/Proofs/Dickson.lean), déduit de [Nielsen.lean](../assumptions/Assumptions/Proofs/Nielsen.lean), 0 `sorry`)

---

## Descriptif

Dickson démontre que pour tout entier fixé $k \ge 1$, il n'existe qu'un **nombre fini** de nombres parfaits impairs possédant exactement $k$ facteurs premiers distincts (et plus généralement un nombre fini de nombres abondants primitifs à $k$ facteurs premiers distincts).

La preuve utilise le fait qu'un nombre parfait impair satisfait $\sum_{d \mid N} \frac{1}{d} = 2$ (ou de manière équivalente une équation en fractions égyptiennes / produits de quotients $\frac{q}{q-1}$), combiné au lemme de Dickson sur les antichaînes de $\mathbb{N}^k$ : tout ensemble infini de $k$-uplets d'exposants contiendrait deux éléments comparables, contredisant le caractère minimal d'un nombre parfait (aucun multiple strict d'un nombre parfait n'est parfait).

**Exploitabilité :** Résultat structurel majeur (et élégant à formaliser en Lean 4 via le lemme de Dickson / `WellQuasiOrdered`). Toutefois, sa preuve originale est non effective : elle a été rendue effective ultérieurement par des bornes explicites comme celle de Nielsen (2003, [2003_Nielsen_Borne-superieure-omega.md](2003_Nielsen_Borne-superieure-omega.md)).

---

## Énoncé formel (LaTeX)

$$
\forall k \in \mathbb{N}^*,\quad
\Bigl\{\, N \in \mathbb{N}^* \;\Big|\; 2 \nmid N \;\land\; \sigma(N) = 2N \;\land\; \omega(N) = k \,\Bigr\}
\text{ est fini.}
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler) ; lemme de Dickson sur les idéaux de $\mathbb{N}^k$.
- **Résultats aval :** [2003_Nielsen_Borne-superieure-omega.md](2003_Nielsen_Borne-superieure-omega.md) (version effective $N < 2^{4^k}$ par Nielsen 2003).

---

## Référence bibliographique

- Dickson, L. E. (1913). Finiteness of the odd perfect and primitive abundant numbers with $n$ distinct prime factors. *American Journal of Mathematics*, 35(4), 413–422. DOI : <https://doi.org/10.2307/2370405>
