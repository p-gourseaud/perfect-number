# Théorème 12 — Bornes d'Ochem–Rao sur la taille ($N > 10^{1500}$) et le nombre total de facteurs premiers ($\Omega(N) \ge 101$)

- **Date :** 2012
- **Auteurs :** Pascal Ochem ; Michaël Rao
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** Non formalisé (preuve massivement assistée par ordinateur)

---

## Descriptif

Ochem et Rao établissent les meilleures bornes inférieures publiées à ce jour sur la taille et le nombre total de facteurs premiers (comptés avec multiplicité, $\Omega(N)$) d'un éventuel nombre parfait impair :
- $N > 10^{1500}$ (pulvérisant la borne antérieure $10^{300}$ de Brent–Cohen–te Riele 1991) ;
- $\Omega(N) \ge 101$ (améliorant la borne $\Omega(N) \ge 75$ de Hare 2007) ;
- La plus grande composante primaire $p^a \parallel N$ dépasse $10^{62}$.

La méthode repose sur un algorithme d'exploration d'arbre (*factor chain*) guidé par des stratégies d'élagage sur les facteurs premiers des valeurs $\sigma(q^{2e})$, les bornes d'abondance, et le théorème de Goto–Ohno ([2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md](2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md)).

**Exploitabilité :** Ce résultat illustre l'ampleur colossale des contraintes numériques pesant sur un éventuel nombre parfait impair, mais confirme aussi les limites de l'approche purement computationnelle : repousser la borne de $10^{300}$ à $10^{1500}$ ne fournit aucune contradiction globale permettant de conclure à `no_odd_perfect`.

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors :}
$$

$$
N > 10^{1500}, \qquad
\Omega(N) \ge 101, \qquad
\max_{p^a \parallel N} p^a > 10^{62},
$$

où $\Omega(N) = \sum_{p^a \parallel N} a$ désigne le nombre total de facteurs premiers de $N$ comptés avec multiplicité.

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler), [1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md](1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md) (Iannucci), [2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md](2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md) (Goto–Ohno, $P_1(N) > 10^8$).
- **Résultats aval :** Référence principale de l'état de l'art numérique pour les nombres parfaits impairs.

---

## Référence bibliographique

- Ochem, P., & Rao, M. (2012). Odd perfect numbers are greater than $10^{1500}$. *Mathematics of Computation*, 81(279), 1869–1877. DOI : <https://doi.org/10.1090/S0025-5718-2012-02563-4>
