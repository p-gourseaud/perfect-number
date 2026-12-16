# Théorème 11 — Borne de Goto–Ohno sur le plus grand facteur premier ($P_1(N) > 10^8$)

- **Date :** 2008
- **Auteurs :** Takeshi Goto ; Yasuo Ohno
- **Volet :** Nombres parfaits impairs
- **Statut dans ce dépôt Lean :** Non formalisé (preuve assistée par ordinateur)

---

## Descriptif

Goto et Ohno démontrent que le plus grand facteur premier $P_1(N)$ d'un éventuel nombre parfait impair $N$ est strictement supérieur à $10^8$ (améliorant la borne antérieure $P_1(N) > 10^7$ de Jenkins 2003).

La preuve combine la forme d'Euler ([1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md)), les propriétés des polynômes cyclotomiques divisant $\sigma(q^{2a})$, et une recherche arborescente systématique qui élimine tous les candidats premiers $p < 10^8$ comme plus grand facteur premier possible.

**Exploitabilité :** Cette borne est une hypothèse critique utilisée par Ochem et Rao ([2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md)) pour pousser la borne inférieure sur $N$ au-delà de $10^{1500}$. Cependant, augmenter indéfiniment la borne sur $P_1(N)$ ne peut jamais prouver l'inexistence de $N$ à elle seule sans une borne supérieure contradictoire.

---

## Énoncé formel (LaTeX)

$$
\text{Si } N \in \mathbb{N}^* \text{ est impair et } \sigma(N) = 2N,\text{ alors son plus grand facteur premier } P_1(N) \text{ vérifie :}
$$

$$
P_1(N) > 10^8.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler), [1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md](1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md) (Iannucci, bornes sur $P_2$ et $P_3$).
- **Résultats aval :** [2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md) (Ochem–Rao, $N > 10^{1500}$ et $\Omega(N) \ge 101$).

---

## Référence bibliographique

- Goto, T., & Ohno, Y. (2008). Odd perfect numbers have a prime factor exceeding $10^8$. *Mathematics of Computation*, 77(263), 1859–1868. DOI : <https://doi.org/10.1090/S0025-5718-08-02050-4>
