# Théorème (Silverman, 1988) — Critère de Wieferich, nombres de Mersenne et conjecture *abc*

- **Date :** 1988
- **Auteur :** Joseph H. Silverman
- **Volet :** Nombres parfaits pairs (nombres de Mersenne) — pont conditionnel sous la conjecture *abc*
- **Statut dans ce dépôt Lean :** **Prouvé** (`Assumptions.Proofs.silverman_nonWieferich_of_abc` et `instance : AssumeSilvermanNonWieferichOfABC` dans [Silverman.lean](../assumptions/Assumptions/Proofs/Silverman.lean), conditionnel à `ABCConjectureStmt`, 0 `sorry`)

---

## Descriptif

Un nombre premier impair $p$ est dit **premier de Wieferich** (en base $2$) si $p^2 \mid 2^{p-1} - 1$. Si $p$ est non-Wieferich en base $2$, les puissances carrées de $p$ ne divisent pas facilement les nombres de Mersenne correspondants, ce qui contrôle la partie sans carré des nombres de la forme $2^n - 1$.

Dans cet article fondateur, Joseph H. Silverman démontre que **la conjecture *abc* implique l'existence d'une infinité de nombres premiers non-Wieferich** dans toute base entière $a \ge 2$ (en particulier $a = 2$), avec une borne inférieure quantitative de l'ordre de $\gg \log x$ jusqu'à $x$.

**Exploitabilité pour notre projet :**
- **Ce que cela apporte** : si la preuve Lean 4 de la conjecture *abc* publiée en décembre 2026 ([2026_OpenAI_Conjecture-abc-ERH-Lean4.md](2026_OpenAI_Conjecture-abc-ERH-Lean4.md)) est définitivement validée par la communauté, le théorème de Silverman devient **inconditionnel** et fournit un contrôle fort sur la partie sans carré des nombres de Mersenne $2^p - 1$.
- **Ce que cela ne suffit pas à prouver** : savoir que $2^p - 1$ a une grande partie sans carré (ou qu'il existe une infinité de premiers non-Wieferich) **n'implique pas** qu'il existe une infinité de nombres *premiers* de Mersenne (`PerfectNumber.infinite_even_perfect`), car un entier sans facteur carré peut encore être composé.

---

## Énoncé formel (LaTeX)

$$
\text{Sous la conjecture } abc\text{, pour tout entier } a \ge 2,\text{ il existe une constante } c_a > 0 \text{ telle que :}
$$

$$
\#\bigl\{\, p \le x \;\big|\; p \in \mathbb{P} \;\land\; a^{p-1} \not\equiv 1 \pmod{p^2} \,\bigr\}
\;\ge\; c_a \log x
\qquad (x \text{ assez grand}).
$$

En particulier, pour $a = 2$, il existe une infinité de nombres premiers $p$ tels que $2^{p-1} \not\equiv 1 \pmod{p^2}$.

---

## Chaîne des preuves

- **Dépendances amont :** [2026_OpenAI_Conjecture-abc-ERH-Lean4.md](2026_OpenAI_Conjecture-abc-ERH-Lean4.md) (conjecture *abc* — si validée).
- **Résultats aval :** Contrôle de la partie sans carré des nombres de Mersenne $2^p - 1$ ([1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md)).

---

## Référence bibliographique

- Silverman, J. H. (1988). Wieferich's criterion and the *abc*-conjecture. *Journal of Number Theory*, 30(2), 226–237. DOI : <https://doi.org/10.1016/0022-314X(88)90019-4>
