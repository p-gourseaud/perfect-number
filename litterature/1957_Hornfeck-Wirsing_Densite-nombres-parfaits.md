# Théorème 07 — Densité asymptotique des nombres parfaits (Hornfeck–Wirsing)

- **Date :** 1957 (Bernhard Hornfeck & Eduard Wirsing) ; 1959 (Eduard Wirsing, amélioration)
- **Auteurs :** Bernhard Hornfeck ; Eduard Wirsing
- **Volet :** Densité globale (nombres parfaits pairs et impairs)
- **Statut dans ce dépôt Lean :** **Prouvé** (`Assumptions.Proofs.hornfeck_wirsing_density` et `instance : AssumeHornfeckWirsingDensity` dans [HornfeckWirsing.lean](../assumptions/Assumptions/Proofs/HornfeckWirsing.lean), preuve élémentaire de Wirsing 1959 avec $c = 99$, 0 `sorry`)

---

## Descriptif

Hornfeck et Wirsing (1957), puis Wirsing seul (1959), montrent que les nombres parfaits (pairs **et** impairs confondus) sont extrêmement rares : leur fonction de comptage $V(x) = \#\{n \le x : \sigma(n) = 2n\}$ est majorée par $x^{c / \log\log x}$ pour une constante absolue $c > 0$.

En particulier, la densité asymptotique des nombres parfaits est nulle ($V(x) = o(x^\varepsilon)$ pour tout $\varepsilon > 0$), bien plus petite que celle des nombres premiers ou des carrés.

**Exploitabilité :** Ce théorème confirme analytiquement l'extrême rareté des nombres parfaits, mais il s'applique indistinctement aux pairs et aux impairs et n'exclut ni l'existence d'un nombre parfait impair isolé, ni l'infinité des nombres parfaits pairs.

---

## Énoncé formel (LaTeX)

$$
\text{Soit } V(x) = \#\bigl\{\, n \in \mathbb{N}^* \;\big|\; n \le x \;\land\; \sigma(n) = 2n \,\bigr\}.
\text{ Il existe une constante absolue } c > 0 \text{ telle que, pour tout } x \ge 3 \text{ assez grand :}
$$

$$
V(x) \le \exp\!\left(c\,\frac{\log x}{\log\log x}\right) = x^{\,c / \log\log x}.
$$

---

## Chaîne des preuves

- **Dépendances amont :** Méthodes de théorie analytique des nombres sur la distribution des valeurs de $\sigma(n)/n$ et majoration du nombre de solutions de $\sigma(n) = \alpha n$.
- **Résultats aval :** Raffinements ultérieurs sur la densité des nombres multiparfaits et des solutions de $\sigma(n)/n = r$.

---

## Références bibliographiques

1. Hornfeck, B., & Wirsing, E. (1957). Über die Häufigkeit vollkommener Zahlen. *Mathematische Annalen*, 133(5), 431–438. URL (EuDML) : <https://eudml.org/doc/160561>
2. Wirsing, E. (1959). Bemerkung zu der Arbeit über vollkommene Zahlen. *Mathematische Annalen*, 137(4), 316–318. DOI : <https://doi.org/10.1007/BF01360967>
