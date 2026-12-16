# Revue de littérature — Le problème des nombres parfaits

Cette revue de littérature recense les résultats scientifiques majeurs établis sur les **nombres parfaits** ($\sigma(n) = 2n$), évalue leur **exploitabilité** pour résoudre les deux conjectures ouvertes du dépôt (`PerfectNumber.no_odd_perfect` et `PerfectNumber.infinite_even_perfect`), et trace la **chaîne des preuves** avec des références universitaires vérifiées (DOI / archives officielles).

---

## 1. Qu'est-ce qui a été découvert jusqu'à présent ?

| Fiche | Date | Auteur(s) | Résultat principal | Volet | Statut Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [theorem_01.md](theorem_01.md) | v. -300 / 1747 | Euclide, Euler | $n$ pair parfait $\iff n = 2^{p-1}(2^p - 1)$ avec $2^p-1 \in \mathbb{P}$ | Pair | **Prouvé** (`Basic.lean`) |
| [theorem_02.md](theorem_02.md) | 1747 (pub. 1849) | Euler | Forme $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$ | Impair | Priorité 1 |
| [theorem_03.md](theorem_03.md) | 1878 / 1930 | Lucas, Lehmer | Test déterministe de primalité de $M_p = 2^p - 1$ | Pair | Dans Mathlib |
| [theorem_04.md](theorem_04.md) | 1888 | Sylvester | $105 \nmid N$ et $\omega(N) \ge 5$ | Impair | Priorité 1 |
| [theorem_05.md](theorem_05.md) | 1913 | Dickson | Finitude des nombres parfaits impairs à $\omega(N) = k$ fixé | Impair | Priorité 2 |
| [theorem_06.md](theorem_06.md) | 1953 / 2002 | Touchard, Holdener | $N \equiv 1 \pmod{12}$ ou $N \equiv 9 \pmod{36}$ | Impair | Priorité 1 |
| [theorem_07.md](theorem_07.md) | 1957 / 1959 | Hornfeck, Wirsing | Densité $V(x) \le x^{c / \log\log x}$ (densité nulle) | Densité | Analytique avancé |
| [theorem_08.md](theorem_08.md) | 1983 | Wagstaff | *Conjecture* : $\sim \frac{e^\gamma}{\ln 2}\ln x$ premiers de Mersenne | Pair | Conjecture heuristique |
| [theorem_09.md](theorem_09.md) | 1999 / 2000 | Iannucci | $P_2(N) > 10^4$ et $P_3(N) > 100$ | Impair | Calculatoire |
| [theorem_10.md](theorem_10.md) | 2003 | Nielsen | Borne supérieure effective $N < 2^{4^{\omega(N)}}$ | Impair | Priorité 2 |
| [theorem_11.md](theorem_11.md) | 2008 | Goto, Ohno | Plus grand facteur premier $P_1(N) > 10^8$ | Impair | Calculatoire |
| [theorem_12.md](theorem_12.md) | 2012 | Ochem, Rao | $N > 10^{1500}$, $\Omega(N) \ge 101$, $\max p^a > 10^{62}$ | Impair | Calculatoire |
| [theorem_13.md](theorem_13.md) | 2012 | Acquaah, Konyagin | Borne supérieure $P_1(N) < (3N)^{1/3}$ | Impair | Priorité 1 |
| [theorem_14.md](theorem_14.md) | 2015 | Nielsen | Nombre minimal de facteurs premiers distincts $\omega(N) \ge 10$ | Impair | Calculatoire |
| [theorem_15.md](theorem_15.md) | 2022 | Andersen, Nielsen et al. | 21 factorisations *spoof* impaires ($k < 7$) et barrière d'obstruction | Impair | Obstruction |

---

## 2. Chaîne des preuves et dépendances

```mermaid
flowchart TD
    T01["01. Euclide–Euler (-300 / 1747)"]
    T02["02. Forme d'Euler (1747)"]
    T03["03. Lucas–Lehmer (1878/1930)"]
    T04["04. Sylvester (1888)"]
    T05["05. Dickson (1913)"]
    T06["06. Touchard / Holdener (1953/2002)"]
    T07["07. Hornfeck–Wirsing (1957/1959)"]
    T08["08. Wagstaff (1983)"]
    T09["09. Iannucci (1999/2000)"]
    T10["10. Nielsen (2003)"]
    T11["11. Goto–Ohno (2008)"]
    T12["12. Ochem–Rao (2012)"]
    T13["13. Acquaah–Konyagin (2012)"]
    T14["14. Nielsen (2015) — ω(N) ≥ 10"]
    T15["15. Andersen et al. (2022) — Spoofs"]

    T01 --> T03
    T01 --> T08
    T02 --> T04
    T02 --> T05
    T02 --> T06
    T02 --> T09
    T02 --> T11
    T02 --> T12
    T02 --> T13
    T04 --> T14
    T05 --> T10
    T09 --> T11
    T10 --> T14
    T11 --> T12
    T14 --> T15
```

---

## 3. Est-ce exploitable pour résoudre le problème ?

### Volet A — Inexistence des nombres parfaits impairs (`PerfectNumber.no_odd_perfect`)

**Diagnostic honnête : non, pas directement avec les outils actuels seuls.**

Les trois siècles de recherche ont accumulé un « entonnoir » de conditions nécessaires impressionnantes ($N > 10^{1500}$, $\omega(N) \ge 10$, $\Omega(N) \ge 101$, $P_1(N) > 10^8$, $P_2(N) > 10^4$, $P_3(N) > 100$, $P_1(N) < (3N)^{1/3}$, $N \equiv 1 \pmod{12}$ ou $9 \pmod{36}$). Pourtant, deux obstacles fondamentaux empêchent de conclure :

1. **L'absence de contradiction globale entre bornes inférieures et supérieures** : les méthodes de *factor chain* (Iannucci, Goto–Ohno, Ochem–Rao, Nielsen) repoussent les bornes inférieures par élimination d'arbres finis, mais l'espace des factorisations admissibles croît avec $\omega(N)$ (borne $N < 2^{4^{\omega(N)}}$), laissant toujours une fenêtre ouverte pour des $\omega(N)$ plus grands.
2. **La barrière des nombres « spoofs »** ([theorem_15.md](theorem_15.md), Andersen–Nielsen et al., 2022) : il existe 21 factorisations *spoof* impaires primitives non triviales à moins de 7 bases (à commencer par celle de Descartes, $3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$) qui satisfont $\tilde{\sigma}(F) = 2F$ ainsi que la quasi-totalité des contraintes algébriques/multiplicatives connues (Euler, Touchard, Sylvester, polynômes cyclotomiques). **Conséquence stratégique :** aucune preuve n'exploitant que la multiplicativité formelle de $\sigma$ et des congruences locales ne pourra démontrer `no_odd_perfect`. Une percée exigera un ingrédient qui **distingue fondamentalement un vrai nombre premier d'un pseudo-facteur composé**.

### Volet B — Infinité des nombres parfaits pairs (`PerfectNumber.infinite_even_perfect`)

**Diagnostic honnête : réduit à une conjecture tout aussi ouverte (Mersenne).**

Le théorème d'Euclide–Euler ([theorem_01.md](theorem_01.md)) fournit une réduction **exacte et complète** : `infinite_even_perfect` équivaut à l'infinité des nombres premiers de Mersenne $2^p - 1$. Or :
- Le test de Lucas–Lehmer ([theorem_03.md](theorem_03.md)) permet de vérifier efficacement la primalité d'exposants géants (52 nombres premiers de Mersenne connus à fin 2024), mais ne donne aucun théorème d'existence asymptotique.
- L'heuristique de Wagstaff ([theorem_08.md](theorem_08.md)) explique quantitativement pourquoi il devrait y en avoir une infinité ($\sim \frac{e^\gamma}{\ln 2}\ln x$ pour $p \le x$), mais la suite $(2^p - 1)$ est **exponentiellement lacunaire** : les méthodes actuelles de théorie analytique des nombres (cribles, formes modulaires, méthodes de Zhang/Maynard sur les écarts entre premiers) ne savent prouver l'infinité de nombres premiers pour aucune suite de croissance exponentielle.

---

## 4. Feuille de route exploitable pour ce dépôt Lean 4

Si les deux conjectures finales restent hors de portée des techniques actuelles, plusieurs **théorèmes théoriques courts et élégants** de cette littérature sont **directement formalisables sans `sorry`** dans ce dépôt pour construire une bibliothèque Lean 4 solide autour des nombres parfaits :

1. **Priorité 1 (fondations algébriques et congruences dans `OddPerfect.lean`) :**
   - [theorem_02.md](theorem_02.md) — **Forme d'Euler** ($N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$) via `Nat.factorization` et `isMultiplicative_sigma`.
   - [theorem_06.md](theorem_06.md) — **Théorème de Touchard** ($N \equiv 1 \pmod{12}$ ou $N \equiv 9 \pmod{36}$) via la preuve élémentaire de Holdener (2002).
   - [theorem_04.md](theorem_04.md) — **Sylvester** ($105 \nmid N$, puis $\omega(N) \ge 4$ et $\omega(N) \ge 5$).
   - [theorem_13.md](theorem_13.md) — **Acquaah–Konyagin** ($P_1(N) < (3N)^{1/3}$), preuve élémentaire de 4 pages.
2. **Priorité 2 (résultats structurels de finitude) :**
   - [theorem_05.md](theorem_05.md) — **Théorème de Dickson** (finitude à $\omega(N) = k$ fixé).
   - [theorem_10.md](theorem_10.md) — **Borne de Nielsen** ($N < 2^{4^k}$).
3. **Volet pair (`EvenPerfect.lean`) :**
   - Propriétés élémentaires issues d'Euclide–Euler (nombres triangulaires, chiffre des unités $\in \{6, 8\}$, congruence modulo $9$ pour $n > 6$) et certification de `496`, `8128` via `Mathlib.NumberTheory.LucasLehmer`.
