# Revue de littérature — Le problème des nombres parfaits

Cette revue de littérature recense les résultats scientifiques majeurs établis sur les **nombres parfaits** ($\sigma(n) = 2n$) ainsi que les **avancées récentes (octobre–décembre 2026) en démonstration formalisée en Lean 4 par IA**, évalue leur **exploitabilité** pour résoudre les deux conjectures ouvertes du dépôt (`PerfectNumber.no_odd_perfect` et `PerfectNumber.infinite_even_perfect`), et trace la **chaîne des preuves** avec des références vérifiées (DOI, archives officielles, dépôts Lean 4).

---

## 1. Qu'est-ce qui a été découvert jusqu'à présent ?

### A. Résultats classiques et contemporains sur les nombres parfaits (17 fiches)

| Fiche | Date | Auteur(s) | Résultat principal | Volet | Statut Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md) | v. -300 / 1747 | Euclide, Euler | $n$ pair parfait $\iff n = 2^{p-1}(2^p - 1)$ avec $2^p-1 \in \mathbb{P}$ | Pair | **Prouvé** (`Basic.lean`) |
| [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) | 1747 (pub. 1849) | Euler | Forme $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$ | Impair | **Prouvé** (`Assumptions.Proofs.Euler`) |
| [1878_Lucas-Lehmer_Test-primalite-Mersenne.md](1878_Lucas-Lehmer_Test-primalite-Mersenne.md) | 1878 / 1930 | Lucas, Lehmer | Test déterministe de primalité de $M_p = 2^p - 1$ | Pair | Dans Mathlib |
| [1888_Sylvester_Facteurs-premiers-parfaits-impairs.md](1888_Sylvester_Facteurs-premiers-parfaits-impairs.md) | 1888 | Sylvester | $105 \nmid N$ et $\omega(N) \ge 5$ *(étendu à $\omega(N) \ge 6$ par Kühnel 1949)* | Impair | **Prouvé** (`Sylvester`, `SylvesterOmega` & `Strategy.Proofs.OmegaSixComplete.kuhnel_omega_ge_six`) |
| [1913_Dickson_Finitude-parfaits-impairs.md](1913_Dickson_Finitude-parfaits-impairs.md) | 1913 | Dickson | Finitude des nombres parfaits impairs à $\omega(N) = k$ fixé | Impair | **Prouvé** (`Assumptions.Proofs.Dickson`) |
| [1953_Touchard-Holdener_Congruences-parfaits-impairs.md](1953_Touchard-Holdener_Congruences-parfaits-impairs.md) | 1953 / 2002 | Touchard, Holdener | $N \equiv 1 \pmod{12}$ ou $N \equiv 9 \pmod{36}$ | Impair | **Prouvé** (`Assumptions.Proofs.Touchard`) |
| [1957_Hornfeck-Wirsing_Densite-nombres-parfaits.md](1957_Hornfeck-Wirsing_Densite-nombres-parfaits.md) | 1957 / 1959 | Hornfeck, Wirsing | Densité $V(x) \le x^{c / \log\log x}$ (densité nulle) | Densité | **Prouvé** (`Assumptions.Proofs.HornfeckWirsing`) |
| [1983_Wagstaff_Heuristique-premiers-Mersenne.md](1983_Wagstaff_Heuristique-premiers-Mersenne.md) | 1983 | Wagstaff | *Conjecture* : $\sim \frac{e^\gamma}{\ln 2}\ln x$ premiers de Mersenne | Pair | Conjecture heuristique |
| [1988_Silverman_Wieferich-et-conjecture-abc.md](1988_Silverman_Wieferich-et-conjecture-abc.md) | 1988 | Silverman | *abc* $\implies$ infinité de premiers non-Wieferich ($2^{p-1} \not\equiv 1 \pmod{p^2}$) | Pair (pont *abc*) | **Prouvé** (`Assumptions.Proofs.Silverman`, cond. *abc*) |
| [1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md](1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md) | 1999 / 2000 | Iannucci | $P_2(N) > 10^4$ et $P_3(N) > 100$ | Impair | Calculatoire |
| [2003_Nielsen_Borne-superieure-omega.md](2003_Nielsen_Borne-superieure-omega.md) | 2003 | Nielsen | Borne supérieure effective $N < 2^{4^{\omega(N)}}$ | Impair | **Prouvé** (`Assumptions.Proofs.Nielsen`) |
| [2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md](2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md) | 2008 | Goto, Ohno | Plus grand facteur premier $P_1(N) > 10^8$ | Impair | Calculatoire |
| [2010_Luca-Pomerance_Radical-nombres-parfaits.md](2010_Luca-Pomerance_Radical-nombres-parfaits.md) | 2010 / 2016 | Luca, Pomerance (+ Klurman) | Majoration $\operatorname{rad}(N) < 2 N^{17/26}$, Klurman $\operatorname{rad}(N)^{14} < N^9$ *(amélioré incond. à $\operatorname{rad}(N)^{62} < N^{39}$)* | Impair & Pair | **Prouvé** (`LucaPomeranceUpper` & **`RadicalRegimeTight`**, erratum `IMP-08`) |
| [2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md](2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md) | 2012 | Acquaah, Konyagin | Borne supérieure $P_1(N) < (3N)^{1/3}$ | Impair | **Prouvé** (`Assumptions.Proofs.AcquaahKonyagin`) |
| [2012_Ochem-Rao_Borne-taille-et-Omega.md](2012_Ochem-Rao_Borne-taille-et-Omega.md) | 2012 | Ochem, Rao | $N > 10^{1500}$, $\Omega(N) \ge 101$, $\max p^a > 10^{62}$ | Impair | Calculatoire *(borne $N \ge 10^{17}$ & $\Omega \ge 15$ prouvées dans `OmegaSixLowerBoundTight`/`AssemblyStatusV3`)* |
| [2015_Nielsen_Borne-inferieure-omega-10.md](2015_Nielsen_Borne-inferieure-omega-10.md) | 2015 | Nielsen | Nombre minimal de facteurs premiers distincts $\omega(N) \ge 10$ | Impair | Calculatoire |
| [2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md) | 2022 | Andersen, Nielsen et al. | 21 factorisations *spoof* impaires ($k < 7$) et barrière d'obstruction | Impair | Obstruction |

### B. Avancées récentes IA + Lean 4 & analyse transversale (octobre–décembre 2026, 4 fiches)

| Fiche | Date | Auteur(s) / Labo | Résultat principal | Statut de validation (au 18 déc. 2026) |
| :--- | :--- | :--- | :--- | :--- |
| [2026_DeepMind_AlphaProof-Nexus-Erdos-Lean4.md](2026_DeepMind_AlphaProof-Nexus-Erdos-Lean4.md) | Oct. 2026 | Google DeepMind | 9 problèmes ouverts d'Erdős résolus et vérifiés en Lean 4 (*Science*) | **Validé** (comité de lecture + Lean 4) |
| [2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md](2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md) | Nov. 2026 | Levent Alpöge (Anthropic / Claude) | Preuve Lean 4 (édition condensée `490k` l. `v4.37.0`) de RH et GRH pour les fonctions $L$ de Dirichlet | **Confirmé Lean FRO & Mathlib** (0 `sorry`, pont vérifié `CheckRH_GRH.lean`) ; lecture humaine en cours |
| [2026_OpenAI_Conjecture-abc-ERH-Lean4.md](2026_OpenAI_Conjecture-abc-ERH-Lean4.md) | 12 déc. 2026 | OpenAI (`openai/math`) | 12 preprints + >4,5M lignes Lean 4 (`v4.34.1`) : **conjecture *abc* effective, `MinimalFourTermException`, `SharpHigherABC`** (Family 383), **ERH** (Family 384), Schanuel | **Compilé 100 % sources en local** (`CheckABC`, `CheckHigherABC` `k=4`, `CheckERH`, 0 `sorry`) ; ⚠️ **audit sémantique humain (*specification gap*) en cours** |
| [2026_Analyse-techniques-RH-abc-pour-OddPerfect.md](2026_Analyse-techniques-RH-abc-pour-OddPerfect.md) | 18 déc. 2026 | Projet `perfect-number` (audit interne) | **Analyse transversale du code Lean de RH & *abc*** : théorèmes intermédiaires (`JointRadicalBound`, `PadicLogarithms`, `GaussValuation`, `ImaginaryQuadraticField`, `AlgHeight`), tactiques (`HasLogBound`/`scale_arith`, `Speed.lean`) et fausses pistes face aux 6 verrous d'`OddPerfect` | **Vérifié directement dans les sources** (`406bf42` & `d8a83e9`) |

---

## 2. Chaîne des preuves et dépendances

```mermaid
flowchart TD
    T01["1849. Euclide–Euler (-300 / 1747)"]
    T02["1849. Forme d'Euler (1747)"]
    T03["1878. Lucas–Lehmer"]
    T04["1888. Sylvester"]
    T05["1913. Dickson"]
    T06["1953. Touchard / Holdener"]
    T07["1957. Hornfeck–Wirsing"]
    T08["1983. Wagstaff (Conjecture)"]
    SILV["1988. Silverman (abc -> non-Wieferich)"]
    T09["1999. Iannucci"]
    T10["2003. Nielsen (N < 2^(4^k))"]
    T11["2008. Goto–Ohno"]
    LP["2010. Luca–Pomerance (rad(N))"]
    T12["2012. Ochem–Rao"]
    T13["2012. Acquaah–Konyagin"]
    T14["2015. Nielsen (ω(N) ≥ 10)"]
    T15["2022. Andersen et al. (Spoofs)"]
    AI_AP["2026. DeepMind AlphaProof Nexus"]
    AI_RH["2026. Alpöge / Anthropic (RH & GRH)"]
    AI_ABC["2026. OpenAI (abc effectif & ERH)"]

    T01 --> T03
    T01 --> T08
    T02 --> T04
    T02 --> T05
    T02 --> T06
    T02 --> T09
    T02 --> T11
    T02 --> LP
    T02 --> T12
    T02 --> T13
    T04 --> T14
    T05 --> T10
    T09 --> T11
    T10 --> T14
    T11 --> T12
    T14 --> T15
    AI_ABC --> SILV
    AI_ABC --> LP
    SILV --> T01
    AI_ABC -. "brise la symétrie des spoofs" .-> T15
    AI_RH -. "bornes effectives cyclotomiques" .-> T02
    AI_AP -. "méthode boucle fermée Lean 4" .-> T02
```

---

## 3. Est-ce exploitable pour résoudre le problème ? (État classique)

### Volet A — Inexistence des nombres parfaits impairs (`PerfectNumber.no_odd_perfect`)

**Diagnostic honnête : les résultats classiques seuls ne suffisent pas encore à conclure.**

Les trois siècles de recherche ont accumulé un « entonnoir » de conditions nécessaires impressionnantes ($N > 10^{1500}$, $\omega(N) \ge 10$, $\Omega(N) \ge 101$, $P_1(N) > 10^8$, $P_2(N) > 10^4$, $P_3(N) > 100$, $P_1(N) < (3N)^{1/3}$, $N \equiv 1 \pmod{12}$ ou $9 \pmod{36}$). Pourtant, deux obstacles fondamentaux subsistent :

1. **Absence de contradiction globale entre bornes inférieures et supérieures** : les méthodes de *factor chain* (Iannucci, Goto–Ohno, Ochem–Rao, Nielsen) éliminent des arbres finis, mais l'espace des factorisations admissibles croît avec $\omega(N)$ ($N < 2^{4^{\omega(N)}}$).
2. **La barrière des nombres « spoofs »** ([2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md)) : il existe 21 factorisations *spoof* impaires primitives non triviales à moins de 7 bases (à commencer par celle de Descartes, $3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$) qui satisfont $\tilde{\sigma}(F) = 2F$ ainsi que la quasi-totalité des contraintes multiplicatives connues. Aucune preuve n'exploitant que la multiplicativité formelle de $\sigma$ et des congruences locales ne peut donc démontrer `no_odd_perfect`.

### Volet B — Infinité des nombres parfaits pairs (`PerfectNumber.infinite_even_perfect`)

Le théorème d'Euclide–Euler ([1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md)) fournit une réduction **exacte** à l'infinité des nombres premiers de Mersenne $2^p - 1$. Le test de Lucas–Lehmer ([1878_Lucas-Lehmer_Test-primalite-Mersenne.md](1878_Lucas-Lehmer_Test-primalite-Mersenne.md)) certifie des exposants géants (52 connus) et l'heuristique de Wagstaff ([1983_Wagstaff_Heuristique-premiers-Mersenne.md](1983_Wagstaff_Heuristique-premiers-Mersenne.md)) prédit $\sim \frac{e^\gamma}{\ln 2}\ln x$ premiers de Mersenne d'exposant $p \le x$, mais la suite $(2^p - 1)$ reste **exponentiellement lacunaire** pour les méthodes de crible classiques.

---

## 4. Avancées IA + Lean 4 (fin 2026) : quel impact réel sur nos deux preuves ?

Les percées d'octobre–décembre 2026 changent la donne sur deux plans — **sans pour autant résoudre automatiquement nos deux conjectures** :

1. **Conjecture *abc* effective (`openai/math`, 12 déc. 2026) — le levier le plus prometteur pour `no_odd_perfect`** :
   - **Pourquoi *abc* est stratégique :** contrairement aux méthodes purement multiplicatives bloquées par les *spoofs*, la conjecture *abc* porte sur le **vrai radical** $\operatorname{rad}(abc)$ (produit des *vrais* facteurs premiers distincts). Combinée aux bornes sur $\operatorname{rad}(N)$ ([2010_Luca-Pomerance_Radical-nombres-parfaits.md](2010_Luca-Pomerance_Radical-nombres-parfaits.md)) et aux équations exponentielles issues de $\sigma(p^a) = \frac{p^{a+1}-1}{p-1}$, une version **effective** d'*abc* est l'un des rares outils théoriques capables de distinguer fondamentalement un vrai nombre premier d'un pseudo-facteur *spoof*.
   - **Limite pour `infinite_even_perfect` :** via [1988_Silverman_Wieferich-et-conjecture-abc.md](1988_Silverman_Wieferich-et-conjecture-abc.md), *abc* garantit une infinité de nombres premiers non-Wieferich en base $2$ et une grande partie sans carré pour $2^p - 1$, mais **ne suffit pas** à prouver que $2^p - 1$ est premier une infinité de fois.
   - **Prudence obligatoire :** bien qu'Andrew Sutherland (MIT) ait confirmé la compilation Lean 4 sans `sorry`, la relecture humaine de la correspondance exacte des définitions est encore en cours au 16 décembre 2026. Ne pas importer d'axiome *abc* non vérifié dans nos preuves définitives.
2. **RH / GRH vérifiées en Lean 4 (Alpöge / Anthropic, nov. 2026) :**
   - Officiellement confirmée par Lean FRO & Mathlib Initiative (0 `sorry`, axiomes standards). GRH fournit des bornes effectives sur les plus petits premiers en progression arithmétique (utiles pour les diviseurs cyclotomiques de $\sigma(p^a)$) et implique la conjecture d'Artin sur les ordres de $2 \pmod q$, mais ne résout directement ni `no_odd_perfect` ni `infinite_even_perfect`.
3. **Méthodologie AlphaProof Nexus (*Science*, oct. 2026) :**
   - Montre qu'une recherche systématique en boucle fermée contre le noyau Lean 4 permet de résoudre et certifier des lemmes ouverts non triviaux. C'est directement applicable pour formaliser les jalons prioritaires ci-dessous.

---

## 5. Feuille de route exploitable pour ce dépôt Lean 4

1. **Priorité 1 (fondations algébriques et congruences dans `OddPerfect.lean`) :**
   - [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) — **Forme d'Euler** ($N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$) via `Nat.factorization` et `isMultiplicative_sigma`.
   - [1953_Touchard-Holdener_Congruences-parfaits-impairs.md](1953_Touchard-Holdener_Congruences-parfaits-impairs.md) — **Théorème de Touchard** ($N \equiv 1 \pmod{12}$ ou $N \equiv 9 \pmod{36}$) via la preuve élémentaire de Holdener (2002).
   - [1888_Sylvester_Facteurs-premiers-parfaits-impairs.md](1888_Sylvester_Facteurs-premiers-parfaits-impairs.md) — **Sylvester** ($105 \nmid N$, puis $\omega(N) \ge 4$ et $\omega(N) \ge 5$).
   - [2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md](2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md) — **Acquaah–Konyagin** ($P_1(N) < (3N)^{1/3}$), preuve élémentaire de 4 pages.
2. **Priorité 2 (résultats structurels de finitude et radicaux) :**
   - [1913_Dickson_Finitude-parfaits-impairs.md](1913_Dickson_Finitude-parfaits-impairs.md) — **Théorème de Dickson** (finitude à $\omega(N) = k$ fixé).
   - [2003_Nielsen_Borne-superieure-omega.md](2003_Nielsen_Borne-superieure-omega.md) — **Borne de Nielsen** ($N < 2^{4^k}$).
   - [2010_Luca-Pomerance_Radical-nombres-parfaits.md](2010_Luca-Pomerance_Radical-nombres-parfaits.md) — **Bornes sur $\operatorname{rad}(N)$** (et exploration conditionnelle sous *abc* une fois l'audit d'`openai/math` stabilisé).
3. **Volet pair (`EvenPerfect.lean`) :**
   - Propriétés élémentaires issues d'Euclide–Euler (nombres triangulaires, chiffre des unités $\in \{6, 8\}$, congruence modulo $9$ pour $n > 6$) et certification de `496`, `8128` via `Mathlib.NumberTheory.LucasLehmer`.
