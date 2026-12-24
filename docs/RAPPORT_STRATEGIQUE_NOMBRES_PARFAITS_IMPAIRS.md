# Rapport stratégique de recherche sur le problème des nombres parfaits impairs : goulots d'étranglement, pistes prometteuses et percées structurelles minimales

**Date :** 24 décembre 2026  
**Dépôt de référence :** [`perfect-number`](../README.md) (Lean `v4.37.0` + Mathlib `v4.37.0` `@ b19a33db3379`, `TauCeti v4.37.0` `@ 8da081f38942`)  
**Portée :** Synthèse mathématique, informatique formelle et stratégique ancrée dans l'état vérifié du dépôt, les audits des preuves externes (`external/`), les travaux `TauCeti`/Palomar (`palomar/`, `overnight/`) et la littérature contemporaine jusqu'en décembre 2026.

---

## Table des matières

1. [Résumé exécutif & Thèse stratégique](#1-résumé-exécutif--thèse-stratégique)
2. [État des lieux vérifié du dépôt `perfect-number` (Lean `v4.37.0`) et des audits externes](#2-état-des-lieux-vérifié-du-dépôt-perfect-number-lean-v4370-et-des-audits-externes)
3. [Taxonomie épistémique rigoureuse (Statuts A / B / C / D)](#3-taxonomie-épistémique-rigoureuse-statuts-a--b--c--d)
4. [Anatomie des goulots d'étranglement majeurs (B1–B5)](#4-anatomie-des-goulots-détranglement-majeurs-b1b5)
5. [Évaluation et matrice comparative des 5 principales pistes de recherche](#5-évaluation-et-matrice-comparative-des-5-principales-pistes-de-recherche)
6. [Caractérisation des avancées minimales pour une véritable percée (vs améliorations marginales)](#6-caractérisation-des-avancées-minimales-pour-une-véritable-percée-vs-améliorations-marginales)
7. [Feuille de route priorisée (Mathématiques pures & Formalisation Lean 4)](#7-feuille-de-route-priorisée-mathématiques-pures--formalisation-lean-4)

---

## 1. Résumé exécutif & Thèse stratégique

Un entier impair $N \ge 1$ est parfait si $\sigma(N) = 2N$, où $\sigma(N) = \sum_{d \mid N} d$. Par le théorème d'Euler (1747 / publ. 1849), tout nombre parfait impair (NPI) s'écrit de manière unique sous la forme :
$$N = p^\alpha m^2, \qquad p \text{ premier},\quad \gcd(p, m) = 1,\quad p \equiv \alpha \equiv 1 \pmod 4.$$
Malgré près de trois siècles de résultats partiels et une formalisation Lean `v4.37.0` sans précédent dans le dépôt `perfect-number` (`115` fichiers principaux, `0` axiome non standard, `0` `sorry` hors des deux conjectures ouvertes `PerfectNumber.no_odd_perfect` et `PerfectNumber.infinite_even_perfect`), **le problème demeure fondamentalement ouvert**.

### Thèse stratégique centrale

> **Les attaques purement multiplicatives, locales ou à nombre borné de facteurs premiers se heurtent à un mur structurel triple — la symétrie des *spoofs* (Descartes, Andersen–Nielsen 2022), la divergence combinatoire $\omega(N) \to \infty$ (et $\omega(d) \to \infty$, $|S_p| \to \infty$), et le mur du radical $\operatorname{rad}(N)$ au-dessus de $N^{1/2}$ — qu'aucune amélioration incrémentale de bornes computationnelles ($N > 10^{1500} \to 10^{2200} \to 10^{3000}$, $\omega \ge 10 \to 11$) ni aucun rabotage d'exposants dans le même régime ne permettront de franchir.**

La formalisation actuelle dans [`strategy/Strategy/Proofs/AssemblyStatus.lean`](../strategy/Strategy/Proofs/AssemblyStatus.lean) prouve rigoureusement deux constats complémentaires :
1. **Sous l'hypothèse `EffectiveABCConjectureStmt` seule**, la conjecture `PerfectNumber.no_odd_perfect` est réduite (sans aucune hypersurface `Poly = 0` ni réduction vacante anti-`IMP-12`) à une borne finie explicite $B$ et exactement **6 verrous résiduels plats** (`ResLockBNot3`, `ResLockBAlpha5`, `ResLockBAlphaGe17`, `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`). Sous `JointRadicalBoundStmt` seul (`external/openai-math`), `ResLockBAlpha5` est entièrement éliminé (`6 → 5` verrous) et **100 % du régime borné $\omega(d) \le K_d$** tombe pour tout $K_d \in \mathbb{N}$ — mais **en dehors d'hypersurfaces exceptionnelles `Poly = 0`** dont la nécessité en boîte noire pour $k \ge 2$ est elle-même prouvée dans [`LockCJointRadical.lean`](../strategy/Strategy/Proofs/LockCJointRadical.lean).
2. **Inconditionnellement**, les records atteints dans le dépôt — $\operatorname{rad}(N)^{92} < N^{55}$ ($55/92 \approx 0.59783 < 73/122$ de Taylor déc. 2026), $51\,\omega(N) \le 19\,\Omega(N) + 96$, $(P_1 P_2)^{25} < 2^{25} N^{12}$, $(P_1 P_2 P_3)^{50} < 2^{50} N^{29}$, $P_k(N)^{4k+1} < 8k^3 N^2$, ainsi que les dichotomies « Super-Norton » et la concentration asymptotique de la masse réciproque $T_{>2K}(N) \to \log 2$ dans `OvernightLab/Track2` — montrent comment **coupler** la théorie multiplicative/cyclotomique fine (LTE, $\mathbb{Z}[\omega]$, Zsigmondy) avec la distribution analytique des nombres premiers en progressions arithmétiques (PNT in AP, CRT).

### Classement stratégique synthétique des 5 pistes de recherche

| Rang | Piste de recherche | Potentiel de percée réelle | Justification stratégique |
| :---: | :--- | :---: | :--- |
| **1** | **Voie 1 — *abc* conjoint (`JointRadicalBound`), *abc* sous-exponentiel de Pasten (`arXiv:2612.02284`) & géométrie diophantienne** | **Très élevé (Conditionnel)** | Seule voie connue réduisant $\omega(d) \le K_d$ tout en comptant $\operatorname{rad}(d)$ une seule fois et en forçant une croissance super-polynomiale locale $\operatorname{rad}(\sigma(q^a)) \gg_{q,A} ((a+1)\log q)^A$ uniformément en $\omega(N) \to \infty$ (sous réserve de briser `Poly = 0` sur des points premiers). |
| **2** | **Voie 4 — Méthodes cyclotomiques, $p$-adiques, $S$-unités et formes linéaires de logarithmes (Baker–Laurent–Matveev)** | **Élevé (Inconditionnel)** | Exploite directement la primalité et l'arithmétique fine ($\mathbb{Z}[\omega]$, `PadicLogarithms`, `TwistedLattice`) pour attaquer de front la tour de Pell en $q=7$, le cas $\alpha \ge 5$ de Lock B et le problème de Dris complet ($p^\alpha < m$). |
| **3** | **Voie 2 — Cribles analytiques, « Super-Norton » (`TauCeti`) et couplage ERH/GRH $\Rightarrow$ Linnik effectif** | **Élevé ($\omega \to \infty$)** | Attaque directement le régime asymtotique $\omega(N) \to \infty$ (via la concentration $T_{>2K} \to \log 2$) et fournit le lien manquant pour éliminer l'hypothèse *k-restrained* lorsque $\omega(N) \le p_1^A$. |
| **4** | **Voie 5 — Attaques hybrides conditionnelles combinées (Ochem–Rao + ERH + Pasten/Baker + Bornes Palomar/`TauCeti`)** | **Moyen-Élevé (Fermeture de régimes)** | Permet d'écraser le seuil astronomique de la tour à 4 exponentielles d'`openai/math` et d'élargir massivement la portée des réductions conditionnelles, mais ne résout pas à elle seule $\omega(d) \to \infty$ ni $\operatorname{rad}(N) < N^{1/2}$ sans avancée structurelle. |
| **5** | **Voie 3 — Théorie multiplicative pure ($P_1, P_k, p_1$, $\Omega/\omega$, *k-restrained* d'Ochem–Zelinsky)** | **Moyen (Briques essentielles)** | Indispensable comme outillage et levier de réduction (e.g., $q_0 = 3$ pour 1-*restrained*, $3 \mid N$ pour $k \le 13$), mais impuissante seule face aux *spoofs* à grand $\omega(N)$ et bloquée à $1/3$ par la tour de Pell en $q = 7$. |

---

## 2. État des lieux vérifié du dépôt `perfect-number` (Lean `v4.37.0`) et des audits externes

Toutes les informations ci-dessous ont été vérifiées directement dans les fichiers sources de l'espace de travail `/home/pg/projects/perfect-number`.

### 2.1 Cœur formel Lean `v4.37.0` + Mathlib `v4.37.0`

- **Architecture & pureté axiomatique :** Le dépôt principal repose sur Lean `v4.37.0` et Mathlib `v4.37.0` (commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`). Il totalise **`115` fichiers `.lean` principaux** :
  - `1` point d'entrée racine ([`PerfectNumber.lean`](../PerfectNumber.lean)),
  - `3` fichiers dans [`PerfectNumber/`](../PerfectNumber/) (`Basic.lean`, `OddPerfect.lean`, `EvenPerfect.lean`),
  - `15` fichiers dans [`assumptions/`](../assumptions/),
  - `96` fichiers dans [`strategy/`](../strategy/), dont `9` fichiers d'entrée/cibles/réductions (`Strategy.lean`, `CanonicalForm.lean`, `EulerExponentTrack.lean`, `DrisAndIndexTrack.lean`, `CyclotomicAndGraphTrack.lean`, `RadicalAndSpoofTrack.lean`, `MultiComponentABCTrack.lean`, `Reductions.lean`, `Proofs.lean`) et **`87` fichiers** sous `strategy/Strategy/Proofs/` (`81` modules de preuve de premier niveau + `6` sous-modules `PadicLog/{Def,Series,Approximation,Basic,Disc,Exp}.lean` portés depuis `openai/math`). *(Note éditoriale : `strategy/README.md` indique `81` modules en sections 1–2 et `74` dans un renvoi hérité du `README.md` racine ; le décompte exact vérifié sur disque est de `81` modules de preuve de premier niveau + `6` sous-modules `PadicLog`.)*
- **Séparation stricte des deux conjectures ouvertes :** Seuls deux `sorry` subsistent dans tout le cœur du dépôt :
  1. `PerfectNumber.no_odd_perfect` ([`PerfectNumber/OddPerfect.lean`](../PerfectNumber/OddPerfect.lean)) : $\forall n \in \mathbb{N},\ \mathrm{Odd}(n) \implies \neg \mathrm{Nat.Perfect}(n)$.
  2. `PerfectNumber.infinite_even_perfect` ([`PerfectNumber/EvenPerfect.lean`](../PerfectNumber/EvenPerfect.lean)) : $\{n \in \mathbb{N} \mid \mathrm{Even}(n) \land \mathrm{Nat.Perfect}(n)\}.\mathrm{Infinite}$.
- **Audit déterministe :** Le script [`scripts/verify_all.sh`](../scripts/verify_all.sh) exécute `lake build`, vérifie `-DwarningAsError=true` sur les modules critiques, confirme `0` occurrence non commentée de `axiom`, `admit`, `unsafe`, `native_decide` et `0` nouvelle `instance` globale (`IMP-06`), et contrôle par `#print axioms` **`56` déclarations clés et théorèmes maîtres**, qui dépendent exclusivement de `[propext, Classical.choice, Quot.sound]`.
- **Fondations paires et partagées :** [`PerfectNumber/Basic.lean`](../PerfectNumber/Basic.lean) prouve la caractérisation d'Euclide–Euler (`PerfectNumber.euclid_euler`). [`PerfectNumber/EvenPerfect.lean`](../PerfectNumber/EvenPerfect.lean) prouve l'équivalence `PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes`, les corollaires classiques (`even_perfect_is_triangular`, `even_perfect_mod_ten`, `even_perfect_mod_nine`, `even_perfect_sum_odd_cubes`), `PerfectNumber.perfect_not_square` et la caractérisation harmonique `PerfectNumber.sum_inv_divisors_eq_two` ($\sum_{d \mid n} 1/d = 2$). [`CanonicalForm.lean`](../strategy/Strategy/Proofs/CanonicalForm.lean) prouve `Strategy.Proofs.perfect_not_prime_pow`.

### 2.2 Bibliothèque `assumptions/` (`Assumptions`) : énoncés déchargés vs ouverts

Le module `assumptions/` n'introduit aucun `axiom` global : chaque énoncé est défini comme abréviation (`...Stmt`) et typeclass (`class Assume... : Prop`), déchargé par `instance` dès qu'une preuve est formalisée.

- **9 théorèmes de la littérature déchargés (`assumptions/Assumptions/Proofs/`) :**
  - `Euler.lean` (`Assumptions.Proofs.euler_odd_perfect`, forme $n = p^\alpha m^2$ avec $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$) ;
  - `Touchard.lean` (`Assumptions.Proofs.touchard_congruence`, $n \equiv 1 \pmod{12} \lor n \equiv 9 \pmod{36}$) ;
  - `Sylvester.lean` (`Assumptions.Proofs.sylvester_not_dvd_105`, $105 \nmid n$) & `SylvesterOmega.lean` (`Assumptions.Proofs.sylvester_omega_ge_five`, $\omega(n) \ge 5$) ;
  - `Dickson.lean` (`Assumptions.Proofs.dickson_finite`, finitude à $\omega(n) = k$ fixé) ;
  - `AcquaahKonyagin.lean` (`Assumptions.Proofs.acquaah_konyagin_upper_bound`, $P_1(n)^3 < 3n$) ;
  - `Nielsen.lean` (`Assumptions.Proofs.nielsen_upper_bound`, $n < 2^{4^{\omega(n)}}$) ;
  - `HornfeckWirsing.lean` (`Assumptions.Proofs.hornfeck_wirsing_density`, densité nulle) ;
  - `Silverman.lean` (`Assumptions.Proofs.silverman_nonWieferich_of_abc`, conditionnel à `ABCConjectureStmt`).
- **Énoncés computationnels et conjecturaux non déchargés ([`OddPerfect.lean`](../assumptions/Assumptions/OddPerfect.lean), [`DensityAndMersenne.lean`](../assumptions/Assumptions/DensityAndMersenne.lean), [`ExternalConjectures.lean`](../assumptions/Assumptions/ExternalConjectures.lean)) :**
  - Bornes de littérature/calculatoires : `IannucciSecondPrimeStmt` ($P_2 > 10^4$), `IannucciThirdPrimeStmt` ($P_3 > 100$), `GotoOhnoLargestPrimeStmt` ($P_1 > 10^8$), `NielsenOmegaGeTenStmt` ($\omega \ge 10$), `OchemRaoLowerBoundStmt` ($n > 10^{1500}$, $\Omega \ge 101$, $\max p^a > 10^{62}$, *Math. Comp.* 2012), `OchemRao2014OmegaLinearStmt` ($\Omega \ge 2\omega + 51$, *Math. Comp.* 2014a), `OchemRao2014RadicalEulerPrimeStmt` ($n < \operatorname{rad}(n)^2 \implies p > 10^{60}$, *Fib. Quart.* 2014b), `OchemRaoUpdatedLowerBoundStmt` ($n > 10^{2200}$, $\Omega \ge 121$, $\Omega \ge 2\omega + 55$), `WagstaffMersenneConjectureStmt`. *(Le seuil intermédiaire $10^{2000} \le n$ est également explicité en hypothèse locale dans `odd_perfect_radical_of_ochem_rao_2000_world_record`.)*
  - Erratum historique `IMP-08` documenté : `LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) comporte un sens d'inégalité inversé par erreur historique (conservé pour l'intégrité des signatures ; les vraies bornes supérieures inconditionnelles de Luca–Pomerance $17/26$ et Klurman $9/14$ sont prouvées dans `RadicalRegimeTight.lean`).
  - **9 conjectures externes majeures** dans [`ExternalConjectures.lean`](../assumptions/Assumptions/ExternalConjectures.lean) : `ABCConjectureStmt`, `EffectiveABCConjectureStmt K`, `RiemannHypothesisStmt`, `GeneralizedRiemannHypothesisStmt`, `BakerExplicitABCStmt`, `NTermABCConjectureStmt K`, `FourTermABCConjectureStmt K4`, `JointRadicalBoundStmt`, `EffectiveLinnikERHStmt`.

### 2.3 Synthèse unifiée `AssemblyStatus.lean` et records inconditionnels (`strategy/`)

Le fichier maître [`strategy/Strategy/Proofs/AssemblyStatus.lean`](../strategy/Strategy/Proofs/AssemblyStatus.lean) expose **11 théorèmes maîtres (Parties 0, A, B, C, D, E, F, G)** et **6 structures plates de verrous résiduels** :

1. **Partie 0 (`odd_perfect_unconditional_master_summary`) & Parties E, F, G (Cascade du radical) :**
   - Bornes de structure inconditionnelles : $n \ge 10^{17}$ (`no_odd_perfect_below_10_pow_17`), $\omega(n) \ge 6$ (`kuhnel_omega_ge_six`), $m \ge 984\,555$, $15\,\operatorname{rad}(m) \le m$, $\Omega(n) \ge 15$ ($\ge 19$ si $\alpha \ge 5$), ainsi que les bornes de Norton (`GrunAndMinFac.lean`) : $3 \nmid n \implies \omega(n) \ge 8$, $3 \nmid n \land 5 \nmid n \implies \omega(n) \ge 15$ (`fifteen_le_omega_of_not_three_five_dvd`, soit $\gcd(n, 15)=1$) et $3 \nmid n \land 5 \nmid n \land 7 \nmid n \implies \omega(n) \ge 27$ (`twentyseven_le_omega_of_not_three_five_seven_dvd`, soit $\gcd(n, 105)=1$, la seule non-divisibilité $105 \nmid n$ étant déjà vraie pour tout NPI par Sylvester).
   - Exposants uniformes exclus : **16 exposants** au total ($10$ de Track 3 dans `KanoldUniformExclusions` : $e \in \{5, 10, 12, 16, 17, 25, 31, 34, 49, 62\}$ + $6$ de Track 4 : $e \in \{1, 2, 3, 4, 7, 13\}$, plus $e_q \equiv 7 \pmod{15}$, Brauer 1943 et Hagis–McDaniel cubique).
   - **Cascade du radical (Parties 0, E, F, G) :**
     - $5/8$ (Palomar `PALOMAR-2026-12-22-000137`) : $2\,621\,440 \cdot \operatorname{rad}(n)^8 < n^5$ (impair) et $2^{21}\operatorname{rad}(N)^8 < N^5$ (tout parfait $N > 33\,550\,336$) ; dichotomie `31/50`: $\operatorname{rad}(n)^{50} < n^{31} \lor 327 K^4\operatorname{rad}(n)^8 < n^5$ (et $\alpha \ge 5 \implies \operatorname{rad}(n)^{50} < n^{31}$).
     - **Partie E (`odd_perfect_radical_eight_thirteenths_master`, `8/13`) :** $\operatorname{rad}(n)^{13} < n^8$ (sans $10^{17}$), $2^{21}\operatorname{rad}(n)^{13} < n^8$, $3\,000\,000\,\operatorname{rad}(n)^8 < n^5$, amplifications $10^{1500} \le n$ ($10^{119}/2^{396}$ et $10^{115}/2^{383}$).
     - **Partie F (`odd_perfect_radical_ochem_blast_master`, `11/18`) :** $\operatorname{rad}(n)^{18} < n^{11}$ (sans $10^{17}$), $10^{11}\operatorname{rad}^{18} < n^{11} \land 2^{37}\operatorname{rad}^{18} < n^{11}$, $2^{30}/10^9$ à $8/13$, $2^{23}/8\,000\,000$ à $5/8$, et amplifications paramétriques Ochem–Rao 2012+2014a ($10^{127}/2^{422}$ à $11/18$, $10^{175}/2^{582}$ à $8/13$, $10^{223}/2^{741}$ à $5/8$) et Updated $10^{2200}$ ($10^{136}/2^{454}$, $10^{221}/2^{734}$, $10^{305}/2^{1014}$).
     - **Partie G (`odd_perfect_radical_world_record_55_92_master`, record mondial `55/92`) :** `odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive` prouve $\operatorname{rad}(n)^{92} < n^{55}$ ($55/92 \approx 0.597826 < 73/122 \approx 0.598361 < 3/5$), surclassant la borne de Taylor (déc. 2026, $\operatorname{rad}^{122} \le 2^{100049} N^{73}$) en exposant, dénominateur ($92 < 122$) et constante ($1$ contre $2^{100049}$, **zéro point de croisement** pour tout $n \ge 1$). S'y ajoutent $12\,\operatorname{rad}^{122} < n^{73}$ ($10$, $2^3$), $\operatorname{rad}^5 < n^3$, et les amplifications Ochem–Rao à $10^{1500}$, $10^{2000}$ et $10^{2200}$ (atteignant $10^{143}/2^{476}$ à $73/122$, $10^{23}/2^{79}$ à $3/5$, $10^{526}/2^{1747}$ à $11/18$, $10^{502}/2^{1668}$ à $8/13$ et $10^{478}/2^{1588}$ à $5/8$).
   - **Autres records inconditionnels de Track 4 :**
     - `minFac` mod $210$ ([`MinFacMod210.lean`](../strategy/Strategy/Proofs/MinFacMod210.lean)) : $1128\,p_1(n) < 250\,\omega(n) + 13\,113$ (pente $\approx 0.22163$, près de $2\times$ plus fine que Stone 2024 : $3/7 \approx 0.42857$).
     - Bornes linéaires $\Omega/\omega$ ([`BigOmegaLinearBounds.lean`](../strategy/Strategy/Proofs/BigOmegaLinearBounds.lean), `PALOMAR-2026-12-24-000091`) : $51\,\omega(n) \le 19\,\Omega(n) + 96$ (général, rejetant le *spoof* de Descartes $305 < 306$) et $78\,\omega(n) \le 29\,\Omega(n) + 69$ ($3 \nmid n$), dominant Clayton–Hansen (2023).
     - Grands facteurs premiers ([`TopTwoPrimes.lean`](../strategy/Strategy/Proofs/TopTwoPrimes.lean), [`TopThreePrimes.lean`](../strategy/Strategy/Proofs/TopThreePrimes.lean)) : $(P_1 P_2)^{25} < 2^{25} n^{12}$ ($12/25 = 0.48$), $(P_1 P_2 P_3)^{50} < 2^{50} n^{29}$ ($29/50 = 0.58$) et $P_1^{25} < 2^{25} n^8$ ($8/25 = 0.32$ pour $\alpha = 1, e_q = 1$, violé par Descartes d'un facteur $> 4.5 \times 10^{10}$).
2. **Partie A (*abc* seul, 0 `Poly = 0`) & Partie C (`global_captured_odd_perfect_finite_of_abc`) :**
   - Fermeture à 100 % sous `EffectiveABC` seul : toute la bande étroite de Dris ($m < p$), tout $\alpha = 1 \land \omega(d) = 2$, tout $\alpha = 1 \land \omega(d) = 3 \land e_0 \in \{1, 4\}$ (tous $q_0, g$), et tout $9 \le \alpha \land p \equiv 2 \pmod 3$ en Lock B, ainsi que $\operatorname{rad}(d) \le R$.
   - Réduction à **6 verrous résiduels plats** (`ResLockBNot3`, `ResLockBAlpha5`, `ResLockBAlphaGe17`, `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) + une borne finie $B$.
3. **Partie B (`JointRadicalBoundStmt` seul, 0 `Poly_plane`) :**
   - **`ResLockBAlpha5` est éliminé à 100 %** (`6 → 5` verrous, [`LockBAlphaFiveJointRadical.lean`](../strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean)).
   - **100 % du régime $\omega(d) \le \max(K_d, 3)$ est fermé** pour tout $K_d \in \mathbb{N}$ ([`LockCEoOneAllKComplete.lean`](../strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean)), garantissant $4 \le \omega(d)$ et $K_d < \omega(d)$ sur 5/5 verrous et $K_p < |S_p|$ sur les 2 verrous Lock B, **hors d'hypersurfaces polynomiales explicites `Poly_3A, Poly_3D, Poly_std, Poly_ext, Poly_B, Poly_A ≠ 0`**.
   - **Obstruction en boîte noire (`LockCJointRadical.lean`, `PALOMAR-2026-12-23-000143`) :** `jointRadicalBound_requires_poly_for_k_ge_two` démontre que l'exclusion `Poly = 0` ne peut pas être éliminée en boîte noire pour $k \ge 2$.
4. **Partie D (`descartesSpoof_assembly_status_filter`) :** certification symbolique anti-*spoof* sur $198\,585\,576\,189 = 22\,021 \cdot 3\,003^2$.

### 2.4 Écosystème Palomar, `papers/` et `overnight/` (`TauCeti v4.37.0`)

Il est impératif de distinguer trois niveaux de maturité dans les extensions récentes du projet :

1. **Entrées enregistrées sur Palomar (vérifiées indépendamment) :**
   - `PALOMAR-2026-12-22-000137` (borne $5/8$ du radical) ;
   - `PALOMAR-2026-12-23-000143` (finitude effective sous *abc* et obstruction `Poly = 0`, [`papers/paper_2b_abc_finiteness/`](../papers/paper_2b_abc_finiteness/)) ;
   - `PALOMAR-2026-12-24-000091` (bornes linéaires $\Omega/\omega$ $51/19$ et $78/29$, [`palomar/odd_perfect_bigomega_linear_bounds/`](../palomar/odd_perfect_bigomega_linear_bounds/), [`papers/paper_3_bigomega_linear_bounds/`](../papers/paper_3_bigomega_linear_bounds/)).
2. **Paquets locaux préparés pour Palomar (`palomar/`, `papers/`) :**
   - [`palomar/odd_perfect_radical_eleven_eighteenths/`](../palomar/odd_perfect_radical_eleven_eighteenths/) (`11/18` + amplifications Ochem–Rao, [`papers/paper_2a_radical_bound/`](../papers/paper_2a_radical_bound/)) et [`palomar/odd_perfect_top_primes/`](../palomar/odd_perfect_top_primes/) (`12/25`, `29/50`, `8/25`, [`papers/paper_4_top_two_three_primes/`](../papers/paper_4_top_two_three_primes/)). *(Précision technique vérifiée : [`scripts/verify-comparator.sh`](../palomar/odd_perfect_radical_eleven_eighteenths/scripts/verify-comparator.sh) exécute `lake comparator` avec **3** vérificateurs — `Lean`, `nanoda_bin` et `con-ron` — avec `enable_nanoda: true` dans `comparator.json`, bien que le `README.md` du dépôt principal évoque « 6 noyaux via `--paranoid` ».)*
3. **Travaux `overnight/` (`TauCeti v4.37.0` `@ 8da081f38942`) — distinction critique compilé vs sondé :**
   - **Compilés avec `0 sorry` et `#print axioms` pur dans `overnight/tauceti_lab/OvernightLab/` (`wave3_summary.json`) :**
     - **Voie I (`OvernightLab/Track1/`, 4 modules : `UniversalKthPrime`, `TauCetiOrderBounds`, `TauCetiCompositeGen`, `LadderGapParityEngine`)** et paquet associé `odd_perfect_kth_and_largest_primes` (espace de noms `OddPerfectKthPrimes.*`, [`overnight/paper/paper5_kth_and_largest_primes/`](../overnight/paper/paper5_kth_and_largest_primes/)) :
       - Pure $\mathbb{N}$ : $P_3(n)^{13} < 28 n^2$ ($2/13 \approx 0.15385 < 1/6$) et universel $P_k(n)^{4k+1} < 8k^3 n^2$ pour tout $3 \le k \le \omega(n)$ (brisant $1/(2k)$ uniformément en $\omega(n)$) ;
       - LTE `TauCeti` : générateurs de Fermat ($q-1=2^s \implies p^{11} < 8748 n^2$, $2/11$ ; $p^6 < 162n$ pour $q \ge 5$) et dichotomie tour d'ordre $3/10$ ($P_1^{10} < 648 n^3 \lor 5 b_{\mathrm{non}} < b$) ;
       - Cyclotomie homogène `TauCeti` : $2e+1$ composé ($r_0^2 \le 2e+1, e \ge 2$) $\implies P_1^{3r_0+1} < 6^{r_0} n^{r_0}$ (unifiant $e \equiv 1 \pmod 3$ sous $P_1^{25} < 2^{25} n^8$) ;
       - Moteur Ladder-Gap : $f \ge 1 \implies P_1^{6e-2f} < 3^f 12^{2e-f} n^{2e-f}$ et première rupture de $1/3$ à $e = 2$ ($P_1^{193} < 2^{431} n^{64}$, $64/193 \approx 0.33161$).
     - **Voie II (`OvernightLab/Track2/`, 5 modules : `PrimeAPAnalytic`, `CyclotomicResidueDensity`, `SublinearMinFac`, `ReciprocalPrimeSum`, `SuperNortonDichotomy`)** et paquets `odd_perfect_super_norton_analytic` (`OddPerfectSuperNorton.*`) et `odd_perfect_sublinear_and_reciprocal` (`OddPerfectSublinear.*`, variante purement élémentaire Chebyshev/Mertens sans `LSeries`/`PrimeNumberTheorem`), [`overnight/paper/paper6_super_norton_analytic/`](../overnight/paper/paper6_super_norton_analytic/) :
       - Sandwich mod $3$ ($3 \nmid n \implies 2\omega_1 + 2\omega \le \Omega + 3 \land 20\omega \le 5\Omega + 19\omega_1 + 6$) ;
       - Sous-linéarité de $p_1(n)$ : explicite $p_1(n) \le 25\sqrt{\omega\log(\omega+2)}$ (bat Stone 2024 pour $\omega \ge 35\,653$), asymptotique $(1+\varepsilon)\sqrt{\omega\log\omega}$, anti-abondant $p_4 \le (1+\varepsilon)(\omega\log\omega)^{255/256}$, et $p_{j+1} \le (\omega\log\omega)^{\beta_j}$ ($\beta_j < 1$) pour tout $j$ fixé ainsi qu'à rang croissant ;
       - Sandwich réciproque explicite (`opn_reciprocal_sum_lower_explicit`) : $\log 2 - \frac{2}{3p_1^2} - \frac{4(2\log 4 + 2)}{3p_1\log p_1} < T(n) < \log 2 + \frac{1}{2p_1^2}$ (strict $< \log 2$ si $p \ne p_1 \lor \alpha \ge 5$) et **concentration de masse sur les grands exposants** ($T_{\le 2K} \to 0, T_{>2K} \to \log 2$ quand $\omega \le p_1^A$) ;
       - Dichotomies Super-Norton : sauts de constante par divergence KL ($0.52597$ mod $3$, $0.61946$ mod $21$ à $\theta = 20/29$), $\max(\Omega/\omega, \omega/(p_1^2/\log p_1)) \to +\infty$ (`super_norton_bigOmega_dichotomy`), et $\omega > p_1^A$ dès que $\#\{q : v_q > 2K\} \le p_1^\beta$ ($\beta < 2$) (`super_polynomial_omega_of_few_high_exp`).
   - **Plan d'attaque Voie III sondé (NON encore compilé dans `OvernightLab/`) :** Documenté uniquement dans [`wave1_Track_III_Zsigmondy_UnitEq_Pasten_final.json`](../overnight/reports/wave1_Track_III_Zsigmondy_UnitEq_Pasten_final.json) et [`probe_track3.py`](../overnight/reports/probe_track3.py) : planification de $q_0 = 3$ pour 1-*restrained* (Ochem–Zelinsky juil. 2026) + $k \le 13$ ($q \equiv 2\bmod 3$), bornes LP paramétriques ($11\omega \le 4\Omega + n_4 + 21$, $178\omega \le 57\Omega + 74 n_4 + 185$), loi de conservation $3$-adique + Zsigmondy, $\Phi_3(\Phi_5(q))$ dans $\mathbb{Z}[\omega]$, et application de Pasten (déc. 2026) + `TauCeti.ExponentialEquation.Gap`. **Ce corpus Voie III relève strictement du Statut C (esquisse/blueprint sondé, non compilé en Lean).**

### 2.5 Audit des preuves externes (`external/`)

| Dépôt isolé | État de compilation & Version | Correspondance ponts (`external/bridges/`) | Lacunes & caveats critiques audités (`AUDIT_EXTERNAL_PROOFS.md`) |
| :--- | :--- | :--- | :--- |
| **`external/riemann-hypothesis`** (Alpöge / Anthropic `grh-lean` `@ 406bf42fd1aa`) | `827` fichiers (`489\,727` lignes), Lean `v4.37.0`, même commit Mathlib (`b19a33db3379`), restauré par **cache CI/TauCeti** (`0 sorry`, SHA-256 vérifié, non recompilé localement depuis les sources). | [`CheckRH_GRH.lean`](../external/bridges/CheckRH_GRH.lean) : égalité définitionnelle (`rfl`) avec `RiemannHypothesisStmt` et `GeneralizedRiemannHypothesisStmt`, axiomes standards. | (1) Cache SHA-256 $\ne$ recompilation locale complète ; (2) « indigestion de preuve » / lisibilité humaine encore en cours d'extraction ; (3) `+16 Go` de dépendances (`TauCeti`) si intégré au `lakefile.toml` racine ; (4) aucune déduction vers `EffectiveLinnikERHStmt`. |
| **`external/openai-math`** (Familles 383 & 384 `@ d8a83e95f278`) | Lean `v4.34.1`, **compilé 100 % depuis les sources** via `external/verify-abc/` en 3 vagues : Wave 1 *abc* (`585` modules, `118\,884` lignes), Wave 2 `MinimalFourTermException ∪ SharpHigherAbc` (`1\,075` modules), Wave 3 ERH (`1\,081` modules, `199\,784` lignes). | [`CheckABC.lean`](../external/bridges/CheckABC.lean), [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean) (`1\,769` lignes, `0 sorry` : Brownawell–Masser $3\times 3$ Wronskien $g \le 1$, `FourTermABCConjectureStmt`, `JointRadicalBoundStmt`), [`CheckERH.lean`](../external/bridges/CheckERH.lean) (RH, GRH primitive, ERH Dedekind, Hecke/Artin). | (1) ***Specification gap*** : audit sémantique humain des définitions internes `OAI.*` en cours ; (2) **Tour à 4 exponentielles** dans `Effective.cutoff` ($s = 2^{\lceil 64000/\eta\rceil} \to k = 2^{s^{50}} \to h_0 = 2^{k^3} \to \operatorname{cutoff}(\delta) = 3^{h_0}$) rendant `B` astronomiquement inaccessible ; (3) **`EffectiveLinnikERHStmt` absent** (`Primes.lean` ne donne qu'un `∀ᶠ W` sur puissances `M^k`, mod `1 mod M^k`) ; (4) **`BakerExplicitABCStmt` non prouvé** (strictement plus fort que *abc*). |

---

## 3. Taxonomie épistémique rigoureuse (Statuts A / B / C / D)

Pour prévenir toute ambiguïté entre théorèmes certifiés par le noyau Lean, littérature mathématique établie, hypothèses externes ou prépublications récentes, et verrous ouverts, chaque objet cité dans ce rapport est rattaché à l'un des quatre statuts suivants :

- **Statut (A) — Formalisé et vérifié en Lean 4** (`0 sorry`, `0 axiom`, `0 native_decide`, axiomes exclusivement dans `[propext, Classical.choice, Quot.sound]`).
- **Statut (B) — Prouvé dans la littérature évaluée par les pairs** (admis comme résultat mathématique établi, non encore entièrement formalisé ou en attente d'instance Lean dans `assumptions/`).
- **Statut (C) — Hypothèse externe assumée, prépublication récente, extension computationnelle ou plan d'attaque sondé non compilé**.
- **Statut (D) — Obstruction mathématique ouverte / verrou structurel résiduel**.

| Objet / Résultat / Référence | Statut | Portée & Précision épistémique vérifiée |
| :--- | :---: | :--- |
| `euclid_euler`, `perfect_not_square`, `perfect_not_prime_pow`, `sum_inv_divisors_eq_two` | **(A)** | Cœur `PerfectNumber/` & `CanonicalForm.lean`, Lean `v4.37.0`. |
| Euler (`p^α m^2`), Touchard, Sylvester (`105 ∤ n`, `ω ≥ 5`), Dickson, Acquaah–Konyagin, Nielsen (`2^{4^ω}`), Hornfeck–Wirsing, Silverman (`abc ⇒` non-Wieferich) | **(A)** | Déchargés par `instance` dans `assumptions/Assumptions/Proofs/`. |
| Kühnel ($\omega \ge 6$), $n \ge 10^{17}$, $m \ge 984\,555$, $\Omega \ge 15$ ($\ge 19$), Norton ($3 \nmid n \implies \omega \ge 8$ ; $\gcd(n,15)=1 \implies \omega \ge 15$ ; $\gcd(n,105)=1 \implies \omega \ge 27$), $16$ exposants uniformes exclus ($10$ dans `KanoldUniformExclusions` + $6$ en Track 4), Luca–Pomerance (`17/26`), Klurman (`9/14`) | **(A)** | Prouvés dans `strategy/Strategy/Proofs/` (`GrunAndMinFac.lean`, `SteuerwaldExtended.lean`, `EvenExponentsObstructions.lean`, `EvenExponentsTight.lean`, `RadicalRegimeTight.lean`, etc.) ; la Partie 0 d'`AssemblyStatus.lean` (`odd_perfect_unconditional_master_summary`) synthétise spécifiquement $n \ge 10^{17}$, $\omega \ge 6$, $m \ge 984\,555$, $\Omega \ge 15$ ($\ge 19$), $3 \nmid n \implies \omega \ge 8$, `KanoldUniformExclusions` ($10$ exposants) et les dichotomies $5/8$ et $31/50$. |
| Records du dépôt : `55/92` ($\operatorname{rad}^{92} < n^{55}$), `11/18`, `8/13`, `5/8` (`PALOMAR-2026-12-22-000137`), `51/19` & `78/29` (`PALOMAR-2026-12-24-000091`), `1128·minFac < 250·ω + 13113`, `(P₁P₂)^{25} < 2^{25} n^{12}`, `(P₁P₂P₃)^{50} < 2^{50} n^{29}`, `P₁^{25} < 2^{25} n^8` | **(A)** | Compilés `0 sorry`, vérifiés par `scripts/verify_all.sh` (`56` déclarations `#print axioms`). Les paquets Palomar dédiés (`11/18`, `top_primes`) sont prêts localement (`lake comparator` 3 noyaux). |
| Réductions conditionnelles `AssemblyStatus.lean` (Parties A, B, C) & obstruction `jointRadicalBound_requires_poly_for_k_ge_two` (`PALOMAR-2026-12-23-000143`) | **(A)** | L'implication `(Hypothèse + Verrous) ⇒ Résultat` est un théorème Lean `0 sorry` ; la prémisse externe (`EffectiveABC`, `JointRadicalBoundStmt`) relève de **(C)**. |
| `OvernightLab/Track1` ($P_k^{4k+1} < 8k^3 n^2$, Fermat `2/11`, composé `3r₀+1`, $f \ge 1$, $e=2$ `64/193`) & `OvernightLab/Track2` ($p_1 \le 25\sqrt{\omega\log(\omega+2)}$, $T(n)$ sandwich, Super-Norton KL, dichotomies) | **(A)** | Compilés `0 sorry` dans `overnight/tauceti_lab/OvernightLab/` (`wave3_summary.json`), axiomes standards sur `TauCeti v4.37.0` + Mathlib `v4.37.0`. |
| Iannucci ($P_2 > 10^4$, $P_3 > 100$), Goto–Ohno ($P_1 > 10^8$), Nielsen ($\omega \ge 10$, *Math. Comp.* 2015), Ochem–Rao (*Math. Comp.* 2012 : $n > 10^{1500}, \Omega \ge 101$ ; 2014a : $\Omega \ge 2\omega+51$ ; 2014b : $n < \operatorname{rad}^2 \implies p > 10^{60}$), Clayton–Hansen (2023), Andersen–Nielsen (2022, 21 spoofs $k < 7$), Stone (2024) | **(B)** | Littérature publiée à comité de lecture (statut `...Stmt` en Lean pour les bornes de `assumptions/Assumptions/OddPerfect.lean`). |
| Ochem–Rao étendu ($n > 10^{2000}$, $n > 10^{2200}, \Omega \ge 121, \Omega \ge 2\omega+55$), Brown (2016, $p < m$ sur arXiv) | **(C)** | Extensions computationnelles LIRMM ou prépublications non évaluées / non formalisées. |
| Taylor (déc. 2026, `hexagon:2612.01892v1`, $\operatorname{rad}^{122} \le 2^{100049} N^{73}$, Lean 4) ; Pasten (déc. 2026, `arXiv:2612.02284`, `PALOMAR-2026-12-12-000033`, *abc* sous-exponentiel) ; Ochem–Zelinsky (juil. 2026, `arXiv:2607.19746`, $q_0 = 3$ pour 1-*restrained*) | **(C)** | Prépublications de 2026 (non intégrées dans le build racine `perfect-number`). Note : la borne $55/92$ **(A)** du dépôt bat Taylor sans dépendre de sa formalisation. |
| Preuves Lean externes de RH / GRH (`external/riemann-hypothesis`, `v4.37.0`) et *abc* / `EffectiveABC` / `FourTermABC` / `JointRadicalBound` / ERH (`external/openai-math`, `v4.34.1`) | **(C)** | Compilées avec axiomes standards (`openai/math` 100 % depuis les sources, `riemann-hypothesis` via cache CI), mais classées **(C)** vis-à-vis de `perfect-number` en raison du *specification gap* (audit sémantique humain en cours) et de la non-importation par la racine. |
| `BakerExplicitABCStmt`, `EffectiveLinnikERHStmt` (déduction analytique `GRH ⇒ p ≤ C(φ(q) log q)²`), et `NTermABCConjectureStmt` pour $k \ge 5$ | **(C) / (D)** | Aucune formalisation Lean publique ; `BakerExplicitABCStmt` est strictement plus fort que *abc* ; `EffectiveLinnikERHStmt` requiert ~1 500–3 000 lignes de théorie analytique absentes des deux dépôts externes. |
| Blueprints Voie III (`wave1_Track_III_Zsigmondy_UnitEq_Pasten_final.json`) | **(C)** | Esquisses complètes vérifiées numériquement par `probe_track3.py`, **non encore compilées en Lean** dans `OvernightLab/`. |
| `no_odd_perfect`, `infinite_even_perfect`, les 6→5 verrous résiduels d'`AssemblyStatus.lean`, $\omega(d) \to \infty$, `Poly = 0` ($k \ge 2$), tour de Pell en $q = 7$, $\operatorname{rad}(N) < N^{1/2}$, et Dris complet ($p^\alpha < m$) | **(D)** | Obstructions mathématiques ouvertes constituant le cœur du problème. |

---

## 4. Anatomie des goulots d'étranglement majeurs (B1–B5)

Pourquoi trois siècles d'attaques n'ont-ils pas éliminé les nombres parfaits impairs, alors même que de nombreuses inégalités très fines sont prouvées ? L'analyse conjointe de la formalisation Lean et de la littérature met au jour **cinq verrous fondamentaux**.

```mermaid
flowchart TD
    OPN["Hypothèse : N = p^α m² NPI (σ(N) = 2N)"]
    B1["B1 : Barrière d'abondance & symétrie des spoofs (Descartes, Andersen-Nielsen 2022)"]
    B2["B2 : Divergence ω(N) → ∞, ω(d) → ∞, |S_p| → ∞ (tour de Nielsen 2^(4^ω))"]
    B3["B3 : Mur du radical rad(N) vs N^(1/2) (55/92 & 73/122 > 1/2 ; branches C1/C2)"]
    B4["B4 : Tours de Pell (q = 7), facteurs sans carré s_* > S & strates e₀ ∈ {2,3}"]
    B5["B5 : Limites des conjectures externes (4-exp cutoff, Poly = 0, GRH ⇏ Linnik effectif)"]

    OPN --> B1
    OPN --> B2
    OPN --> B3
    OPN --> B4
    B2 & B3 & B4 --> B5
    B5 -->|"6→5 verrous résiduels dans AssemblyStatus.lean"| OPEN["PerfectNumber.no_odd_perfect (D)"]
```

### B1 — Barrière d'abondance et symétrie des *spoofs*

En 1638, Descartes exhiba $N_D = 198\,585\,576\,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22\,021^1$, qui satisfait la formule multiplicative formelle $\tilde{\sigma}(F) = 2F$ si l'on traite le facteur composé $22\,021 = 19^2 \cdot 61$ comme un nombre premier. Andersen, Nielsen et al. (*J. Number Theory*, 2022) ont classifié exhaustivement les factorisations *spoof* impaires primitives à moins de $7$ bases : il en existe exactement **21** (dont le *spoof* négatif de Voight).

**Mécanisme de blocage :**
- Toute démonstration qui n'utilise que l'identité multiplicative formelle $\prod_i \sigma(b_i^{e_i}) = 2\prod_i b_i^{e_i}$, les congruences modulaires locales (Euler, Touchard, mod 12/36) et les estimations d'abondance ($I(N) = 2$, bornes élémentaires sur $T(N)$ ou $p_1(N)$ style Norton) **s'applique mot pour mot aux *spoofs*** et ne peut donc jamais conclure.
- Même des inégalités plus avancées sont testées explicitement sur le *spoof* de Descartes : [`BigOmegaLinearBounds.lean`](../strategy/Strategy/Proofs/BigOmegaLinearBounds.lean) (`descartesSpoof_violates_51_19`, $305 < 306$ à `51/19`), [`TopTwoPrimes.lean`](../strategy/Strategy/Proofs/TopTwoPrimes.lean) (`descartesSpoof_top_two_primes_filter`, $2^{25} N_D^8 < 22\,021^{25}$ à `8/25`), [`RadicalRegimeWorldRecord55_92.lean`](../strategy/Strategy/Proofs/RadicalRegimeWorldRecord55_92.lean) (`descartesSpoof_fiftyfive_ninetyseconds_filter`, violation de `55/92`, `73/122` et `3/5` avec facteur formel $F$) et [`AssemblyStatus.lean`](../strategy/Strategy/Proofs/AssemblyStatus.lean) (`descartesSpoof_assembly_status_filter`, cohérence de `5/8`, `31/50` et des témoins `T18`, `T27`, `T28a/b`, `T29a`), prouvant que ces théorèmes exploitent réellement la primalité des facteurs. Cependant, **la primalité des diviseurs de $m^2$ demeure exploitée uniquement de façon locale ou paire à paire** (via $\Phi_d(q)$), sans contrainte globale capable de détruire tous les *spoofs* pour $\omega$ arbitrairement grand.

### B2 — Divergence combinatoire $\omega(N) \to \infty$, $\omega(d) \to \infty$, $|S_p| \to \infty$

Le théorème de Dickson (1913, formalisé dans `Dickson.lean`) assure la finitude pour $\omega(N)$ fixé, et Nielsen (2003, `Nielsen.lean`) donne $N < 2^{4^{\omega(N)}}$. Symétriquement, sous *abc* (`AssemblyStatus.lean` Partie A) et sous `JointRadicalBoundStmt` (Partie B), on contrôle intégralement tout $\omega(d) \le K_d$ (pour $d = \sigma(m^2)/p^\alpha$ ou $d$ dans le cas $\alpha=1$) et tout $|S_p| \le K_p$ (où $S_p = \{q \mid m : p \mid \sigma(q^{2e_q})\}$).

**Mécanisme de blocage :**
- La tour doublement exponentielle $2^{4^{\omega(N)}}$ rend l'élimination cas par cas impossible dès $\omega(N) \ge 11$.
- Symétriquement, les recherches par chaînes de facteurs (Ochem–Rao : $N > 10^{1500}, \Omega \ge 101$ en 2012, puis $> 10^{2200}, \Omega \ge 121$ en extension LIRMM) repoussent les seuils inférieurs par exploration d'arbres finis, mais **laissent intact le régime asymptotique $\omega(N) \to \infty$, $\omega(d) \to \infty$, $|S_p| \to \infty$**.
- Pire encore : dans les preuves conditionnelles à *abc* ou `JointRadicalBound`, le nombre de couplages multiplicatifs croît avec $\omega(d)$ et $|S_p|$, ce qui dégrade les exposants et fait diverger les constantes et les degrés polynomiaux. C'est précisément pour cette raison que les 5 verrous résiduels de la Partie B satisfont tous $K_d < \omega(d)$ (et $K_p < |S_p|$ en Lock B).

### B3 — Le mur du radical $\operatorname{rad}(N)$ vs $N^{1/2}$

Écrivons l'invariant $K := m / \operatorname{rad}(m) \ge 1$. Lorsque $\alpha = 1$ ($N = p m^2$), on a $\operatorname{rad}(N) = p \operatorname{rad}(m)$, d'où l'identité structurelle exacte :
$$K^2 \operatorname{rad}(N)^2 = p \cdot N \qquad \text{(et plus généralement } K^2 \operatorname{rad}(N)^2 = p^{2-\alpha} N\text{)}.$$
Cette identité gouverne toute la hiérarchie du radical :
- Si $\alpha \ge 5$, le facteur $p^{\alpha - 2} \ge p^3$ pousse immédiatement l'exposant sous $1/2$ (`radical_m_quotient_and_alpha_ge_five_tight` prouve $968\,877\,\operatorname{rad}(N)^2 \le N$).
- En revanche, dès que $\alpha = 1$ et $K$ est borné (ou modérément grand), obtenir $\operatorname{rad}(N) < N^\beta$ équivaut à borner $p < K^2 N^{2\beta - 1}$. Avec le record d'Acquaah–Konyagin $p \le P_1(N) < (3N)^{1/3}$, l'injection directe plafonne mécaniquement à $\beta = 2/3$ ($0.6667$).
- Les percées de Luca–Pomerance ($17/26 \approx 0.6538$), Klurman ($9/14 \approx 0.6429$), `5/8` (`0.625`), `8/13` (`0.6154`), `11/18` (`0.6111`), Taylor (`73/122 ≈ 0.59836`) et du record mondial du dépôt `55/92` (`≈ 0.59783`) exploitent des chaînes cyclotomiques $\Phi_3(q) = q^2 + q + 1$ quand le générateur d'Euler $q$ satisfait $e_q = 1$ et $q \mid \sigma((m')^2)$ (branches internes `C1 (r ∤ h)`, `C1 (r ∥ h)`, `C2-A`, `C2-B` annihilée à `False`, et `C2-C` dans [`RadicalRegimeWorldRecord55_92.lean`](../strategy/Strategy/Proofs/RadicalRegimeWorldRecord55_92.lean)).
- **Pourquoi l'exposant bloque autour de $0.5978$ et reste loin de $1/2 = 0.5000$ :** dans les branches internes `C1`/`C2`, le générateur $q$ satisfait $p \mid q^2 + q + 1$ et $q \mid r_1^2 + r_1 + 1$, mais $h = (p+1)/2$ absorbe des facteurs carrés et les résultants quadratiques/cubiques entre $(p, q, r_1, r_2)$ ne parviennent pas à pousser $p$ en dessous de $N^{1/5}$ (ce qui donnerait $3/5$ sans constante, atteint à $55/92$) ou de $N^0$ (qui donnerait $1/2$). Or Ochem–Rao (*Fib. Quart.* 2014b) ont montré que franchir $\operatorname{rad}(N) < N^{1/2}$ (i.e. $N < \operatorname{rad}(N)^2$ faux) serait critique : inversement, si $\operatorname{rad}(N) > N^{1/2}$, alors $p > 10^{60}$, mais **personne ne sait prouver inconditionnellement $\operatorname{rad}(N) < N^{1/2}$** ni même $\operatorname{rad}(N) \ll N^{1/2 + \varepsilon}$.

### B4 — Obstructions cyclotomiques, $p$-adiques et tours de Pell

Au cœur des verrous locaux se cachent de véritables équations de Thue, Pell et $S$-unités qui imitent parfaitement les équations des NPI :
1. **La tour de Pell en $q = 7$ (`OvernightLab/Track1` & `probe_track1.py` Suite 2C) :** Lorsqu'on cherche à améliorer Acquaah–Konyagin ($P_1(N) < (3N)^{1/3}$) vers $P_1(N) \ll N^{1/3 - \delta}$ *uniformément pour tout exposant* $e = v_q(m) \to \infty$, la dichotomie `odd_perfect_order_tower_dichotomy` isole le cas critique où plus de $4/5$ de la valuation $q$-adique $b = v_q(\sigma((m')^2))$ provient de nombres premiers $r \mid m'$ avec $\operatorname{ord}_q(r) = 2a_r + 1 \ge 3$. Pour $q = 7$, l'équation $r^2 + r + 1 = t_r \cdot 7^{b_r}$ (avec $a_r = 1$, $d_r = 3 \mid 7 - 1$) admet par relèvement de Hensel des racines modulo $7^{b_r}$ correspondant à l'équation de type Pell/Thue :
   $$(2r + 1)^2 + 3 = 4\,t_r\,7^{b_r}.$$
   À partir des bornes $p < 3 q^b$ et $t p^3 < 6 n$ (`euler_gen_order_tower_decomp`), *toute* minoration uniforme $t \ge q^{\alpha b}$ avec **$\alpha > 0$** (seuil critique $\alpha = 0$) suffirait à donner $p^{3+\alpha} < C n$, donc $P_1(N) < C N^{1/(3+\alpha)}$ strictement sous $1/3$ (en particulier, dans `TauCetiOrderBounds.lean`, les composantes non verrouillées vérifient $t_r > q^{(5/3)b_r}$, ce qui entraîne $t > q^{b/3}$, soit $\alpha = 1/3$ et $p^{10} < 648 n^3$, dès que $b \le 5 b_{\mathrm{non}}$). Or sur la tour de Pell $q = 7$, un représentant premier exceptionnellement petit ($r \sim 7^{b_r/2}$) produit un cofacteur borné $t_r = O(1)$, mettant en échec *tout* exposant $\alpha > 0$ dans $t \ge q^{\alpha b}$ et bloquant la descente sous $N^{1/3}$ uniformément en $e$ !
2. **Les 5 facteurs sans carré de Lock B (`ResLockBNot3`, `ResLockBAlphaGe17`) :** Pour $\alpha \ge 5$ et $m < p^\alpha$, les demi-équations $\sigma(p^{k-1}) = s_A x^2$ et $p^k + 1 = 2 s_B y^2$ (et, lorsque $3 \mid k = (\alpha+1)/2$, le découpage en $s_0, s_1, s_2$ de $(p^{k/3}+1)/2$ et $p^{2k/3} \pm p^{k/3} + 1$) résistent dès que tous les facteurs sans carré $s_A, s_B, s_0, s_1, s_2$ croissent au-delà du seuil $S$ comme des puissances fractionnaires de $p^\alpha$. Aucun lemme élémentaire d'ordre multiplicatif ou de descente en $\mathbb{Z}[\omega]$ n'empêche jusqu'ici $s_i \approx p^{\theta}$ de rester sans carré.
3. **Les survivants $\omega(d) = 3, e_0 \in \{2, 3\}$ en Lock C (`ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) :** Sous *abc* seul (sans `JointRadicalBound`), les équations couplées sur les 3 facteurs premiers de $d = q_0^{2e_0} \dots$ font apparaître des solutions de Pell (comme $(3, 181, 313)$ avec $313^2 + 313 + 1 = 3 \cdot 181^2$) qui satisfont $q_1 q_2 > q_0$ et neutralisent l'application équation par équation de *abc* — laissant survivre l'unique strate $e_0 = 2$ pour $g = 1, q_0 = q_{\max}$ et $e_0 \in \{2, 3\}$ pour $g > 1$.

### B5 — Limites structurelles des grandes conjectures externes

Même en supposant les plus grandes conjectures du millénaire, quatre limitations strictes ont été établies formellement dans ce dépôt :
1. **Inaccessibilité numérique de la tour à 4 exponentielles (`Effective.cutoff`) :** Dans `external/openai-math`, la constante $K(\delta)$ d'`EffectiveABC` passe par $s = 2^{\lceil 64000/\eta\rceil} \to k = 2^{s^{50}} \to h_0 = 2^{k^3} \to \operatorname{cutoff}(\delta) = 3^{h_0}$. Injecter $K = \operatorname{cutoff} + 1$ dans `no_odd_perfect_of_effective_abc_and_locks` donne une borne $B$ littéralement incalculable et infiniment hors de portée de toute recherche finie (alors même que `BakerExplicitABCStmt`, à décroissance $C\varepsilon^{-\omega(abc)}$, reste non prouvé).
2. **Inévitabilité de `Poly = 0` en boîte noire (`LockCJointRadical.lean`) :** `jointRadicalBound_requires_poly_for_k_ge_two` prouve qu'il est **mathématiquement impossible** (sans démonstration de transcendance ou géométrie supplémentaire) de supprimer l'hypersurface exceptionnelle $P(a_0/c_0, \dots, a_{k-1}/c_{k-1}) = 0$ pour $k \ge 2$ à partir du seul énoncé `JointRadicalBoundStmt`, et `jointRadicalBound_blackbox_adversarial_vanishing` montre qu'un témoin $(P, C)$ arbitraire peut toujours être multiplié par $\prod_i (27 X_i - 1)$ pour s'annuler sur des coordonnées prescrites.
3. **Absence de pont ERH/GRH $\implies$ Linnik effectif et non-transférabilité automorphe :** L'audit [`literature/2026_Analysis-RH-abc-Techniques-for-OddPerfect.md`](../literature/2026_Analysis-RH-abc-Techniques-for-OddPerfect.md) établit que : (i) ni `external/riemann-hypothesis` ni `external/openai-math` ne formalisent la déduction uniforme $\mathrm{GRH} \implies p \le C(\varphi(q)\log q)^2$ (`Primes.lean` ne traite que `∀ᶠ W`, mod $M^k$, classe $1$) ; (ii) l'arsenal automorphe et cohomologique d'Alpöge (`U(p,q)`, variétés de Shimura, correspondance thêta, modules de Kisin, `GlobalSieve`) **ne s'applique pas** à l'équation ponctuelle $\sigma(N) = 2N$ (absence de motif ou de courbe de Frey pour $\omega(N)$ arbitraire).
4. **Incertitude sémantique (*specification gap*) :** L'audit humain des 226 390 fichiers d'`openai/math` et des 827 fichiers de `riemann-hypothesis` est toujours en cours, interdisant toute transformation prématurée en axiomes globaux.

---

## 5. Évaluation et matrice comparative des 5 principales pistes de recherche

### Voie 1 — *abc* conjoint (`JointRadicalBound`), *abc* sous-exponentiel de Pasten (`arXiv:2612.02284`) et géométrie diophantienne

- **Mécanisme central :**
  1. Comme démontré dans `literature/2026_Analysis-RH-abc-Techniques-for-OddPerfect.md` (§4.2) et formalisé dans [`LockCEoOneAllKComplete.lean`](../strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean), l'application simultanée de `JointRadicalBound` aux $k = \omega(d)$ équations $q_i^{2e_i+1} - 1 = (q_i - 1)\sigma(q_i^{2e_i})$ ne compte le radical partagé $\operatorname{rad}(p d)$ **qu'une seule fois**, ce qui fait basculer le bilan des exposants vers $\sum_{i=1}^{k-1}(2e_i - 1 - o(1))\log q_i - (1+o(1))\log q_0 \le C$ et **ferme intégralement tout $\omega(d) \le K_d$** (hors `Poly = 0`).
  2. Le plan sondé Voie III (`wave1_Track_III_Zsigmondy_UnitEq_Pasten_final.json`) montre que le théorème *abc* sous-exponentiel inconditionnel de **Héctor Pasten** (déc. 2026, `arXiv:2612.02284`, `PALOMAR-2026-12-12-000033`, $\log\log c \ll \log R / \log\log R$) se réduit *sans aucun calcul différentiel* (en ~15 lignes élémentaires) à une forme *abc* sous-exponentielle effective impliquant une **croissance super-polynomiale locale** :
     $$\forall A > 0,\ \exists c_A > 0,\quad c_A \big((a + 1)\log q\big)^A \le q^2 \operatorname{rad}(\sigma(q^a))$$
     uniformément pour tout NPI et tout $q^a \parallel N$ (y compris lorsque $\omega(N) \to \infty$), et de même pour les demi-équations $1 + p^k = 2 s_B y^2$ et $1 + (p-1) s_A x^2 = p^k$ de Lock B ($\alpha \ge 5$).
- **Ce qu'elle débloque :** La fermeture complète des strates de petits $k$ et de l'exposant local $a$ sur des facteurs premiers lisses ; couplée à `TauCeti.ExponentialEquation.Gap`, elle borne explicitement $(a+1)\log q \le 2C\log(2C/\log 2)$ sur tout ensemble $S$ de premiers obéissant à une forme linéaire de Baker.
- **Limites et risques :** (i) Pour `JointRadicalBound`, la dépendance en $k$ empêche de passer directement à $\omega(d) \to \infty$, et l'exclusion `Poly = 0` exige une preuve géométrique ad hoc (e.g. par hauteur/sous-variétés ou positivité des points premiers $(q_i^{2e_i+1})$) ; (ii) le théorème de Pasten est local sur $q^a$ et reste à formaliser/importer dans `perfect-number`, tout en ne bornant pas $N$ globalement lorsque $q$ varie et $a = 1$.

### Voie 2 — RH / GRH / ERH, cribles analytiques et « Super-Norton » (`TauCeti`)

- **Mécanisme central :** Exploite les théorèmes des nombres premiers en progressions arithmétiques (`Chebyshev.exists_abs_psiAP_sub_div_totient_le_div_log_pow` de `TauCeti`) couplés au théorème des restes chinois (CRT) sur les racines de $\Phi_r(x)$ modulo les petits premiers $\ell \le L < p_1(N)$ (module `OvernightLab/Track2`).
- **Avancées déjà prouvées dans le dépôt (Statut A) :**
  - `opn_reciprocal_sum_concentrates_on_high_exp` : si $\omega(N) \le p_1(N)^A$, alors $100\,\%$ de la masse réciproque $\log 2$ se concentre sur les exposants strictement supérieurs à $2K$ ($T_{>2K} \to \log 2$ et $T_{\mathrm{even},\le 2K} \to 0$).
  - `super_polynomial_omega_of_few_high_exp` : si le nombre de premiers à exposant élevé $\#\{q \mid N : v_q(N) > 2K\} \le p_1(N)^\beta$ pour un $\beta < 2$, alors $\omega(N) > p_1(N)^A$ pour **tout** $A > 0$.
  - `super_norton_bigOmega_dichotomy` : $\max\big(\Omega(N)/\omega(N),\, \omega(N)/(p_1^2/\log p_1)\big) \to +\infty$ quand $p_1(N) \to \infty$.
- **Synergie avec ERH/GRH :** Sous GRH/ERH, les termes d'erreur du PNT en AP passent de $x/(\log x)^k$ à $O(x^{1/2}\log(qx))$, abaissant drastiquement le seuil $P_0$ et étendant le couplage CRT jusqu'aux modules $M \approx p_1^{1/2 - \varepsilon}$. Si la déduction `GRH ⇒ EffectiveLinnikERHStmt` est formalisée, on obtient en sus un contrôle fin sur le plus petit générateur ou facteur premier dans une progression arithmétique fixée.
- **Limites et risques :** Toute la machinerie de Norton/Super-Norton ne produit de contradiction qu'à **grand $p_1(N)$** et exige une majoration des grands exposants pour éviter l'échappatoire $\omega(N) > p_1^A$. Par ailleurs, pour $p_1(N) = 3, 5, 7, \dots$ borné, Super-Norton est inopérant.

### Voie 3 — Théorie multiplicative pure, grands/petits facteurs premiers ($P_1, P_k, p_1$), $\Omega/\omega$ et *k-restrained*

- **Mécanisme central :** Optimisations linéaires (LP primal=dual sur la partition de $\mathbb{Z}[\omega]$ et des résidus mod $3$, $15$, $21$, $210$), élimination de parité et récurrences sur $P_k(N)$, et analyse par feuilles d'abondance des NPI *k-restrained* (où $k = |\{q \mid N : 2 \mid v_q(N),\, v_q(N) \ge 4\}|$ est borné).
- **Acquis et prolongements (Statuts A et C) :**
  - `OvernightLab/Track1` brise $1/(2k)$ pour tout $k \ge 3$ ($P_k^{4k+1} < 8k^3 N^2$) et $1/3$ pour $P_1$ dans quatre régimes infinis (Fermat, $2e+1$ composé, $f \ge 1$, $e=2$ avec $64/193$).
  - L'esquisse Voie III (`wave1_Track_III_...`) étend Ochem–Zelinsky (juil. 2026, `arXiv:2607.19746`, $q_0 = 3$ pour 1-*restrained*) aux $k$-*restrained* jusqu'à $k \le 13$ ($q \equiv 2\bmod 3$) et établit la loi de conservation $3$-adique pour 1-*restrained* : $2e = |\{r \mid N : r \ne p, r \equiv 1\bmod 3\}| + v_3(\alpha+1) + [p \equiv 2\bmod 3]v_3(p+1)$.
- **Limites et risques :** Le prober (`probe_track3.py`) a démontré l'existence de **rayons extrémaux exacts** saturant les bornes LP ($\Omega/\omega = 51/19$ général et $78/29$ pour $3 \nmid N$, ainsi que $11/4$ pour $n_4 = 0$), prouvant qu'aucun découpage mod $15$ ou mod $105$ ne peut améliorer ces pentes globalement. De plus, l'approche *k-restrained* exige par définition que le nombre d'exposants pairs $\ge 4$ reste borné, ce qui entre en tension frontale avec la concentration `Super-Norton` ($T_{>2K} \to \log 2$).

### Voie 4 — Méthodes cyclotomiques, $p$-adiques, $S$-unités et formes linéaires de logarithmes (Baker–Laurent–Matveev)

- **Mécanisme central :** Remplacer les bornes *abc* ineffectives ou à 4 exponentielles par des **minorations inconditionnelles explicites** de formes linéaires en 2 ou 3 logarithmes complexes et $p$-adiques (Bugeaud–Laurent 1996, Laurent 1994 par déterminants d'interpolation, Matveev), appuyées sur l'arithmétique exacte des corps quadratiques/cyclotomiques ($\mathbb{Z}[\omega]$, `ImaginaryQuadraticField.lean`), les valuations de Gauss (`GaussValuation.lean`) et l'API déjà présente dans le dépôt (`PadicLog/{Def,...,Exp}.lean`, `CyclotomicValuations.lean`, `EisensteinDescent.lean`).
- **Ce qu'elle débloque :**
  1. **Élimination directe de la constante astronomique $B$ :** Là où `Effective.cutoff` bloque tout calcul, Baker/Laurent donne des bornes en $O((\log H)^2)$ ou $O(p^\varepsilon)$ sur les exposants des équations $p^k + 1 = 2s_B y^2$, $(p^{k}-1)/(p-1) = s_A x^2$ (Lock B) et $q^{2e+1} - 1 = (q-1) k p$ (Dris / Lock C).
  2. **Attaque frontale de la tour de Pell en $q = 7$ :** Les formes linéaires $p$-adiques en 2 logarithmes (ou l'approximation diophantienne effective de Thue–Siegel–Baker sur $(2r+1)^2 + 3 = 4 t_r 7^{b_r}$) peuvent borner inférieurement $t_r$ en fonction de $7^{b_r}$ dès que $b_r$ est grand, cassant le goulot d'étranglement de $P_1(N) \ll N^{1/3-\delta}$ uniforme en $e$.
  3. **Exploitation directe de la primalité :** Des arguments en $\mathbb{Z}[\omega]$ comme le **blueprint sondé Voie III non encore compilé (Statut C)** `phi3_phi5_eisenstein_universal_obstruction` ([`wave1_Track_III_Zsigmondy_UnitEq_Pasten_final.json`](../overnight/reports/wave1_Track_III_Zsigmondy_UnitEq_Pasten_final.json), qui établit sur esquisse vérifiée numériquement $q^2 - q + 1 \notin Q_2$ pour tout premier impair $q \ge 3$, alors que l'énoncé échoue pour le composé $q = 36$) montrent comment exploiter véritablement l'irréductibilité des nombres premiers pour franchir le filtre des *spoofs*.
- **Limites et risques :** Les formes linéaires de Baker/Laurent ne contrôlent que **2 ou 3 unités/premiers à la fois** (ou un ensemble $S$ fini de premiers fixé). Elles échouent dès que $s_A, s_B$ dans Lock B possèdent un grand nombre de facteurs premiers arbitraires ($\omega(s_A s_B) \to \infty$) ou que $\operatorname{rad}(d)$ n'est pas borné.

### Voie 5 — Attaques hybrides conditionnelles combinées

- **Mécanisme central :** Combiner simultanément les bornes computationnelles étendues d'Ochem–Rao ($N > 10^{2000}$ ou $10^{2200}$, $\Omega \ge 121$, $p > 10^{60}$ si $N < \operatorname{rad}^2$), les réductions `AssemblyStatus.lean` (Parties A/B), *abc* effectif de type Baker ou Pasten, ERH/GRH pour le PNT en AP (Super-Norton effectif), et le pont `TauCeti.ExponentialEquation.Gap`.
- **Ce qu'elle ferme réellement :** Sous `OchemRaoUpdatedLowerBoundStmt` ($10^{2200}$), les amplifications du dépôt ferment des marges énormes sur le radical ($10^{526} \operatorname{rad}^{18} < n^{11}$, $10^{143} \operatorname{rad}^{122} < n^{73}$) ; avec Pasten + `Gap`, on ferme tout régime $S$-lisse local ; avec Baker explicite à la place de `Effective.cutoff`, on pourrait potentiellement descendre la borne $B$ de la Partie A vers la zone de test computationnel, sous réserve de fermer les 6→5 verrous.
- **Ce qui résiste toujours même en combinant toutes ces briques :** Aucune combinaison triviale des outils actuels ne ferme simultanément : (i) les régimes asymptotiques $\omega(d) \to \infty$ et $|S_p| \to \infty$ dans les 5 verrous résiduels, (ii) l'hypersurface `Poly = 0` de `JointRadicalBound`, et (iii) l'écart entre $55/92$ (ou $73/122$) et $1/2$ pour $\operatorname{rad}(N)$.

### Matrice comparative des 5 voies de recherche

| Piste | Cibles / Verrous adressés | Brise les *spoofs* ? | Dompte $\omega(N) \to \infty$ ? | Hypothèses externes requises | Risque / Obstruction principale | Leviers Lean 4 / `TauCeti` disponibles |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **Voie 1 : *abc* conjoint, Pasten & géométrie diophantienne** | Lock C ($\omega(d) \le K_d$, $e_0=2$), `ResLockBAlpha5`, composantes locales $q^a$ | **Oui** (via `Poly = 0` / hauteur / primalité des points) | **Partiellement** (Pasten est uniforme en $\omega$, `JRB` dépend de $k$) | `JointRadicalBoundStmt` ou Pasten (`arXiv:2612.02284`) **(C)** | Hypersurface `Poly = 0` pour $k \ge 2$ (`LockCJointRadical.lean`) ; borne $k$-dépendante | `CheckHigherABC.lean`, `LockCEoOneAllKComplete.lean`, `TauCeti.ExponentialEquation.Gap` |
| **Voie 2 : RH/GRH/ERH, cribles & Super-Norton** | Régime $p_1(N)$ grand, concentration $T_{>2K} \to \log 2$, liens $\Omega/\omega$ vs $\omega_1$ | **Partiellement** (CRT sur $\Phi_r$ brise l'abondance pure, pas tout *spoof*) | **Oui** (conçue pour $\omega(N), p_1(N) \to \infty$) | **Aucune** pour `Track2` **(A)** ; GRH/ERH **(C)** pour seuils effectifs | Inopérant pour $p_1$ petit ; l'échappatoire $\omega > p_1^A$ neutralise le comptage des petits exposants | `OvernightLab/Track2/*` (`PrimeAPAnalytic`, `SuperNortonDichotomy`), `TauCeti` PNT en AP |
| **Voie 3 : Multiplicative pure ($P_1, P_k, p_1$, $\Omega/\omega$, *k-restrained*)** | $P_k(N)$, $P_1(N)$ par régimes, $q_0 = 3$ (1-*restrained*), bornes $\Omega/\omega$ | **Localement oui** ($\mathbb{Z}[\omega]$, mod 4/8/12) | **Oui** pour $P_k$ et $\Omega/\omega$ ; **Non** pour *k-restrained* | **Aucune** **(A)** (ou $k$-*restrained* **(C)**) | Saturation exacte des LP (`51/19`, `78/29`) ; mur de la tour de Pell en $q = 7$ ; $k \to \infty$ | `OvernightLab/Track1/*`, `BigOmegaLinearBounds.lean`, `MinFacMod210.lean` |
| **Voie 4 : Cyclotomie, $p$-adique, $S$-unités & Baker–Laurent** | Lock B ($s_A, s_B, s_i > S$), tour de Pell $q=7$, Dris $p^\alpha < m$, borne $B$ | **Oui** (valuations exactes $v_\ell$, unités de $\mathbb{Z}[\omega]$) | **Non** (limité à $S$ fini ou 2–3 logs) | **Aucune** **(A)** (ou Baker explicite pour $k$ logs) | Explosion de la dépendance en $|S|$ quand $\omega(s_A s_B) \to \infty$ | `PadicLog/*`, `CyclotomicValuations.lean`, `EisensteinDescent.lean`, `AlgHeight`, `TwistedLattice` |
| **Voie 5 : Hybride conditionnelle combinée** | Amplifications du radical, strates mixtes, réduction de la borne $B$ | **Conditionnellement** | **Partiellement** (couvre davantage de branches) | Ochem–Rao $10^{2200}$ + Pasten/Baker + ERH **(C)** | N'élimine pas $\omega(d)\to\infty$ ni `Poly = 0` sans percée dans les Voies 1–4 | `AssemblyStatus.lean`, `RadicalRegimeWorldRecord55_92.lean` |

---

## 6. Caractérisation des avancées minimales pour une véritable percée (vs améliorations marginales)

La distinction entre progrès **incrémental** (qui raffine une constante ou un exposant à l'intérieur d'une même barrière méthodologique) et **percée structurelle minimale** (qui fait sauter un verrou qualitatif ou couple deux branches aujourd'hui disjointes) est résumée ci-dessous sur chacun des six fronts actifs.

### Tableau comparatif : amélioration marginale vs percée structurelle minimale

| Front mathématique | Amélioration marginale / incrémentale (insuffisante pour conclure) | Avancée minimale requise pour une véritable percée structurelle | Impact qualitatif attendu |
| :--- | :--- | :--- | :--- |
| **1. Exposant du radical $\operatorname{rad}(N) < C N^\beta$** | Grignoter $\beta$ entre $0.60$ et $0.58$ (ex. $55/92 \approx 0.5978 \to 5/9 \approx 0.5556$) ou élargir les constantes $10^{526}$ en supposant $N > 10^{2200}$. | Prouver **$\operatorname{rad}(N) < N^{1/2}$** (ou même $\operatorname{rad}(N) \ll N^{1/2+\varepsilon}$ effectif couplé à $p > 10^{60}$ d'Ochem–Rao 2014b), i.e., **borner $p = o(K^2)$ ou anéantir les branches internes `C1`/`C2` sous $\beta \le 1/2$**. | Inverse le sens d'attaque : impose $p > 10^{60}$ (2014b) ou force $m / \operatorname{rad}(m) = K \to \infty$ avec contrôle direct de l'exposant d'Euler. |
| **2. Plus grand et $k$-ième facteurs premiers ($P_1, P_k$)** | Améliorer les constantes devant $N^{2/(4k+1)}$ ou passer $e = 2$ de $64/193$ à $63/190$, ou ajouter $e = 3, 4$ isolés. | **Tuer la tour de Pell en $q = 7$** ($(2r+1)^2 + 3 = 4 t_r 7^{b_r}$) pour obtenir une minoration uniforme $t \ge q^{\alpha b}$ avec **$\alpha > 0$** (seuil critique $0$, via une croissance uniforme $t_r \gg q^{\eta b_r}$, $\eta > 0$, sur les composantes verrouillées) **indépendante de $e$**, impliquant $P_1(N) < C N^{1/(3+\alpha)}$ ($< N^{1/3-\delta}$) pour *tout* NPI. | Unifie Lock C ($\alpha = 1$) sous une borne sous-cubique uniforme sur $P_1(N)$ indépendante de $e_q$ et ferme l'échappatoire de la tour d'ordre (`TauCetiOrderBounds`). |
| **3. Problème de Dris ($p^\alpha < m$ vs $m < p^\alpha$)** | Fermer la bande étroite $m < p$ (déjà close sous *abc* dans `DrisNarrowBandTight.lean` et sur arXiv par Brown 2016) ou fermer $\alpha = 5$ seul sous `JRB`. | **Fermer $m < p^\alpha$ pour tout $\alpha \ge 5$** (Lock B : `ResLockBNot3` et `ResLockBAlphaGe17`) en bornant $\sigma(p^{k-1}) = s_A x^2$ et $p^k + 1 = 2 s_B y^2$ même lorsque $s_A, s_B > S$ croissent avec $|S_p| \to \infty$. | Réduit l'ensemble du problème des NPI au seul régime $\alpha = 1$ (ou $p^\alpha < m$, Lock C), éliminant définitivement les 2 verrous restants de Lock B. |
| **4. $\Omega/\omega$, *k-restrained* et Super-Norton** | Déplacer $\Omega/\omega$ de $51/19 = 2.684$ à $2.69$ (ou $178/57$ conditionnel à $n_4 = 0$), ou étendre *k-restrained* de $k \le 13$ à $k \le 15$. | **Éliminer la restriction *k-restrained* ($k \to \infty$)** en couplant la concentration Super-Norton ($T_{>2K} \to \log 2$) avec la croissance super-polynomiale de Pasten ($\operatorname{rad}(\sigma(q^a)) \gg ((a+1)\log q)^A$) pour contraindre simultanément $v_q(N) \ge 4$ et $\omega(N)$. | Relie directement le bas du spectre ($p_1$, petits exposants $T_{\le 2K}$) au haut du spectre (grands exposants $T_{>2K}$), brisant l'échappatoire $\omega > p_1^A$. |
| **5. Lock C & `JointRadicalBound` (`Poly = 0`)** | Fermer des sous-strates finies supplémentaires ($e_0 = 2$ pour $g > 1$ ou $\omega(d) = 4$ à la main). | **(i) Résoudre `Poly = 0` sur des points premiers $(q_i^{2e_i+1})$** d'abord pour $k = 3$ puis pour $k$ général (en montrant qu'une hypersurface algébrique $P \ne 0$ ne peut contenir de famille infinie satisfaisant $\sigma(q_i^{2e_i}) \mid pd$), **et** (ii) rendre la constante $C(k)$ explicite ou découpler $k = \omega(d)$. | Fermerait sous `JointRadicalBound` les deux derniers verrous de $\alpha = 1$ (`ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) à $\omega(d)$ borné, puis potentiellement asymptotiquement. |
| **6. Bornes inférieures computationnelles ($N, \omega, P_1$)** | Pousser par arbres de facteurs $N > 10^{2200} \to 10^{3000}$, $\Omega \ge 121 \to 140$, ou $\omega \ge 10 \to 11$. | **Abaisser la borne finie $B$ d'`AssemblyStatus.lean` sous le seuil computationnel** (en remplaçant `Effective.cutoff` à 4 exponentielles par des bornes explicites de type Baker–Laurent–Pasten dans les 5 verrous). | Transforme une preuve conditionnelle « d'existence d'une borne $B$ inaccessible » en une **réfutation complète vérifiable par calcul fini**. |

### Seuils quantitatifs concrets à viser pour une percée

1. **Seuil radical $\beta \le 1/2$ :** Passer de $\beta = 55/92 \approx 0.59783$ (ou Taylor $73/122 \approx 0.59836$) à $\beta \le 1/2$ représente un saut qualitatif de $\approx 0.098$, exigeant un mécanisme qui borne $p$ sous $K^2$ (ou empêche simultanément $K$ petit et $p$ grand dans `C1`/`C2`).
2. **Seuil $P_1(N)$ uniforme à exposant $< 1/3$ :** Toute borne $P_1(N) < C N^{1/3 - \delta}$ avec $\delta > 0$ **uniforme en $e_q \ge 1$** — obtenue dès que l'on franchit le seuil critique $\alpha > 0$ dans $t \ge q^{\alpha b}$ (surpassant le cas $t_r = O(1)$ de la tour de Pell en $q = 7$, là où les composantes non verrouillées vérifient déjà $t_r > q^{(5/3)b_r}$, donnant $\alpha = 1/3$ sous $b \le 5 b_{\mathrm{non}}$) — modifie immédiatement la géométrie des branches internes du radical.
3. **Seuil Super-Norton $\beta = 2$ :** `super_polynomial_omega_of_few_high_exp` montre que dès que le nombre de premiers à exposant $> 2K$ est $\le p_1^\beta$ avec **$\beta < 2$** (pour n'importe quel $\beta$ strictement inférieur à $2$), $\omega(N)$ doit croître plus vite que *tout* polynôme en $p_1(N)$ ($\omega(N) > p_1^A$). Réussir à borner ce cardinal sous $p_1^{2-\varepsilon}$ par un argument cyclotomique ou de Pasten forcerait $\omega(N)$ dans le régime super-polynomial, où la densité d'abondance entre en conflit avec l'équation $\sigma(m^2) = p^\alpha d$ — ou, à l'inverse, s'il existe $\ge p_1^{2-\varepsilon}$ premiers à exposant $> 2K$, il suffit de fermer la branche haute.

---

## 7. Feuille de route priorisée (Mathématiques pures & Formalisation Lean 4)

Cette feuille de route articule les actions à plus fort effet de levier en mathématiques pures et leur formalisation vérifiée dans `perfect-number` (`Lean v4.37.0` + `TauCeti v4.37.0`).

### Horizon 1 — Court terme (Consolidation `TauCeti`, Voie III & ergonomie Lean `v4.37.0`)

1. **Formaliser les 5 théorèmes de la Voie III dans `OvernightLab` (`Statut C → A`) :**
   - Compiler dans `overnight/tauceti_lab/OvernightLab/` les 5 modules déjà esquissés et validés numériquement par `probe_track3.py` (`wave1_Track_III_Zsigmondy_UnitEq_Pasten_final.json`) :
     - `ZsigmondyComponentBounds` (prebuilt `TauCeti` : $\tau(v_q+1) \le \omega$, loi de conservation $3$-adique 1-*restrained*) ;
     - `RestrainedBigOmega` (optima LP exacts $11\omega \le 4\Omega + n_4 + 21$ et $178\omega \le 57\Omega + 74 n_4 + 185$) ;
     - `Phi3Phi5Obstruction` ($\Phi_3(\Phi_5(q)) = (q^2-q+1)G(q)$ en $\mathbb{Z}[\omega]$ pour tout NPI, $3 \mid N$ inclus) ;
     - `OneRestrainedQ0Three` (première formalisation Lean d'Ochem–Zelinsky juil. 2026 $q_0 = 3$ via les 9 feuilles + extension $k \le 13$) ;
     - `PastenAndTauCetiOPN` (après `lake build TauCeti.NumberTheory.ExponentialEquation.Gap`, réduction sans calcul différentiel de Pasten déc. 2026 à $\operatorname{rad}(\sigma(q^a)) \gg_{q,A} ((a+1)\log q)^A$ et borne $S$-lisse via `Gap`).
2. **Adopter les gains d'ingénierie Lean `v4.37.0` sans dépendance lourde :**
   - Porter la micro-bibliothèque pure-Mathlib `HasLogBound` + `scale_arith` / `scale_split` (~180 lignes extraites de `external/riemann-hypothesis/src/New/Reduction/Data/Magnitudes.lean`) et utiliser `IntervalDyadicReal.{Exp,Log,Sqrt}` de Mathlib `v4.37.0` pour automatiser les chaînes d'inégalités logarithmiques.

### Horizon 2 — Moyen terme (Outillage $p$-adique, Laurent/Baker effectif & attaque de `Poly = 0`)

3. **Construire la pile inconditionnelle « Formes linéaires de 2 logarithmes » (`PadicLog` + `AlgHeight` + `TwistedLattice`) :**
   - Compléter `strategy/Strategy/Proofs/PadicLog/` (déjà porté sur 6 sous-modules) par le portage sélectif d'`AlgHeight/{Operations,Mv}.lean` (`mvSize_det`, Liouville) d'`openai/math` et d'une adaptation pure Mathlib de `TwistedLattice.covolume_add_index_nonneg` (patron de Laurent 1994 sur $\mathbb{Q}$) et `GaussValuation.lean`.
   - **Objectif mathématique :** Obtenir des bornes *inconditionnelles* explicites sur la tour de Pell $q = 7$ ($(2r+1)^2 + 3 = 4 t_r 7^{b_r}$), sur Lock B (`ResLockBAlphaGe17`, `ResLockBNot3`) pour $s_A, s_B$ $S$-lisses, et sur la strate $e_0 \in \{2, 3\}$ de Lock C à $\omega(d) = 3$.
4. **Résoudre le problème de `Poly = 0` sur les points premiers $(q_i^{2e_i+1})$ en dimension $k = 3$ :**
   - Étudier spécifiquement les polynômes $P(X_0, X_1, X_2) \in \mathbb{Q}[X_0, X_1, X_2] \setminus \{0\}$ de `JointRadicalBound` évalués aux triplets de puissances premières $(q_0^{2e_0+1}, q_1^{2e_1+1}, q_2^{2e_2+1})$ satisfaisant la clôture multiplicative $\sigma(q_i^{2e_i}) \mid pd$. Même une preuve pour $k = 3$ (en exploitant le fait que deux coordonnées déterminent la troisième sur une courbe algébrique, ramenée au théorème de Brownawell–Masser ou aux $S$-unités de Siegel/Runge) fermerait conditionnellement tout $\omega(d) = 3$ hors d'un ensemble fini calculable.
5. **Déduction analytique `GRH / ERH ⇒ EffectiveLinnikERHStmt` et couplage Super-Norton :**
   - Évaluer la formalisation (~1 500–3 000 lignes) du pont $\mathrm{GRH} \implies p \le C(\varphi(q)\log q)^2$ ou, de façon plus ciblée, d'un **PNT en AP explicite sous GRH** (`|θ(x; q, a) - x/φ(q)| ≤ c · x^(1/2) log²(qx)`) branché directement sur `OvernightLab/Track2/PrimeAPAnalytic.lean` pour abaisser le seuil $P_0$ de `super_polynomial_omega_of_few_high_exp` à portée des bornes inférieures de $p_1(N)$ et d'Ochem–Rao.

### Horizon 3 — Long terme (Percées de rupture pour la résolution globale)

6. **Attaquer le couplage « Concentration Super-Norton $\times$ Pasten / *abc* » dans le régime $\omega(N) \to \infty$ :**
   - Formaliser sur papier puis en Lean le couplage structurel suivant : si $\omega(N)$ est borné polynomialement en $p_1(N)$, la concentration $T_{>2K}(N) \to \log 2$ force une fraction massive de la masse réciproque sur des puissances $q^{2e_q}$ à exposants $2e_q > 2K$ arbitrairement grands ; appliquer la minoration super-polynomiale de Pasten $\operatorname{rad}(\sigma(q^{2e_q})) \gg ((2e_q+1)\log q)^A$ et la conservation cyclotomique pour engendrer une contradiction entre le coût en nouveaux facteurs premiers de $\sigma(q^{2e_q})$ et le budget $\omega(N) \le p_1^A$.
7. **Viser la barrière $\operatorname{rad}(N) < N^{1/2}$ et la fermeture complète du cas de Dris :**
   - Rechercher un invariant combinatoire/cyclotomique global reliant $K = m / \operatorname{rad}(m)$ à l'exposant d'Euler $\alpha$ et à $p$ au-delà des branches locales `C1`/`C2` (par exemple via la somme $\sum_{q \mid m} v_p(\sigma(q^{2e_q}))$ couplée aux formes linéaires $p$-adiques sur $\sigma(p^\alpha)$), seul chemin identifié permettant soit de forcer $m < p^\alpha$ à être vide pour tout $\alpha \ge 5$, soit de descendre l'exposant du radical sous $1/2$ et de déclencher l'effet de levier $p > 10^{60}$ d'Ochem–Rao (2014b).

---

*Rapport rédigé exclusivement à partir des sources vérifiées du dépôt `/home/pg/projects/perfect-number` (`PerfectNumber/`, `assumptions/`, `strategy/`, `external/`, `literature/`, `palomar/`, `papers/`, `overnight/`).*
