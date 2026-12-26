# Classement des résultats publiables sur l'état de l'art (`perfect-number`)

> **Date :** 26 décembre 2026 (`HEAD` : `44cdb65`, branche `feat/categorical-bridges-opn`)  
> **Environnement vérifié :** Lean `v4.37.0` + Mathlib `v4.37.0` (100 % pur Mathlib à la racine, `0 sorry` hors des deux conjectures ouvertes, `0` axiome non standard, `1 258` déclarations vérifiées par `#print axioms`)

Ce document classe **uniquement les résultats authentiquement publiables comme avancées scientifiques sur l'état de l'art** (au standard de revues de théorie des nombres à comité de lecture), du plus fort impact scientifique au moins prioritaire, **dans le scénario où *abc* (`ABC` / `EffectiveABC`) et `ERH` / `GRH` sont acceptés comme théorèmes par la communauté mathématique** (voir l'audit de compilation 100 % depuis les sources dans [`external/AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md)).

> **Cadre épistémique explicite du classement :**
> - **`Inconditionnel (0 conjecture)`** : vrai indépendamment de tout résultat externe.
> - **`Acquis sous abc / ERH (+ théorèmes publiés)`** : découle directement d'`ABC` / `EffectiveABC` (`openai/math` Fam. 383, [`CheckABC.lean`](../external/bridges/CheckABC.lean)), de `RH` / `GRH` / `ERH` (`riemann-hypothesis` + `openai/math` Fam. 384, [`CheckRH_GRH.lean`](../external/bridges/CheckRH_GRH.lean), [`CheckERH.lean`](../external/bridges/CheckERH.lean)), ou de leur couplage avec des théorèmes publiés (`UniformMordell` DGH–Kühne 2021 *Annals of Math.*, `GRH-Littlewood` LLS 2015).
> - **`Extension Fam. 383 / Vojta`** *(explicitement distinguée)* : utilise en plus `FourTermABC` / `MinimalFourTermException` / `JointRadicalBound` (compilés depuis les sources dans Fam. 383 et pontés par [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean)) ou `TruncatedVojtaSigmaSurfaceStmt` (Vojta 1998, pont Lean direct non encore écrit).
> - **`Toujours exclu / ouvert`** : `BakerExplicitABCStmt` reste strictement plus fort qu'*abc* (la borne `Effective.cutoff` d'`openai/math` étant une tour à 4 exponentielles), et les ré-formalisations sans gain mathématique, records internes surpassés et conjectures *ad hoc* restent écartés (§ 4).
>
> **Figures reproductibles :** les **9 graphes vectoriels (SVG)** intégrés ci-dessous sont générés de façon déterministe à partir des constantes exactes vérifiées en Lean 4 via [`scripts/generate_figures.py`](../scripts/generate_figures.py).

![Tableau de bord du Top 3 des résultats publiables, dépôts Palomar et articles LaTeX](figures/top3_breakthroughs_dashboard.svg)

*Figure 0 — Synthèse visuelle du Top 3 publiable (Avant / Après sur l'état de l'art) avec les 3 dépôts Palomar autonomes et les 3 manuscrits LaTeX associés.*

---

## Synthèse rapide (scénario *abc* + ERH acquis)

| Rang | Résultat phare | Hypothèses exactes | Impact relatif (si *abc* + ERH vrais) | Revues cibles |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Corridor bilatéral global sur $P_1(n)$ pour TOUS les OPN** : $(\log n)^{2/3}\exp(\dots) \le P_1(n) \le C_\delta n^{8/25+\delta}$ (`2/7+δ` pour tout $e_0=1$, Dris 100 % fini) ; **`3/10+δ`** (+ `hTV`) ; **`1/4+δ`** (`JRB`) | **`abc` seul** (socle) ; + `hTV` / `JRB` | Brise globalement l'exposant `1/3` (AK 2012) et établit $(\log n)^{2/3-o(1)}$ pour **tout** OPN | *Acta Arith.*, *JNT*, *Duke / IMRN* |
| **2** | **Fermeture globale de strates majeures de `no_odd_perfect` & mur radical `1/2 + δ`** : finitude totale 0-`Poly` de $\alpha=5$ (Lock B, `6→5` verrous), $p\equiv 2[3]$, $\omega(d)\le 2$, $\omega(d)=3\,(\alpha\ge 9)$, nucléaire en $k$ ; `ω(d)≤3` tous $\alpha$ (`+hTV`) ; `ω(d)≤K_d` & `rad(n) ≤ A n^{1/2+δ}` global (`JRB`) | **`abc` seul** (socle) ; + `hTV` / `JRB` | Finitude effective de familles entières d'OPN + franchissement du mur radical `1/2` | *Acta Arith.*, *JNT*, *Math. Comp.* |
| **3** | **Record mondial radical `37/62` (constante `1`, zéro croisement) + première borne sous-`1/2` en $\omega(n)$ (`rad(n)² < 2^{4^ω(n)}`)** | **0 conjecture** | Non impliqué par *abc* (constante `1` vs tour 4-exp, et `rad² < 2^{4^ω}`) ; bat Taylor (déc. 2026) partout | *Math. Comp.*, *Acta Arith.*, *JNT* |
| **4** | **Croissance exponentielle étirée $\exp(p_1^{c_0}) < P_1(n), \omega(n)$ & Super-Norton 0-GRH** (crible de Selberg à deux zones) | **0 conjecture** | **Surclasse même GRH** (qui ne donnait que $p_1^A$) en détruisant toute bande quasi-polynomiale | *Acta Arith.*, *Mathematika*, *JNT* |
| **5** | **Brèches `$m$-smooth` par Brun–Titchmarsh + *abc* (`M1 ≤ (1/256)p₁² log p₁`, `θ = 2/3 × (log log n)^{1/3}`, `D < 4`, `θ < 1, 2`) & synergie Uniform Mordell + *abc* (+ GRH) zéro-`M`, tous `α`** | **`abc` seul** (M1–M3) ; **DGH–Kühne** (+ `abc`/GRH) | Dépasse $D=2$ et $\theta=2/3$ sous *abc* seul (zéro `JRB`), supprime $B_s$-lissité et `M`, et force 2 premiers non lisses sur $\omega(d)=4$ | *JNT*, *Acta Arith.*, *IJNT* |
| **6** | **Barrières formelles M2/M3 (Mersenne), obstruction `Poly = 0` ($\deg_Y(P) \ge \lceil 1/\eta\rceil - 3$) & ponts ERH/*abc* ↔ OPN** | **0 conjecture** (no-go) + **`abc`/ERH** (ponts) | Répond formellement à « pourquoi *abc* + `JRB` + ERH ne résolvent-ils toujours ni Mersenne ni OPN ? » | *IJNT*, *Exp. Math.*, *JNT*, *Integers* |
| **7** | **Famille complète de records sur $P_2$ (`2/11`), $P_3$ (`4/27`), $P_k$ (`4/(8k+3)`), $P_1 P_2$ (`6/13`), $P_1 P_2 P_3$ (`13/24`)** | **0 conjecture** | Totalement indépendant d'*abc* et d'ERH ; 5 records d'exposants sur Zelinsky (2019) & BVZ (2021) | *IJNT*, *JNT*, *Acta Arith.* |
| **8** | **Bornes linéaires records $\Omega/\omega$ (`51/19`, `78/29`) & $p_1/\omega$ (`250/1128`)** | **0 conjecture** | Orthogonal à *abc*/ERH ; bat Clayton–Hansen (2023) partout et divise presque par 2 Stone (2024) | *Integers*, *IJNT*, *JNT* |
| **9** | **Borne effective explicite $39270 P_1^3 < 78541 n$, gap spectral exact & $n > 10^{3759}$ en bande étroite de Dris** | **0 conjecture** | Asymptotiquement surpassé par #1 sous *abc*, mais garde une valeur effective pure `ℕ` sans constante géante | *IJNT*, *Math. Comp.*, *Exp. Math.* |
| **10** | **Descente universelle de groupes de classes quadratiques (`2^{t-1} k ∣ h(-d)`) & finitude acyclique sans borne sur les exposants** | **0 conjecture** (+ amplification GRH) | Relie groupes de classes et exposants non bornés ; amplifié par GRH-Littlewood | *JNT*, *Acta Arith.*, *IJNT* |
| **11** | **Borne `p⁷ < 6 m²` (`p¹² < 6 n`) à $\alpha = 5$, famille $\alpha \equiv 5 \pmod{12}$ & Dris sans 2-cycle / mono-pivot** | **0 conjecture** | À $\alpha=5$ Lock B tombe déjà via #2, mais reste effectif (constante `6`) + prouve Dris ($H=1$) | *JNT*, *IJNT*, *Integers* |
| **12** | **Impossibilité des graphes $\sigma$ $(2e_q)$-out-réguliers, anatomie de $s_B$ (43/43 sur `[5, 173]` avec *abc*, 40/43 sans) & $1$-restreints** | **0 conjecture** + **`abc`** (43/43) | Les 3 derniers cas $\{33, 81, 145\}$ se ferment avec *abc* ; compléments neufs à Ochem–Zelinsky (2026) | *Integers*, *Ramanujan J.*, *IJNT* |
| **13** | **Bibliothèque Lean `v4.37.0` pur Mathlib (`446k` lignes, `263` modules) + ponts vérifiés *abc*/`HigherABC`/ERH & protocole anti-`IMP-12`** | Formalisation | Modèle d'exploitation vérifiée de preuves formelles externes sur un problème ouvert millénaire | *JAR*, *ITP*, *CPP*, *AFM* |

---

## 1. Catégorie I — Percées de premier plan (théorèmes globaux sous *abc* / ERH et records absolus non impliqués par eux)

### 1. Rupture globale de la barrière cubique $1/3$ & corridor bilatéral sur $P_1(n)$ pour TOUS les nombres parfaits impairs
- **Énoncés certifiés :**
  - **Sous `EffectiveABC` seul (`0 Poly`, `0 JRB`, `0 Vojta`, `0 GRH`) :**
    - **Rupture globale de l'exposant cubique $1/3$ d'Acquaah–Konyagin (2012)** pour **100 % des nombres parfaits impairs** : **$P_1(n) \le C_\delta\,n^{8/25 + \delta}$** (`0,320 < 0,333`) et **$P_1(n) \le C\,n^{33/103}$** (via morphisme de Belyi–Granville universel $G_{d,g}(X) = (X^d + gX)^{d-1}$) ;
    - **$P_1(n) \le C_\delta\,n^{2/7 + \delta}$** (`0,2857`) pour **100 % des OPN à $e_0 = 1$** ;
    - **Élimination 100 % de la bande étroite de Dris ($m < p$)** hors d'une boîte finie effective ;
    - **Borne inférieure globale Baker–Wigert sans perte `+δ`** pour **tout** OPN :
      $$P_1(n) \;\ge\; (\log n)^{2/3}\,\exp\!\left(-C_2 \frac{\log\log n}{\log\log\log n}\right).$$
  - **Extension Fam. 383 / Vojta :** avec `TruncatedVojtaSigmaSurfaceStmt` (toujours **0-`Poly`**, 0-`JRB`, 0-GRH), le plafond global pour **tout** OPN tombe à **$P_1(n) \le C_\delta\,n^{3/10 + \delta}$** (`0,300`), formant le corridor bilatéral maître ; et sous `JointRadicalBoundStmt` (Fam. 383), le plafond descend à **$P_1(n) \le C_\delta\,n^{1/4 + \delta}$** (`0,250`).
- **Avancée sur l'état de l'art :** Dans un monde où *abc* est acquis, c'est le résultat le plus spectaculaire du dépôt : la première amélioration **globale** de la borne cubique $P_1(n) < (3n)^{1/3}$ d'Acquaah–Konyagin (inchangée depuis 2012) couplée à une borne inférieure globale $(\log n)^{2/3 - o(1)}$ qui écrase toutes les bornes connues sans hypothèse sur $\omega(n)$.
- **Sources Lean :** [`OvernightWallsBreakthroughSynthesis.lean`](../strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean), [`TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean`](../strategy/Strategy/Proofs/TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean), [`TopPrimeZeroPolyE0TwoAndResidual.lean`](../strategy/Strategy/Proofs/TopPrimeZeroPolyE0TwoAndResidual.lean), [`BakerWigertAndReducedTauCriticalWall.lean`](../strategy/Strategy/Proofs/BakerWigertAndReducedTauCriticalWall.lean), [`GrandAttackSynthesis.lean`](../strategy/Strategy/Proofs/GrandAttackSynthesis.lean).
- **Revues cibles :** *Acta Arithmetica*, *Journal of Number Theory*, *IMRN* / *Duke Math. J.* (si *abc* officiellement validé).

![Diagramme de phase du gap spectral sur P₁(n)³/n et corridor conditionnel bilatéral global 0-Poly](figures/largest_prime_spectral_gap_and_corridor.svg)

*Figure 1 — Droite : progression 0-`Poly` du plafond global $P_1(n) \le C_\delta n^{\beta+\delta}$ dès *abc* seul ($1/3 \to 8/25$, puis $2/7$ pour tout $e_0 = 1$), jusqu'à $3/10$ (+ `hTV`) et $1/4$ (`JRB`), et corridor bilatéral maître avec le plancher $(\log n)^{2/3}\exp(\dots)$. Gauche : diagramme de phase inconditionnel sur $P_1^3/n$ montrant la micro-tranche $(2, 78541/39270)$ que *abc* ferme intégralement.*

---

### 2. Fermeture globale de strates majeures de `no_odd_perfect` (Lock B & Lock C) et franchissement du mur radical `1/2 + δ`
- **Énoncés certifiés :**
  - **Sous `EffectiveABC` seul (`0 Poly`, `0 JRB`, `0 Vojta`) :**
    - **Élimination totale (finitude effective) de `ResLockBAlpha5`** ($\alpha = 5, m < p^5 \implies n < K(1/96)^{714}$), ramenant les verrous résiduels plats de `6 → 5` ;
    - **Élimination totale de Lock B à $p \equiv 2 \pmod 3$** pour tout $\alpha \ge 5$, des graphes à marches bornées (Record-Telescoping), de **$\omega(d) \le 2$ pour TOUS $\alpha \ge 1$**, et de **$\omega(d) = 3, \alpha \ge 9$** ;
    - **Théorème nucléaire général en $k$** ($\omega(d) \le k \implies$ au moins 2 exposants simultanément non bornés) et **Pell-7 `4/7 + δ`** sur le radical pour 100 % des $q_0 \equiv 2 \pmod 3$.
  - **Extension Fam. 383 / Vojta :**
    - Sous `EffectiveABC` + `TruncatedVojtaSigmaSurfaceStmt` (**0-`Poly`**, 0-`JRB`) : **finitude totale de $\omega(d) \le 3$ pour TOUS $\alpha \ge 1$ et tout cofacteur $g$ non borné** (relevant les 3 verrous Lock C à $4 \le \omega(d)$), balayage nucléaire 5-modules de $\omega(d) = 4$, et **atlas infini `H1` à $g$ non borné** $\operatorname{rad}(n) \le C n^{\frac{2e_0}{4e_0-1}+\varepsilon} \to 1/2 + \varepsilon$.
    - Sous `JointRadicalBoundStmt` (Fam. 383) : **finitude de tout $\omega(d) \le K_d$ ($\forall K_d$)** et **borne asymptotique $\operatorname{rad}(n) \le A\,n^{1/2 + \delta}$ uniformément en $\omega(n)$** (hors lieu fini fixe `Poly r = 0`), plus élimination 0-`Poly` des *Staircases* Lock B via Schwartz–Zippel rang `k = 2, 3`.
- **Avancée sur l'état de l'art :** Dès qu'*abc* est vrai, des familles infinies entières de nombres parfaits impairs ($\alpha = 5$ en Lock B, $p \equiv 2 \pmod 3$, $\omega(d) \le 2$, $\omega(d)=3$ pour $\alpha \ge 9$) deviennent **effectivement finies** ; avec `JointRadicalBound` (même Fam. 383) et `TruncatedVojta`, la barrière historique $\operatorname{rad}(n) \ll n^{1/2+\delta}$ est atteinte globalement uniformément en $\omega(n)$ et $\omega(d) \le 3$ disparaît totalement (socle initial enregistré `PALOMAR-2026-12-23-000143`).
- **Sources Lean :** [`LockBAlphaFiveTotalZeroPolyKill.lean`](../strategy/Strategy/Proofs/LockBAlphaFiveTotalZeroPolyKill.lean), [`LockCOmegaThreeTotalZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeTotalZeroPolyClosure.lean), [`LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean), [`LockCOmegaFourNuclearZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaFourNuclearZeroPolyClosure.lean), [`H1UnboundedGHirzebruchAtlas.lean`](../strategy/Strategy/Proofs/H1UnboundedGHirzebruchAtlas.lean), [`RadicalWallHalfJointRadical.lean`](../strategy/Strategy/Proofs/RadicalWallHalfJointRadical.lean), [`LockBZeroPolySchwartzZippelJRB.lean`](../strategy/Strategy/Proofs/LockBZeroPolySchwartzZippelJRB.lean).
- **Revues cibles :** *Acta Arithmetica*, *Journal of Number Theory*, *Mathematics of Computation*.

![Atlas de couverture conditionnelle des nombres parfaits impairs et 5 verrous résiduels plats](figures/odd_perfect_regime_atlas.svg)

*Figure 2 — Cartographie complète de la réduction de `no_odd_perfect` sous `EffectiveABC` (+ `TruncatedVojta` 0-`Poly`) et `JointRadicalBound` : élimination totale de `ResLockBAlpha5` (`6 → 5` verrous plats), fermeture 100 % 0-`Poly` de $\omega(d) \le 3$ pour tout $\alpha \ge 1$ (relevant les 3 verrous Lock C à $4 \le \omega(d)$), et synthèse honnête de la frontière irréductible restante.*

---

### 3. Record mondial inconditionnel sur le radical (`37/62`, constante `1`) + première borne sous-`1/2` en $\omega(n)$ (`rad(n)² < 2^{4^ω(n)}`)
- **Énoncés certifiés (0 conjecture) :**
  - **$\operatorname{rad}(n)^{62} < n^{37}$** ($\frac{37}{62} \approx 0{,}596774$, **constante `1`**) pour tout nombre parfait impair et tout nombre parfait (pair ou impair) $n > 8128$ (seuil exact en $n = 8128$), et $\operatorname{rad}(n)^{62} < 2^{65} n^{37}$ pour tout parfait $n \ge 1$ (optimal au bit près en $n = 6$).
  - Couplage avec Deng `5/6` : $441^{37}\operatorname{rad}(n)^{372} < 2^{185 \cdot 4^{\omega(n)}} \implies \mathbf{\operatorname{rad}(n)^2 < 2^{4^{\omega(n)}}}$ ($\frac{185}{372} \approx 0{,}49731 < \frac{1}{2}$).
  - Records de strates inconditionnels : `9/16` ($3 \nmid n$), `15/26` (branche `H1`, constante `1`), `11/20` (`H1`, $e_0 = 2, f \ge 1$), et $q_0^2 \mid sv^2 \implies \operatorname{rad}(n)^2 < n$.
- **Pourquoi il reste dans le top 3 même si *abc* + ERH sont prouvés :** *abc* seul **n'implique pas** $\operatorname{rad}(n)^{62} < n^{37}$ avec constante `1` (la borne `Effective.cutoff` d'`openai/math` est une tour à 4 exponentielles, et *abc* seul ne donne même pas $\operatorname{rad}(n) \ll n^{37/62}$ globalement sans `JointRadicalBound`!), ni la borne sous-`1/2` en fonction de $\omega(n)$. Il surclasse simultanément Luca–Pomerance (2010), Klurman (2016) et Bradley Taylor (déc. 2026, `73/122`, $C = 2^{100049}$) **sans aucun point de croisement**.
- **Sources Lean :** [`RadicalRegimeWorldRecordSub43.lean`](../strategy/Strategy/Proofs/RadicalRegimeWorldRecordSub43.lean), [`DengFiveSixthsBound.lean`](../strategy/Strategy/Proofs/DengFiveSixthsBound.lean), [`RadicalRegimeNotThreeDvdNineSixteenths.lean`](../strategy/Strategy/Proofs/RadicalRegimeNotThreeDvdNineSixteenths.lean), [`RadicalRegimeH1Phi5Resultants.lean`](../strategy/Strategy/Proofs/RadicalRegimeH1Phi5Resultants.lean), [`TargetDRadicalAtlasAndPell7.lean`](../strategy/Strategy/Proofs/TargetDRadicalAtlasAndPell7.lean).
- **Revues cibles :** *Mathematics of Computation*, *Acta Arithmetica*, *Journal of Number Theory*.

![Assaut sur le mur radical 1/2 : échelle d'exposants globaux, strates et première percée sous-1/2 en ω(n)](figures/radical_exponent_ladder.svg)

*Figure 3 — Gauche : progression de l'exposant radical $\beta$ de 2010 à décembre 2026 vers le mur $1/2$ (record global inconditionnel $37/62$, strates inconditionnelles $15/26, 9/16, 11/20$ et atlas $1/2+\delta$). Droite : couplage Deng `5/6` $\times$ `37/62` $= 185/372 \approx 0{,}4973$, brisant pour la première fois le seuil $c = 1/2$ dans $\log_2 \operatorname{rad}(n) < c \cdot 4^{\omega(n)}$.*

![Comparaison quantitative des bornes radicales inconditionnelles et domination sans croisement sur Taylor déc. 2026](figures/radical_bounds_comparison.svg)

*Figure 4 — Gauche : régime de netteté et filtre anti-spoof de Descartes ($10^6 \le n \le 10^{18}$, seuil exact $n > 8128$ pour $37/62$ à constante `1`). Droite : domination macroscopique sans aucun point de croisement sur Bradley Taylor (déc. 2026, $73/122$ avec constante $2^{100049}$), avec jalons Ochem–Rao ($10^{1500}$) et Dris pur Lean 4 ($10^{3759}$).*

---

### 4. Croissance exponentielle étirée $\exp(p_1^{c_0}) < P_1(n), \omega(n)$ & Super-Norton 0-GRH (crible de Selberg à deux zones)
- **Énoncés certifiés (0 conjecture) :**
  - **Crible de Selberg à deux zones :** pour tout OPN à exposants pairs bornés ($e_q \le K_e$) **ou à exposants non bornés de rugosité bornée** ($P^-(v_q + 1) \le B$ hors $\le C_0 p_1^\beta, \beta < 2$, avec $\alpha$ arbitraire) : **$\exp(p_1^{c_0}) < P_1(n)$**, **$\exp(p_1^{c_0}) < \omega(n)$**, **$p_1^{c_0} < \log\log n$**, d'où la **finitude inconditionnelle sur toute bande polynomiale et quasi-polynomiale** $P_1(n) \le \exp(C(\log p_1)^A)$.
  - Décharge **100 % inconditionnelle (zéro GRH)** de `SuperNortonConcentrationStmt` ($\forall K \ge 1, \beta < 2, A > 0$) via Mertens bilatéral mod tout premier impair $r \ge 3$ ($L(1, \chi) \ne 0$) et crible de Selberg uniforme $\kappa(r) = 2$.
- **Pourquoi il reste dans le top 4 même si GRH/ERH est prouvé :** GRH ne donnait que la croissance **polynomiale** $\omega(n) > p_1^A$. Le crible à deux zones prouve une croissance **exponentielle étirée** $\exp(p_1^{c_0})$ qui **surclasse qualitativement même la version GRH**, élimine toute bande quasi-polynomiale (dont les monstres `(6, 10)` et `(6, 10, 12)`), et reste 100 % autonome.
- **Sources Lean :** [`TwoZoneSelbergStretchedExpSuperNorton.lean`](../strategy/Strategy/Proofs/TwoZoneSelbergStretchedExpSuperNorton.lean), [`AllOddPrimeSelbergAndUnconditionalSuperNorton.lean`](../strategy/Strategy/Proofs/AllOddPrimeSelbergAndUnconditionalSuperNorton.lean), [`UnconditionalSelbergSieveSuperNorton.lean`](../strategy/Strategy/Proofs/UnconditionalSelbergSieveSuperNorton.lean).
- **Revues cibles :** *Acta Arithmetica*, *Mathematika*, *Journal of Number Theory*.

![Croissance exponentielle étirée Super-Norton 0-GRH et carte des régimes m-smooth asymptotiques](figures/super_norton_and_msmooth_walls.svg)

*Figure 5 — Gauche : hiérarchie inconditionnelle (zéro GRH) des bornes inférieures sur $\omega(n)$ et $P_1(n)$ en fonction de $p_1(n)$, du linéaire mod-210 et Norton (1961) au Super-Norton polynomial jusqu'au crible à deux zones $\exp(p_1^{c_0})$ (écrasant même la version GRH polynomiale). Droite : carte de phases des régimes `$m$-smooth` asymptotiques (brèches sous *abc* au-delà de $D = 2$ sur M1 et de $\theta = 2/3$ sur M2/M3, voir #5).*

---

### 5. Brèches asymptotiques `$m$-smooth` par Selberg Brun–Titchmarsh + *abc* (`M1 ≤ (1/256)p₁² log p₁`, `θ = 2/3 × (log log n)^{1/3}`) & synergie Uniform Mordell + *abc* (+ GRH) zéro-`M`, tous `α`
- **Énoncés certifiés :**
  - **Brun–Titchmarsh élémentaire pur Mathlib ($\kappa = 1$, 0 GRH, 0 $\mathbb{C}$) + `EffectiveABC` SEUL (`0 JRB`, `0 GRH`, `0 Poly`) :**
    - **Crible de Selberg $\kappa = 1$ autonome** (`brun_titchmarsh_mod_one_elementary` : $\pi(Y; d, 1) \le \frac{9Y}{\varphi(d)\log(Y/d)}$ pour tout $Y \ge 2d$) + borne cyclotomique pure-`ℝ` $\log|\Phi_d(q)| \le 2\varphi(d)\log q$ + séparation `reducedTau` sans facteur $\log Y$ ($\log \operatorname{rad}(\sigma(q^{L-1})) \le \log L + 51\,\operatorname{reducedTau}(L)\sqrt{Y\log q}$, **gain plein $\sqrt{\log Y}$**) ;
    - **Model M1 écrasé au-delà de $D = 2$ sans `JRB` ni hypothèse de fibre/image :** à $D = 2$ ($P_1 \le C p_1^2$), **$H_{16\sqrt{C} p_1/\sqrt{\log p_1}} = \emptyset$** (vide ! écrase l'ancienne borne `JRB` $O(p_1/\log p_1)$) ; pour tout $2 \le D < 4$, chaque exposant $p_1$-rugueux est premier et vérifie $L \le 16\sqrt{C}\,p_1^{D/2}/\sqrt{\log p_1}$ ; et **finitude totale de Model M1 jusqu'à $P_1(n) \le \frac{1}{256} p_1^2 \log p_1$** (et tout $P_1 \le C p_1^2$) sans aucune hypothèse de fibre ni d'image ; plus forçage dual jusqu'à $D < 4$ / $D < 8/3$ ;
    - **Models M2 / M3 brisés strictement au-delà de $\theta = 2/3$ sous `EffectiveABC` seul (0 `JRB`) :** $\sum_{q \in S} v_q \log q \le C T_0 P_1(n)^{3/2}/\sqrt{\log P_1(n)}$, donnant la **finitude exacte jusqu'à $P_1(n) \le c_0 (\log n)^{2/3}(\log\log n)^{1/3}$** pour `reducedTau ≤ T₀`, et pour **tout $c > 0$**, tout $3\beta + 2\alpha < 1$, même avec **`reducedTau` non borné $\le C_0 (\log P_1)^\alpha$** et un ensemble d'exceptions sous-linéaire $|S_{\text{high}}| \le C_1 P_1^\gamma$ ($\gamma < 1$) ; plus finitude uniforme en $\ell$ des tours $\ell^{m_q}$ jusqu'à **$\theta < 1$ ($\ell \mid n$) et $\theta < 2$ ($\ell \nmid n$)** et plancher Baker–Wigert global $(\log n)^{2/3}\exp(-C_2 \frac{\log\log n}{\log\log\log n})$.
  - **Miracle de la chaîne de diviseurs `UniformMordell` SEUL (théorème publié DGH–Kühne 2021 *Annals of Math.* — `0 abc`, `0 GRH`, `0 JRB` !) :**
    - Borne explicite sur les exposants $B$-lisses **$v_q(m) \le E_{\text{um}}(K, B)$** (via $\tau((2v_q+1)/(2f+1)) \le M(f, K)$) et **borne uniforme d'Euler $P.\alpha \le A_{\max}(K_s, B_k)$ sous $\omega(P.s) \le K_s$ seul** (supprimant complètement la lissité $B_s$ de $P.s$ en Lock B !), complétant la finitude de Lock B à $s, k$ lisses.
  - **Synergie inédite `EffectiveABC` + `UniformMordell` (+ `GRH-Littlewood`, `0 Poly`, `0 JRB`, `0 Vojta`) :**
    - **Finitude effective tous `α`, tous `K`, ZÉRO borne `M` sur les petits exposants $v_q(m) \le 2$**, **zéro contrainte hors de `P.index`**, et **un premier exceptionnel arbitraire $q_* \in P.\text{index}$** autorisé — avec version hybride `+ GRH-Littlewood` acceptant *soit* la lissité *soit* un discriminant quadratique imaginaire borné ($d_A \le D_A, d_r \le D$) ;
    - **Upgrade des 2 dernières poches ouvertes de $\omega(d) = 4$** : force **deux premiers distincts $a \ne b \in P.\text{index}$** simultanément non-$B$-lisses (et $d_a, d_b > D$ sous GRH) pour tout OPN assez grand à $\alpha = 1, \omega(d) = 4$.
- **Avancée sur l'état de l'art :** Les théorèmes `UniformMordell` sont **déjà inconditionnels** (2021), et dès qu'*abc* et GRH sont acquis, **l'ensemble du bloc devient inconditionnel** : les barrières $D = 2$ (jusqu'à $\frac{1}{256} p_1^2 \log p_1$) et $\theta = 2/3$ (jusqu'à $(\log n)^{2/3}(\log\log n)^{1/3}$ même à `reducedTau` non borné) tombent sous *abc* seul sans `JRB`, et la synergie `UniformMordell + EffectiveABC (+ GRH)` élimine la barrière $M$ des petits exposants ($v_q \le 2$) pour tout $\alpha \ge 1$.
- **Sources Lean :** [`SelbergBrunTitchmarshAndEffectiveABCM1M3Breakthrough.lean`](../strategy/Strategy/Proofs/SelbergBrunTitchmarshAndEffectiveABCM1M3Breakthrough.lean), [`UniformMordellEffectiveABCSynergy.lean`](../strategy/Strategy/Proofs/UniformMordellEffectiveABCSynergy.lean), [`ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean`](../strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean), [`ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean`](../strategy/Strategy/Proofs/ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean), [`UniformMordellAndGRHLittlewoodOPNClosure.lean`](../strategy/Strategy/Proofs/UniformMordellAndGRHLittlewoodOPNClosure.lean), [`JointRadicalCriticalTwoThirdsWall.lean`](../strategy/Strategy/Proofs/JointRadicalCriticalTwoThirdsWall.lean).
- **Revues cibles :** *Journal of Number Theory*, *Acta Arithmetica*, *IJNT*.

---

### 6. Théorèmes d'impossibilité (Barrières M2/M3, obstruction `Poly = 0`) & ponts ERH/*abc* entre Mersenne et OPN
- **Énoncés certifiés :**
  - **Barrières formelles de non-suffisance d'*abc*, `JRB` et ERH/GRH pour `infinite_even_perfect` (0 conjecture) :**
    - **Barrière M2 (`mersenne_abc_barrier_no_go`)** : tout ensemble fini de $M_p$ sans facteur carré (dont les semi-premiers composites `{11, 23, 29}`) satisfait déjà `EffectiveABC(K≡1)`, `Baker(C=1)`, `Pasten(C=1)` et `JRB(C=1, η=0, P=1)` — prouvant formellement que *même une fois *abc* et `HigherABC` prouvés*, ils sont radicalement aveugles à la primalité des nombres de Mersenne ;
    - **Barrière M3 (`grh_error_dominates_main_below_quadratic`, `grh_kummer_index_superpoly_at_sqrt_mersenne`)** : l'erreur GRH/ERH domine sous $16c^2(p-1)^2$ et exclure les diviseurs jusqu'à $\sqrt{M_p} = 2^{p/2}$ exige des indices de Kummer super-polynomiaux.
  - **Obstruction quantitative `Poly = 0` sur `JointRadicalBound` (0 conjecture) :** les chaînes de Mersenne $(M_q, M_{mq})$ prouvent **$\deg_Y(P) \ge \lceil 1/\eta\rceil - 3 = \Omega(1/\eta)$** en dimension $k = 2$ ; réfutations formelles de toute suppression boîte noire de `Poly = 0` via Zhang (premiers jumeaux), van der Corput (3-AP), `CE-5` (chaînes $\Phi_3$) et la famille de Tchebychev réfutant `MinimalJointRadicalException{2,3}`.
  - **Ponts positifs activés par *abc* et ERH :**
    - Sous **ERH** : résolution de l'analogue exact $\mathbb{F}_2[T]$ de `infinite_even_perfect` (infinité de $\Phi_p(T)$ irréductibles), théorème bilatéral de Hasse `7/24` & exclusion de `17/24` des premiers, et exclusion de petits premiers par Ankeny GRH sur Lock B ;
    - Sous ***abc*** : finitude effective de **Goormaghtigh–OPN** ($q^{2e-3} < K(1/3)$ pour $e \ge 2$), croissance super-polynomiale de $\operatorname{rad}(M_n)$, $P^+(M_p) \ge (1-\delta)\log 2 \cdot p^2/\log p$, et seuil exact Wieferich–Silverman $\theta < \frac{2e+1}{e+2}$ ;
    - **Inconditionnel :** $q_0 \equiv 1 \pmod{12}$ dans Exact Tier C $a = 1$ (éliminant tous les premiers de Mersenne $M_r$) et effondrement QR $2^{-|T|}$ sur Lock B.
- **Pourquoi ce bloc bondit dans le classement si *abc* + ERH sont prouvés :** Au moment où *abc* et ERH deviennent des théorèmes, la première question de la communauté est précisément : *« Cela résout-il les nombres parfaits pairs (Mersenne) ou impairs ? »* Ce bloc apporte la réponse rigoureuse, complète et certifiée en Lean 4 — à la fois ce qui **tombe immédiatement** et les **barrières mathématiques précises qui résistent même à *abc* + `JRB` + ERH**.
- **Sources Lean :** [`EvenPerfectABCAndBarriers.lean`](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean), [`EvenPerfectGRHAndERH.lean`](../strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean), [`EvenPerfectToOPNBridges.lean`](../strategy/Strategy/Proofs/EvenPerfectToOPNBridges.lean), [`EvenPerfectLockBQRBridge.lean`](../strategy/Strategy/Proofs/EvenPerfectLockBQRBridge.lean), [`PolyDimThreeTrinomialAndRefutation.lean`](../strategy/Strategy/Proofs/PolyDimThreeTrinomialAndRefutation.lean), [`LockCOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean).
- **Revues cibles :** *IJNT*, *Experimental Mathematics*, *Journal of Number Theory*, *Integers*.

---

## 2. Catégorie II — Records inconditionnels orthogonaux à *abc* / ERH et bornes effectives pures `ℕ`

### 7. Famille complète de records mondiaux sur les plus grands facteurs premiers ($P_2, P_3, P_k, P_1 P_2, P_1 P_2 P_3$)
- **Énoncés certifiés (0 conjecture) :**
  - **$P_2(n)^{11} < 1000\,n^2$** (`2/11`, bat Zelinsky 2019 *IJNT* `1/5`) ;
  - **$P_3(n)^{27} < 12500\,n^4$** (`4/27`, sans cas résiduel, bat Bibby–Vyncke–Zelinsky 2021 *Integers* `1/6`) ;
  - **Universel ($\forall 3 \le k \le \omega(n)$) :** **$P_k(n)^{8k+3} < (2k+2)^{14} n^4$** (brise uniformément `1/(2k)` et `1/(2k-1)` de Zelinsky 2019) ;
  - **$(P_1 P_2)^{13} < 38095\,n^6$** (`6/13`, bat Zelinsky 2019 `1/2`) et **$(P_1 P_2 P_3)^{24} < 2^{64} n^{13}$** (`13/24`, bat BVZ 2021 `3/5`) ;
  - Plus $P_1(n)^{13} < 6561 n^4$ (`4/13`) pour tout $e_0 = 1$.
- **Avancée sur l'état de l'art :** Complètement orthogonal à *abc* et ERH (aucun des deux ne fournit ces exposants sur $P_2, P_3, P_k, P_1 P_2, P_1 P_2 P_3$), preuves 100 % pure-$\mathbb{N}$ à petites constantes explicites (premier jalon enregistré `PALOMAR-2026-12-24-000286`).
- **Sources Lean :** [`TopPrimeZeroPolyE0TwoAndResidual.lean`](../strategy/Strategy/Proofs/TopPrimeZeroPolyE0TwoAndResidual.lean), [`KthPrimeFourOverEightKAddThree.lean`](../strategy/Strategy/Proofs/KthPrimeFourOverEightKAddThree.lean), [`TopPrimesUnconditionalRecordsDawn.lean`](../strategy/Strategy/Proofs/TopPrimesUnconditionalRecordsDawn.lean).
- **Revues cibles :** *International Journal of Number Theory*, *Journal of Number Theory*, *Acta Arithmetica*.

![Records mondiaux inconditionnels sur les plus grands facteurs premiers et courbe universelle k-ième facteur premier](figures/top_primes_records.svg)

*Figure 6 — Gauche : comparaison directe des exposants inconditionnels de l'état de l'art (Zelinsky 2019, Bibby–Vyncke–Zelinsky 2021, Acquaah–Konyagin 2012, borne triviale $\alpha = 5$) face aux nouveaux records ($-7{,}7\%$ à $-58{,}3\%$). Droite : courbe universelle du $k$-ième plus grand facteur premier $4/(8k+3)$ brisant uniformément $1/(2k)$ et $1/(2k-1)$ pour tout $k \ge 3$.*

---

### 8. Bornes linéaires records sur $\Omega(n)/\omega(n)$ (`51/19` & `78/29`) et sur $p_1(n)/\omega(n)$ (`250/1128`)
- **Énoncés certifiés (0 conjecture) :**
  - **$51\,\omega(n) \le 19\,\Omega(n) + 96$** (tout OPN, rejetant le *spoof* de Descartes au rasoir $305 < 306$) et **$78\,\omega(n) \le 29\,\Omega(n) + 69$** ($3 \nmid n$), plus bornes LP paramétriques $11\omega \le 4\Omega + n_4 + 21$ et $178\omega \le 57\Omega + 74 n_4 + 185$.
  - **$1128\,p_1(n) < 250\,\omega(n) + 13113$** (pente `0,22163`).
- **Avancée sur l'état de l'art :** Complètement indépendant d'*abc* et d'ERH ; domine strictement **Clayton–Hansen (*Integers* 2023)** pour tout $\omega \ge 0$ (`PALOMAR-2026-12-24-000091`) et réduit de **$-48{,}3\%$** la pente de **Andrew Stone (*Integers* 2024, `3/7`)**.
- **Sources Lean :** [`BigOmegaLinearBounds.lean`](../strategy/Strategy/Proofs/BigOmegaLinearBounds.lean), [`RestrainedBigOmega.lean`](../strategy/Strategy/Proofs/RestrainedBigOmega.lean), [`MinFacMod210.lean`](../strategy/Strategy/Proofs/MinFacMod210.lean).
- **Revues cibles :** *Integers*, *IJNT*, *Journal of Number Theory*.

![Bornes linéaires inconditionnelles sur Ω(n)/ω(n) et sur le plus petit facteur premier p₁(n)/ω(n)](figures/linear_prime_count_bounds.svg)

*Figure 7 — Gauche : bornes inférieures linéaires $51/19$ (générale) et $78/29$ ($3 \nmid n$) dominant strictement Clayton–Hansen (*Integers* 2023) pour tout $\omega \ge 0$, avec le point exact du spoof de Descartes $(\omega=6, \Omega=11)$ violant $51/19$ au rasoir ($305 < 306$). Droite : borne supérieure mod-210 sur $p_1(n)$ réduisant de $48{,}3\%$ la pente d'Andrew Stone (*Integers* 2024) dès $\omega \ge 42$.*

---

### 9. Borne effective explicite $39270\,P_1(n)^3 < 78541\,n$, gap spectral exact & $n > 10^{3759}$ en bande étroite de Dris
- **Énoncés certifiés (0 conjecture, `0 ℝ`) :**
  - Pour tout OPN : **$39270\,P_1(n)^3 < 78541\,n$** (`2,0000255 n`, écrasant Acquaah–Konyagin `3n` de 99,9975 % vers `2n`), et **gap spectral exact** $P_1^3 < n \lor (2n < P_1^3 \land 39270 P_1^3 < 78541 n \land \mathbf{10^{3759} < n})$ ($q \ge 78541, e \ge 128$, dépassant Ochem–Rao $10^{1500}$ de $> 2{,}5\times$ en pur `ℕ`).
- **Positionnement si *abc* est prouvé :** Asymptotiquement absorbé par #1 ($P_1 \le C_\delta n^{8/25+\delta}$ et finitude de la bande étroite sous *abc*), mais reste une avancée **effective** de poids : aucune constante 4-exponentielle (constante explicite $78541/39270$ et borne $10^{3759}$ valables pour tout $n$ sans seuil asymptotique ; à positionner par rapport à la prépublication arXiv non évaluée de Brown 2016).
- **Sources Lean :** [`AlphaOneNarrowBandFortyThreeKRecord.lean`](../strategy/Strategy/Proofs/AlphaOneNarrowBandFortyThreeKRecord.lean), [`DrisNarrowBandCyclotomicSieveRecord.lean`](../strategy/Strategy/Proofs/DrisNarrowBandCyclotomicSieveRecord.lean), [`MoonshotNarrowBandAndAlphaClosureSynthesis.lean`](../strategy/Strategy/Proofs/MoonshotNarrowBandAndAlphaClosureSynthesis.lean).
- **Revues cibles :** *International Journal of Number Theory*, *Mathematics of Computation*, *Experimental Mathematics*.

---

### 10. Descente universelle de groupes de classes quadratiques & finitude acyclique sans borne sur les exposants
- **Énoncés certifiés (0 conjecture + amplification GRH) :**
  - Loi universelle de descente couplée à la théorie des genres : $(2e_q+1) \mid h(-d_q)$ et $2^{t-1} k \mid h(-d)$ ($d_A \ge 47, d_q \ge 58$).
  - **Finitude inconditionnelle sans borne *a priori* sur $e_q, \alpha, \omega(n)$** de familles acycliques multi-premiers dès que les nombres de classes $h(-d_A), h(-d_q)$ (ou $d_A, d_q$) sont bornés ; et finitude élémentaire pour exposants uniformes à $2e+1$ composé ou à même radical composé.
  - **Couplage GRH-Littlewood ($h(-d) \le C\sqrt{d}\log\log d$) :** renforce directement les contraintes de divisibilité sur $k \mid h(-d)$ et alimente le théorème Uniform Mordell (#5).
- **Sources Lean :** [`ImagQuadClassGroupDescent.lean`](../strategy/Strategy/Proofs/ImagQuadClassGroupDescent.lean), [`ImagQuadUniversalDescentAndGenus.lean`](../strategy/Strategy/Proofs/ImagQuadUniversalDescentAndGenus.lean), [`ImagQuadRedeiFourRank.lean`](../strategy/Strategy/Proofs/ImagQuadRedeiFourRank.lean), [`MultiPrimeAcyclicAndClassNumberFiniteness.lean`](../strategy/Strategy/Proofs/MultiPrimeAcyclicAndClassNumberFiniteness.lean), [`UniformAndBoundedExpFiniteness.lean`](../strategy/Strategy/Proofs/UniformAndBoundedExpFiniteness.lean).
- **Revues cibles :** *Journal of Number Theory*, *Acta Arithmetica*, *IJNT*.

---

### 11. Borne $p^7 < 6 m^2$ (`p^{12} < 6 n`) à $\alpha = 5$, famille $\alpha \equiv 5 \pmod{12}$ & Dris sans 2-cycle / mono-pivot
- **Énoncés certifiés (0 conjecture) :**
  - Pour tout OPN à $\alpha = 5$ (sans hypothèse sur $|S_p|$) : **$p^7 < 6 m^2$** et **$p^{12} < 6 n$** ; pour tout $\alpha \equiv 5 \pmod{12}$ : $p^{3\alpha+4} < 75 m^6$ ; universel $72 p^{3\alpha+2} < 3125 m^6$ ($\forall \alpha \ge 5$).
  - Conjecture complète de Dris **$p^\alpha < m$** sans 2-cycle ($H = 1$) ou à pivot unique ($q \ge p+2$, $q \mid (p+1)/2$, ou $q = 3$ à $\alpha = 5$), plus $p^{29} < 40 m^6$ (1 pivot) et $p^{23} < 136 m^6$ (2 pivots) à $\alpha = 5$.
- **Positionnement si *abc* est prouvé :** Bien que Lock B à $\alpha = 5$ ($m < p^5$) soit déjà fermé asymptotiquement par #2 sous *abc*, la borne effective `p^{12} < 6 n` (constante `6`), la famille infinie $\alpha \equiv 5 \pmod{12}$ et la preuve complète de Dris pour $H = 1$ / mono-pivot restent entièrement nouvelles et non redondantes.
- **Sources Lean :** [`NoTwoCycleDrisSharp.lean`](../strategy/Strategy/Proofs/NoTwoCycleDrisSharp.lean), [`NoTwoCycleDrisSingleTwoPivot.lean`](../strategy/Strategy/Proofs/NoTwoCycleDrisSingleTwoPivot.lean), [`NoTwoCycleDris.lean`](../strategy/Strategy/Proofs/NoTwoCycleDris.lean), [`NoTwoCycleDrisResultant.lean`](../strategy/Strategy/Proofs/NoTwoCycleDrisResultant.lean).
- **Revues cibles :** *Journal of Number Theory*, *IJNT*, *Integers*.

![Bornes de Dris pour α ≥ 5 et paysage inconditionnel des bornes inférieures sur s_B pour les 43 valeurs 5 ≤ α ≤ 173](figures/alpha_sB_and_dris_bounds.svg)

*Figure 8 — Gauche : décroissance de l'exposant $\gamma(\alpha)$ dans $p \ll n^{\gamma(\alpha)}$ entre la borne triviale $1/\alpha$, notre record universel $3/(6\alpha+2)$ (et $1/12$ à $\alpha = 5$, $-58{,}3\%$) et la cible de Dris $1/(3\alpha)$ (prouvée pour $H = 1$). Droite : paysage complet des bornes inférieures sur $s_B$ à travers les **43 valeurs** $\alpha \equiv 1 \pmod 4$ dans $[5, 173]$ : **40/43 fermées inconditionnellement** ($s_B \ge 7$ jusqu'à $709$ en $\alpha = 117$) et **43/43 fermées dès qu'*abc* est acquis** (les 3 cas rouges $\{33, 81, 145\}$ étant explicitement bornés sous `EffectiveABC`, voir #12).*

---

### 12. Impossibilité des graphes $\sigma$ $(2e_q)$-out-réguliers, anatomie de $s_B$ (`43/43` sur `[5, 173]` avec *abc*) & $1$-restreints
- **Énoncés certifiés :**
  - **Inconditionnel :** $\Omega(\sigma(p_1^{2e})) \le 2e - 1$, éliminant **tout** OPN $(2e_q)$-out-régulier (dont le monstre biparti `(6, 10)`), loi exacte de conservation $\Omega$, connexité forte du graphe $\sigma$, et Mertens sans intégrales mod `5, 7, 8, 11, 13` ($P_1 > p_1^{13}, p_1^{15}, p_1^7$).
  - **Anatomie de $s_B$ sur $\alpha \in [5, 173]$ :** **40/43 valeurs fermées sans *abc*** ($s_B \ge 7$ jusqu'à $709$, $\omega(s) \ge 2$) via $E_5$ rang 0, genres réel × imaginaire et Mod-8/Mod-16 — et **les 3 dernières valeurs $\{33, 81, 145\}$ se ferment sous `EffectiveABC`** (par ex. $p^{71} < 2187 K(1/6)^{12}$ à $\alpha = 33$), donnant **100 % de `[5, 173]` fermé** dans le scénario *abc* !
  - **Compléments à Ochem–Zelinsky (*Integers* 2026) sur les $1$-restreints :** impossibilité inconditionnelle de la bande de Dris ($p < m$), équivalence exacte **$3 \mid v \iff 9 \mid (\alpha + 1)$** ($\forall \alpha \ge 1$), $\gcd(\prod_{q \in S_p} q, v) = 1$ à $\alpha = 5$, élimination de $(v_3 = 8, p = 757)$, et finitude à $v_3 \le V$ ($\alpha = 1$ ou $p \equiv 2 \pmod 3$).
- **Sources Lean :** [`BipartiteMonsterOmegaAndMertensKill.lean`](../strategy/Strategy/Proofs/BipartiteMonsterOmegaAndMertensKill.lean), [`MultiColorOmegaAndMertensMod5Mod13.lean`](../strategy/Strategy/Proofs/MultiColorOmegaAndMertensMod5Mod13.lean), [`AlphaMod16AndCompositeClosure.lean`](../strategy/Strategy/Proofs/AlphaMod16AndCompositeClosure.lean), [`OneRestrainedCompleteAttack.lean`](../strategy/Strategy/Proofs/OneRestrainedCompleteAttack.lean), [`OneRestrainedKillAndOchemZelinsky.lean`](../strategy/Strategy/Proofs/OneRestrainedKillAndOchemZelinsky.lean).
- **Revues cibles :** *Integers*, *Ramanujan Journal*, *IJNT*.

---

## 3. Catégorie III — Ingénierie de preuve formelle Lean 4 & ponts vérifiés vers *abc* / ERH

### 13. Bibliothèque Lean `v4.37.0` pur Mathlib (`446k` lignes, `263` modules) + ponts vérifiés vers `external/` & méthodologie anti-`IMP-12`
- **Portée :** Architecture vérifiée de `263` modules (`446 181` lignes, `0 sorry`, `0` axiome, `0` dépendance `TauCeti`), **ponts formels vérifiés `#print axioms`** reliant [`external/riemann-hypothesis`](../external/AUDIT_EXTERNAL_PROOFS.md) (RH/GRH) et [`external/openai-math`](../external/AUDIT_EXTERNAL_PROOFS.md) (*abc*, `EffectiveABC`, `FourTermABC`, `JointRadicalBound`, ERH/Hecke/Artin, compilés 100 % depuis les sources), formalisations autonomes réutilisables (crible de Selberg $\kappa = 1, 2$ & Brun–Titchmarsh, réciprocité cubique d'Eisenstein–Williams & biquadratique de Burde sans $\mathbb{C}$/$\mathbb{R}$, cylindre 3D de Mordell–Legendre, Hilbert–Brauer global, pile 2-log Laurent/$p$-adique/complexe, Deng `5/6`, Ramanujan–Nagell), et protocole anti-hallucination (anti-`IMP-12`, double filtre Descartes + Voight).
- **Revues / conférences cibles :** *Journal of Automated Reasoning (JAR)*, *ITP*, *CPP*, *Annals of Formalized Mathematics*.

---

## 4. Ce qui a été volontairement exclu de ce classement

- **Ré-formalisations classiques ou récentes sans amélioration mathématique :** Euclide–Euler, Euler, Sylvester, Kühnel $\omega \ge 6$, Touchard, Dickson, Nielsen, Acquaah–Konyagin $3n$, Luca–Pomerance, Klurman, Deng `5/6` seul, 16 exposants uniformes de Kanold/Steuerwald/McDaniel/Hagis–McDaniel, Ramanujan–Nagell, Hasse `7/24` isolé, $n \ge 10^{17}$, 14 premiers parfaits pairs.
- **Nos propres records intermédiaires déjà surpassés :** `5/8`, `8/13`, `11/18`, `55/92`, `49/82`, `43/72` (absorbés par #3) ; `12/25`, `29/50`, `4/21`, `2/13`, `127/63`, `4621/2310`, `10^{1640}` (absorbés par #7 et #9).
- **Énoncés sous conjectures encore ouvertes même dans le scénario *abc* + ERH :** `BakerExplicitABCStmt` (non impliqué par `Effective.cutoff` d'`openai/math`), conjectures *ad hoc* OPN-adjacentes (`SelfContainedOddProductABCStmt`, `SmoothnessSafeUniformJRBStmt`) et impossibilités Voie 5 à seuils numériques artificiels ($K(1/96) \le 10^k$ ou $C_{\text{Baker}} \le 10^k$).

---

## 5. Découpage en manuscrits & packages Palomar (scénario *abc* + ERH acquis)

| Manuscrit / Package Palomar | Contenu (rangs) | État local | Positionnement éditorial |
| :--- | :---: | :---: | :--- |
| **Paper 5** (`papers/paper_5_largest_prime_corridor/main.pdf`) + [`odd_perfect_largest_prime_corridor`](https://github.com/p-gourseaud/odd_perfect_largest_prime_corridor) | **#1** | **Compilé & certifié** | **Rupture globale de $1/3$ & corridor bilatéral sur $P_1(n)$** (`8/25+δ`, `33/103`, `2/7+δ`, `3/10+δ`, `1/4+δ`, Baker–Wigert `(log n)^{2/3}`) |
| **Paper 6** (`papers/paper_6_zero_poly_locks_and_radical_half/main.pdf`) + [`odd_perfect_zero_poly_locks_and_radical_half`](https://github.com/p-gourseaud/odd_perfect_zero_poly_locks_and_radical_half) | **#2** | **Compilé & certifié** | **Fermetures 0-`Poly` de strates ($\alpha=5$, $p\equiv 2[3]$, $\omega(d)\le 3$ tous $\alpha$) & mur radical `1/2 + δ`** (`H1` atlas & Tier B `JRB`) |
| **Paper 7** (`papers/paper_7_radical_37_62_and_sub_half_omega/main.pdf`) + [`odd_perfect_radical_thirtyseven_sixtyseconds`](https://github.com/p-gourseaud/odd_perfect_radical_thirtyseven_sixtyseconds) | **#3** | **Compilé & certifié** | **Record radical inconditionnel `37/62` (constante `1`) + première borne sous-`1/2` en $\omega(n)$ (`rad² < 2^{4^ω}`)** + strates `9/16`, `15/26`, `11/20` |
| **Papier C** *(à rédiger)* | **#4 + #5** | Lean 100 % prouvé | **Régimes asymptotiques $\omega(n) \to \infty$ & OPN lisses** : $\exp(p_1^{c_0})$ (surclassant même GRH), Selberg Brun–Titchmarsh + *abc* (`M1 ≤ (1/256)p₁² log p₁`, `θ=2/3×(log log n)^{1/3}`), et Uniform Mordell + *abc* (+ GRH) zéro-`M` |
| **Papier D** *(à rédiger)* | **#6** | Lean 100 % prouvé | **Pourquoi *abc*, `HigherABC` et ERH ne résolvent-ils toujours pas le problème des nombres parfaits ?** Barrières formelles M2/M3 (Mersenne), obstruction $\deg_Y(P) \ge \lceil 1/\eta\rceil - 3$, et ponts positifs ERH/*abc* ↔ OPN |
| **Papier E** *(suite de `paper_3` / `paper_4`)* | **#7 + #8 + #9** | Lean 100 % prouvé | **Records inconditionnels pure-$\mathbb{N}$ sur les facteurs premiers ($P_1, P_2, P_3, P_k, P_1 P_2, P_1 P_2 P_3$), $\Omega/\omega$ et $p_1/\omega$** |
| **Papier F** *(à rédiger)* | **#10 + #11 + #12** | Lean 100 % prouvé | **Structure algébrique & multiplicative** : groupes de classes quadratiques (+ GRH-Littlewood), Dris ($\alpha \ge 5$), fermeture 43/43 de $s_B$ sur `[5, 173]`, graphes $(2e_q)$-out-réguliers et $1$-restreints |
| **Papier G** *(à rédiger)* | **#13** | Lean 100 % prouvé | **Formalisation Lean `v4.37.0` pur Mathlib, ponts vérifiés *abc*/ERH & protocole anti-hallucination** (*JAR* / *ITP* / *CPP*) |
