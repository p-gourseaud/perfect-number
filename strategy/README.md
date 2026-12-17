# Stratégie d'attaque pour `OddPerfect` (`./strategy/`)

Cette bibliothèque Lake (`Strategy`, configurée via `srcDir = "strategy"` dans [lakefile.toml](../lakefile.toml)) formalise un **plan d'attaque structuré en théorèmes intermédiaires et en 5 phases** pour traiter l'inexistence des nombres parfaits impairs ([OddPerfect.lean](../PerfectNumber/OddPerfect.lean) : `∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) à partir de `./assumptions/` ([OddPerfect.lean](../assumptions/Assumptions/OddPerfect.lean), [DensityAndMersenne.lean](../assumptions/Assumptions/DensityAndMersenne.lean), [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean)).

- **Zéro `sorry`, zéro `axiom` global** : chaque jalon intermédiaire est encodé comme une proposition transparente (`abbrev Goal...Stmt : Prop`) et une typeclass (`class Goal... : Prop`), exactement sur le modèle de `./assumptions/`.
- **Réductions logiques machine-vérifiées** : [Strategy/Reductions.lean](Strategy/Reductions.lean), [Proofs/AssemblyStatus.lean](Strategy/Proofs/AssemblyStatus.lean) et [Proofs/ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean) **démontrent intégralement en Lean 4** des réductions non tautologiques (anti-`IMP-12`) vers `OddPerfectTarget`.

**Légende des statuts dans cette feuille de route :**
- **✅ Prouvé en Lean** : compilé, 0 `sorry`, `#print axioms` limité à `[propext, Classical.choice, Quot.sound]`.
- **🔧 Niveau 1 (démontrable)** : résultat classique ou couplage accessible en Lean 4, prêt à formaliser.
- **🔬 Niveau 2 (verrou de recherche ouverte)** : frontière mathématique ouverte dont la résolution clôturerait (ou presque) la conjecture des nombres parfaits impairs.
- **⛔ Erratum / Piège (`IMP-07`, `IMP-08`, `IMP-12`)** : énoncé identifié comme ouvert, inversé ou tautologique (conservé intact par discipline d'intégrité, vrai théorème ou réduction propre formalisé séparément).

---

## 1. Colonne vertébrale : paramétrisation canonique $(p, \alpha, s, u, v)$

À partir du théorème d'Euler ([Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean) : $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$), l'équation $\sigma(p^\alpha)\sigma(m^2) = 2 p^\alpha m^2$ force :

$$
d := \gcd(m^2, \sigma(m^2)) = \frac{\sigma(m^2)}{p^\alpha}, \qquad
m^2 = d \cdot \frac{\sigma(p^\alpha)}{2}.
$$

Comme $d \cdot \frac{\sigma(p^\alpha)}{2} = m^2$ est un carré parfait, $d$ et $\frac{\sigma(p^\alpha)}{2}$ partagent exactement la même partie sans facteur carré $s$ (`Squarefree s`) :

$$
d = s u^2, \qquad \frac{\sigma(p^\alpha)}{2} = s v^2, \qquad m = s u v, \qquad \sigma(m^2) = p^\alpha s u^2,
$$

ce qui donne le **triplet *abc* exact** sur la composante d'Euler ([CanonicalForm.lean](Strategy/CanonicalForm.lean)) :

$$
1 + 2(p - 1) s v^2 = p^{\alpha + 1}, \qquad \gcd\bigl(1,\ 2(p - 1) s v^2\bigr) = 1.
$$

---

## 2. État actuel : Phases A, B (théorique), C & D0 accomplies (7 587 jobs, 0 `sorry`) ✅

### A. Hypothèses déjà déchargées dans `./assumptions/Assumptions/Proofs/` (**9/19**, soit 100 % des théorèmes théoriques classiques)

| Théorème | Fichier | Énoncé prouvé (`instance`) |
| :--- | :--- | :--- |
| Forme d'Euler (1747 / 1849) | [Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean) | `AssumeEulerOddPerfect` : $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p,m) = 1$ |
| Touchard–Holdener (1953 / 2002) | [Touchard.lean](../assumptions/Assumptions/Proofs/Touchard.lean) | `AssumeTouchardCongruence` : $N \equiv 1 \pmod{12} \lor N \equiv 9 \pmod{36}$ |
| Sylvester (1888) — $105 \nmid N$ | [Sylvester.lean](../assumptions/Assumptions/Proofs/Sylvester.lean) | `AssumeSylvesterNotDvd105` : $105 \nmid N$ |
| Sylvester (1888) — $\omega(N) \ge 5$ | [SylvesterOmega.lean](../assumptions/Assumptions/Proofs/SylvesterOmega.lean) | `AssumeSylvesterOmegaGeFive` : $5 \le \omega(N)$ |
| Acquaah–Konyagin (2012) | [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean) | `AssumeAcquaahKonyaginUpperBound` : $P_1(N)^3 < 3 N$ (et $r^4 < N$ pour $r \neq p$) |
| Nielsen (2003) | [Nielsen.lean](../assumptions/Assumptions/Proofs/Nielsen.lean) | `AssumeNielsenUpperBound` : $N < 2^{4^{\omega(N)}}$ |
| Dickson (1913) | [Dickson.lean](../assumptions/Assumptions/Proofs/Dickson.lean) | `AssumeDicksonFinite` : finitude à $\omega(N) = k$ fixé |
| Silverman (1988) | [Silverman.lean](../assumptions/Assumptions/Proofs/Silverman.lean) | `AssumeSilvermanNonWieferichOfABC` : *abc* $\implies$ non-Wieferich $\gg \log x$ *(étendu à Baker & $n$-termes dans [ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean))* |
| Hornfeck–Wirsing (1957 / 1959) | [HornfeckWirsing.lean](../assumptions/Assumptions/Proofs/HornfeckWirsing.lean) | `AssumeHornfeckWirsingDensity` : $V(x) \le \exp(c \log x / \log\log x)$ |

*(Hypothèses restantes non déchargées dans `Assumptions` : 4 résultats calculatoires massifs — Iannucci $P_2, P_3$, Goto–Ohno $P_1 > 10^8$, Ochem–Rao $N > 10^{1500}$, Nielsen $\omega \ge 10$ ; 7 conjectures/conséquences externes dans [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) — `ABC`, `EffectiveABC`, `BakerExplicitABC`, `NTermABC`, `RH`, `GRH`, `EffectiveLinnikERH` ; et 1 énoncé inversé `LucaPomeranceRadicalStmt`, cf. `IMP-08` ci-dessous.)*

### B. Modules de `./strategy/` et bilan des 5 Axes (**18 modules de preuves** + `Reductions.lean`)

| Module (Spec / Preuves) | Axe mathématique | Jalons **✅ Prouvés** dans [Proofs.lean](Strategy/Proofs.lean) | Verrous **🔧 / 🔬** restants |
| :--- | :--- | :--- | :--- |
| [CanonicalForm.lean](Strategy/CanonicalForm.lean) / [Proofs/CanonicalForm.lean](Strategy/Proofs/CanonicalForm.lean) | Socle $(p, \alpha, s, u, v)$ | `GoalCanonicalDecomposition`, `GoalEulerABCEquation`, `GoalEulerPowerNeSquareRoot` | — |
| [EulerExponentTrack.lean](Strategy/EulerExponentTrack.lean) / [Proofs/EulerExponent.lean](Strategy/Proofs/EulerExponent.lean) + [Proofs/NagellLjunggren.lean](Strategy/Proofs/NagellLjunggren.lean) + [Proofs/AlphaGeFiveStructure.lean](Strategy/Proofs/AlphaGeFiveStructure.lean) + [Proofs/ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean) | **Axe 1** — Exposant d'Euler ($\alpha = 1$ vs $\alpha \ge 5$) & *abc* | `GoalABCBoundOnEulerEquation`, `GoalABCLowerBoundOnSForAlphaGeFive`, **`GoalNoOddPerfectAlphaGeFiveSquarefreeOne`** (Ljunggren 1943, incond.), demi-factorisation exacte $s = s_A s_B$ ($3 \le s_A$, $s \nmid p+1$, dichotomie cyclotomique), famille continue $\alpha_0 a < (\alpha_0 - 2)b$, borne universelle $16 v^4 < \max(K(1/24),1)^4 p^\alpha$, **finitude de $n$ dans $m < p^\alpha$ à $s_B \le S$ seul ($\alpha \ge 5$) ou $s_A \le S$ seul ($\alpha \ge 9$)**, pont **`BakerExplicitABC → EffectiveABC → ABC`** | 🔧 3-factorisation $\alpha = 5$ (`R8`) ; 🔬 **Verrou B résiduel** ($\alpha \ge 5 \land m < p^\alpha \land (p^\alpha)^a < s^b \land s_B > S \land (\alpha \ge 9 \Rightarrow s_A > S) \land \operatorname{rad}(d) > R$) |
| [DrisAndIndexTrack.lean](Strategy/DrisAndIndexTrack.lean) / [Proofs/DrisAndIndex.lean](Strategy/Proofs/DrisAndIndex.lean) + [Proofs/NagellLjunggren.lean](Strategy/Proofs/NagellLjunggren.lean) + [Proofs/IndexBounds.lean](Strategy/Proofs/IndexBounds.lean) + [Proofs/SmallEulerPowerBounds.lean](Strategy/Proofs/SmallEulerPowerBounds.lean) | **Axe 2** — Conjecture de Dris ($p^\alpha < m$) & indice $d = su^2$ | **`GoalDrisTwoThirdsBound`** ($3p^\alpha < 2m^2$, incond.), **Chen–Chen (2012)** (`¬ d.Prime`, `d ≠ q^2`, `15 ≤ d`, `15 p^α < 2 m^2`, `4n < 5d^3`), `19305 ≤ m`, `30889 ≤ d` ($p^\alpha < m$), **Joyau #1** ($\alpha=1$ : $m < p \iff \omega(d)=1$, $p < m \iff \omega(d) \ge 2$, `38611 ≤ d`, `8n < d^3`), **Joyau #2** ($q_0 \mid d$, $d \mid m_0^2 \sigma(m_0^2)$, $n < 10 m_0^{12}$), cofacteur $g = \sigma(q_0^{2e_0})/p$, **finitude effective de $n$ (tous $\alpha$) à $d \le D$, $\operatorname{rad}(d) \le R$ ou $d$ $S$-friable** sous les 4 variantes *abc* | 🔧 Strate $\omega(d) = 2$ & régime $g = 1$ (`R9`) ; 🔬 **Verrou C résiduel** ($p^\alpha < m \land (\alpha = 1 \Rightarrow 2 \le \omega(d)) \land \operatorname{rad}(d) > R$) |
| [CyclotomicAndGraphTrack.lean](Strategy/CyclotomicAndGraphTrack.lean) / [Proofs/CyclotomicAndGraph.lean](Strategy/Proofs/CyclotomicAndGraph.lean) + [Proofs/SteuerwaldExtended.lean](Strategy/Proofs/SteuerwaldExtended.lean) | **Axe 3** — Cyclotomie $\Phi_d(q)$, Bang–Zsigmondy, graphe $G(N)$ | `GoalCyclotomicSigmaFactorization`, `GoalGraphClosure`, `GoalZsigmondyPrimitiveDivisor`, **Steuerwald (1937)** (`E = 0, 1`), **Kanold (1941)** ($e_q = 2$, $e_q \equiv 7 \pmod{15}$, $e_q = 7$), **McDaniel (1970)** ($e_q \equiv 1 \pmod 3 \implies 3^8 \mid n$, $e_q \equiv 4 \pmod 9 \implies 3^{26} \mid n$, $e_q = 4$), **Brauer (1943)** ($3 \mid n$ tout $q_0$, élimination pour tout $q_0 \not\equiv 1 \pmod 3$) | 🔧 Nouvelles familles Kanold / Brauer & `bigOmega` (`R10`) ; ⛔ `GoalGRHBoundedEvenExponentsImpossible 2` *(mixte $\{2, 4\}$ : ouvert, `IMP-07`)* |
| [RadicalAndSpoofTrack.lean](Strategy/RadicalAndSpoofTrack.lean) / [Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean) + [Proofs/LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean) + [Proofs/GrunAndMinFac.lean](Strategy/Proofs/GrunAndMinFac.lean) | **Axe 4** — Radical $\operatorname{rad}(N)$, petits facteurs, fenêtres globales & anti-*spoof* | **`GoalNoOddPerfectBelow 48885890625`** (×90,8 vs `538 319 925`), **Grün (1952)** ($3\,\text{minFac}(n) < 2\omega(n)+6$ + cubique mod 6), **Sylvester (1888)** ($3 \nmid n \Rightarrow 8 \le \omega(n)$), **Norton (1960/61)** ($\omega \ge 15 / 27$), sauts de radical de Brauer, **Klurman (2016)** ($\operatorname{rad}(n)^{14} < n^9$), **vrai Luca–Pomerance (2010)** ($\operatorname{rad}(n)^{26} < 2^{26} n^{17}$), filtres anti-*spoof* (`descartesSpoof`) | 🔧 Zelinsky $P_k$, Roberts (`R7`), $\omega \ge 6$ & relèvement `GoalNoOddPerfectBelow` (`R11`) ; ⛔ `LucaPomeranceRadicalStmt` (`IMP-08`) |
| [MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) / [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) + [Proofs/DrisNarrowBandABC.lean](Strategy/Proofs/DrisNarrowBandABC.lean) + [Proofs/IndexBounds.lean](Strategy/Proofs/IndexBounds.lean) + [Proofs/IndexABC.lean](Strategy/Proofs/IndexABC.lean) + [Proofs/DrisNarrowBandTight.lean](Strategy/Proofs/DrisNarrowBandTight.lean) | **Axe 5** — Couplage multi-composantes *abc*, degrés entrants de $G(N)$ & bande étroite de Dris | `GoalPerComponentABCBound`, `GoalIndexOneEffectiveQBound`, `GoalGraphInDegreeRadicalIdentity`, `GoalGlobalMultiComponentABCBound`, `GoalAlphaOneUniqueEulerGenerator`, **élimination complète de `inDeg_m` via $\prod r^{\text{inDeg}_m(r)} \mid d$** (`IndexABC`), bande étroite de Dris serrée (`p % 16 = 1`, `8 ≤ e`, `13^16 ≤ d`, `10^53 < n`, `2 rad(n)^48 < 25 n^25`, seuil `K(2/11) > 28 561`, `Baker` $n < 10^{252} (\max C\,1)^{54}$, fermeture en 5 régimes sous `OchemRao` / seuils *abc*) | 🔬 Fermeture inconditionnelle du **Verrou A** (`GoalAlphaOneDrisNarrowBandImpossible`, déjà fini sous *abc* et fermé sous `OchemRao` + seuil *abc*) |
| [Reductions.lean](Strategy/Reductions.lean) + [Proofs/AssemblyStatus.lean](Strategy/Proofs/AssemblyStatus.lean) + [Proofs/ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean) | **Synthèse logique (0 `sorry`, anti-`IMP-12`)** | 9 réductions générales + synthèse maîtresse inconditionnelle (14 bornes), spécialisations propres (R4/R6 exclus `IMP-08`/`IMP-12`), **réduction anti-`IMP-12` de `OddPerfectTarget` aux 2 verrous résiduels strictement rétrécis** sous `EffectiveABC` / `NTermABC` / `BakerExplicitABC`, finitude globale unifiée | 🔧 Consolidation Run #3 (`R12` — `AssemblyStatusV2.lean`) |

---

## 3. Corrections importantes issues de l'audit formel (`IMP-07`, `IMP-08` & `IMP-12`)

1. **`IMP-07` — Attribution sur `GoalGRHBoundedEvenExponentsImpossible 2`** :
   - L'impossibilité d'un mélange arbitraire d'exposants pairs dans $\{2, 4\}$ (`∀ q ∈ P.m.primeFactors, v_q(m) ≤ 2`) est un **problème ouvert** (ping-pong cyclotomique ouvert entre $\Phi_3$ et $\Phi_5$), et non le théorème de McDaniel (1970).
   - Les vrais théorèmes démontrables associés (**Kanold 1941**, **McDaniel 1970**, **Brauer 1943**) sont prouvés dans [Proofs/SteuerwaldExtended.lean](Strategy/Proofs/SteuerwaldExtended.lean).
2. **`IMP-08` — Sens réel du théorème de Luca–Pomerance (2010)** :
   - `Assumptions.LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) **inverse** la majoration réelle de Luca–Pomerance ($\operatorname{rad}(n) < 2 n^{17/26}$).
   - La vraie majoration **et** Klurman (2016 : $\operatorname{rad}(n)^{14} < n^9$) sont prouvées inconditionnellement dans [Proofs/LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean) ; les réductions R4 et R6 de [Reductions.lean](Strategy/Reductions.lean) ne sont plus utilisées en synthèse.
3. **`IMP-12` — Fidélité sémantique des réductions à borne effective** :
   - Passer `(hFin : ∀ B : ℕ, GoalNoOddPerfectBelowStmt B)` en hypothèse est **tautologiquement équivalent** à `OddPerfectTarget`, et conclure `∃ B : ℕ, GoalNoOddPerfectBelowStmt B → ... → OddPerfectTarget` est une **tautologie classique vacueuse**.
   - Règle stricte appliquée dans [SmallEulerPowerBounds.lean](Strategy/Proofs/SmallEulerPowerBounds.lean), [AssemblyStatus.lean](Strategy/Proofs/AssemblyStatus.lean) et [ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean) : toujours fixer une **unique** borne explicite `B` avant l'énoncé (`hBelow : GoalNoOddPerfectBelowStmt B`) ou conclure directement `(∃ B, ∀ n, ... → n < B) ∧ {...}.Finite`.

---

## 4. Plan maître actualisé (Phases A → E) et état des deux verrous résiduels

```mermaid
flowchart TD
    ASSUMP["Assumptions [9/19 OK]\nEuler, Touchard, Sylvester (105 & omega>=5),\nAcquaah-Konyagin, Nielsen, Dickson,\nSilverman, Hornfeck-Wirsing prouves"]

    PA["Phases A-C [OK]\nSocle canonique + Axes 1-5 Niveau 1\nLjunggren, Klurman/Luca-Pomerance,\nKanold/McDaniel/Brauer, Chen-Chen 2012"]

    PD0["Phase D0 + Run #2 [OK]\nIndexABC (elim. inDeg_m), Grun 1952,\nSylvester 3 nmid N => omega>=8, Below 48.88G,\nDrisTight, Baker -> EffectiveABC -> ABC,\nFinitude rad(d)<=R, sB<=S, sA<=S"]

    PR3A["Run #3 Classique [R7, R10, R11]\nZelinsky P_k + Roberts + bigOmega\nKanold/Brauer etendus + Kuhnel omega>=6 (5 nmid n)\n+ Rehaussement GoalNoOddPerfectBelow"]

    PR3B["Run #3 Verrous Residuels [R8, R9]\nVerrou B: 3-factorisation alpha=5 & 5<=alpha\nVerrou C: strate omega(d)=2 & regime g=1"]

    PE["Phase E [Objectif]\nConsolidation R12 (AssemblyStatusV2)\n-> PerfectNumber.no_odd_perfect"]

    ASSUMP --> PA
    PA --> PD0
    PD0 --> PR3A
    PD0 --> PR3B
    PR3A --> PE
    PR3B --> PE
```

### État précis des deux verrous résiduels sous *abc* (`ResidualLocksTight.lean`)

Toutes les variantes d'*abc* du dépôt forment désormais une hiérarchie machine-vérifiée (`BakerExplicitABC → EffectiveABC → ABC` et `NTermABC → EffectiveABC → ABC`), fermant le **Verrou A** (bande étroite de Dris $m < p$, fini sous *abc* et éliminé sous `OchemRao` + seuil explicite) et réduisant `PerfectNumber.no_odd_perfect` à exactement **deux verrous résiduels** :

1. **Verrou B résiduel ($\alpha \ge 5$, grand facteur d'Euler $m < p^\alpha$)** :
   $$5 \le \alpha \;\land\; m < p^\alpha \;\land\; (p^\alpha)^a < s^b\ (\forall\, 5a < 3b,\ \forall\, \alpha_0 a < (\alpha_0 - 2)b) \;\land\; s_B > S \;\land\; (\alpha \ge 9 \Rightarrow s_A > S) \;\land\; \operatorname{rad}(d) > R.$$
2. **Verrou C résiduel ($p^\alpha < m$, petit facteur d'Euler)** :
   $$p^\alpha < m \;\land\; (\alpha = 1 \Rightarrow 2 \le \omega(d)) \;\land\; \operatorname{rad}(d) > R.$$

*(Note honnête issue du Run #2 : `EffectiveLinnikERHStmt` — existence d'un petit premier dans une progression arithmétique — n'impose pas son appartenance aux facteurs premiers de $n$ et n'est donc pas utilisé artificiellement.)*

---

## 5. Tableau de suivi des prochaines tâches Lean 4 (Run autonome #3 : `R7` → `R12` + Bonus `R13`, voir [PROOF_PLAN.md](../PROOF_PLAN.md))

| Priorité | Étape | Fichier Lean cible | Objectif | Statut |
| :---: | :--- | :--- | :--- | :---: |
| **1** | **R7 — Zelinsky (2019), Iannucci/Goto–Ohno & Roberts (2008)** | `strategy/Strategy/Proofs/ZelinskyAndRoberts.lean` | Bornes inconditionnelles sur $P_k(n)$ ($P_2^5 < n$, $P_1^2 P_2^2 < n$, $P_3^6 < n$, $P_k^{2k-1} < n$), ponts Iannucci/Goto–Ohno, Roberts (2008) & `bigOmega n` | **🔧 Prêt (Cycle 17)** |
| **2** | **R8 — Verrou B : 3-factorisation cyclotomique (`α = 5` & `5 ≤ α`)** | `strategy/Strategy/Proofs/LockBFactorization.lean` | 3-factorisation exacte $\sigma(p^5)/2 = \frac{p+1}{2}(p^2-p+1)(p^2+p+1)$, $3 \le s_1, s_2$, $21 \le s_A$, $7 \le s$ ($21 \le s$ si $p \equiv 1 \pmod 3$), couplage *abc* sur `(sA, sB, v, rad(d))` | **🔬 Prêt (Cycle 18)** |
| **3** | **R9 — Verrou C (`α = 1`) : Strate `ω(d) = 2` & régime `g = 1`** | `strategy/Strategy/Proofs/LockCAlphaOneStrata.lean` | Structure exacte `α = 1 ∧ ω(d) = 2` ($q_0 \in \{q_1, q_2\}$), régime charnière `g = 1 ∧ p < m` ($d = \sigma(m_0^2)$), bornes/finitude *abc* sur les sous-strates capturées | **🔬 Prêt (Cycle 19)** |
| **4** | **R10 — Axe 3 : Extensions Kanold / Brauer / McDaniel & `bigOmega`** | `strategy/Strategy/Proofs/EvenExponentsObstructions.lean` | Nouvelles familles uniformes/congrues interdites (`e_q = 3, 5, 6` ou mixte `{1, 2}` avec $3 \nmid n$, strict anti-`IMP-07`), petits $q_0 \equiv 1 \pmod 3$ de Brauer, relèvement `bigOmega n` | **🔧 Prêt (Cycle 20)** |
| **5** | **R11 — Vers $\omega(n) \ge 6$ (`5 ∤ n`) & Relèvement `GoalNoOddPerfectBelow`** | `strategy/Strategy/Proofs/OmegaSixAndLowerBound.lean` | Élimination complète de $\omega(n) = 5$ pour $5 \nmid n$ (Kühnel 1949 : `{3,11,13,17,19}` et `{3,7,q₃,q₄,q₅}`) $\implies \neg(5 \mid n) \to 6 \le \omega(n)$, + relèvement massif de `GoalNoOddPerfectBelow` (`> 48 885 890 625`) | **🔧 Prêt (Cycle 21)** |
| **6** | **R12 — Consolidation globale, Réductions v2 & Assemblage final** | `strategy/Strategy/Proofs/AssemblyStatusV2.lean` (+ `OddPerfect.lean` si fermé) | Synthèse Run #2 + Run #3, réduction anti-`IMP-12` resserrée aux 2 verrous résiduels, finitude globale élargie, audit `proof-auditor` complet | **🏁 Prêt (Cycle 22)** |
| **Bonus** | **R13 — Post-R12 (si budget restant ≥ 20 min)** | `OmegaSixComplete.lean` ou extension `LockCAlphaOneStrata.lean` | **R13a** : fermer le dernier cas `3 ∣ n ∧ 5 ∣ n ∧ 7 ∤ n` pour `6 ≤ ω(n)` complet ; **ou R13b** : renforcement radical / strate `ω(d) = 2` | **⭐ Bonus** |

---

## 6. Discipline anti-*spoof* et règles d'intégrité

Toute future proposition censée faire progresser un verrou de Niveau 2 doit passer les **filtres anti-*spoof*** formalisés dans le dépôt :
1. **Filtre du radical** ([Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean) & [Proofs/LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean)) : `descartesSpoof_true_radical_eq_and_not_perfect`, `spoof_radical_lt_formal_of_not_squarefree_base`, `descartesSpoof_formal_violates_klurman_and_luca_pomerance`.
2. **Filtre du générateur unique, de l'indice & des verrous résiduels** ([Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean), [Proofs/DrisNarrowBandABC.lean](Strategy/Proofs/DrisNarrowBandABC.lean), [Proofs/IndexABC.lean](Strategy/Proofs/IndexABC.lean), [Proofs/GrunAndMinFac.lean](Strategy/Proofs/GrunAndMinFac.lean), [Proofs/DrisNarrowBandTight.lean](Strategy/Proofs/DrisNarrowBandTight.lean), [Proofs/AlphaGeFiveStructure.lean](Strategy/Proofs/AlphaGeFiveStructure.lean), [Proofs/SmallEulerPowerBounds.lean](Strategy/Proofs/SmallEulerPowerBounds.lean), [Proofs/AssemblyStatus.lean](Strategy/Proofs/AssemblyStatus.lean), [Proofs/ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean)).

Chaque conversion en Lean 4 respecte impérativement les invariants de `AGENTS.md` : système `module` de Lean `v4.37.0`, zéro `sorry`, zéro `axiom` custom, zéro avertissement, compilation complète `lake build` et audit `#print axioms`.
