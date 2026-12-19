# Stratégie d'attaque pour `OddPerfect` (`./strategy/`)

Cette bibliothèque Lake (`Strategy`, configurée via `srcDir = "strategy"` dans [lakefile.toml](../lakefile.toml)) formalise un **plan d'attaque structuré en théorèmes intermédiaires et en 5 phases** pour traiter l'inexistence des nombres parfaits impairs ([OddPerfect.lean](../PerfectNumber/OddPerfect.lean) : `∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) à partir de `./assumptions/` ([OddPerfect.lean](../assumptions/Assumptions/OddPerfect.lean), [DensityAndMersenne.lean](../assumptions/Assumptions/DensityAndMersenne.lean), [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean)).

- **Zéro `sorry`, zéro `axiom` global** : chaque jalon intermédiaire est encodé comme une proposition transparente (`abbrev Goal...Stmt : Prop`) et une typeclass (`class Goal... : Prop`), exactement sur le modèle de `./assumptions/`.
- **Réductions logiques machine-vérifiées** : [Strategy/Reductions.lean](Strategy/Reductions.lean), [Proofs/AssemblyStatus.lean](Strategy/Proofs/AssemblyStatus.lean), ..., [Proofs/AssemblyStatusV10.lean](Strategy/Proofs/AssemblyStatusV10.lean) et **[Proofs/AssemblyStatusV11.lean](Strategy/Proofs/AssemblyStatusV11.lean)** **démontrent intégralement en Lean 4** des réductions non tautologiques (anti-`IMP-12`) vers `OddPerfectTarget` (ramenées à **6 verrous résiduels** sous *abc* seul [Volet A, 0 `Poly = 0`, dont `100 %` de `ω(d) = 3 ∧ e₀ ∈ {1, 4}` et `100 %` de `p % 3 = 2 ∧ 9 ≤ α` clos] et à **5 verrous seulement sous `JointRadicalBoundStmt` seul** [Volet B, `0 Poly_plane`, **`100 %` de `ω(d) ≤ K_d` clos**, `K_d < ω(d)` sur 5/5 verrous]).

**Légende des statuts dans cette feuille de route :**
- **✅ Prouvé en Lean** : compilé, 0 `sorry`, `#print axioms` limité à `[propext, Classical.choice, Quot.sound]`.
- **🔧 Niveau 1 (démontrable)** : résultat classique ou couplage accessible en Lean 4, prêt à formaliser.
- **🔬 Niveau 2 (verrou de recherche ouverte)** : frontière mathématique ouverte dont la résolution clôturerait (ou presque) la conjecture des nombres parfaits impairs.
- **⛔ Erratum / Piège (`IMP-07`, `IMP-08`, `IMP-12`, `IMP-13`, `IMP-14`)** : énoncé identifié comme ouvert, inversé, tautologique ou réfuté par contre-exemple (conservé intact si signature protégée, vrai théorème ou réduction propre formalisé séparément).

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

## 2. État actuel : Sprints 01–51 & Consolidation **`AssemblyStatusV11`** (`78` modules de preuves, `7 869` jobs, `145 836` lignes Lean, `0 sorry`) ✅

### A. Hypothèses déjà déchargées dans `./assumptions/Assumptions/Proofs/` (**9/20**, soit 100 % des théorèmes théoriques classiques)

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

*(Hypothèses restantes non déchargées dans `Assumptions` : 4 résultats calculatoires massifs — Iannucci $P_2, P_3$, Goto–Ohno $P_1 > 10^8$, Ochem–Rao $N > 10^{1500}$, Nielsen $\omega \ge 10$ ; 9 conjectures/conséquences externes dans [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) — `ABC`, `EffectiveABC`, `BakerExplicitABC`, `NTermABC`, `FourTermABC`, `JointRadicalBound`, `RH`, `GRH`, `EffectiveLinnikERH` ; et 1 énoncé inversé `LucaPomeranceRadicalStmt`, cf. `IMP-08` ci-dessous.)*

### B. Modules de `./strategy/` et bilan des 5 Axes (**`78` modules de preuves** + `Reductions.lean`)

| Module (Spec / Preuves) | Axe mathématique | Jalons **✅ Prouvés** dans [Proofs.lean](Strategy/Proofs.lean) | Verrous **🔧 / 🔬** restants |
| :--- | :--- | :--- | :--- |
| [CanonicalForm.lean](Strategy/CanonicalForm.lean) / [Proofs/CanonicalForm.lean](Strategy/Proofs/CanonicalForm.lean) | Socle $(p, \alpha, s, u, v)$ | `GoalCanonicalDecomposition`, `GoalEulerABCEquation`, `GoalEulerPowerNeSquareRoot` | — |
| [EulerExponentTrack.lean](Strategy/EulerExponentTrack.lean) / [Proofs/EulerExponent.lean](Strategy/Proofs/EulerExponent.lean) + [Proofs/NagellLjunggren.lean](Strategy/Proofs/NagellLjunggren.lean) + [Proofs/AlphaGeFiveStructure.lean](Strategy/Proofs/AlphaGeFiveStructure.lean) + [Proofs/ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean) + [Proofs/LockBFactorization.lean](Strategy/Proofs/LockBFactorization.lean) + [Proofs/LockBTightBounds.lean](Strategy/Proofs/LockBTightBounds.lean) | **Axe 1** — Exposant d'Euler ($\alpha = 1$ vs $\alpha \ge 5$) & *abc* | **`GoalNoOddPerfectAlphaGeFiveSquarefreeOne`** (Ljunggren 1943, incond.), demi-factorisation $s = s_A s_B$ ($3 \le s_A$, $s \nmid p+1$), **3-factorisation exacte pour $\alpha \equiv 5 \pmod 6$** ($13 \le s_1$, $3 \le s_2$, $39 \le s_1 s_2$, $7 \le s_B$, $39 \le s$, $2 \le \omega(s)$, $91 \le s$ si $p \equiv 2 \pmod 3$, $3 \mid n$, $p \ge 13$, respect `IMP-13`), scission $\Phi_c/\Phi_{2c}$, famille continue $\alpha_0 a < (\alpha_0 - 2)b$, borne universelle $16 v^4 < \max(K(1/24),1)^4 p^\alpha$, **finitude de $n$ dans $m < p^\alpha$ à $s_B \le S$ ($\alpha \ge 5$) ou $s_A \le S$ ($\alpha \ge 9$)**, pont **`BakerExplicitABC → EffectiveABC → ABC`**, **`LockBTightBounds.lean` complet (`T4` clos, `T1–T11`)** : raffinements mod 24/mod 3, couplage `15 * rad(m) ≤ m`, bornes *abc* `1/24` + `Baker`/`NTermABC` sur facteurs individuels, finitude à facteur capturé & réduction anti-`IMP-12` | 🔬 **Verrou B résiduel** ($\alpha \ge 5 \land m < p^\alpha \land (p^\alpha)^a < s^b \land s_B > S \land (\alpha \ge 9 \Rightarrow s_A > S) \land \operatorname{rad}(d) > R$, scindé en $\neg(3 \mid k)$, $\alpha = 5$, et $17 \le \alpha \land 3 \mid k$) |
| [DrisAndIndexTrack.lean](Strategy/DrisAndIndexTrack.lean) / [Proofs/DrisAndIndex.lean](Strategy/Proofs/DrisAndIndex.lean) + [Proofs/NagellLjunggren.lean](Strategy/Proofs/NagellLjunggren.lean) + [Proofs/IndexBounds.lean](Strategy/Proofs/IndexBounds.lean) + [Proofs/SmallEulerPowerBounds.lean](Strategy/Proofs/SmallEulerPowerBounds.lean) + [Proofs/LockCAlphaOneStrata.lean](Strategy/Proofs/LockCAlphaOneStrata.lean) + [Proofs/LockCStrataTight.lean](Strategy/Proofs/LockCStrataTight.lean) + [Proofs/LockCOmegaTwoDeep.lean](Strategy/Proofs/LockCOmegaTwoDeep.lean) + [Proofs/LockCOmegaTwoComplete.lean](Strategy/Proofs/LockCOmegaTwoComplete.lean) + [Proofs/LockCOmegaGeThreeDeep.lean](Strategy/Proofs/LockCOmegaGeThreeDeep.lean) | **Axe 2** — Conjecture de Dris ($p^\alpha < m$) & indice $d = su^2$ | **`GoalDrisTwoThirdsBound`** ($3p^\alpha < 2m^2$), **Chen–Chen (2012)** (`¬ d.Prime`, `d ≠ q^2`, `15 ≤ d`, `15 p^α < 2 m^2`, `4n < 5d^3`), **`984555 ≤ m`**, **`α = 1 → 1575289 ≤ d`**, **`3315 ≤ m₀`**, **`345 ≤ rad(d)`**, **Joyau #1** ($\alpha=1$ : $m < p \iff \omega(d)=1$, $p < m \iff \omega(d) \ge 2$), **Joyau #2** ($q_0 \mid d$, $d \mid m_0^2 \sigma(m_0^2)$, $n < 10 m_0^{12}$), **FERMETURE 100 % SOUS *abc* DE `α = 1 ∧ ω(d) = 2`** (`LockCOmegaTwoDeep` + `LockCOmegaTwoComplete`, **T8+T10 clos** : LTE, élimination incond. `S3/S4`, Goormaghtigh + Nagell–Ljunggren + `ε = 1/239` fermant `S1/S2`, suppression complète de `hResC_omega2`), **verrou `3 ≤ ω(d)` & `5 ≤ α ∧ p^α < m`** (`LockCOmegaGeThreeDeep`, **T9 clos** : pont Nielsen, LTE `g_ram * g_unram`, fermeture `ω(d) = k` dès `k + 4 ≤ 2e₀`), **finitude effective de $n$ à $d \le D$, $\operatorname{rad}(d) \le R$ ou $d$ $S$-friable** sous les 4 variantes *abc* | 🔬 **Verrou C résiduel** ($p^\alpha < m \land \operatorname{rad}(d) > R$, réduit à 3 strates hors $\omega(d) = 2$ : $3 \le \omega(d) \land g = 1$, $3 \le \omega(d) \land 1 < g$, et $5 \le \alpha$) |
| [CyclotomicAndGraphTrack.lean](Strategy/CyclotomicAndGraphTrack.lean) / [Proofs/CyclotomicAndGraph.lean](Strategy/Proofs/CyclotomicAndGraph.lean) + [Proofs/SteuerwaldExtended.lean](Strategy/Proofs/SteuerwaldExtended.lean) + [Proofs/EvenExponentsObstructions.lean](Strategy/Proofs/EvenExponentsObstructions.lean) + **[Proofs/EvenExponentsTight.lean](Strategy/Proofs/EvenExponentsTight.lean)** | **Axe 3** — Cyclotomie $\Phi_d(q)$, Bang–Zsigmondy, graphe $G(N)$ | `GoalCyclotomicSigmaFactorization`, `GoalGraphClosure`, `GoalZsigmondyPrimitiveDivisor`, **Steuerwald (1937)** (`E = 0, 1`), **Kanold (1941)** ($e_q = 2, 3, 7$, $e_q \equiv 7 \pmod{15}$), **McDaniel (1970)** ($e_q \equiv 1 \pmod 3$, $4 \pmod 9$, $13 \pmod{27}$, uniformes $4, 13$), **Hagis–McDaniel cubique COMPLET** (y compris $q_0 \equiv 1 \pmod 3$ via $\mathbb{Z}[\omega]$) & congruences Kanold $11 \mid n, 13 \mid n, 5 \mid n$ (`EvenExponentsTight.lean`), **Brauer (1943) COMPLET** (tout $q_0$), **`15 * rad(m) ≤ m`**, **`2ω(n) + 3 ≤ Ω(n) ∧ 15 ≤ Ω(n)`** | 🔧 Kanold–Fermat ($e_q = 5, 6, 8, 12, 14$) ; ⛔ `GoalGRHBoundedEvenExponentsImpossible 2` *(mixte $\{2, 4\}$ : ouvert, `IMP-07`)* |
| [RadicalAndSpoofTrack.lean](Strategy/RadicalAndSpoofTrack.lean) / [Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean) + [Proofs/LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean) + [Proofs/RadicalRegimeTight.lean](Strategy/Proofs/RadicalRegimeTight.lean) + **[Proofs/RadicalRegimeTightV2.lean](Strategy/Proofs/RadicalRegimeTightV2.lean)** + [Proofs/GrunAndMinFac.lean](Strategy/Proofs/GrunAndMinFac.lean) + [Proofs/ZelinskyAndRoberts.lean](Strategy/Proofs/ZelinskyAndRoberts.lean) + [Proofs/OmegaSixAndLowerBound.lean](Strategy/Proofs/OmegaSixAndLowerBound.lean) + [Proofs/OmegaSixBase.lean](Strategy/Proofs/OmegaSixBase.lean) + [Proofs/OmegaSixRegimes.lean](Strategy/Proofs/OmegaSixRegimes.lean) + [Proofs/OmegaSixComplete.lean](Strategy/Proofs/OmegaSixComplete.lean) + [Proofs/OmegaSixLowerBoundTight.lean](Strategy/Proofs/OmegaSixLowerBoundTight.lean) | **Axe 4** — Radical $\operatorname{rad}(N)$, grands/petits facteurs, `bigOmega` & anti-*spoof* | **`GoalNoOddPerfectBelow (10 ^ 17)`**, **KÜHNEL (1949) COMPLET** (`kuhnel_omega_ge_six`, $6 \le \omega(n)$), **Grün (1952)**, **Sylvester** ($3 \nmid n \Rightarrow 8 \le \omega$), **Norton** ($\omega \ge 15 / 27$), **Zelinsky (2019)** ($P_k^{2k-1} < n$), **Roberts (2008)**, **Klurman (2016)** (`rad^14 < n^9`), **vrai Luca–Pomerance (2010)** (`rad^26 < 2^26 n^17`), **`rad(n)^62 < n^39`**, et **PERCÉE INCONDITIONNELLE `RadicalRegimeTightV2.lean` (`T13c` clos, 100 % `ℕ`)** : **`(radical n) ^ 8 < n ^ 5`** ($5/8 = 0{,}625$, constante exacte `1`, + `11250 * rad^8 < n^5` en C1 + `496 < n → rad^8 < n^5` pour tout parfait) | 🔧 `1024 * rad^8 < n^5` (`T15b`) ; ⛔ `LucaPomeranceRadicalStmt` (`IMP-08`) |
| [MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) / [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) + [Proofs/DrisNarrowBandABC.lean](Strategy/Proofs/DrisNarrowBandABC.lean) + [Proofs/IndexBounds.lean](Strategy/Proofs/IndexBounds.lean) + [Proofs/IndexABC.lean](Strategy/Proofs/IndexABC.lean) + [Proofs/DrisNarrowBandTight.lean](Strategy/Proofs/DrisNarrowBandTight.lean) | **Axe 5** — Couplage multi-composantes *abc*, degrés entrants de $G(N)$ & bande étroite de Dris | Élimination complète de `inDeg_m` via $\prod r^{\text{inDeg}_m(r)} \mid d$ (`IndexABC`), bande étroite de Dris serrée (`p % 16 = 1`, `8 ≤ e`, `13^16 ≤ d`, `10^53 < n`, `2 rad(n)^48 < 25 n^25`, seuil `K(2/11) > 28 561`, `Baker` $n < 10^{252}(\max C\,1)^{54}$, fermeture en 5 régimes sous `OchemRao` / seuils *abc* / `GoalNoOddPerfectBelow (10 ^ 17)`) | 🔬 Fermeture inconditionnelle du **Verrou A** (`GoalAlphaOneDrisNarrowBandImpossible`, déjà fini sous *abc* et fermé sous `OchemRao` + seuil *abc*) |
| [Reductions.lean](Strategy/Reductions.lean) + [Proofs/AssemblyStatus.lean](Strategy/Proofs/AssemblyStatus.lean) + [Proofs/ResidualLocksTight.lean](Strategy/Proofs/ResidualLocksTight.lean) + [Proofs/AssemblyStatusV2.lean](Strategy/Proofs/AssemblyStatusV2.lean) + [Proofs/AssemblyStatusV3.lean](Strategy/Proofs/AssemblyStatusV3.lean) + [Proofs/AssemblyStatusV4.lean](Strategy/Proofs/AssemblyStatusV4.lean) + [Proofs/AssemblyStatusV5.lean](Strategy/Proofs/AssemblyStatusV5.lean) + **[Proofs/AssemblyStatusV6.lean](Strategy/Proofs/AssemblyStatusV6.lean)** | **Synthèse logique (0 `sorry`, anti-`IMP-12`)** | Synthèse maîtresse **v6** (`AssemblyStatusV6.lean`, `8` thms publics) consolidant les **52 modules** : **Volet 0** (`(radical n)^8 < n^5`, Hagis–McDaniel cubique complet) ; **Volet A** (`EffectiveABC` / `NTermABC` / `Baker`, **0 `Poly = 0`**, 6 verrous resserrés par Candidat A sans hausser `B` + `IsLockCOmegaThreeCapturedV3`) ; **Volet B** (**5 verrous résiduels sous `JointRadicalBoundStmt` SEUL**, `hResB_alpha5_J` 100 % éliminé, `K_p < |S_p|`, plafond **`e₀ ≤ 2`** + courbe plane `Fin 2`) ; finitude globale `CapturedV6` | 🔬 Fermeture des 5 verrous résiduels Volet B / 6 verrous Volet A (`PerfectNumber.no_odd_perfect` reste ouvert) |
| [Proofs/LogBounds.lean](Strategy/Proofs/LogBounds.lean) + [Proofs/LockCJointRadical.lean](Strategy/Proofs/LockCJointRadical.lean) + [Proofs/PadicLogarithms.lean](Strategy/Proofs/PadicLogarithms.lean) + [Proofs/CyclotomicValuations.lean](Strategy/Proofs/CyclotomicValuations.lean) + [Proofs/EisensteinDescent.lean](Strategy/Proofs/EisensteinDescent.lean) + [Proofs/LockBAlphaFiveAndPadicTight.lean](Strategy/Proofs/LockBAlphaFiveAndPadicTight.lean) + [Proofs/LockCOmegaGeThreeTight.lean](Strategy/Proofs/LockCOmegaGeThreeTight.lean) + [Proofs/LockCJointRadicalTight.lean](Strategy/Proofs/LockCJointRadicalTight.lean) + **[Proofs/LockCJointRadicalV2.lean](Strategy/Proofs/LockCJointRadicalV2.lean)** + **[Proofs/LockCEoThreeFourTight.lean](Strategy/Proofs/LockCEoThreeFourTight.lean)** + **[Proofs/LockBAlphaFiveJointRadical.lean](Strategy/Proofs/LockBAlphaFiveJointRadical.lean)** + **[Proofs/LockCEoGeThreeComplete.lean](Strategy/Proofs/LockCEoGeThreeComplete.lean)** | **Outillage RH / *abc* (`P1–P2`) & Percées Verrous B/C (`Lots 1–3`, `T13b`, `T14a`)** | `HasLogBound`, **`Padic.log` LTE dual**, descente $\mathbb{Z}[\omega]$, **T12 + T13b Volet A** (`IsLockCOmegaThreeCapturedV3`, `e₀ = 3, g_unram = 1`, `e₀ = 4`, `M₄₈₀`), **Candidat A complet** (`v_p ≤ 2, 3 ≤ |S_p| ≤ 5`), **`JRB → EffectiveABC`**, **3A–3D** (`100 %` de `5 ≤ α ∧ ω(d) ≤ K_d` et **`100 %` de `hResB_alpha5_J`** [6 → 5 verrous] sous `hJ` seul), **3C / `drop_q0` (`Fin 2`)**, **3E+** (**`100 %` de `3 ≤ e₀`** sous `hJ` seul → plafond **`e₀ ≤ 2`** + coupes `e₀ = 2`), obstruction boîte noire `Poly = 0` | 🔬 `T15a` (`e₀ = 2 → e₀ = 1`), hypersurface $P = 0$, mur de Pell $e_0 \in \{1, 2\}$ et régime $\omega(d), |S_p| \to \infty$ |

---

## 3. Corrections & découvertes issues des audits formels (`IMP-07`, `IMP-08`, `IMP-12`, `IMP-13`, `IMP-14`)

1. **`IMP-07` — Attribution sur `GoalGRHBoundedEvenExponentsImpossible 2`** : l'impossibilité d'un mélange arbitraire d'exposants pairs dans $\{2, 4\}$ est un **problème ouvert** (même sous $3 \nmid n$, ping-pong $\{\Phi_3, \Phi_5\}$). Les vrais théorèmes démontrables (**Kanold 1941**, **McDaniel 1970**, **Brauer 1943 complet**) sont prouvés dans [SteuerwaldExtended.lean](Strategy/Proofs/SteuerwaldExtended.lean) et [EvenExponentsObstructions.lean](Strategy/Proofs/EvenExponentsObstructions.lean).
2. **`IMP-08` — Sens réel du théorème de Luca–Pomerance (2010)** : `Assumptions.LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) inverse la majoration réelle $\operatorname{rad}(n) < 2 n^{17/26}$. La vraie majoration et Klurman (2016) sont prouvés dans [LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean) ; R4 et R6 de [Reductions.lean](Strategy/Reductions.lean) ne sont plus utilisés.
3. **`IMP-12` — Fidélité sémantique des réductions** : `∀ B, GoalNoOddPerfectBelowStmt B` en hypothèse équivaut tautologiquement à `OddPerfectTarget`, et `∃ B, GoalNoOddPerfectBelowStmt B → ... → OddPerfectTarget` est classiquement vacueux. Toutes les réductions de `SmallEulerPowerBounds`, `AssemblyStatus`, `ResidualLocksTight`, `LockBFactorization`, `LockCAlphaOneStrata` et `AssemblyStatusV2` fixent une unique borne explicite `B` ou concluent directement `(∃ B, ∀ n, ... → n < B) ∧ {...}.Finite`.
4. **`IMP-13` — Contre-exemples sur la 3-factorisation $\alpha = 5$** : `p = 313` ($313^2 + 313 + 1 = 3 \cdot 181^2$) et `p = 5` ont réfuté `21 ≤ sA` et `P.s = s₀ s₁ s₂` ; les vraies bornes exactes (`13 ≤ s₁`, `3 ≤ s₂`, `39 ≤ s₁ s₂`, `7 ≤ sB`, `39 ≤ P.s`, `2 ≤ ω(P.s)`, `91 ≤ P.s` si $p \equiv 2 \pmod 3$) sont prouvées dans [LockBFactorization.lean](Strategy/Proofs/LockBFactorization.lean).
5. **`IMP-14` — Limites noyau Lean `v4.37.0`** : `decide` sur grands premiers / récursions profondes atteint `maxRecDepth` ; contourné par `norm_num` par paquets, `powModB`, `fuel : Nat` et tranches `≤ 180` ([OmegaSixAndLowerBound.lean](Strategy/Proofs/OmegaSixAndLowerBound.lean)).

---

## 4. Plan maître actualisé (Phases A → E) et front de recherche ouvert

```mermaid
flowchart TD
    ASSUMP["Assumptions [9/19 OK]\nEuler, Touchard, Sylvester (105 & omega>=5),\nAcquaah-Konyagin, Nielsen, Dickson,\nSilverman, Hornfeck-Wirsing prouves"]

    R1["Run #1 [OK - 11 modules]\nSocle canonique, Ljunggren, Klurman/Luca-Pomerance,\nKanold/McDaniel, Chen-Chen, DrisNarrowBandABC"]

    R2["Run #2 [OK - +7 modules]\nIndexABC, Grun 1952, Sylvester 3 nmid N => omega>=8,\nBelow 48.88G, Baker->EffectiveABC->ABC,\nFinitude rad(d)<=R, sB<=S, sA<=S"]

    R3["Run #3 [OK - +6 modules -> 24 modules]\nZelinsky P_k, Roberts, Brauer 1943 COMPLET,\n15*rad(m)<=m, 2*omega+3<=Omega, Kuhnel 5 nmid n => omega>=6,\nBelow 1.95e13, LockB 3-fact., LockC omega(d)=2 & g=1,\nAssemblyStatusV2 (7599 jobs, 0 sorry)"]

    R46["Runs #4-#6 + v4 [OK - +12 modules -> 36 modules]\nKuhnel omega(n) >= 6 COMPLET, Below 10^17,\nrad(n)^62 < n^39 (incond.), LockBTightBounds,\nLockCStrataTight, LockCOmegaTwoComplete (100% omega(d)=2 sous abc),\nLockCOmegaGeThreeDeep, AssemblyStatusV4 (6 verrous, 7625 jobs, 0 sorry)"]

    NEXT["Chantiers P1-P2 + Lots 1-4 -> v5 [OK - +9 modules -> 45 modules]\nPadic.log LTE dual, Eisenstein, alpha=5 paires s1*s2 & s0*s2,\nT12 complet (LockCOmegaGeThreeTight), JRB 3A-3C (LockCJointRadicalTight),\nAssemblyStatusV5 (Volets A & B, 7803 jobs, 0 sorry)"]

    V6["Sprints 19-25 + T14a/T14b -> v6 [OK - +7 modules -> 52 modules]\nHagis-McDaniel cubique complet, rad(n)^8 < n^5 (incond.),\nT13b (LockCJointRadicalV2 + LockCEoThreeFourTight, CapturedV3),\nT14a (Percees 3D & 3E+, Candidat A), AssemblyStatusV6 (7817 jobs, 0 sorry)"]

    V11["Sprints 26-51 + T29a/V11 -> v11 [OK - +26 modules -> 78 modules]\nVolet B : 100% omega(d)<=K_d clos (T15a+T17+T21, 0 Poly_plane)\nVolet A : 100% p%3=2 (alpha>=9), 100% omega(d)=3 & e0 in {1,4} (T26-T29a)\nIncond. : 2621440*rad^8<n^5, H2a->31/50, 16 exp. Kanold (7869 jobs, 0 sorry)"]

    PE["Phase E [Ouvert - 6 verrous Volet A / 5 verrous Volet B]\nVolet B (JRB seul) : 100% omega(d)<=K_d clos, K_d < omega(d) sur 5/5\nVolet A (abc seul) : omega(d)=3, q0=q_max -> e0=2 (g=1) / {2,3} (g>1)\nMurs : omega(d),|S_p| -> inf ; Poly = 0 ; T29b-1/2 ; T24a/b\n-> PerfectNumber.no_odd_perfect"]

    ASSUMP --> R1
    R1 --> R2
    R2 --> R3
    R3 --> R46
    R46 --> NEXT
    NEXT --> V6
    V6 --> V11
    V11 --> PE
```

### État précis des verrous résiduels v11 ([AssemblyStatusV11.lean](Strategy/Proofs/AssemblyStatusV11.lean))

1. **Verrou B résiduel ($\alpha \ge 5$, grand facteur d'Euler $m < p^\alpha$, 3 sous-verrous en Volet A → 2 en Volet B)** :
   - **Volet A (`EffectiveABC` seul, 0 `Poly = 0`, coût nul sur `hR_v10` et `B`)** : `ResLockBNot3V11` (**`P.p % 3 = 1` forcé**, `3 ≤ |S_p|`, dominance `S_1^s`), `ResLockBAlpha5V11` (`W ≤ 24`, `v_p ≤ 2`, `3 ≤ |S_p| ≤ 5`, `v_p = 2 → e ≤ 2`), `ResLockBAlphaGe17V11` (**`P.p % 3 = 1` forcé**, `4 ≤ |S_p|`) ;
   - **Volet B (`JointRadicalBoundStmt` SEUL, `0 Poly_plane`)** : **`hResB_alpha5_J` est 100 % ÉLIMINÉ** ; les 2 sous-verrous restants exigent **`K_d < omega P.index ∧ K_p < (eulerPreimages P).card`**.
2. **Verrou C résiduel ($p^\alpha < m$, petit facteur d'Euler, 3 sous-verrous — `ω(d) = 2`, `ω(d) = 3 ∧ e₀ = 1`, et `ω(d) = 3 ∧ e₀ = 4` sont 100 % fermés !)** :
   - **Volet A (`EffectiveABC` seul, `0 Poly = 0`, coût nul sur `hR_v10` et `B`)** : `ResLockCAlphaGe5V11`, `ResLockCOmegaGe3G1V11` (**`e₀ = 1 → 4 ≤ ω(d)`**, **`ω(d) = 3 → 2 ≤ e₀ ∧ e₀ ≠ 4`**, **`ω(d) = 3 ∧ q₀ = q_max → e₀ = 2` unique**) & `ResLockCOmegaGe3GGt1V11` (**`e₀ = 1 → 4 ≤ ω(d)`**, **`ω(d) = 3 → 2 ≤ e₀ ∧ e₀ ≠ 4 ∧ g ≠ 3`**, **`ω(d) = 3 ∧ q₀ = q_max → e₀ ∈ {2, 3}`**) ;
   - **Volet B (`JointRadicalBoundStmt` SEUL, `0 Poly_plane`)** : **100 % de `ω(d) ≤ K_d` est éliminé** (`T21`) ; les 3 sous-verrous C exigent tous **`K_d < omega P.index`** (`4 ≤ ω(d)`).

---

## 5. Discipline anti-*spoof* et règles d'intégrité

Toute future proposition censée faire progresser un verrou de Niveau 2 doit passer les **filtres anti-*spoof*** formalisés dans les modules `RadicalAndSpoof`, `LucaPomeranceUpper`, `RadicalRegimeTight`, `RadicalRegimeTightV2`, `EvenExponentsTight`, `MultiComponentABC`, `DrisNarrowBandABC`, `IndexABC`, `GrunAndMinFac`, `DrisNarrowBandTight`, `AlphaGeFiveStructure`, `SmallEulerPowerBounds`, `AssemblyStatus`, `ResidualLocksTight`, `ZelinskyAndRoberts`, `LockBFactorization`, `LockBTightBounds`, `LockCAlphaOneStrata`, `LockCStrataTight`, `LockCOmegaTwoDeep`, `LockCOmegaGeThreeDeep`, `LockCOmegaTwoComplete`, `EvenExponentsObstructions`, `OmegaSixAndLowerBound`, `OmegaSixComplete`, `OmegaSixLowerBoundTight`, `AssemblyStatusV2`, `AssemblyStatusV3`, `AssemblyStatusV4`, `LockCJointRadical`, `LockBAlphaFiveAndPadicTight`, `LockCOmegaGeThreeTight`, `LockCJointRadicalTight`, `AssemblyStatusV5`, `LockCJointRadicalV2`, `LockCEoThreeFourTight`, `LockBAlphaFiveJointRadical`, `LockCEoGeThreeComplete` et `AssemblyStatusV6`.

Chaque conversion en Lean 4 respecte impérativement les invariants de `AGENTS.md` : système `module` de Lean `v4.37.0`, zéro `sorry`, zéro `axiom` custom, zéro avertissement, compilation complète `lake build` et audit `#print axioms`.
