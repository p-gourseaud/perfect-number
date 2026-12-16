# Stratégie d'attaque pour `OddPerfect` (`./strategy/`)

Cette bibliothèque Lake (`Strategy`, configurée via `srcDir = "strategy"` dans [lakefile.toml](../lakefile.toml)) formalise un **plan d'attaque structuré en théorèmes intermédiaires et en 5 phases** pour traiter l'inexistence des nombres parfaits impairs ([OddPerfect.lean](../PerfectNumber/OddPerfect.lean) : `∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) à partir de `./assumptions/` ([OddPerfect.lean](../assumptions/Assumptions/OddPerfect.lean), [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean)).

- **Zéro `sorry`, zéro `axiom` global** : chaque jalon intermédiaire est encodé comme une proposition transparente (`abbrev Goal...Stmt : Prop`) et une typeclass (`class Goal... : Prop`), exactement sur le modèle de `./assumptions/`.
- **Réductions logiques machine-vérifiées** : [Strategy/Reductions.lean](Strategy/Reductions.lean) **démontre intégralement en Lean 4** que l'assemblage de l'une quelconque des voies complètes entraîne formellement `OddPerfectTarget`.

**Légende des statuts dans cette feuille de route :**
- **✅ Prouvé en Lean** : compilé, 0 `sorry`, `#print axioms` limité à `[propext, Classical.choice, Quot.sound]`.
- **🔧 Niveau 1 (démontrable)** : résultat classique ou réduction nouvelle accessible en Lean 4, prêt à convertir.
- **🔬 Niveau 2 (verrou de recherche ouverte)** : frontière mathématique ouverte dont la résolution clôturerait (ou presque) la conjecture des nombres parfaits impairs.

---

## 1. Colonne vertébrale : paramétrisation canonique $(p, \alpha, s, u, v)$

À partir du théorème d'Euler déjà prouvé ([Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean) : $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$), l'équation $\sigma(p^\alpha)\sigma(m^2) = 2 p^\alpha m^2$ force :

$$
d := \gcd(m^2, \sigma(m^2)) = \frac{\sigma(m^2)}{p^\alpha}, \qquad
m^2 = d \cdot \frac{\sigma(p^\alpha)}{2}.
$$

Comme $d \cdot \frac{\sigma(p^\alpha)}{2} = m^2$ est un carré parfait, $d$ et $\frac{\sigma(p^\alpha)}{2}$ partagent exactement la même partie sans facteur carré $s$ (`Squarefree s`) :

$$
d = s u^2, \qquad \frac{\sigma(p^\alpha)}{2} = s v^2, \qquad m = s u v, \qquad \sigma(m^2) = p^\alpha s u^2.
$$

On obtient ainsi le **triplet *abc* exact** sur la composante d'Euler ([CanonicalForm.lean](Strategy/CanonicalForm.lean)) :

$$
1 + 2(p - 1) s v^2 = p^{\alpha + 1}, \qquad \gcd\bigl(1,\ 2(p - 1) s v^2\bigr) = 1.
$$

---

## 2. État actuel : Phase A, Étape B2 & Étapes C1–C2 accomplies ✅

### A. Hypothèses déjà déchargées dans `./assumptions/Assumptions/Proofs/`

| Théorème | Fichier | Énoncé prouvé (`instance`) |
| :--- | :--- | :--- |
| Forme d'Euler (1747 / 1849) | [Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean) | `AssumeEulerOddPerfect` : $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p,m) = 1$ |
| Touchard–Holdener (1953 / 2002) | [Touchard.lean](../assumptions/Assumptions/Proofs/Touchard.lean) | `AssumeTouchardCongruence` : $N \equiv 1 \pmod{12} \lor N \equiv 9 \pmod{36}$ |
| Sylvester (1888) | [Sylvester.lean](../assumptions/Assumptions/Proofs/Sylvester.lean) | `AssumeSylvesterNotDvd105` : $105 \nmid N$ |
| Acquaah–Konyagin (2012) | [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean) | `AssumeAcquaahKonyaginUpperBound` : $P_1(N)^3 < 3 N$ (et plus fortement $r^3 < 3N$ pour tout premier $r \mid N$, avec $r^4 < N$ pour $r \neq p$) |

### B. Modules de `./strategy/` et bilan des Axes 1 à 5

| Module | Axe mathématique | Jalons **✅ Prouvés** dans [Proofs.lean](Strategy/Proofs.lean) | Verrous **🔧 / 🔬** restants | Dépendances `Assumptions` |
| :--- | :--- | :--- | :--- | :--- |
| [CanonicalForm.lean](Strategy/CanonicalForm.lean) | Socle $(p, \alpha, s, u, v)$ | `GoalCanonicalDecomposition`, `GoalEulerABCEquation`, `GoalEulerPowerNeSquareRoot` ([Proofs/CanonicalForm.lean](Strategy/Proofs/CanonicalForm.lean)) | — | `AssumeEulerOddPerfect` *(✅)* |
| [EulerExponentTrack.lean](Strategy/EulerExponentTrack.lean) | **Axe 1** — Exposant d'Euler ($\alpha = 1$ vs $\alpha \ge 5$) & *abc* | `GoalABCBoundOnEulerEquation`, `GoalABCLowerBoundOnSForAlphaGeFive`, `abc_lower_bound_on_s_pow_seven` ($p^{5\alpha-16} < 16384 K(1/6)^{12} s^7$), `squarefree_one_two_squares`, `squarefree_one_alpha_mod_16` ($17 \le \alpha$, $p \equiv 1 \pmod 8$), `squarefree_one_effective_abc_bound` ($p^{69} < 16384 K(1/6)^{12}$) ([Proofs/EulerExponent.lean](Strategy/Proofs/EulerExponent.lean)) | 🔧 `GoalNoOddPerfectAlphaGeFiveSquarefreeOne` *(Nagell–Ljunggren $\alpha \ge 17$)* ; 🔬 `GoalNoOddPerfectAlphaGeFive` *(Verrou B)*, `GoalNoOddPerfectAlphaOne` *(Verrou A)* | `AssumeEffectiveABC` |
| [DrisAndIndexTrack.lean](Strategy/DrisAndIndexTrack.lean) | **Axe 2** — Conjecture de Dris ($p^\alpha < m$) & indice $d = su^2$ | `GoalLargeEulerPowerForcesSmallU` ($u < 2v$), `GoalEulerPrimeCubeBound`, `euler_prime_cube_bound_unconditional` *(inconditionnel)*, `dris_abundancy_inequality` ($I(p^\alpha) < I(m)$), `dris_two_thirds_equivalences` ($3p^\alpha < 2m^2 \iff d \neq 1 \iff p^\alpha < m^2$), `dris_two_thirds_of_alpha_eq_one`, `dris_two_thirds_of_no_sf_one`, `index_one_forces_square_sigma_component` ($\sigma(q^{2e}) = p^{2t}$, $e \ge 2$), `alpha_one_euler_prime_sq_lt_three_m_sq` & `alpha_one_euler_prime_sq_lt_three_m_sq_unconditional` ($p^2 < 3m^2$) ([Proofs/DrisAndIndex.lean](Strategy/Proofs/DrisAndIndex.lean)) | 🔧 `GoalDrisTwoThirdsBound` *(réduit exactement à $d \neq 1$ / Nagell–Ljunggren)* ; 🔬 `GoalNoOddPerfectLargeEulerPower` *(Dris)*, `GoalNoOddPerfectSmallEulerPower` *(Verrou C)* | `AssumeAcquaahKonyaginUpperBound` *(✅)* |
| [CyclotomicAndGraphTrack.lean](Strategy/CyclotomicAndGraphTrack.lean) | **Axe 3** — Cyclotomie $\Phi_d(q)$, Bang–Zsigmondy, graphe $G(N)$ & GRH | `GoalCyclotomicSigmaFactorization`, `GoalGraphClosure`, `GoalZsigmondyPrimitiveDivisor`, `cyclotomic_prime_dvd_intrinsic_or_mod_eq_one`, `cyclotomic_graph_edge_of_dvd_succ`, `primeFactorGraph_no_self_loop_and_no_sink`, `primeFactorGraph_has_directed_cycle`, `no_odd_perfect_squarefree_m` *(Steuerwald 1937)*, `GoalGRHBoundedEvenExponentsImpossible 0` & `1` ([Proofs/CyclotomicAndGraph.lean](Strategy/Proofs/CyclotomicAndGraph.lean)) | 🔧 `GoalGRHBoundedEvenExponentsImpossible 2` *(McDaniel 1970)* ; 🔬 `GoalGRHBoundedEvenExponentsImpossible E` pour $E$ arbitraire | `AssumeGeneralizedRiemannHypothesis`, `AssumeOchemRaoLowerBound`, `AssumeNielsenOmegaGeTen` |
| [RadicalAndSpoofTrack.lean](Strategy/RadicalAndSpoofTrack.lean) | **Axe 4** — Radical $\operatorname{rad}(N)$, fenêtres globales & anti-*spoof* | `GoalNoOddPerfectBelow 3185325`, `omega_and_radical_eq_of_params`, `radical_bounds_of_steuerwald` ($3\operatorname{rad}(m) \le m$), `abundancy_radical_totient_bound` ($2\varphi(\operatorname{rad}(n)) < \operatorname{rad}(n)$), `seven_le_omega_of_not_three_dvd`, `four_le_omega`, `radical_cube_le_eight_mul_iff`, `luca_pomerance_forces_large_m`, `nielsen_ochem_rao_seven_le_omega` ($7 \le \omega(n)$), `spoof_radical_lt_formal_of_not_squarefree_base`, `descartesSpoof_true_radical_eq_and_not_perfect` ([Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean)) | 🔬 `GoalGlobalRadicalUpperBound` *(Verrou D — seuil $p^3 m \le 8 p^\alpha k_m^3$)*, `GoalGlobalOmegaUpperBound 9` | `AssumeLucaPomeranceRadical`, `AssumeNielsenOmegaGeTen`, `AssumeNielsenUpperBound`, `AssumeOchemRaoLowerBound` |
| [MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) | **Axe 5** — Couplage multi-composantes *abc*, degrés entrants de $G(N)$ & anti-*spoof* | `GoalPerComponentABCBound`, `GoalIndexOneEffectiveQBound` ($q^{10e_q - 16} < 128 K(1/6)^{12}$), `GoalGraphInDegreeRadicalIdentity`, `GoalGlobalMultiComponentABCBound`, `GoalAlphaOneUniqueEulerGenerator`, `descartesSpoof_violates_unique_generator`, `GoalAlphaOneDrisWindow` & `alpha_one_dris_window_unconditional` ($v < u$, $4sv^2 \le 3su^2 + 3$, $2p < 3d + 2$) ([Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean)) | 🔬 `GoalBoundedInDegreeOverlap` *(Front D1)*, `GoalAlphaOneDrisNarrowBandImpossible` *(Front D2)* | `AssumeEffectiveABC`, `AssumeGeneralizedRiemannHypothesis`, `AssumeAcquaahKonyaginUpperBound` *(✅)* |
| [Reductions.lean](Strategy/Reductions.lean) | **Synthèse logique (0 `sorry`)** | `no_odd_perfect_of_alpha_dichotomy`, `no_odd_perfect_of_dris_dichotomy`, `no_odd_perfect_of_omega_le_nine`, `no_odd_perfect_of_radical_contradiction`, `no_odd_perfect_below_10_pow_1500`, `no_odd_perfect_alpha_one_of_dris_and_narrow_band`, `no_odd_perfect_of_multicomponent_abc_overlap` | — | Toutes ci-dessus |

---

## 3. Le nouvel Axe 5 : `MultiComponentABCTrack` (Couplage multi-composantes & invariants anti-*spoof*)

### Pourquoi un Axe 5 est nécessaire

Chacun des 4 premiers axes s'arrête sur une **limitation locale** :
- **Axe 1** n'applique *abc* qu'à la **seule composante d'Euler** $1 + 2(p-1)sv^2 = p^{\alpha+1}$ : inopérant pour $\alpha = 1$ (où $\sigma(p) = p+1 = 2sv^2$) et aveugle à la taille de $s$ pour $\alpha \ge 5$.
- **Axe 2** compare $p^\alpha$ et $m$ sans contrôler globalement les composantes primaires $q^{2e_q}$ de $m^2$.
- **Axe 3** exploite la fermeture du graphe $G(N)$ mais n'injecte pas le budget global du radical $\operatorname{rad}(N)$.
- **Axe 4** caractérise $\operatorname{rad}(N)^3 \le 8N \iff p^3 m \le 8 p^\alpha (m / \operatorname{rad}(m))^3$ sans encore injecter *abc* sur chaque composante $q^{2e_q} \parallel m^2$.

L'**Axe 5** ([MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) et [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean)) est conçu pour **coupler simultanément toutes les composantes primaires de $N$** et exploiter des invariants qui **séparent réellement les vrais nombres parfaits des *spoofs***.

---

### Volet 5.1 — Système *abc* multi-composantes & degrés entrants dans $G(N)$

Pour **tout** facteur premier $q \in P.m.\text{primeFactors}$ d'exposant $e_q := P.m.\text{factorization } q \ge 1$, on dispose du triplet *abc* copremier exact :

$$
1 + (q - 1)\,\sigma(q^{2 e_q}) = q^{2 e_q + 1}, \qquad \gcd\bigl(1,\ (q - 1)\,\sigma(q^{2 e_q})\bigr) = 1.
$$

Or $\sigma(q^{2 e_q})$ est **impair** et premier à $q$. Par fermeture du graphe $G(N)$ (**Axe 3** `graph_closure`), tout facteur premier de $\sigma(q^{2 e_q})$ appartient à $N.\text{primeFactors} \setminus \{q\}$, d'où :

$$
\operatorname{rad}\bigl(\sigma(q^{2 e_q})\bigr) \ \Big|\ \frac{\operatorname{rad}(N)}{q}, \qquad
\operatorname{rad}\Bigl((q - 1)\,\sigma(q^{2 e_q})\,q^{2 e_q + 1}\Bigr) \le (q - 1)\,\operatorname{rad}(N).
$$

**Théorèmes intermédiaires du Volet 5.1 :**

1. **`GoalPerComponentABCBoundStmt K`** (**✅ Prouvé en Lean** — `per_component_abc_bound` dans [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean)) :
   Pour tout $q \in P.m.\text{primeFactors}$ et tout $\varepsilon > 0$ :
   $$
   q^{2 e_q + 1} < K(\varepsilon) \cdot \Bigl(q\,(q - 1)\,\operatorname{rad}\bigl(\sigma(q^{2 e_q})\bigr)\Bigr)^{1 + \varepsilon}
   \le K(\varepsilon) \cdot \bigl((q - 1)\,\operatorname{rad}(N)\bigr)^{1 + \varepsilon}.
   $$
2. **`GoalIndexOneEffectiveQBoundStmt K`** (**✅ Prouvé en Lean** — `index_one_effective_q_bound` dans [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean)) :
   Lorsque $d = 1$, le théorème `index_one_forces_square_sigma_component` (Axe 2) fournit un premier impair $q \mid m$ avec $e_q \ge 2$ et $\sigma(q^{2 e_q}) = p^{2t}$ ($t \ge 1$). Comme $\operatorname{rad}((q-1) p^{2t} q^{2e_q+1}) < q^2 p$ et $p^2 \le \sigma(q^{2e_q}) < 2 q^{2e_q}$, l'application d'*abc* à $\varepsilon = 1/6$ donne :
   $$
   q^{10 e_q - 16} < 128 \cdot K(1/6)^{12}
   \quad\Longrightarrow\quad
   q^4 < 128 \cdot K(1/6)^{12}.
   $$
   Couplé à `squarefree_one_effective_abc_bound` ($p^{69} < 16384 K(1/6)^{12}$), le cas $d = 1$ possède ainsi une **borne effective explicite à la fois sur $p$ et sur $q$** !
3. **`GoalGraphInDegreeRadicalIdentityStmt`** (**✅ Prouvé en Lean** — `graph_indegree_radical_identity`, inconditionnel) :
   En notant $\operatorname{inDeg}_m(r) := \bigl|\{q \in P.m.\text{primeFactors} \mid r \mid \sigma(q^{2 e_q})\}\bigr|$ (`primeFactorInDegreeFromM P r`) le degré entrant de $r$ dans $G(N)$ issu de $m$, on a l'identité exacte :
   $$
   \prod_{q \in P.m.\text{primeFactors}} \operatorname{rad}\bigl(\sigma(q^{2 e_q})\bigr)
   = \prod_{r \in N.\text{primeFactors}} r^{\,\operatorname{inDeg}_m(r)}.
   $$
4. **`GoalGlobalMultiComponentABCBoundStmt K`** (**✅ Prouvé en Lean** — `global_multicomponent_abc_bound` sous `EffectiveABCConjectureStmt K`) :
   En multipliant la borne (1) sur tous les $q \in P.m.\text{primeFactors}$ :
   $$
   m^2 \cdot \operatorname{rad}(m) < K(\varepsilon)^{\omega(m)} \cdot
   \left(\operatorname{rad}(m)\,\varphi(\operatorname{rad}(m)) \prod_{r \in N.\text{primeFactors}} r^{\,\operatorname{inDeg}_m(r)}\right)^{1 + \varepsilon}.
   $$
5. **`GoalBoundedInDegreeOverlapStmt K`** (**🔬 Niveau 2 — front de recherche avec GRH / Chebotarev**) :
   Contrôler le terme de chevauchement $\prod_r r^{\operatorname{inDeg}_m(r)}$ (en lien avec les degrés entrants dans $G(N)$) afin de contraindre $m / \operatorname{rad}(m)$ ou de déclencher la contradiction de Verrou D ($\operatorname{rad}(N)^3 \le 8N$, câblée via `no_odd_perfect_of_multicomponent_abc_overlap` dans [Reductions.lean](Strategy/Reductions.lean)).

---

### Volet 5.2 — Invariants anti-*spoof* fins sur $\alpha = 1$ (attaque du Verrou A et de Dris)

Le *spoof* de Descartes ($3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$) vit exactement dans le régime $\alpha = 1$. Les trois résultats suivants exploitent la **primalité effective de $p$** pour casser cette symétrie :

1. **`GoalAlphaOneUniqueEulerGeneratorStmt`** (**✅ Prouvé en Lean** — `alpha_one_unique_euler_generator`, inconditionnel) :
   Si $P.\alpha = 1$, comme $\sigma(m^2) = p \cdot d$ avec $p$ premier et $p \nmid d$, il existe un **unique** facteur premier $q_* \in P.m.\text{primeFactors}$ tel que :
   $$
   p \parallel \sigma(q_*^{2 e_{q_*}}), \qquad
   2 p < 3 q_*^{2 e_{q_*}}, \qquad
   \forall q \in P.m.\text{primeFactors} \setminus \{q_*\},\ \sigma(q^{2 e_q}) \mid d.
   $$
   De plus, il existe un diviseur $c_* \mid (2 e_{q_*} + 1)$ ($c_* \ge 3$) tel que $p \mid \Phi_{c_*}(q_*)$, donc soit $p \equiv 1 \pmod{c_*}$, soit $p = P^+(c_*)$.
   - **Test anti-*spoof* vérifié en Lean (`descartesSpoof_violates_unique_generator`)** : dans `descartesSpoof`, la base formelle $22021 = 19^2 \cdot 61$ se répartit sur **trois** composantes ($\sigma(7^2) = 3 \cdot 19$, $\sigma(11^2) = 7 \cdot 19$, $\sigma(13^2) = 3 \cdot 61$) et ne provient d'aucun générateur unique !
2. **`GoalAlphaOneDrisWindowStmt`** (**✅ Prouvé en Lean — inconditionnel** via `alpha_one_dris_window_unconditional` grâce à [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean)) :
   Lorsque $P.\alpha = 1$, de `alpha_one_euler_prime_sq_lt_three_m_sq` ($p^2 < 3 m^2$), $p = 2 s v^2 - 1$, $m = s u v$ et `no_odd_perfect_below_3185325` (Axe 4), on déduit :
   $$
   v < u, \qquad 4 s v^2 \le 3 s u^2 + 3, \qquad 2 p < 3 d + 2.
   $$
   La conjecture de Dris pour $\alpha = 1$ ($p < m \iff 2 v \le u$) se réduit ainsi exactement à l'élimination de l'étroite fenêtre $\frac{2}{\sqrt{3}} v \le u < 2 v$ (câblée via `no_odd_perfect_alpha_one_of_dris_and_narrow_band` dans [Reductions.lean](Strategy/Reductions.lean)) !
3. **`GoalAlphaOneDrisNarrowBandImpossibleStmt`** (**🔬 Niveau 2 — front de recherche**) :
   Éliminer la fenêtre $4 s v^2 \le 3 s u^2 + 3$ et $u < 2 v$ (qui implique $p = 2 s v^2 - 1 > m = s u v$ et donc $q_*^{2 e_{q_*}} > \frac{2}{3} p > \frac{2}{3} m$), via couplage entre $q_*$, le triplet *abc* $1 + (q_* - 1)\sigma(q_*^{2e_{q_*}}) = q_*^{2e_{q_*}+1}$ et la descente diophantienne / formes linéaires en logarithmes.

---

## 4. Plan maître en 5 phases (Phases A → E)

```mermaid
flowchart TD
    ASSUMP["Assumptions\n(Euler, Touchard, 105 nmid N, Acquaah-Konyagin prouves ;\nabc effectif, GRH, Nielsen, Ochem-Rao, Luca-Pomerance)"]

    PA["Phase A [OK]\nSocle canonique + Axes 1-4 Niveau 1\n+ Reductions.lean (0 sorry)"]

    PB1["B1: Sylvester omega >= 5"]
    PB2["B2 [OK]: Acquaah-Konyagin P1^3 < 3N"]
    PB3["B3: Dickson & Nielsen N < 2^(4^omega)"]
    PB4["B4: Luca-Pomerance 8N < rad(N)^3"]

    PC1["C1 [OK]: Axe 5.1\nabc multi-composantes + inDeg_m(r)\n+ borne q^4 sur d = 1"]
    PC2["C2 [OK]: Axe 5.2\nGenerateur unique q_* (alpha = 1)\n+ fenetre v < u (Dris)"]
    PC3["C3: Ljunggren 1943 (s = 1)\n-> ferme GoalDrisTwoThirdsBound"]
    PC4["C4: Steuerwald E = 2\n(McDaniel 1970)"]

    PD1["D1 [Recherche]: GRH/Chebotarev + Axe 5.1\n-> Verrou D (rad^3 <= 8N) ou Verrou B (alpha >= 5)"]
    PD2["D2 [Recherche]: Axe 5.2 + Baker/Frey\n-> Conjecture de Dris ou Verrou A (alpha = 1)"]

    PE["Phase E [Objectif]\nAssemblage via Reductions.lean\n-> PerfectNumber.no_odd_perfect"]

    ASSUMP --> PA
    ASSUMP --> PB1
    ASSUMP --> PB2
    ASSUMP --> PB3
    ASSUMP --> PB4

    PA --> PC1
    PA --> PC2
    PA --> PC3
    PA --> PC4

    PB2 --> PC2
    PB1 --> PC4
    PB4 --> PD1
    PB3 --> PD1

    PC1 --> PD1
    PC3 --> PD1
    PC2 --> PD2
    PC4 --> PD2

    PD1 --> PE
    PD2 --> PE
```

### Détail opérationnel de chaque phase

#### Phase A — Socle & Jalons de Niveau 1 des Axes 1–4 (**✅ Accomplie**)
- 3 théorèmes prouvés et déchargés dans [Assumptions/Proofs.lean](../assumptions/Assumptions/Proofs.lean).
- 41 théorèmes prouvés dans [Strategy/Proofs.lean](Strategy/Proofs.lean) (`CanonicalForm`, `EulerExponent`, `DrisAndIndex`, `CyclotomicAndGraph`, `RadicalAndSpoof`) + 5 réductions dans [Strategy/Reductions.lean](Strategy/Reductions.lean).

#### Phase B — Consolidation inconditionnelle de `./assumptions/Assumptions/Proofs/` (**B2 ✅ / B1, B3, B4 🔧**)
Objectif : décharger les 5 hypothèses classiques de la littérature dont la preuve est élémentaire ou modérément analytique (sans arbre de calcul massif), afin de rendre un maximum de nos théorèmes d'Axes 1–5 **inconditionnels** :
- **Étape B1 (`SylvesterOmegaGeFive`)** : étendre `four_le_omega` (Axe 4) à `5 ≤ omega n` en éliminant les quadruplets admissibles avec $3 \mid n$, $105 \nmid n$ via `cyclotomic_graph_edge_of_dvd_succ` (Axe 3).
- **Étape B2 (`AcquaahKonyaginUpperBound`, ✅ Prouvé en Lean)** : [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean) démontre $r^4 < N$ pour tout premier $r \neq p$, $p^2 < 3 m^2$ pour $\alpha = 1$, $r^3 < 3N$ pour tout premier $r \mid N$, et décharge `AssumeAcquaahKonyaginUpperBound`. **Effet réalisé** : corollaires inconditionnels `euler_prime_cube_bound_unconditional`, `alpha_one_euler_prime_sq_lt_three_m_sq_unconditional` (Axe 2) et `alpha_one_dris_window_unconditional` (Axe 5.2).
- **Étape B3 (`DicksonFinite` & `NielsenUpperBound`)** : formaliser la finitude de Dickson (1913) puis sa version quantitative $N < 2^{4^{\omega(N)}}$ de Nielsen (2003) via suites de fractions égyptiennes / Sylvester. **Effet immédiat** : décharge la moitié de `nielsen_ochem_rao_seven_le_omega` (Axe 4).
- **Étape B4 (`LucaPomeranceRadical`)** : formaliser la minoration $8 N < \operatorname{rad}(N)^3$ pour $N$ assez grand (Luca–Pomerance 2010), déchargeant `luca_pomerance_forces_large_m` (Axe 4).

#### Phase C — Implémentation Lean de l'Axe 5 & fermeture des derniers jalons Niveau 1 (**C1–C2 ✅ / C3–C4 🔧**)
- **Étape C1 (`MultiComponentABCTrack` — Volet 5.1, ✅ Prouvé en Lean)** : [MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) & [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) prouvent `per_component_abc_bound`, `index_one_effective_q_bound` ($q^{10e_q - 16} < 128 K(1/6)^{12}$), `graph_indegree_radical_identity` et `global_multicomponent_abc_bound`, avec réduction logique `no_odd_perfect_of_multicomponent_abc_overlap` dans [Reductions.lean](Strategy/Reductions.lean).
- **Étape C2 (`MultiComponentABCTrack` — Volet 5.2, ✅ Prouvé en Lean)** : [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) prouve `alpha_one_unique_euler_generator`, `descartesSpoof_violates_unique_generator` et `alpha_one_dris_window` ($v < u$, $4 s v^2 \le 3 s u^2 + 3$, $2p < 3d + 2$ sous Acquaah–Konyagin), avec réduction logique `no_odd_perfect_alpha_one_of_dris_and_narrow_band` dans [Reductions.lean](Strategy/Reductions.lean).
- **Étape C3 (Fermeture de $s = 1$ & de `GoalDrisTwoThirdsBound`)** : formaliser la descente de Ljunggren (1943) / Nagell–Ljunggren sur le système simultané $p^k + 1 = 2 y^2$, $\sigma(p^{k-1}) = x^2$ ($k \ge 9$, $p \equiv 1 \pmod 8$). **Effet double** : ferme `GoalNoOddPerfectAlphaGeFiveSquarefreeOne` (Axe 1) **et** décharge automatiquement `GoalDrisTwoThirdsBound` ($3 p^\alpha < 2 m^2$, Axe 2) via notre pont `dris_two_thirds_of_no_sf_one`.
- **Étape C4 (Extension de Steuerwald à $E = 2$)** : démontrer `GoalGRHBoundedEvenExponentsImpossible 2` (McDaniel 1970 : pas tous les exposants pairs dans $\{2, 4\}$), couplant congruences cyclotomiques $\Phi_3(q), \Phi_5(q)$ et fermetures de $G(N)$.

#### Phase D — Front de recherche active : attaque des verrous de Niveau 2 (**🔬 Niveau 2**)
- **Étape D1 (Verrous B & D — couplage *abc* multi-composantes + GRH)** : utiliser GRH (et bornes effectives de Chebotarev sur les ordres multiplicatifs / diviseurs cyclotomiques) pour majorer le produit de chevauchement $\prod_r r^{\operatorname{inDeg}_m(r)}$ de l'étape `C1`, afin d'obtenir une majoration globale de $\operatorname{rad}(N)^3$ (Verrou D) ou un contrôle effectif de $s$ pour $\alpha \ge 5$ (Verrou B).
- **Étape D2 (Conjecture de Dris & Verrou A — $\alpha = 1$)** : exploiter l'unicité du générateur $q_*$ et la fenêtre étroite $\frac{2}{\sqrt{3}} v \le u < 2 v$ de l'étape `C2` par des méthodes transcendantes/géométriques (formes linéaires en logarithmes de Baker, courbes elliptiques / descente de Frey–Hellegouarch) capables de distinguer une vraie puissance première $q_*^{2 e_{q_*}}$ d'un produit *spoof*.

#### Phase E — Assemblage final vers `PerfectNumber.no_odd_perfect` (**🏁 Objectif final**)
- Dès qu'une seule voie complète de [Reductions.lean](Strategy/Reductions.lean) (ou la future réduction issue de l'Axe 5) voit tous ses prérequis déchargés par `instance`, [PerfectNumber/OddPerfect.lean](../PerfectNumber/OddPerfect.lean) conclut `no_odd_perfect` sans `sorry` en invoquant directement la réduction correspondante.

---

## 5. Tableau de conversion directe vers Lean 4 (prochaines tâches)

| Étape | Fichier Lean cible | Déclarations clés à créer / prouver | Prérequis directs | Priorité |
| :--- | :--- | :--- | :--- | :--- |
| **C1** | [MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) + [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) | `GoalPerComponentABCBound`, `GoalIndexOneEffectiveQBound`, `GoalGraphInDegreeRadicalIdentity`, `GoalGlobalMultiComponentABCBound` | Axes 1–4 *(✅)*, `EffectiveABCConjectureStmt K` | **✅ Fait** |
| **C2** | [MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) + [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) | `GoalAlphaOneUniqueEulerGenerator`, `descartesSpoof_violates_unique_generator`, `GoalAlphaOneDrisWindow` ($v < u$, $4sv^2 \le 3su^2 + 3$) | Axes 2–4 *(✅)*, `AcquaahKonyaginUpperBoundStmt` | **✅ Fait** |
| **B2** | [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean) | `prime_factor_cube_lt_three_mul`, `acquaah_konyagin_upper_bound` + `instance : AssumeAcquaahKonyaginUpperBound` | `Euler.lean` *(✅)* | **✅ Fait** |
| **B1** | `assumptions/Assumptions/Proofs/SylvesterOmega.lean` | `sylvester_omega_ge_five` + `instance : AssumeSylvesterOmegaGeFive` | `Sylvester.lean` *(✅)*, `four_le_omega` *(✅)* | **2** |
| **B3** | `assumptions/Assumptions/Proofs/Dickson.lean` + `Nielsen.lean` | `dickson_finite` + `nielsen_upper_bound` (`instance`) | `Euler.lean` *(✅)*, `abundancy_radical_totient_bound` *(✅)* | **3** |
| **C3** | `strategy/Strategy/Proofs/NagellLjunggren.lean` | Descente de Ljunggren (1943) $\implies$ `instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne` + `instance : GoalDrisTwoThirdsBound` | `squarefree_one_two_squares` *(✅)*, `dris_two_thirds_of_no_sf_one` *(✅)* | **3** |
| **C4** | `strategy/Strategy/Proofs/SteuerwaldExtended.lean` | `instance : GoalGRHBoundedEvenExponentsImpossible 2` | `CyclotomicAndGraph.lean` *(✅)* | **4** |
| **B4** | `assumptions/Assumptions/Proofs/LucaPomerance.lean` | `luca_pomerance_radical` + `instance : AssumeLucaPomeranceRadical` | `Euler.lean` *(✅)*, `RadicalAndSpoof.lean` *(✅)* | **4** |
| **D1–D2** | Extensions `MultiComponentABCTrack.lean` / `Reductions.lean` | Attaques conditionnelles des Verrous A, B, C, D & Conjecture de Dris | Phases B & C + `AssumeEffectiveABC`, `AssumeGeneralizedRiemannHypothesis` | **Recherche ouverte** |

---

## 6. Discipline anti-*spoof* et règles d'intégrité

Toute future proposition censée faire progresser un verrou de Niveau 2 doit passer **deux filtres anti-*spoof*** formalisés dans le dépôt :
1. **Filtre du radical** (`descartesSpoof_true_radical_eq_and_not_perfect` et `spoof_radical_lt_formal_of_not_squarefree_base` dans [Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean)) : pour le *spoof* de Descartes ($198\,585\,576\,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$), le **vrai radical** vaut $3\,480\,477 < 66\,129\,063$, et la vraie perfection échoue sur $\sigma(19^2) = 381 \nmid 2 \cdot 198\,585\,576\,189$.
2. **Filtre du générateur unique (Axe 5.2)** (`alpha_one_unique_euler_generator` et `descartesSpoof_violates_unique_generator` dans [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean)) : toute preuve visant $\alpha = 1$ doit exploiter la primalité réelle de $p$ (unicité de $q_*$ tel que $p \parallel \sigma(q_*^{2 e_{q_*}})$) ou le vrai radical (*abc* multi-composantes) — sans quoi elle échouerait face aux factorisations *spoof* d'Andersen–Nielsen (2022) ([litterature/README.md](../litterature/README.md)).

Chaque conversion en Lean 4 respecte impérativement les invariants de `AGENTS.md` : système `module` de Lean `v4.37.0`, zéro `sorry`, zéro `axiom` custom, zéro avertissement, compilation complète `lake build` et audit `#print axioms`.
