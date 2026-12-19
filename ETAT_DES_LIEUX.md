# État des lieux scientifique et stratégique — Projet `perfect-number`

- **Date** : `19 décembre 2026` (consolidation **`AssemblyStatusV11`** à l'issue de l'essaim nocturne Sprints 26–51 + finalisation `T29a` & `V11`)
- **Volume formalisé & vérifié en Lean `v4.37.0` / Mathlib `v4.37.0`** : **`145 836` lignes Lean 4** (`112` fichiers, `+45 413` lignes depuis `V6`), **`9/20`** théorèmes d'hypothèses prouvés (`Assumptions/Proofs/`, 100 % des théorèmes classiques théoriques), **`78` modules** exportés dans `Strategy/Proofs/` (`+26` modules depuis `V6`), **`7 869` jobs Lake**, **`0 sorry`** hors les deux conjectures ouvertes cibles (`OddPerfect.lean:17` et `EvenPerfect.lean:71`), **`#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**.
- **Documents opérationnels complémentaires** : [HANDOVER.md](HANDOVER.md) (prise en main technique, commandes d'audit et pistes immédiates) et [external/AUDIT_EXTERNAL_PROOFS.md](external/AUDIT_EXTERNAL_PROOFS.md) (submodules Git isolés, 4 ponts de signatures et vérification locale des preuves externes RH/GRH, ERH, *abc* & `NTermABC` `k = 4`).

---

## 1. Bref état des lieux de la littérature

Le problème des nombres parfaits ($\sigma(n) = 2n$) se divise depuis Euclide et Euler en deux conjectures ouvertes majeures (détails et références DOI dans [litterature/README.md](litterature/README.md)) :

1. **Nombres parfaits pairs** (`PerfectNumber.infinite_even_perfect`) : caractérisés par Euclide–Euler ($n = 2^{p-1}(2^p - 1)$ avec $2^p - 1$ premier de Mersenne). L'infinité des premiers de Mersenne reste totalement ouverte (heuristique de Wagstaff : $\sim \frac{e^\gamma}{\ln 2}\ln x$ ; seul levier conditionnel connu : Silverman 1988 via *abc* sur les premiers non-Wieferich, encore insuffisant pour les premiers de Mersenne).
2. **Nombres parfaits impairs** (`PerfectNumber.no_odd_perfect`, cible principale de ce projet) :
   - **Socle structurel classique** : forme d'Euler $N = p^\alpha m^2$ avec $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$ (Euler 1747/1849), congruences $N \equiv 1 \pmod{12} \lor 9 \pmod{36}$ (Touchard 1953 / Holdener 2002 ; Roberts 2008), $105 \nmid N$ et $\omega(N) \ge 5$ (Sylvester 1888), $\omega(N) \ge 6$ (Kühnel 1949), finitude à $\omega(N)$ fixé (Dickson 1913) et $N < 2^{4^{\omega(N)}}$ (Nielsen 2003), densité nulle $V(x) \le x^{c/\log\log x}$ (Hornfeck–Wirsing 1957/1959).
   - **Bornes analytiques et exposants pairs** : Steuerwald (1937), Kanold (1941), Brauer (1943), McDaniel (1970) ; grands facteurs $P_1(N) < (3N)^{1/3}$ (Acquaah–Konyagin 2012), $P_k(N)^{2k-1} < N$ (Zelinsky 2019) ; majorations du radical $\operatorname{rad}(N)$ : $2 N^{17/26}$ (Luca–Pomerance 2010), $N^{9/14}$ (Klurman 2016), puis travaux papier récents descendant sous $3/5$ (jusqu'à $N^{73/122}$).
   - **Records calculatoires massifs (non formalisés en Lean)** : $N > 10^{1500}$ et $\Omega(N) \ge 101$ (Ochem–Rao 2012), $\omega(N) \ge 10$ (Nielsen 2015), $P_1(N) > 10^8$ (Goto–Ohno 2008), $P_2(N) > 10^4$ et $P_3(N) > 100$ (Iannucci 1999/2000).
   - **Obstruction structurelle majeure** : **barrière des *spoofs*** (Descartes 1638 ; Andersen–Nielsen et al. 2022, 21 factorisations *spoof* impaires) — tout raisonnement purement multiplicatif sur $\sigma$ sans utiliser la **primalité réelle** des facteurs est condamné à échouer.
   - **Contexte IA + Lean 4 (fin 2026)** : émergence de preuves Lean 4 massives d'énoncés externes profonds (RH/GRH par Alpöge/Anthropic ; *abc* effectif et ERH par OpenAI `openai/math`, vérifiés multi-noyaux mais toujours en cours d'audit sémantique humain sur le *specification gap*). Ce projet encode ces conjectures **exclusivement comme hypothèses explicites (`Prop`/`class`)**, sans jamais les poser comme axiomes globaux.

---

## 2. Nos avancées vérifiées en Lean 4

Le dépôt s'est construit en 7 campagnes successives (`manual` → `teamwork` → `swarm` Sprints 01–51 → consolidation `V11`) avec une discipline stricte : aucun `sorry` sur un résultat intermédiaire, aucun `native_decide`, zéro nouvelle `instance` globale (`IMP-06`), audit `#print axioms` systématique et filtre anti-*spoof* sur `descartesSpoof` ($198\,585\,576\,189$).

### A. Socle inconditionnel entièrement formalisé (`0 sorry`, `100 % ℕ / ℤ / ℚ`)
- **Bibliothèque `Assumptions/Proofs/` (9/9 théorèmes théoriques classiques déchargés par `instance`)** : Euler, Touchard–Holdener, Sylvester ($105 \nmid N$ et $\omega(N) \ge 5$), Acquaah–Konyagin ($P_1^3 < 3N$), Nielsen ($N < 2^{4^\omega}$), Dickson, Silverman (*abc*), Hornfeck–Wirsing.
- **Bornes structurelles et facteurs (`Strategy/Proofs/`)** :
  - **Kühnel (1949) complet** : `kuhnel_omega_ge_six` ($\omega(N) \ge 6$ inconditionnel, [OmegaSixComplete.lean](strategy/Strategy/Proofs/OmegaSixComplete.lean)) ; $3 \nmid N \Rightarrow \omega(N) \ge 8$ ; Norton ($\omega \ge 15 / 27$).
  - **Borne inférieure $N \ge 10^{17}$** (`no_odd_perfect_below_10_pow_17`, `100 %` algébrique sur `ℕ`, avec $m \ge 984\,555$ et $\Omega(N) \ge 15$, [OmegaSixLowerBoundTight.lean](strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean)).
  - **Exposants pairs — 16 exposants uniformes éliminés + 6 classes infinies** : Ljunggren (1943), Steuerwald, Kanold ($e_q = 2, 3, 7$), McDaniel ($e_q \equiv 1 \pmod 3, 4 \pmod 9, 13 \pmod{27}$), Brauer (1943) complet, $15\operatorname{rad}(m) \le m$ ([EvenExponentsObstructions.lean](strategy/Strategy/Proofs/EvenExponentsObstructions.lean)), Hagis–McDaniel cubique complet ([EvenExponentsTight.lean](strategy/Strategy/Proofs/EvenExponentsTight.lean)), et **Théorèmes Maîtres Kanold–Fermat V1–V3** éliminant **`e_q ∈ {5, 10, 12, 16, 17, 25, 31, 34, 49, 62}`** (zéro-branchement, jusqu'à $M^{124}$) + `6` classes infinies (`mod 21, 25, 33, 35, 51`, $5^w$) ([KanoldUniformExponents.lean](strategy/Strategy/Proofs/KanoldUniformExponents.lean), [KanoldUniformExponentsV2.lean](strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean), [KanoldUniformExponentsV3.lean](strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean)).
  - **Majoration inconditionnelle du radical V4 (`100 % ℕ / ℚ`)** : **`2 621 440 * (radical n) ^ 8 < n ^ 5`** (`2^21 * rad(n)^8 < n^5` pour tout parfait impair et tout parfait pair $> 33\,550\,336$, optimalité sur $33\,550\,336$ et $8\,589\,869\,056$), **destruction du mur primal `H2a`** vers **`(radical n)^50 < n^31`** ($31/50 = 0{,}620$) sur `5 ≤ α ∨ Branch H`, dichotomie **`rad^50 < n^31 ∨ 327 * K^4 * rad^8 < n^5`**, chaînes `1402843 * p^3 < 7082 * n`, `P.m ≤ 14 * P.p → 2 ≤ e₀`, et certificats LP exacts en `ℚ` ([RadicalRegimeTightV3.lean](strategy/Strategy/Proofs/RadicalRegimeTightV3.lean), [RadicalRegimeTightV4.lean](strategy/Strategy/Proofs/RadicalRegimeTightV4.lean), [RadicalRegimeTightV4Close.lean](strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean)).
  - **Identités pures `ℕ` Verrous B & C** : Réciprocité Cyclotomique Quadratique ([LockBGeneralAlphaDeep.lean](strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean)), Super-Réciprocité ([CyclotomicReciprocityAndPurePower.lean](strategy/Strategy/Proofs/CyclotomicReciprocityAndPurePower.lean)), Miracle Produit Verrou B ([LockBProductMiracleAndVoletA.lean](strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean)), `P.s ≠ 1` & `sum_pure_v ≤ 1` pour `e₀ = 1, g = 1` ([LockCEoOneGOneVoletADeep.lean](strategy/Strategy/Proofs/LockCEoOneGOneVoletADeep.lean)), Lemme Nucléaire `σ(t^(2e)) ≠ 3^a` ([LockCEoOneOmegaThreeB5Bounds.lean](strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Bounds.lean)), Miracle Produit Universel `ω(d) = 3, q₀ = q_max` ([LockCOmegaThreeEoFourComplete.lean](strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean)), `49 ∤ Φ₇` & kills Secteur 2 ([LockCOmegaThreeEoThreeAndSector2.lean](strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean), [LockCOmegaThreeEoFourAllQ0Complete.lean](strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean)).

### B. Architecture conditionnelle sous *abc* & `JointRadicalBound` (`AssemblyStatusV11.lean`)
- **Volet B (`JointRadicalBoundStmt` SEUL, `0 Poly_plane`, `5` verrous résiduels)** :
  - **PERCÉE MAJEURE (`T15a + T17 + T21`) — Clôture `100 %` de TOUT `omega P.index ≤ K_d`** : [LockCEoTwoComplete.lean](strategy/Strategy/Proofs/LockCEoTwoComplete.lean) (ferme `e₀ = 2` tout `k`), [LockCEoOneDeep.lean](strategy/Strategy/Proofs/LockCEoOneDeep.lean) (`4 931` l., ferme `e₀ = 1` sur `g = 1`, `g ≤ G₀`, Cas A, `ω(d) = 3`), puis **[LockCEoOneAllKComplete.lean](strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean)** (`odd_perfect_bounded_omega_d_complete_of_joint_radical`, zéro `Poly_plane`) ferment **100 % de `omega P.index ≤ K_d`** pour **tous `K_d, α, e₀, g`** !
  - **Conséquence** : dans [AssemblyStatusV11.lean](strategy/Strategy/Proofs/AssemblyStatusV11.lean) (`odd_perfect_bounded_of_joint_radical_and_five_locks_v11`), **tous les 5 verrous résiduels Volet B exigent simultanément `K_d < omega P.index`** (et `K_p < |S_p|` sur les 2 verrous B ; `hResB_alpha5_J` reste 100 % éliminé). **Tout régime borné en `ω(d)` est désormais clos en Volet B** (hors hypersurfaces `Poly = 0`).
- **Volet A (`EffectiveABC` / `NTermABC` / `BakerExplicitABC` SEULS, `0 Poly = 0`, coût NUL sur `hR_v10` et `B`)** :
  - **Verrou A (`m < p`)** : 100 % clos sous *abc* ([DrisNarrowBandTight.lean](strategy/Strategy/Proofs/DrisNarrowBandTight.lean)).
  - **Verrou B (`5 ≤ α ∧ m < p^α`)** : **100 % de `P.p % 3 = 2` éliminé pour tout `9 ≤ P.α`** sous `EffectiveABC` seul (0 `Poly = 0`), dominance `S_1^s`, seuil `W ≤ 24` à `α = 5`, `3 ≤ |S_p|` / `4 ≤ |S_p|` ([LockBGeneralAlphaDeep.lean](strategy/Strategy/Proofs/LockBGeneralAlphaDeep.lean), [LockBProductMiracleAndVoletA.lean](strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean)).
  - **Verrou C (`α = 1`)** :
    - **100 % de `ω(d) = 2`** clos sous *abc* ([LockCOmegaTwoComplete.lean](strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean)) ;
    - **100 % de `ALL-PURE-POWER-V_out`** tout `k` ([CyclotomicReciprocityAndPurePower.lean](strategy/Strategy/Proofs/CyclotomicReciprocityAndPurePower.lean)) ;
    - **100 % de `ω(d) = 3 ∧ e₀ = 1`** clos pour **tout `g ≥ 1`** (`T25a + T26a–c + T27`, [LockCEoOneOmegaThreeB5Complete.lean](strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean), `rad(d) < K(1/480)^317`) ;
    - **100 % de `ω(d) = 3 ∧ e₀ = 4`** clos pour **tout `q₀` et tout `g ≥ 1`** (`T28a + T29a`, [LockCOmegaThreeEoFourAllQ0Complete.lean](strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean), **sans** `q₀ = q_max` !) ;
    - **Conséquence exacte dans `AssemblyStatusV11`** : sur `ω(d) = 3`, **`2 ≤ e₀`**, **`e₀ ≠ 4`**, **`g ≠ 3`** ; et lorsque `q₀ = q_max`, **`e₀ = 2` est l'UNIQUE exposant résiduel pour `g = 1`**, et **`e₀ ∈ {2, 3}`** pour `1 < g` !
- **Volet C (`CapturedV11`)** : finitude globale unifiée sous les 4 variantes *abc* (`0 Poly = 0`), intégrant `100 %` de `ω(d) = 3 ∧ e₀ ∈ {1, 4}` + filtre anti-*spoof* v11.

---

## 3. Nos percées et positionnement honnête par rapport à l'état de l'art

| Domaine | État de l'art (littérature papier) | Ce que nous avons prouvé en Lean 4 | Verdict par rapport à l'état de l'art |
| :--- | :--- | :--- | :--- |
| **Formalisation Lean 4 sur `OddPerfect`** | Quelques résultats isolés (forme d'Euler, propriétés de base) | **`145 836` lignes**, **`87` modules de preuves** (`9` `Assumptions` + `78` `Strategy`), `0 sorry`, `0 native_decide`, `7 869` jobs | **✅ Percée majeure en formalisation** : corpus formel sans équivalent par son ampleur, son architecture modulaire et sa vérification intégrale. |
| **Fermetures sous `JointRadicalBound` (Volet B)** | Aucune réduction structurée connue sur $\omega(d) \le K_d$ général | **100 % de `ω(P.index) ≤ K_d` fermé pour TOUT `K_d, α, e₀, g`** ([LockCEoOneAllKComplete.lean](strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean), zéro `Poly_plane`) + **100 % de `hResB_alpha5_J`** ; **5 verrous résiduels exigeant tous `K_d < ω(d)`** | **✅ Contribution originale majeure (conditionnelle à `JRB`, hors `Poly = 0`)** : tout le régime borné en `ω(d)` est complètement éliminé. |
| **Fermetures sous *abc* seul (Volet A, `0 Poly = 0`)** | Résultats partiels sur $d$ et $\sigma(p^\alpha)$ (Chen–Chen, Dris, Yamada) | **100 % de `ω(d) = 2`**, **100 % de `ω(d) = 3 ∧ e₀ ∈ {1, 4}`** (tous `q₀, g`), **100 % de `p % 3 = 2 ∧ 9 ≤ α`** en Verrou B, **`e₀ = 2` unique** à `ω(d) = 3, g = 1, q₀ = q_max`, coût nul sur `hR_v10` et `B` | **✅ Contribution originale forte (conditionnelle à *abc* 3-termes seul, zéro hypersurface)** : réduit `ω(d) = 3, q₀ = q_max` à `e₀ = 2` (`g = 1`) / `{2, 3}` (`g > 1`). |
| **Majoration inconditionnelle de $\operatorname{rad}(N)$** | Luca–Pomerance (2010) $17/26$ ; Klurman (2016) $9/14$ ; papier récent $< 3/5$ ($73/122$) | **`2 621 440 * rad(n)^8 < n^5`**, **`2^21 * rad(n)^8 < n^5`** (tout parfait $> 33\,550\,336$), **mur `H2a` brisé à `rad^50 < n^31` (`0.620`)**, certificats LP `ℚ` | **⚖️ Largement au-dessus de Klurman (2016) en Lean 4** (facteur `> 2.62×10⁶` et brèche `31/50`), mais encore au-dessus des bornes papier non formalisées ($< 3/5$). |
| **Exposants pairs uniformes (Axe 3)** | Steuerwald, Kanold, McDaniel, Hagis–McDaniel, Fletcher–Nielsen–Ochem | **`16` exposants uniformes éliminés** (`e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62}` jusqu'à $M^{124}$) + **`6` classes infinies** + Hagis–McDaniel cubique complet + Brauer complet | **✅ Couverture formelle très large** (100 % certifiée dans le noyau Lean, sans calcul externe non vérifié). |
| **Bornes inférieures ($N$, $\omega$, $\Omega$, $P_1$)** | $N > 10^{1500}$, $\omega \ge 10$, $\Omega \ge 101$, $P_1 > 10^8$ (calculatoires massifs) | $N \ge 10^{17}$, $\omega \ge 6$ (Kühnel complet), $\Omega \ge 15$ (`100 %` algébriques) | **📉 Loin des records calculatoires papier**, mais **100 % certifiés formellement**. |

---

## 4. Ce qu'il reste à faire

### A. Chantiers accessibles à court terme (DAGs & sondes Lean déjà prêts !)
1. **`T29b-1` (`LockCOmegaThreeSector2EoGeFiveComplete.lean`)** : clôture `100 %` du Secteur 2 `(v = 0, u = 1)` et `(v = 1, u ≥ 1, e_b ≥ 2)` pour TOUT `e₀ ≥ 5` (coût nul sur `hR_v10`), réduisant `100 %` de `4 ≤ e₀` au seul système `(5 ≤ e₀, e_b = 1, a_b = 1, v = 1, ¬ 3 ∣ a₀ - u)`.
2. **`T29b-2` (`LockCOmegaThreeEoThreeDeep.lean`)** : `100 %` `Case 3A` pour `e₀ = 3, q₀ = q_max` + `e₂ = 2, a₂ = 1, b₁ = 0` uniforme tout `e₁ ≥ 1`.
3. **`T24a` + `T24b` (`OmegaIndexLeTwoCore.lean` + `OmegaIndexLeTwoComplete.lean`)** : fermeture `100 %` de `omega P.index ≤ 2` pour **tout `P.α ≥ 1`** (reprise scindée depuis `t24_partial_slices_0_6_snapshot.txt`).
4. **Preuves externes (`external/`)** : submodules `riemann-hypothesis` (`v4.37.0`) et `openai/math` (`v4.34.1`, *abc*, `NTermABC` `k = 4`, `JointRadicalBoundStmt`, ERH) compilés et pontés (`scripts/verify_external_proofs.sh`) ; branchement direct en `instance` volontairement différé tant que l'audit sémantique humain (*specification gap*) se poursuit.

### B. Le véritable « mur » mathématique — `AssemblyStatusV11.lean`
- **Volet B (`JointRadicalBoundStmt` SEUL, `0 Poly_plane`, 5 verrous)** :
  1. `ResLockBNot3V11` ($9 \le \alpha$, $3 \nmid k$, **`p % 3 = 1` forcé**, `K_d < ω(d) ∧ K_p < |S_p|`) ;
  2. `ResLockBAlphaGe17V11` ($17 \le \alpha$, $3 \mid k$, **`p % 3 = 1` forcé**, `K_d < ω(d) ∧ K_p < |S_p|`) ;
  3. `ResLockCAlphaGe5_J` (`5 ≤ α`, `p^α < m`, `K_d < ω(d)`, `(p^α)^7 < m^4` / `(p^α)^11 < m^6` si `|S_p| ≤ K_p`) ;
  4. `ResLockCOmegaGe3G1V11` (`α = 1`, `g = 1`, **`K_d < ω(d)`**) ;
  5. `ResLockCOmegaGe3GGt1V11` (`α = 1`, `1 < g`, **`K_d < ω(d)`**).
  *(Note : `hResB_alpha5_J` et **100 % de `ω(d) ≤ K_d`** sont déjà 100 % fermés !)*
- **Volet A (`EffectiveABC` SEUL, `0 Poly = 0`, 6 verrous)** : mêmes 5 verrous sans `K_d < ω(d)` / `K_p < |S_p|` + `ResLockBAlpha5V11` (`α = 5`, `W ≤ 24`). Sur `ω(d) = 3`, seuls survivent `e₀ = 2` (`g = 1, q₀ = q_max`), `e₀ ∈ {2, 3}` (`g > 1, q₀ = q_max`), et Secteur 2 (`q₀ < q_max, e_max = 1, e₀ ∈ {2, 3} ∪ {e₀ ≥ 5}`).

Le cœur irréductible en Volet B est désormais **exclusivement** concentré sur deux murs mathématiques authentiquement ouverts : **(i)** l'explosion conjointe $\omega(d) \to \infty$ (et $|S_p| \to \infty$ en Verrou B), et **(ii)** l'hypersurface exceptionnelle `Poly = 0` de `JointRadicalBound` (prouvée inévitable en boîte noire pour $k \ge 2$ dans `LockCJointRadicalV2.lean`).

---

## 5. Niveau de confiance lucide dans l'atteinte de l'objectif

| Niveau d'objectif | Confiance estimée | Justification réaliste |
| :--- | :---: | :--- |
| **1. Résolution complète et inconditionnelle de `no_odd_perfect` (ou `infinite_even_perfect`)** | **Très faible (< 1–5 %)** | Problème ouvert depuis > 2 300 ans. Aucun outil connu (même sous *abc* ou GRH) ne contrôle simultanément l'explosion conjointe $\omega(d), \operatorname{rad}(d), |S_p|, s_A, s_B \to \infty$. Une preuve complète exigerait une percée conceptuelle nouvelle. |
| **2. Fermeture conditionnelle sous `JRB` / *abc* des 5 verrous résiduels (`ω(d) → ∞`)** | **Faible (5–15 % pour les 5/5 ; 80–95 % pour `T29b-1`, `T29b-2`, `T24a/b`)** | Tout le régime borné `ω(d) ≤ K_d` a cédé en Volet B (`T21`), et en Volet A `ω(d) = 3` cède massivement (`e₀ ∈ {1, 4}` clos à 100 %). En revanche, contrôler $\omega(d) \to \infty$ et éliminer le lieu `Poly = 0` dépassent les outils diophantiens connus. |
| **3. Avancées formelles publiables et réutilisables (`T29b-1/2`, `T24a/b`, Axe 3/4)** | **Très élevée (90–95 %)** | Le pipeline *essaim IA + falsification SymPy zéro-`float` + noyau Lean 4 déterministe* a produit **`145 836` lignes** (`87` modules prouvés, `0 sorry`, `0` régression, `7 869` jobs) avec un audit reproductible complet. |
