# État des lieux scientifique et stratégique — Projet `perfect-number`

- **Date** : `18 décembre 2026` (consolidation **`AssemblyStatusV5`** après les chantiers externes, `P1–P2` et Lots `1–4`)
- **Volume formalisé & vérifié en Lean `v4.37.0` / Mathlib `v4.37.0`** : **`86 618` lignes Lean 4**, **`9/20`** théorèmes d'hypothèses prouvés (`Assumptions/Proofs/`, 100 % des théorèmes classiques théoriques), **`45` modules** dans `Strategy/Proofs/`, **`7 803` jobs Lake**, **`0 sorry`** hors les deux conjectures ouvertes cibles, **`#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**.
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

Le dépôt s'est construit en 6 campagnes successives (`manual` → `teamwork` → `swarm`) avec une discipline stricte : aucun `sorry` sur un résultat intermédiaire, aucun `native_decide`, audit `#print axioms` systématique et filtre anti-*spoof* sur `descartesSpoof` ($198\,585\,576\,189$).

### A. Socle classique entièrement formalisé (`0 sorry`)
- **Bibliothèque `Assumptions/Proofs/` (9/9 théorèmes théoriques classiques déchargés par `instance`)** : Euler, Touchard–Holdener, Sylvester ($105 \nmid N$ et $\omega(N) \ge 5$), Acquaah–Konyagin ($P_1^3 < 3N$), Nielsen ($N < 2^{4^\omega}$), Dickson, Silverman (*abc*), Hornfeck–Wirsing.
- **Théorèmes structurels inconditionnels (`Strategy/Proofs/`, 100 % sur `ℕ`/`ℤ`)** :
  - **Kühnel (1949) complet** : `kuhnel_omega_ge_six` ($\omega(N) \ge 6$ inconditionnel, [OmegaSixComplete.lean](strategy/Strategy/Proofs/OmegaSixComplete.lean)) ; $3 \nmid N \Rightarrow \omega(N) \ge 8$ ; Norton ($\omega \ge 15 / 27$).
  - **Borne inférieure $N \ge 10^{17}$** (`no_odd_perfect_below_10_pow_17`, `100 %` algébrique sur `ℕ`, avec $m \ge 984\,555$ et $\Omega(N) \ge 15$, [OmegaSixLowerBoundTight.lean](strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean)).
  - **Exposants pairs** : Ljunggren (1943) ($s = 1 \Rightarrow 3p^\alpha < 2m^2$, [NagellLjunggren.lean](strategy/Strategy/Proofs/NagellLjunggren.lean)), Steuerwald, Kanold ($e_q = 2, 3, 7$), McDaniel ($e_q \equiv 1 \pmod 3, 4 \pmod 9, 13 \pmod{27}$), **Brauer (1943) complet** (tout $q_0$), $15\operatorname{rad}(m) \le m$ ([EvenExponentsObstructions.lean](strategy/Strategy/Proofs/EvenExponentsObstructions.lean)).
  - **Facteurs, congruences et indice $d = \sigma(m^2)/p^\alpha$** : Grün (1952), Zelinsky (2019) ($P_k^{2k-1} < N$), Roberts (2008), Chen–Chen (2012), relèvements universels $\alpha = 1$ ($m_0 \ge 3\,315$, $d \ge 10\,989\,227$, $3 \le \omega(d) \Rightarrow \operatorname{rad}(d) \ge 345$, décomposition LTE $g = g_{\text{ram}} g_{\text{unram}}$, rigidité $g \in \{3, 5\}$, [LockCOmegaGeThreeDeep.lean](strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean)).

### B. Architecture conditionnelle sous *abc* & `JointRadicalBound` (`AssemblyStatusV5.lean`)
- **Pont unifié** : `BakerExplicitABC → EffectiveABC → ABC` (et `NTermABC → EffectiveABC`) prouvé en Lean ([ResidualLocksTight.lean](strategy/Strategy/Proofs/ResidualLocksTight.lean)).
- **Fermeture complète du Verrou A (bande étroite de Dris $m < p$)** : finitude effective sous *abc*, fermeture sous `OchemRao` ou seuils $K(2/11)$ ([DrisNarrowBandTight.lean](strategy/Strategy/Proofs/DrisNarrowBandTight.lean)).
- **Percées Verrou B (`α = 5` & `Padic.log` dual, Lot 1 — `EffectiveABC` seul)** :
  - Brise le **mur de genre 1 de Sprint 05 à $\alpha = 5$** en fermant mono-équation (`ε = 1/24`, sans augmenter `B_S`/`X_S`) les paires **`s₁·s₂ ≤ S`** ($p^{38}$) et **`s₀·s₂ ≤ S`** ($p^{13}$) pour tout $\alpha \equiv 5 \pmod 6$, imposant $S < s_0 s_1$, **$S^3 < 81\,P.s^2$**, et (pour $p \equiv 1 \pmod 3$) $3 \mid P.s \land 3 \nmid P.v \land s_B = s_0 s_1 \land S^3 < P.s^2$ + formes normiques d'Eisenstein $u^2 + uv + v^2$ ([LockBAlphaFiveAndPadicTight.lean](strategy/Strategy/Proofs/LockBAlphaFiveAndPadicTight.lean), [EisensteinDescent.lean](strategy/Strategy/Proofs/EisensteinDescent.lean)).
  - **Critères `Padic.log` LTE duaux** sur $a^k - 1$ et $a^k + 1$ ($k$ impair) : pour tout premier impair $\ell \mid (p - 1)$, $\ell \mid s_A \iff \operatorname{Odd}(v_\ell(k))$ ($\ell \nmid s_B, y$) ; pour tout $\ell \mid (p + 1)$, $\ell \mid s_B \iff \operatorname{Odd}(v_\ell(p + 1) + v_\ell(k))$ ($\ell \nmid s_A, x$) ([PadicLogarithms.lean](strategy/Strategy/Proofs/PadicLogarithms.lean), [CyclotomicValuations.lean](strategy/Strategy/Proofs/CyclotomicValuations.lean)).
- **Percées Verrou C (`T12` complet, Lot 2 — `EffectiveABC` seul, 0 `Poly = 0`)** ([LockCOmegaGeThreeTight.lean](strategy/Strategy/Proofs/LockCOmegaGeThreeTight.lean)) :
  - **T12.1** : supprime $q_0 = \max(d.\text{pf})$ pour tout $\omega(d) = k \ge 2$ dès $k + 1 \le 2 e_{\max}$ (en particulier $\omega(d) = 3, q_0 < q_{\max}, 2 \le e_{\max} \Rightarrow \operatorname{rad}(d) < M_0^4$).
  - **T12.2** : compression des petits premiers ($\omega(d) = 3$) fermant **100 % de $\omega(d) = 3, q_0 = q_{\max}, e_0 = 3, g = 1$** (éliminant les 5 clauses résiduelles de `AssemblyStatusV4`).
  - **T12.3** : lemme maître 2-équations par division par $G = \gcd(q_0^{2e_0+1}, g(q_0 - 1) - 1)$, éliminant **tout $g \ge 1$ (y compris $1 < g_{\text{unram}}$)** pour $\omega(d) = 3, q_0 = q_{\max}, 5 \le e_0$ et pour tout $k \ge 2, 3k + 3 \le 2 e_0$.
- **Percées `JointRadicalBoundStmt` (`P1` + Lot 3 — hors hypersurfaces propres `Poly = 0`)** ([LockCJointRadical.lean](strategy/Strategy/Proofs/LockCJointRadical.lean), [LockCJointRadicalTight.lean](strategy/Strategy/Proofs/LockCJointRadicalTight.lean)) :
  - **3A (`JointRadicalBound` SEUL, sans `EffectiveABC`)** : système $(k + 1)$-équations $\{p\} \cup d.\text{pf}$ ($\eta = 1/12$, 100 % indépendant de $\omega(v)$) fermant **100 % de $5 \le \alpha \land \omega(d) \le K_d$** via Nielsen (effondre intégralement `hResC_alpha_ge5` en uniquement $K_d < \omega(d)$ et impose $K_d < \omega(d)$ aux 3 verrous Verrou B !).
  - **3B (`T12.3 + JRB`, $\varepsilon = \eta = 1/48$)** : ferme **100 % de $\alpha = 1 \land \omega(d) = k \land 5 \le e_0$** (tout $k \ge 2$, tout $q_0$, tout $g \ge 1$), plus $e_0 = 4$ ($\forall j \ne i_0, 2 \le e_j$) et $e_0 = 3$ ($\forall j \ne i_0, 3 \le e_j$).
  - **3C (`T12.1 + 3B + excès δ = 1/2`)** : ferme **100 % de $\alpha = 1 \land \omega(d) = 3 \land q_0 < q_{\max}$** (y compris le mur Pell $e_{\max} = 1$, $q_0 = q_{\min}$ et $q_0 = q_{\text{mid}}$ !) hors **un seul polynôme non nul** `Poly := Poly₁ * Poly₂ ≠ 0`.
- **Synthèse maîtresse v5 (`AssemblyStatusV5.lean`, strictement anti-`IMP-12`)** :
  - **Volet A (`EffectiveABC` / `NTermABC` / `BakerExplicitABC`, 0 `Poly = 0`)** : `no_odd_perfect_of_effective_abc_and_locks_v5` ramène `OddPerfectTarget` à une unique borne finie `B` et 6 verrous strictement resserrés par les Lots 1 & 2 (`¬ IsLockCOmegaThreeCapturedV2`, paires `α = 5`, `Padic.log` dual, Eisenstein) ;
  - **Volet B (`EffectiveABC + JointRadicalBound`, hors `Poly = 0`)** : `odd_perfect_bounded_of_effective_abc_and_joint_radical_and_locks_v5` ;
  - **Volet C (`CapturedV5`)** : finitude globale unifiée (4 variantes *abc*, 0 `Poly = 0`).

---

## 3. Nos percées et positionnement honnête par rapport à l'état de l'art

| Domaine | État de l'art (littérature papier) | Ce que nous avons prouvé en Lean 4 | Verdict par rapport à l'état de l'art |
| :--- | :--- | :--- | :--- |
| **Formalisation Lean 4 sur `OddPerfect`** | Quelques résultats isolés (forme d'Euler, propriétés de base) | **86 618 lignes**, **54 modules de preuves** (`9` `Assumptions` + `45` `Strategy`), `0 sorry`, `0 native_decide` | **✅ Percée majeure en formalisation** : corpus formel inédit par son ampleur et son niveau d'intégration (incl. `Padic.log`, $\mathbb{Z}[\omega]$, `JointRadicalBound`, `AssemblyStatusV5`). |
| **Fermetures sous *abc* & `JointRadicalBound` (Verrous B & C)** | Résultats partiels sur l'indice $d$ et $\sigma(p^\alpha)$ (Chen–Chen, Dris, Yamada) | **100 % de $\alpha = 1 \land \omega(d) = 2$** ([LockCOmegaTwoComplete.lean](strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean)) ; **T12 complet** ($\omega(d) = 3, e_0 = 3, g = 1$ ; $\omega(d) = 3, 5 \le e_0$ tout $g$ ; $q_0 < q_{\max}, 2 \le e_{\max}$) ; **percée $\alpha = 5$ (`s₁·s₂`, `s₀·s₂`)** ; **100 % de $5 \le \alpha \land \omega(d) \le K_d$** et **100 % de $\alpha = 1 \land \omega(d) = 3 \land q_0 < q_{\max}$** sous `JointRadicalBound` hors `Poly = 0` | **✅ Contribution originale majeure (conditionnelle à *abc* / `JointRadicalBound`)** : architecture modulaire Volets A & B machine-vérifiée, avec séparation stricte sans/avec hypersurface `Poly = 0`. |
| **Majoration inconditionnelle de $\operatorname{rad}(N)$** | Luca–Pomerance (2010) $17/26 \approx 0{,}654$ ; Klurman (2016) $9/14 \approx 0{,}643$ ; travaux récents papier sous $3/5$ ($73/122 \approx 0{,}598$) | **`rad(n)^62 < n^39`** ($39/62 \approx 0{,}629$, constante exacte `1`, 100 % sur `ℕ`, [RadicalRegimeTight.lean](strategy/Strategy/Proofs/RadicalRegimeTight.lean)) | **⚖️ Dépasse Klurman (2016) en Lean 4**, mais **reste en deçà** des bornes papier non formalisées les plus récentes ($< 3/5$). |
| **Bornes inférieures ($N$, $\omega$, $\Omega$, $P_1$)** | $N > 10^{1500}$, $\omega \ge 10$, $\Omega \ge 101$, $P_1 > 10^8$ (calculatoires massifs) | $N \ge 10^{17}$, $\omega \ge 6$ (Kühnel complet), $\Omega \ge 15$ (`100 %` algébriques, prouvés dans le noyau Lean) | **📉 Loin des records calculatoires papier**, mais **100 % certifiés formellement** sans programme C/C++ externe non vérifié. |
| **Audit d'impasses & anti-*spoof*** | Barrière des *spoofs* (Andersen–Nielsen 2022) | **14 impasses/errata formellement documentés (`IMP-01..IMP-14`)** + tests symboliques `descartesSpoof` dans chaque module | **✅ Acquis méthodologique précieux** : évite aux collègues de rejouer des énoncés inversés (`IMP-08`), tautologiques (`IMP-12`) ou faux (`IMP-13`). |

---

## 4. Ce qu'il reste à faire

### A. Chantiers accessibles à court / moyen terme (poursuite directe)
1. **Resserrements inconditionnels supplémentaires** : piste `T5` réduite (Hagis–McDaniel cubique complet, Kanold $e_q = 5 / 6$ — [t5_even_exponents_handoff_notes.md](proofs_or_notes/track_b/t5_even_exponents_handoff_notes.md)), amélioration de $\operatorname{rad}(N)$ vers $5/8$ ou $3/5$, ou relèvement vers $\omega(N) \ge 7$ / borne $> 10^{17}$.
2. **Raffinement de l'hypersurface `Poly = 0` & petits exposants $\omega(d) = 3, q_0 = q_{\max}, e_0 \in \{3, 4\}$ (`1 < g_unram`)** : exploiter les techniques de [2026_Analyse-techniques-RH-abc-pour-OddPerfect.md](litterature/2026_Analyse-techniques-RH-abc-pour-OddPerfect.md) (`Vojta`, descente $\mathbb{Z}[\omega]$, `Padic.log` dual) pour tester les sous-cas restants de $\omega(d) = 3$ et borner le lieu dégénéré `Poly = 0`.
3. **Preuves externes RH/GRH, ERH, *abc* & `NTermABC` (`external/`)** : les dépôts `leanprover-community/riemann-hypothesis` (`v4.37.0`, même commit Mathlib que `perfect-number`) et `openai/math` (`v4.34.1`, Families 383 & 384 : *abc* / *Effective abc*, `MinimalFourTermException`, `SharpHigherABC`, `jointRadicalBound`, ERH + Hecke/Artin — tous compilés **100 % depuis les sources**) sont épinglés en git submodules isolés avec **4 ponts vérifiés** (`CheckRH_GRH.lean`, `CheckABC.lean`, `CheckHigherABC.lean` prouvant le pont complet **`NTermABC` `k = 4`** via Brownawell–Masser et la spécialisation **`JointRadicalBoundStmt`**, et `CheckERH.lean`) et script reproductible [`scripts/verify_external_proofs.sh`](scripts/verify_external_proofs.sh) — voir l'audit complet et les 3 écarts théoriques résiduels (`BakerExplicitABC`, `NTermABC` `k ≥ 5`, `ERH → EffectiveLinnik`) dans [external/AUDIT_EXTERNAL_PROOFS.md](external/AUDIT_EXTERNAL_PROOFS.md). Leur branchement direct en `instance` dans `Assumptions` reste délibérément optionnel tant que l'audit sémantique humain complet (*specification gap*) se poursuit.

### B. Le véritable « mur » mathématique — Les 6 verrous résiduels de `AssemblyStatusV5.lean`
Pour prouver `PerfectNumber.no_odd_perfect` **même en supposant *abc* (Volet A, 0 `Poly = 0`) ou *abc* + `JointRadicalBound` (Volet B, hors `Poly = 0`)**, il reste à fermer **6 verrous disjoints strictement resserrés** :
- **3 verrous dans le Verrou B ($\alpha \ge 5$, grand facteur d'Euler $m < p^\alpha$, $\operatorname{rad}(d) > R$, $(p^\alpha)^a < s^b$)** :
  1. `ResLockBNot3V5` ($9 \le \alpha$, $3 \nmid k$, $s_A, s_B > S$, + `Padic.log` dual) — **+ $K_d < \omega(d)$ en Volet B** ;
  2. `ResLockBAlpha5V5` ($\alpha = 5$, $S < s_B, s_1 s_2, s_0 s_2, s_0 s_1$, $S^3 < 81\,P.s^2$, $p \equiv 1 \pmod 3 \Rightarrow 3 \mid P.s \land S^3 < P.s^2$, Eisenstein, `Padic.log` dual) — **+ $K_d < \omega(d)$ en Volet B** ;
  3. `ResLockBAlphaGe17V5` ($17 \le \alpha$, $3 \mid k$, les 5 facteurs $> S$, Eisenstein, `Padic.log` dual) — **+ $K_d < \omega(d)$ en Volet B**.
- **3 verrous dans le Verrou C ($p^\alpha < m$, petit facteur d'Euler, $\operatorname{rad}(d) > R$)** :
  4. `ResLockCAlphaGe5V5` ($5 \le \alpha$, $p^\alpha < m$, + coupes `s₁·s₂`, `s₀·s₂` à $\alpha = 5$) — **effondré en uniquement $K_d < \omega(d)$ en Volet B** ;
  5. `ResLockCOmegaGe3G1V5` ($\alpha = 1$, $3 \le \omega(d)$, $g = 1$, `¬ IsLockCOmegaThreeCapturedV2`) — **+ ($\omega(d) = 3 \Rightarrow q_0 = q_{\max}$) et ($\omega(d) \le K_d \Rightarrow e_0 \le 4$) en Volet B** ;
  6. `ResLockCOmegaGe3GGt1V5` ($\alpha = 1$, $3 \le \omega(d)$, $1 < g$, `¬ IsLockCOmegaThreeCapturedV2`) — **+ ($\omega(d) = 3 \Rightarrow q_0 = q_{\max}$) et ($\omega(d) \le K_d \Rightarrow e_0 \le 4$) en Volet B**.

Le cœur irréductible restant en Volet B se concentre sur trois murs authentiquement ouverts : **(i)** $\omega(d) \to \infty$ (où le nombre de premiers de $d$ explose), **(ii)** $\omega(d) = 3, q_0 = q_{\max}, e_0 \in \{1, 2\}$ (familles de Pell comme $(3, 181, 313)$), et **(iii)** l'hypersurface exceptionnelle `Poly = 0` de `JointRadicalBound` (ainsi que $\omega(d) \ge 4, e_0 \le 4$). Et pour un résultat **inconditionnel**, il faudrait en outre s'affranchir d'*abc* elle-même (et abaisser la borne finie $B$ à un seuil vérifiable, ou conclure sans borne finie).

---

## 5. Niveau de confiance lucide dans l'atteinte de l'objectif

Il est essentiel de distinguer **trois niveaux d'objectif** :

| Niveau d'objectif | Confiance estimée | Justification réaliste |
| :--- | :---: | :--- |
| **1. Résolution complète et inconditionnelle de `no_odd_perfect` (ou `infinite_even_perfect`)** | **Très faible (< 1–5 %)** | Problème ouvert depuis > 2 300 ans. Aucun outil connu (même sous *abc* ou GRH) ne contrôle simultanément l'explosion conjointe $\omega(n), \operatorname{rad}(d), s_A, s_B \to \infty$ et les familles de Pell/exposants petits ($e_0 \in \{1, 2\}$). Une preuve complète demanderait une idée mathématique fondamentalement nouvelle. |
| **2. Fermeture conditionnelle sous *abc* / `JointRadicalBound` des 6 verrous résiduels** | **Faible à modérée (10–20 % pour les 6/6 ; 70–85 % pour de nouvelles réductions partielles)** | Nos fermetures complètes de $\omega(d) = 2$ (T10), de T12 (`e₀ = 3, g = 1` ; `5 ≤ e₀` tout $g$), des paires `α = 5` (`s₁·s₂`, `s₀·s₂`), et (sous `JointRadicalBound` hors `Poly = 0`) de $5 \le \alpha \land \omega(d) \le K_d$ et $\omega(d) = 3 \land q_0 < q_{\max}$ montrent que tout régime borné en $\omega(d)$ hors petits exposants cède. En revanche, $\omega(d) \to \infty$, le mur de Pell $\omega(d) = 3, q_0 = q_{\max}, e_0 \in \{1, 2\}$ ($313^2 + 313 + 1 = 3 \cdot 181^2$) et le lieu dégénéré `Poly = 0` dépassent les outils diophantiens actuellement disponibles. |
| **3. Avancées formelles publiables et réutilisables (renforcement $\operatorname{rad}(N)$, $\omega \ge 7$, raffinements V5 / `T5`)** | **Très élevée (85–95 %)** | Le couplage *essaim IA + falsification SymPy exacte + noyau Lean 4 déterministe* a démontré sa fiabilité (`86 618` lignes, `54` modules, `0 sorry`, zéro régression). C'est un socle directement exploitable pour des publications en mathématiques formalisées et pour attaquer de façon ciblée les murs résiduels. |
