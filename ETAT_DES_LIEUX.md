# État des lieux scientifique et stratégique — Projet `perfect-number`

- **Date** : `18 décembre 2026` (jalon Git : tag **`swarm`** sur `main`, `3e0fadb`)
- **Volume formalisé & vérifié en Lean `v4.37.0` / Mathlib `v4.37.0`** : **`78 168` lignes Lean 4**, **`9/19`** théorèmes d'hypothèses prouvés (`Assumptions/Proofs/`), **`36` modules** dans `Strategy/Proofs/`, **`7 625` jobs Lake**, **`0 sorry`** hors les deux conjectures ouvertes cibles, **`#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**.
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

### B. Architecture conditionnelle sous *abc* (`AssemblyStatusV4.lean`)
- **Pont unifié** : `BakerExplicitABC → EffectiveABC → ABC` (et `NTermABC → EffectiveABC`) prouvé en Lean ([ResidualLocksTight.lean](strategy/Strategy/Proofs/ResidualLocksTight.lean)).
- **Fermeture complète du Verrou A (bande étroite de Dris $m < p$)** : finitude effective sous *abc*, fermeture sous `OchemRao` ou seuils $K(2/11)$ ([DrisNarrowBandTight.lean](strategy/Strategy/Proofs/DrisNarrowBandTight.lean)).
- **Finitude globale unifiée v4** (`global_captured_odd_perfect_finite_v4_of_abc`, [AssemblyStatusV4.lean](strategy/Strategy/Proofs/AssemblyStatusV4.lean)) : finitude effective dès que $\operatorname{rad}(d) \le R$, $d$ est $S$-friable, $m < p$, $\alpha = 1 \land \omega(d) = 2$, un facteur de $\sigma(p^\alpha)/2$ est $\le S$, $s^b \le (p^\alpha)^a$ ($5a < 3b$), ou $\omega(d) = k$ avec $k + 4 \le 2 e_0$ (et $g \mid 2e_0 + 1$, $q_0 = \max(d.\text{pf})$).
- **Réduction logique maîtresse (strictement anti-tautologique `IMP-12`)** : `no_odd_perfect_of_effective_abc_and_locks_v4` ramène `OddPerfectTarget` à une **unique** borne finie `GoalNoOddPerfectBelowStmt B` et exactement **6 verrous résiduels disjoints**.

---

## 3. Nos percées et positionnement honnête par rapport à l'état de l'art

| Domaine | État de l'art (littérature papier) | Ce que nous avons prouvé en Lean 4 | Verdict par rapport à l'état de l'art |
| :--- | :--- | :--- | :--- |
| **Formalisation Lean 4 sur `OddPerfect`** | Quelques résultats isolés (forme d'Euler, propriétés de base) | **78 168 lignes**, **45 modules de preuves** (`9` `Assumptions` + `36` `Strategy`), `0 sorry`, `0 native_decide` | **✅ Percée majeure en formalisation** : corpus formel inédit par son ampleur et son niveau d'intégration. |
| **Fermeture sous *abc* de $\alpha = 1 \land \omega(d) = 2$** | Résultats partiels sur l'indice $d$ (Chen–Chen, Dris, Yamada) | **Fermeture à 100 % sous *abc*** de toute la strate $\alpha = 1 \land \omega(d) = 2$ (sans restriction sur $g, s, e_0, q_0$, via Goormaghtigh + Nagell–Ljunggren + $\varepsilon = 1/239$, [LockCOmegaTwoComplete.lean](strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean)) + réduction complète à **6 verrous** | **✅ Contribution originale forte (conditionnelle à *abc*)** : élimination complète d'une strate entière du Verrou C et architecture modulaire machine-vérifiée. |
| **Majoration inconditionnelle de $\operatorname{rad}(N)$** | Luca–Pomerance (2010) $17/26 \approx 0{,}654$ ; Klurman (2016) $9/14 \approx 0{,}643$ ; travaux récents papier sous $3/5$ ($73/122 \approx 0{,}598$) | **`rad(n)^62 < n^39`** ($39/62 \approx 0{,}629$, constante exacte `1`, 100 % sur `ℕ`, [RadicalRegimeTight.lean](strategy/Strategy/Proofs/RadicalRegimeTight.lean)) | **⚖️ Dépasse Klurman (2016) en Lean 4**, mais **reste en deçà** des bornes papier non formalisées les plus récentes ($< 3/5$). |
| **Bornes inférieures ($N$, $\omega$, $\Omega$, $P_1$)** | $N > 10^{1500}$, $\omega \ge 10$, $\Omega \ge 101$, $P_1 > 10^8$ (calculatoires massifs) | $N \ge 10^{17}$, $\omega \ge 6$ (Kühnel complet), $\Omega \ge 15$ (`100 %` algébriques, prouvés dans le noyau Lean) | **📉 Loin des records calculatoires papier**, mais **100 % certifiés formellement** sans programme C/C++ externe non vérifié. |
| **Audit d'impasses & anti-*spoof*** | Barrière des *spoofs* (Andersen–Nielsen 2022) | **14 impasses/errata formellement documentés (`IMP-01..IMP-14`)** + tests symboliques `descartesSpoof` dans chaque module | **✅ Acquis méthodologique précieux** : évite aux collègues de rejouer des énoncés inversés (`IMP-08`), tautologiques (`IMP-12`) ou faux (`IMP-13`). |

---

## 4. Ce qu'il reste à faire

### A. Chantiers accessibles à court / moyen terme (poursuite directe)
1. **Piste `T12` (`LockCOmegaGeThreeTight.lean`, Verrou C `3 ≤ ω(d)` hors T9)** — **prête à formaliser** (script exact vérifié en `0.44 s` + note complète [t12_lock_c_omega_ge3_tight_notes.md](proofs_or_notes/track_b/t12_lock_c_omega_ge3_tight_notes.md)) :
   - Supprimer l'hypothèse $q_0 = \max(d.\text{pf})$ dès $k + 1 \le 2 e_{\max}$ (ferme $k = 3, e_{\max} \ge 2$ sous *abc*) ;
   - Fermer le dernier sous-cas $\omega(d) = 3, g = 1, e_0 = 3$ (coupe exacte $\varepsilon \le 1/28$) ;
   - Traiter $1 < g_{\text{unram}}$ via division par $G = \gcd(q_0^{2e_0+1}, g(q_0 - 1) - 1)$.
2. **Resserrements inconditionnels supplémentaires** : piste `T5` réduite (Hagis–McDaniel cubique complet, Kanold $e_q = 5 / 6$ — [t5_even_exponents_handoff_notes.md](proofs_or_notes/track_b/t5_even_exponents_handoff_notes.md)), amélioration de $\operatorname{rad}(N)$ vers $5/8$ ou $3/5$, ou relèvement vers $\omega(N) \ge 7$.
3. **Preuves externes RH/GRH, ERH, *abc* & `NTermABC` (`external/`)** : les dépôts `leanprover-community/riemann-hypothesis` (`v4.37.0`, même commit Mathlib que `perfect-number`) et `openai/math` (`v4.34.1`, Families 383 & 384 : *abc* / *Effective abc*, `MinimalFourTermException`, `SharpHigherABC`, ERH + Hecke/Artin — tous compilés **100 % depuis les sources**) sont épinglés en git submodules isolés avec **4 ponts vérifiés** (`CheckRH_GRH.lean`, `CheckABC.lean`, `CheckHigherABC.lean` prouvant le pont complet **`NTermABC` `k = 4`** via Brownawell–Masser et couvrant ainsi **100 % des usages effectifs** dans `strategy/`, et `CheckERH.lean`) et script reproductible [`scripts/verify_external_proofs.sh`](scripts/verify_external_proofs.sh) — voir l'audit complet et les 3 écarts théoriques résiduels (`BakerExplicitABC`, `NTermABC` `k ≥ 5`, `ERH → EffectiveLinnik`) dans [external/AUDIT_EXTERNAL_PROOFS.md](external/AUDIT_EXTERNAL_PROOFS.md). Leur branchement direct en `instance` dans `Assumptions` reste délibérément optionnel tant que l'audit sémantique humain complet (*specification gap*) se poursuit.

### B. Le véritable « mur » mathématique — Les 6 verrous résiduels de `AssemblyStatusV4.lean`
Pour prouver `PerfectNumber.no_odd_perfect` **même en supposant *abc***, il reste à fermer **6 verrous disjoints** (`no_odd_perfect_of_effective_abc_and_locks_v4`) :
- **3 verrous dans le Verrou B ($\alpha \ge 5$, grand facteur d'Euler $m < p^\alpha$, $\operatorname{rad}(d) > R$, $(p^\alpha)^a < s^b$)** :
  1. `hResB_not3` ($9 \le \alpha$, $3 \nmid k$, $s_A, s_B > S$) ;
  2. `hResB_alpha5` ($\alpha = 5$, 3-factorisation $(s_0, s_1, s_2, s_B)$ avec $s_B > S$) ;
  3. `hResB_alpha_ge17` ($17 \le \alpha$, $3 \mid k$, les 5 facteurs $s_0, s_1, s_2, s_A, s_B > S$).
- **3 verrous dans le Verrou C ($p^\alpha < m$, petit facteur d'Euler, $\operatorname{rad}(d) > R$)** :
  4. `hResC_alpha_ge5_tight` ($5 \le \alpha$, $p^\alpha < m$, soit $\omega(d) > K_d$, soit $(p^\alpha)^a < s^b$ et facteurs $> S$) ;
  5. `hResC_omega_ge3_g1_tight` ($\alpha = 1$, $3 \le \omega(d)$, $g = 1$, hors `IsLockCOmegaThreeCaptured`) ;
  6. `hResC_omega_ge3_g_gt1_tight` ($\alpha = 1$, $3 \le \omega(d)$, $1 < g$, hors `IsLockCOmegaThreeCaptured`).

Et pour un résultat **inconditionnel**, il faudrait en outre s'affranchir de *abc* elle-même (et abaisser la borne finie $B$ au niveau d'un seuil vérifiable, ou obtenir une contradiction sans borne finie).

---

## 5. Niveau de confiance lucide dans l'atteinte de l'objectif

Il est essentiel de distinguer **trois niveaux d'objectif** :

| Niveau d'objectif | Confiance estimée | Justification réaliste |
| :--- | :---: | :--- |
| **1. Résolution complète et inconditionnelle de `no_odd_perfect` (ou `infinite_even_perfect`)** | **Très faible (< 1–5 %)** | Problème ouvert depuis > 2 300 ans. Aucun outil connu (même sous *abc* ou GRH) ne contrôle simultanément l'explosion conjointe $\omega(n), \operatorname{rad}(d), s_A, s_B \to \infty$ et les familles de Pell/exposants petits ($e_0 \in \{1, 2\}$). Une preuve complète demanderait une idée mathématique fondamentalement nouvelle. |
| **2. Fermeture conditionnelle sous *abc* des 6 verrous résiduels (`no_odd_perfect` sous *abc*)** | **Faible à modérée (10–20 % pour les 6/6 ; 60–80 % pour des réductions partielles supplémentaires)** | Notre fermeture complète de $\omega(d) = 2$ (T10) montre que les strates à petit $\omega(d)$ et grands exposants cèdent face à *abc* + Goormaghtigh/Nagell–Ljunggren. En revanche, les régimes $\omega(d) \to \infty$ (où le radical de $d$ absorbe la taille de $n$), les petits exposants $e_0 \in \{1, 2\}$ (obstacles de Pell comme $313^2 + 313 + 1 = 3 \cdot 181^2$) et le Verrou B $\alpha = 5$ à $(p^5)^a < s^b$ dépassent les arguments *abc* à 1 ou 2 équations. |
| **3. Avancées formelles publiables et réutilisables (`T12`, $\omega(d) = 3$ partiel, renforcement $\operatorname{rad}(N)$, extension du socle Lean 4)** | **Très élevée (85–95 %)** | Le couplage *essaim IA + falsification SymPy exacte + noyau Lean 4 déterministe* a démontré sa fiabilité (`78 168` lignes, `0 sorry`, zéro régression). C'est un socle directement exploitable pour des publications en mathématiques formalisées et pour attaquer de façon ciblée les verrous résiduels. |
