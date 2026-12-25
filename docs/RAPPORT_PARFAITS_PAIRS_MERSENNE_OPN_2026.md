# Rapport stratégique permanent — Infinité des nombres parfaits pairs (premiers de Mersenne) et ponts structurels avec les nombres parfaits impairs (OPN)

**Date & fenêtre de campagne :** 25 décembre 2026 (`09h23–11h20 CET`, campagne autonome de 2 heures à **6 agents spécialisés** + audit indépendant zéro-confiance)  
**Dépôt racine :** [`perfect-number`](../README.md) — **Lean `v4.37.0` + Mathlib `v4.37.0`** (`100 %` pur Mathlib dans `strategy/`, zéro dépendance `TauCeti` dans [`lakefile.toml`](../lakefile.toml))  
**Laboratoire compagnon :** `overnight/tauceti_lab/OvernightLab/Track4/` (`TauCeti v4.37.0` `@ 8da081f38942`)  
**Sources primaires vérifiées de la campagne :**
- Synthèse racine pur Mathlib : [`EvenPerfectMasterSynthesis.lean`](../strategy/Strategy/Proofs/EvenPerfectMasterSynthesis.lean) (Parties E1–E4 + égalité exacte `mersennePrimeExponentCount 127 = 12`)
- Pont bonus Lock B QR : [`EvenPerfectLockBQRBridge.lean`](../strategy/Strategy/Proofs/EvenPerfectLockBQRBridge.lean)
- Synthèse `TauCeti` Track 4 : [`Track4MasterSynthesis.lean`](../overnight/tauceti_lab/OvernightLab/Track4/Track4MasterSynthesis.lean) & décharge directe GRH littérale [`MersenneGRHDirectDischarge.lean`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneGRHDirectDischarge.lean)
- Inventaire `TauCeti` / `Palomar 2026` / externes (Agent 1) : [`agent1_tauceti_palomar_inventory.md`](../overnight/even_perfect_campaign/agent1_tauceti_palomar_inventory.md)
- Sondages Python/SymPy & micro-benchmarks Lean `v4.37.0` (Agent 4, 7 scripts) : [`agent4_probe_report.md`](../overnight/even_perfect_campaign/agent4_probe_report.md)

---

## Convention épistémique stricte (zéro sur-revendication)

Chaque résultat, conjecture, obstacle ou contre-exemple de ce rapport porte explicitement l'un des cinq marqueurs suivants :

- **`[PROVED IN LEAN]`** : théorème **100 % inconditionnel** compilé en Lean `v4.37.0` sous `-DwarningAsError=true`, `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0` nouvelle `instance` globale (`IMP-06`), avec `#print axioms` vérifié strictement inclus dans `[propext, Classical.choice, Quot.sound]`.
- **`[CONDITIONAL — PROVED IN LEAN]`** : implication **formellement démontrée en Lean `v4.37.0`** (mêmes garanties de pureté axiomatique et `0 sorry`), chaque conjecture ou certificat de calcul (`ABCConjectureStmt`, `EffectiveABCConjectureStmt`, `BakerExplicitABCStmt`, `PastenDec2026ABCStmt`, `JointRadicalBoundStmt`, `GeneralizedRiemannHypothesisStmt`, `ExplicitGRHThetaAPStmt`, `EffectiveLinnikERHStmt`, `EffectiveChebotarevKummerERHStmt`, `HooleyArtinPrimitiveRootERHStmt`, `AnkenyGRHLeastNonResidueStmt`, `WagstaffMersenneConjectureStmt`, `PlattRecord`) figurant explicitement en paramètre sous discipline anti-`IMP-12`.
- **`[NUMERICALLY VERIFIED]`** : vérification Python/SymPy exhaustive sur un domaine fini explicitement borné (jamais présentée comme preuve).
- **`[REFUTED + COUNTEREXAMPLE]`** : lemme candidat, raccourci ou piste stratégique **réfuté** par un contre-exemple explicite exact (ou prouvé formellement inopérant en Lean).
- **`[OPEN BARRIER]`** : frontière mathématique ouverte ou lacune d'infrastructure non encore franchie.

---

## 1. Réponse directe aux deux questions centrales

### 1.1 Statut de `PerfectNumber.infinite_even_perfect`

| Question | Verdict honnête au 25 décembre 2026 | Marqueur |
| :--- | :--- | :---: |
| **Infinité inconditionnelle des parfaits pairs** (`PerfectNumber.infinite_even_perfect` $\iff$ infinité des premiers de Mersenne $M_p = 2^p - 1$) | **NON PROUVÉE.** [`PerfectNumber/EvenPerfect.lean`](../PerfectNumber/EvenPerfect.lean#L363) et [`PerfectNumber/OddPerfect.lean`](../PerfectNumber/OddPerfect.lean#L16) demeurent strictement intacts avec les **2 seuls `sorry`** du dépôt racine. | **`[OPEN BARRIER]`** |
| **Infinité conditionnelle sous l'arsenal `abc + EffectiveABC + Baker + Pasten Dec 2026 + JRB + RH/GRH/ERH + TauCeti + Palomar 2026`** | **NON PROUVÉE.** Quatre barrières structurelles irréductibles (**M1–M4**, §4) empêchent l'ensemble de ces conjectures de prouver qu'il existe une infinité de $M_p$ premiers — et nous avons **formellement prouvé en Lean 4** les théorèmes d'obstruction **M2** (cécité radicale de `abc`/`Baker`/`Pasten`/`JRB`) et **M3** (coupure $\sqrt{M_p} = 2^{p/2}$ sous GRH/ERH). En revanche, **l'analogue exact sur le corps de fonctions $\mathbb{F}_2[T]$** ($\Phi_p(T) = (T^p-1)/(T-1)$ irréductible pour une infinité de $p$) **EST PROUVÉ SOUS ERH** (`infinite_irreducible_mersenne_poly_zmod2_of_hooley`). | **`[OPEN BARRIER]`** (sur $\mathbb{Z}$) / **`[CONDITIONAL — PROVED IN LEAN]`** (sur $\mathbb{F}_2[T]$) |

### 1.2 « Peut-être que ça peut nous aider aussi sur OPN ? » — Verdict nuancé

1. **En tant qu'oracle boîte noire : NON (`[COMPLETE SKETCH]` + `[PROVED IN LEAN]`).**  
   Si l'on nous offrait demain `PerfectNumber.infinite_even_perfect` comme théorème acquis, cela n'impliquerait **ni** `PerfectNumber.no_odd_perfect`, **ni** la fermeture du Mur 1 OPN ($\omega(n) \to \infty$ / adversaire biparti de Ramanujan), **ni** la fermeture du Mur 2 OPN (`Poly = 0` en dimension $\ge 2$). Plus encore, `infinite_even_perfect` **obstrue formellement** toute borne radicale universelle tous-parfaits sous l'exposant $1/2$ : pour tout $C < 8$ et tout $N_0$, il existe un parfait pair $n > N_0$ vérifiant $\operatorname{rad}(n)^2 > C\,n$ (`infinite_even_perfect_obstructs_all_perfect_sub_half_radical`, **`[PROVED IN LEAN]`**).
2. **En tant que transfert de méthodes, lois arithmétiques et moteurs formels : OUI — 6 VRAIES PERCÉES CROISÉES `Even/Mersenne ↔ OPN` PROUVÉES EN LEAN 4 !**  
   L'étude conjointe de $M_p = \Phi_p(2)$ et de $\sigma(q^{2e}) = \prod_{d \mid 2e+1, d>1} \Phi_d(q)$ a produit durant cette campagne de 2 heures **six résultats croisés authentiquement nouveaux et entièrement vérifiés par le noyau Lean `v4.37.0`** :
   - **Transfert #1 — Loi de réciprocité quadratique de Mersenne sur le graphe $\sigma$ des OPN (`Even → OPN`, 100 % inconditionnel !)** :  
     En transférant $(2/\ell) = +1$ ($\ell \mid M_p$) à $(q/\ell) = +1$ ($\ell \mid \sigma(q^{2e})$), nous prouvons inconditionnellement :
     - **0 $2$-cycle** parmi les premiers $\equiv 3 \pmod 4$ dans $G(n)$ (donc 0 $2$-cycle entre premiers de Mersenne) ;
     - **Amélioration directe de Tier C `a = 1`** : `tier_C_a_eq_one_q0_mod_twelve_eq_one` fait passer `q₀ % 3 = 1` à **`q₀ % 12 = 1`**, éliminant $q_0 = 7$, tous les $q_0 \equiv 7 \pmod{12}$ et **tous les premiers de Mersenne $M_r$** en 6 lignes !
     - **Nouvelle attaque sur Lock B ($S_p$)** (`EvenPerfectLockBQRBridge.lean`) : pour *tout* $q \in S_p$, $(P.p / q) = (q / P.p) = +1$, d'où $p \equiv 2 \pmod 3 \implies 3 \notin S_p$, congruences mod $20$/$28$ pour $5, 7 \in S_p$, **effondrement exponentiel $2^{-|T|}$** du sous-groupe résiduel admissible de $P.p$ modulo $\prod_{q \in T} q$, et borne GRH d'Ankeny excluant qu'un $S_p$ contienne tous les petits premiers impairs $\le C(\log P.p)^2$ !
   - **Transfert #2 — Chaînes de divisibilité de Mersenne $(M_q, M_{mq})$ $\to$ Renforcement du Mur 2 OPN (`Poly = 0`) (`Even → OPN`, 100 % inconditionnel !)** :  
     `jointRadicalBound_poly_degreeOf_ge_of_mersenne_chains` prouve que pour tout $\eta \in (0, 1/3)$ et tout témoin $(P, C)$ de `JointRadicalBoundStmt` à $k = 2$, **`⌈1/η⌉ - 3 ≤ P.degreeOf 1`** ($\deg_Y P = \Omega(1/\eta)$), renforçant strictement `LockCJointRadical.jointRadicalBound_requires_poly_for_k_ge_two` (qui ne prouvait que la non-constance de $P$).
   - **Transfert #3 — Dualité de Wieferich–Silverman (`Even → OPN`, inconditionnel + `EffectiveABC`)** :  
     Tout premier isolé $\ell \ne P.p$ ($\ell \nmid 2e+1$) divisant $\sigma(q^{2e})$ est nécessairement **Wieferich en base $q$** ($\ell^2 \mid q^{\ell-1} - 1$), et tout non-Wieferich **doit entrer en collision** avec une autre composante de $G(n)$ (séparé proprement de `descartesSpoof` via `61 ∥ σ(13²)` et éclairant le *spoof* de Voight $\sigma(3^4) = 11^2$). Sous `EffectiveABC` (et même *weak abc* jusqu'au seuil exact $\theta < \frac{2e+1}{e+2} \to 2$), la masse sans facteur carré de collision explose comme $q^{(2e-2-\varepsilon')/(1+\varepsilon)}$ dès $e \ge 2$.
   - **Transfert #4 — Ramanujan–Nagell (preuve pure Mathlib complète 1948) & Goormaghtigh–OPN en triple étage (`Even ↔ OPN`)** :  
     - $e = 1$ : classification **exacte inconditionnelle** $\sigma(q^2) = 2^k - 1 \iff q = 5 \wedge k = 5$ (pour $q$ premier impair) ;
     - $e \ge 2$ fixé : **finitude inconditionnelle** via Thue–Mahler (`TauCeti`) + preuve en 5 lignes de la séparabilité complexe de $X^{2e+1} + X - 2$ ;
     - tout $e \ge 2$ simultanément : **finitude effective en 15 lignes sous `EffectiveABC` 3-termes** via le triplet copremier $(q-2) + q^{2e+1} = (q-1)2^k \implies q^{2e-3} < K(1/3)$ !
   - **Transfert #5 — Anatomie des facteurs premiers de Mersenne $M_r \mid n$ dans un OPN** :  
     $M_r \ne P.p$, $M_r \equiv 7 \pmod{24}$, $v_3(\sigma(M_r^2)) = 1$, tout premier $\ell \ne 3$ divisant $\sigma(M_r^2) = \Phi_6(2^r)$ vérifie $\ell \equiv 1 \pmod{6r}$, d'où $3 \nmid n \implies M_r^4 \mid n$ et $e_{M_r} = 1 \wedge P.p \mid \sigma(M_r^2) \implies P.p \equiv 1 \pmod{12r}$.
   - **Transfert #6 — Moteurs analytiques OPN (`TauCeti` + GRH/ERH) $\to$ Mersenne (`OPN → Even`)** :  
     Nos moteurs OPN (`SelbergSieve`, `BrunTitchmarshEffectiveOPN` $C_{\text{BT}} = 3$, `PastenArakelovOPNBridge` `rad ≥ 6`, `GRHToExplicitPNTAP`, `GRHToEffectiveLinnik`, `PlattRecord`) livrent immédiatement sur Mersenne : densité $(1-\delta)\pi(x)$ inconditionnelle pour $P^-(M_p) > c\,p\log p$, $\sum_{q \mid M_p} 1/q \le (3\log p + 134)/(p-1)$ ($p \ge 350$), $P^+(M_p) \ge \frac{1}{300} p^2$ sous `abc`, Kovač–Luca / Erdős #893 $\tau(n) \le \omega(M_n) + 2$, Pasten $\operatorname{rad}(M_n) \ge \frac{1}{2} n^{\frac{1}{2C}\log\log n}$, Hasse $7/24$ bilatéral + exclusion $17/24$ sous ERH, et **décharge directe unifiée** depuis `GeneralizedRiemannHypothesisStmt` littéral (`MersenneGRHDirectDischarge.lean`) couplant Mersenne + OPN + explosion Super-Norton $K$ !

---

## 2. Architecture vérifiée et bilan quantitatif de la campagne (Audit zéro-confiance `PASS`)

```mermaid
flowchart LR
  subgraph PURE["Racine pur Mathlib v4.37.0 (7 modules, 8 188 lignes, 133 thms, 0 TauCeti)"]
    M1["EvenPerfectMersenneStructure\n(49 thms: GCD, Euler, SG, Gerono,\nWieferich, Wagstaff, 14 parfaits p<=607)"]
    M2["EvenPerfectABCAndBarriers\n(24 thms: EffectiveABC, Baker, Pasten,\nJRB deg>=ceil(1/eta)-3, Barriere M2)"]
    M3["RamanujanNagellPure\n(3 thms: Nagell 1948 complet\n+ sigma(q^2)=M_k <=> q=5,k=5)"]
    M4["EvenPerfectToOPNBridges\n(25 thms: Wieferich-Silverman, QR Tier C\nq0%12=1, Goormaghtigh, M_r|n, 6n<=rad^2<8n)"]
    M5["EvenPerfectGRHAndERH\n(19 thms: GRH 50%, Linnik simultane,\nHasse 7/24 & 17/24, Hooley F2[T], Barriere M3)"]
    M6["EvenPerfectLockBQRBridge\n(8 thms: 2^-|T| Lock B, p%3=2=>3 not in S_p,\nAnkeny GRH)"]
    M7["EvenPerfectMasterSynthesis\n(5 thms: count(127)=12 exact\n+ Parties E1, E2, E3, E4)"]
    M1 --> M2
    M1 --> M4
    M2 --> M4
    M3 --> M4
    M1 --> M5
    M4 --> M6
    M1 --> M7
    M2 --> M7
    M3 --> M7
    M4 --> M7
    M5 --> M7
  end

  subgraph TC["Compagnon TauCeti v4.37.0 Track 4 (4 modules, 4 857 lignes, 64 thms)"]
    T1["MersenneZsigmondyAndPasten\n(33 thms: Zsigmondy, Kovac-Luca #893,\nStormer, Pasten rad>=6, BT C=3 P^+>=p^2/300, GRH 8p)"]
    T2["MersenneSelbergLPWAndGoormaghtigh\n(16 thms: Selberg (1-delta)pi(x) P^->c p log p,\nThue-Mahler Goormaghtigh, Platt p<=50000)"]
    T3["Track4MasterSynthesis\n(10 thms: I(M_p)->1, LPW vs M_Mp,\nsum 1/q <= (3 log p + 134)/(p-1))"]
    T4["MersenneGRHDirectDischarge\n(5 thms: decharge directe depuis\nGeneralizedRiemannHypothesisStmt litteral)"]
    T1 --> T3
    T2 --> T3
    T1 --> T4
  end

  subgraph EXT["Conjectures & bibliotheques externes"]
    E_RH["riemann-hypothesis v4.37.0\n(RH, GRH)"]
    E_OAI["openai/math v4.34.1\n(abc, JRB, ERH/Hecke/Artin)"]
    E_PAL["Palomar 2026 & arXiv 2024-2026\n(Pasten, Kovac-Luca #893, Grantham, Graves-Weiss)"]
  end

  E_RH -.-> T4
  E_RH -.-> M5
  E_OAI -.-> M2
  E_OAI -.-> M5
  E_PAL -.-> T1
  E_PAL -.-> M2
```

### Tableau d'inventaire complet (verdict indépendant `proof-auditor` : **`PASS`**, `11/11` modules)

| # | Module Lean `v4.37.0` | Environnement | Lignes | Thms publics | Lemmes priv. | Defs `@[expose]` | `-DwarningAsError` | Pureté `#print axioms` |
| :-: | :--- | :---: | --: | --: | --: | --: | :-: | :-: |
| 1 | [`EvenPerfectMersenneStructure.lean`](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean) | Racine pur Mathlib | `1 084` | `49` | `12` | `2` | `EXIT 0` (`4.0s`) | `49/49` standard |
| 2 | [`EvenPerfectABCAndBarriers.lean`](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean) | Racine pur Mathlib | `1 809` | `24` | `23` | `3` | `EXIT 0` (`5.3s`) | `24/24` standard |
| 3 | [`RamanujanNagellPure.lean`](../strategy/Strategy/Proofs/RamanujanNagellPure.lean) | Racine pur Mathlib | `853` | `3` | `34` | `0` | `EXIT 0` (`4.4s`) | `3/3` standard |
| 4 | [`EvenPerfectToOPNBridges.lean`](../strategy/Strategy/Proofs/EvenPerfectToOPNBridges.lean) | Racine pur Mathlib | `1 799` | `25` | `13` | `0` | `EXIT 0` (`5.5s`) | `25/25` standard |
| 5 | [`EvenPerfectGRHAndERH.lean`](../strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean) | Racine pur Mathlib | `1 623` | `19` | `12` | `8` | `EXIT 0` (`6.5s`) | `19/19` standard |
| 6 | [`EvenPerfectLockBQRBridge.lean`](../strategy/Strategy/Proofs/EvenPerfectLockBQRBridge.lean) | Racine pur Mathlib | `480` | `8` | `6` | `2` | `EXIT 0` (`4.3s`) | `8/8` standard |
| 7 | [`EvenPerfectMasterSynthesis.lean`](../strategy/Strategy/Proofs/EvenPerfectMasterSynthesis.lean) | Racine pur Mathlib | `540` | `5` | `7` | `0` | `EXIT 0` (`4.0s`) | `5/5` standard |
| **—** | **Sous-total Racine (0 `TauCeti`)** | **7 modules** | **`8 188`** | **`133`** | **`107`** | **`15`** | **`7/7 EXIT 0`** | **`133/133` (100 %)** |
| 8 | [`MersenneZsigmondyAndPasten.lean`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean) | `TauCeti` Track 4 | `1 484` | `33` | `12` | `1` | `EXIT 0` (`10.5s`) | `33/33` standard |
| 9 | [`MersenneSelbergLPWAndGoormaghtigh.lean`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneSelbergLPWAndGoormaghtigh.lean) | `TauCeti` Track 4 | `1 714` | `16` | `24` | `1` | `EXIT 0` (`11.1s`) | `16/16` standard |
| 10 | [`Track4MasterSynthesis.lean`](../overnight/tauceti_lab/OvernightLab/Track4/Track4MasterSynthesis.lean) | `TauCeti` Track 4 | `955` | `10` | `7` | `1` | `EXIT 0` (`5.0s`) | `10/10` standard |
| 11 | [`MersenneGRHDirectDischarge.lean`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneGRHDirectDischarge.lean) | `TauCeti` Track 4 | `704` | `5` | `10` | `0` | `EXIT 0` (`4.2s`) | `5/5` standard |
| **—** | **Sous-total `TauCeti` Track 4** | **4 modules** | **`4 857`** | **`64`** | **`53`** | **`3`** | **`4/4 EXIT 0`** | **`64/64` (100 %)** |
| **Σ** | **TOTAL CAMPAGNE** | **11 modules** | **`13 045`** | **`197`** | **`160`** | **`18`** | **`11/11 EXIT 0`** | **`197/197` (100 %)** |

**Garanties d'intégrité vérifiées par `proof-auditor` :**
- `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `0` nouvelle `instance` globale (`IMP-06`), `0` tactique interactive, `0` `simp` non terminal sur les `11` modules ;
- Strictement `2` `sorry` dans tout le dépôt racine (`PerfectNumber/OddPerfect.lean:17` et `PerfectNumber/EvenPerfect.lean:364`) ;
- `0` octet modifié dans `PerfectNumber/`, `assumptions/`, `lakefile.toml`, `lean-toolchain`, `scripts/verify_all.sh`, `OvernightLab.lean`, et `OvernightLab/Track{1,2,3}/` ;
- Tous les fichiers respectent la limite Palomar `< 10 000` lignes (maximum `1 809` lignes).

---

## 3. Les 5 grands axes de recherche sur l'infinité des parfaits pairs (Mersenne)

### 3.1 Axe A — Structure algébrique, cyclotomique, Lucas–Lehmer, Gerono & Wieferich (`[PROVED IN LEAN]`, 100 % inconditionnel)

1. **PGCD exact & coprimalité par paires** :
   - `mersenne_gcd_eq` ([`EvenPerfectMersenneStructure.lean:95`](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L95)) et `mersenne_gcd_eq_tauceti` ([`MersenneZsigmondyAndPasten.lean:99`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L99), via `TauCeti.lucasU_three_two_eq_mersenne` & `gcd_lucasU`) : $\gcd(M_m, M_n) = M_{\gcd(m, n)}$, d'où $M_m \mid M_n \iff m \mid n$, coprimalité des $M_p$ premiers distincts, unicité de l'exposant premier divisé par un premier $q$, infinité des diviseurs premiers distincts (`infinite_prime_divisors_of_mersenne_primes`, [L327](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L327)), et coprimalité par paires de la tour de **Catalan–Mersenne** (`catalanMersenne_pairwise_coprime`, [L387](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L387)).
2. **Théorème d'Euler–Lagrange & dichotomie de Sophie Germain** :
   - `euler_lagrange_mersenne_divisor` ([L196](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L196)) : pour tout premier impair $p$ (`p ≠ 2` strictement requis, $M_2 = 3$ violant mod $4$ et mod $8$) et tout $q \mid M_p$, $\operatorname{ord}_q(2) = p$, $q \equiv 1 \pmod{2p}$, $q \ge 2p+1$, et $q \equiv \pm 1 \pmod 8$.
   - `sophie_germain_mersenne_dichotomy` ([L406](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L406)) : si $p \ge 3$ et $2p+1$ sont premiers, alors $p \equiv 3 \pmod 4 \implies (2p+1) \mid M_p$ (composé dès **`p > 3`**, $M_3 = 7$ étant premier !), tandis que $p \equiv 1 \pmod 4 \implies (2p+1) \mid 2^p+1$ et $\operatorname{ord}_{2p+1}(2) = 2p$ (racine primitive !).
3. **Impossibilité pure-$\mathbb{N}$ de Gerono (1870)** :
   - `mersenne_not_perfect_power` ([L542](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L542)) : $\forall n \ge 2, k \ge 2, a,\; M_n \ne a^k$ (sans Catalan/Mihăilescu, par l'identité sans soustraction $2^n = (a+1)(1 + (a-1)\sum_{i<m} a^{2i+1})$ pour $k$ impair), d'où `isPrimePow_mersenne_iff` ([L615](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L615)) : $M_n$ est une puissance première si et seulement si $M_n$ est premier.
4. **Équivalence exacte Wieferich–Mersenne** :
   - `sq_dvd_mersenne_prime_iff_wieferich` ([L696](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L696)) et `wieferich_iff_sq_dvd_mersenne_prime` ([`MersenneZsigmondyAndPasten.lean:381`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L381)) : pour $p, q$ premiers avec $q \mid M_p$, **$q^2 \mid M_p \iff 2^{q-1} \equiv 1 \pmod{q^2}$**. Par coprimalité, une infinité de $M_p$ non sans facteur carré impliquerait une infinité de premiers de Wieferich (`mersenne_non_squarefree_inf_imp_wieferich_inf`, [L798](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L798)). *(Note computationnelle : les deux seuls premiers de Wieferich connus $\le 10^6$, $1093$ ($\operatorname{ord} = 364$) et $3511$ ($\operatorname{ord} = 1755$), ont un ordre composé et ne divisent aucun $M_p$ premier.)*
5. **Bang–Zsigmondy, Kovač–Luca (`arXiv:2506.04883` / Erdős #893) & Størmer (`TauCeti`)** :
   - `bang_zsigmondy_mersenne` ([`MersenneZsigmondyAndPasten.lean:129`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L129)) + contre-exemple unique $n = 6$ (`mersenne_six_no_primitive_divisor`, [L143](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L143)).
   - `kovac_luca_divisors_le_omega_add_two` ([L198](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L198)) : $\tau(n) \le \omega(M_n) + 2$ pour tout $n \ge 1$ (optimal à $n = 6$).
   - `mersenne_smooth_ncard_le` ([L246](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L246)) : $\#\{n \ge 1 \mid \operatorname{primeFactors}(M_n) \subseteq S\} \le |S| + 2$ (optimal à $S = \{3, 7\}$) ; finitude inconditionnelle des $M_n + k$ $S$-lisses pour tout $k \ne 1$ (`finite_shifted_mersenne_smooth`, [L543](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L543)), avec optimalité prouvée à $k = 1$ (`infinite_mersenne_add_one_smooth`, [L560](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L560)).
6. **Abondance $I(M_p) \to 1$, comptage exact `127 → 12` & 14 parfaits pairs certifiés ($p \le 607$)** :
   - `mersennePrimeExponentCount_127_eq_twelve` ([`EvenPerfectMasterSynthesis.lean:153`](../strategy/Strategy/Proofs/EvenPerfectMasterSynthesis.lean#L153)) : égalité exacte `# {p ≤ 127 prime | M_p prime} = 12`, et `fourteen_le_mersennePrimeExponentCount_607` ([`EvenPerfectMersenneStructure.lean:1059`](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L1059)) certifiant les 14 premiers nombres parfaits pairs jusqu'à $2^{606}(2^{607}-1)$ (366 chiffres !) via Lucas–Lehmer `norm_num` (`0 native_decide`).
   - `evenPerfectCount_le_primeCounting_log` ([`EvenPerfectMersenneStructure.lean:891`](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L891)) : `evenPerfectCount X ≤ π(⌊log₂ X / 2⌋ + 1)` (exponentiellement plus serré que Hornfeck–Wirsing).
   - `even_mersenne_candidate_abundancy_trichotomy` ([`Track4MasterSynthesis.lean:322`](../overnight/tauceti_lab/OvernightLab/Track4/Track4MasterSynthesis.lean#L322)) : tout $2^{p-1}M_p$ ($p$ premier impair) composé est strictement abondant tout en vérifiant $2 < I(2^{p-1}M_p) < 2\exp\bigl(\frac{\log 2}{2\log(2p+1)}\bigr) \to 2^+$, et `mersenne_full_divisor_reciprocal_sum_le` ([L753](../overnight/tauceti_lab/OvernightLab/Track4/Track4MasterSynthesis.lean#L753)) prouve $\sum_{q \mid M_p} 1/q \le \frac{3\log p + 134}{p - 1}$ pour tout $p \ge 350$.
   - `wagstaff_conjecture_imp_infinite_even_perfect` ([`EvenPerfectMersenneStructure.lean:836`](../strategy/Strategy/Proofs/EvenPerfectMersenneStructure.lean#L836)) + divergence logarithmique de la somme LPW (`lpw_heuristic_sum_diverges_log`, [`Track4MasterSynthesis.lean:413`](../overnight/tauceti_lab/OvernightLab/Track4/Track4MasterSynthesis.lean#L413)) face à la convergence géométrique des doubles-Mersenne (`double_mersenne_heuristic_sum_converges`, [L469](../overnight/tauceti_lab/OvernightLab/Track4/Track4MasterSynthesis.lean#L469)).

---

### 3.2 Axe B — `abc`, `EffectiveABC`, `BakerExplicitABC`, `Pasten Dec 2026` & `JointRadicalBound` (`[CONDITIONAL — PROVED IN LEAN]`)

1. **Décomposition sans carré / puissante (`EffectiveABCConjectureStmt K`)** :
   - `effective_abc_mersenne_{radical_lower,powerful_upper,sqfree_lower}` ([`EvenPerfectABCAndBarriers.lean:236-325`](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L236-L325)) : $2^n < K(\varepsilon)(2\operatorname{rad}(M_n))^{1+\varepsilon}$ et $\operatorname{pw}(M_n)^{1+\varepsilon} < 4^{1+\varepsilon} K(\varepsilon)^2 2^{2\varepsilon n}$, où chaque facteur premier de $\operatorname{pw}(M_p)$ ($p$ premier) est de Wieferich (`powerfulPart_mersenne_prime_all_wieferich`, [L218](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L218)).
   - **Avertissement épistémique crucial (`[OPEN BARRIER]`)** : contrairement au cas polynomial de Granville (1998), **`abc` n'implique PAS connueusement une infinité de $M_p$ sans facteur carré ($\operatorname{pw}(M_p) = 1$)** — il borne seulement $\operatorname{pw}(M_p) \ll_\varepsilon 2^{2\varepsilon p}$, compatible avec un carré de Wieferich de taille polynomiale en $p$ dans chaque $M_p$.
2. **`BakerExplicitABCStmt` sans tour d'exponentielles** :
   - `baker_explicit_abc_mersenne_subexp_rad_explicit` ([L394](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L394)) : erreur sous-exponentielle explicite $O(p\log\log p / \log p)$ via $\varepsilon = 1/\log(2p+1)$.
   - `baker_explicit_abc_mersenne_bounded_omega` ([L443](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L443)) : dès que $\omega(M_p) \le k$, borne **polynomiale** $\operatorname{pw}(M_p) < 16 C^2 e^{2(k+1)} p^{2(k+1)}$.
3. **Plus grand facteur premier $P^+(M_p)$ quadratique (surclassant Stewart 2013)** :
   - Pur Mathlib (`abc_mersenne_largest_prime_factor_quadratic_div_log`, [L693](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L693)) : sous `ABCConjectureStmt`, $P^+(M_p) \ge (1 - \delta)\log 2 \cdot p^2 / \log p$.
   - `TauCeti` + Brun–Titchmarsh $C_{\text{BT}} = 3$ (`mersenne_largestPrimeFactor_quadratic_of_abc`, [`MersenneZsigmondyAndPasten.lean:1083`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L1083)) : élimine le facteur $\log p$ pour obtenir **$P^+(M_p) \ge \frac{1}{300} p^2$** (surclassant largement Stewart 2013 $p \exp(\frac{\log p}{104\log\log p})$).
4. **Pasten déc. 2026 (`arXiv:2612.02284`, `PastenDec2026ABCStmt C` et variante `rad ≥ 6` `6,2011×` plus serrée)** :
   - `pasten_dec2026_mersenne_rad_log_loglog` ([`EvenPerfectABCAndBarriers.lean:796`](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L796)) & `mersenne_log_radical_ge_log_mul_log_log_pasten` ([`MersenneZsigmondyAndPasten.lean:723`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneZsigmondyAndPasten.lean#L723)) : **croissance super-polynomiale du radical** $\operatorname{rad}(M_n) \ge \frac{1}{2} n^{\frac{1}{2C}\log\log n}$ ($\forall A > 0,\; \operatorname{rad}(M_n) \gg_A n^A$) et $P^+(M_p) \ge \frac{1}{4C} p \log\log p$ ([L883](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L883)). *(Comparaison honnête : sur $\operatorname{rad}(M_n)$, Pasten écrase Stewart ; sur $P^+(M_p)$ sans borne sur $\omega$, Stewart reste plus fort que $p\log\log p$, Pasten reprenant l'avantage dès $\omega(M_p) = o(\log\log p)$.)*
5. **Verdict sur `JointRadicalBoundStmt`** :
   - Sur des tuples premiers distincts $(M_{p_i})$ : **gain nul** (`jointRadicalBound_mersenne_coprime_rad_eq`, [L1107](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L1107)), les $M_{p_i}$ étant copremiers deux à deux.
   - Sur les chaînes de divisibilité $(M_q, M_{mq})$ : **percée vers le Mur 2 OPN** (`jointRadicalBound_poly_degreeOf_ge_of_mersenne_chains`, [L1423](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L1423), §5.2).

---

### 3.3 Axe C — `RH` / `GRH` / `ERH`, Hasse $7/24$, Hooley–Artin, crible de Selberg & `PlattRecord`

1. **Crible de Selberg 2D uniforme — Rigorisation partielle inconditionnelle de Lenstra–Pomerance–Wagstaff (`[PROVED IN LEAN]`)** :
   - `sophie_germain_mersenne_killed_upper` ([`MersenneSelbergLPWAndGoormaghtigh.lean:1032`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneSelbergLPWAndGoormaghtigh.lean#L1032)) : les exposants tués par $2p+1 \mid M_p$ sont $O(x/(\log x)^2)$ (densité `0` dans $\pi(x)$).
   - **`mersenne_minFac_gt_p_log_p_density_arbitrary`** ([L1168](../overnight/tauceti_lab/OvernightLab/Track4/MersenneSelbergLPWAndGoormaghtigh.lean#L1168)) : pour **tout $\delta \in (0, 1)$**, $\exists c > 0, X_0$ tels que pour tout $x \ge X_0$, **au moins $(1 - \delta)\pi(x)$ premiers $p \le x$ satisfont $P^-(M_p) > c\,p\log p$** (battant la borne d'Euler $2p+1$ d'un véritable facteur $\log p$ sur une densité arbitrairement proche de $1$ !).
2. **Décharge directe depuis `GeneralizedRiemannHypothesisStmt` littéral (`[CONDITIONAL — PROVED IN LEAN]`)** :
   - En pur Mathlib ([`EvenPerfectGRHAndERH.lean`](../strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean)) sous `ExplicitGRHThetaAPStmt` / `EffectiveLinnikERHStmt`, ET **déchargé directement sans aucune hypothèse intermédiaire depuis `GeneralizedRiemannHypothesisStmt` littéral** dans [`MersenneGRHDirectDischarge.lean`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneGRHDirectDischarge.lean#L650) (`criticalStrip_grh_mersenne_and_opn_unified_master`) :
     - $\ge 50\,\%$ des premiers ($\theta(x)/2 - O(\sqrt{x}\log^2(8x))$) ne divisent **aucun** $M_m$ ($m$ impair) ;
     - $\ge 50\,\%$ des premiers ne divisent **aucun** $\sigma(q^{2e})$ OPN (uniforme pour tout premier impair $q$) ;
     - Existence d'un premier simultané $\ell \le C(\varphi(8\prod S)\log(8\prod S))^2$ ne divisant ni aucun $M_m$ impair ni aucun $\sigma(q^{2e})$ ($q \in S$) ;
     - Réservoir asymptotique mod $8p$ (`grh_mersenne_euler_pool_theta_asymptotic`) et plus petits candidats dans les deux branches $q \equiv 1, 7 \pmod 8$ ;
     - Couplage simultané avec l'explosion Super-Norton $K$ et $p_1(n) \le 8000\sqrt{\log n \cdot \log\log\log n / \log\log n}$ sur les OPN !
3. **Certification finie sans GRH via `PlattRecord` ($p \le 50\,000$)** :
   - `platt_mersenne_euler_nonprincipal_zero_strip` & `platt_mersenne_euler_no_real_siegel_zero` ([`MersenneSelbergLPWAndGoormaghtigh.lean:1662-1687`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneSelbergLPWAndGoormaghtigh.lean#L1662-L1687)) : bande critique sans zéro de Siegel et GRH vérifié jusqu'à $10^8/(8p)$ pour tous les caractères mod $8p$ ($p \le 50\,000$) sous seuls certificats finis de Platt (zéro GRH non prouvé !).
4. **Théorème bilatéral de Hasse (1966) $7/24$ + passage à $17/24$ & Hooley–Artin sur $\mathbb{F}_2[T]$ sous ERH** :
   - Sous `EffectiveChebotarevKummerERHStmt` (Lagarias–Odlyzko 1977 sur les corps de Kummer $L_{a,b} = \mathbb{Q}(\zeta_{2^a}, 2^{1/2^b})$ de degré exact $2^{a+b-2}$, sans aucun crible de queue !), nous prouvons les **deux côtés** du théorème de Hasse : `hasse_seven_twentyfourths_tendsto_of_erh` ($\theta_{\text{oddOrd}(2)}(x)/x \to 7/24$, [`EvenPerfectGRHAndERH.lean:1127`](../strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean#L1127)) et l'amélioration de l'exclusion Mersenne de $1/2$ à **`17/24`** (`erh_mersenne_nondiv_ge_seventeen_twentyfourths`, [L1182](../strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean#L1182)).
   - Sous `HooleyArtinPrimitiveRootERHStmt` (Hooley 1967 sous ERH), nous prouvons à la fois l'infinité à densité positive de non-diviseurs de Mersenne et d'OPN (`hooley_primitive_root_nondiv_mersenne_and_opn`, [L1324](../strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean#L1324)) **et l'analogue exact sur le corps de fonctions $\mathbb{F}_2[T]$ de `infinite_even_perfect`** : `infinite_irreducible_mersenne_poly_zmod2_of_hooley` ([L1480](../strategy/Strategy/Proofs/EvenPerfectGRHAndERH.lean#L1480), prouvant l'infinité des premiers $p$ tels que $\Phi_p(T) = (T^p - 1)/(T - 1)$ soit irréductible dans $\mathbb{F}_2[T]$ via `AdjoinRoot`, sans théorie de Galois lourde !).

---

## 4. Diagnostic exact des 4 barrières fondamentales bloquant `infinite_even_perfect` (Axe D)

| Barrière | Mécanisme mathématique | Statut formel dans `perfect-number` | Conséquence |
| :--- | :--- | :---: | :--- |
| **M1 — Sparsité exponentielle & parité de Selberg** | $\#\{M_p \le X\} \sim \frac{\log X}{\log 2 \cdot \log\log X}$ ($\theta = 0$ en niveau de distribution), et la barrière de parité de Selberg bloque $\Omega = 1$ vs $\Omega = 2$ même pour des suites denses. | `evenPerfectCount_le_primeCounting_log` **`[PROVED IN LEAN]`** + **`[OPEN BARRIER]`** | Aucun crible connu (Selberg, Bombieri–Vinogradov, Maynard–Tao, Friedlander–Iwaniec, Elliott–Halberstam) ne s'applique à $2^p - 1$ ; même $\Omega(M_p) \le r$ pour un $r$ fixé reste ouvert. |
| **M2 — Cécité radicale de `abc` / `Baker` / `Pasten` / `JRB`** | Tout ensemble fini $S$ de premiers tel que chaque $M_p$ ($p \in S$) soit **sans facteur carré** satisfait `EffectiveABC(K≡1)`, `Baker(C=1)`, `Pasten(C=1)` ET `JRB(C=1, η=0, P=1)` (via Weierstrass $\sum 2^{-p} \le 5/12 < 1/2$), qu'il soit premier ($\omega = 1$) ou composé ($\omega \ge 2$). | **`mersenne_abc_barrier_no_go`** + témoin *spoof* **`S₀ = {11, 23, 29}`** (`EvenPerfectABCAndBarriers.lean:1572,1781`) **`[PROVED IN LEAN]`** | Aucune conjecture de la famille *abc* / Vojta / courbes de Frey (dont le conducteur est $2\operatorname{rad}(M_p)$) ne peut distinguer un premier de Mersenne d'un semi-premier de Mersenne sans facteur carré. |
| **M3 — Coupure $\sqrt{X}$ de GRH/ERH face à $\sqrt{M_p} = 2^{p/2}$** | Le terme d'erreur GRH $2c\sqrt{X}\log^2(8pX)$ domine le terme principal $X/(2(p-1))$ sur toute la fenêtre initiale $[2p+1, 16c^2(p-1)^2]$, tandis qu'éliminer les diviseurs jusqu'à $\sqrt{M_p} = 2^{p/2}$ impose des indices de Kummer $k = \frac{q-1}{2p} \gg 2^{p/2}/(2p) \gg p^A$ ($\forall A$), exponentiellement hors portée de Chebotarev ERH. | **`grh_error_dominates_main_below_quadratic`** & **`grh_kummer_index_superpoly_at_sqrt_mersenne`** (`EvenPerfectGRHAndERH.lean:1542,1571`) **`[PROVED IN LEAN]`** | GRH et ERH ne contrôlent ni les premiers diviseurs $q \approx 2p+1$ ni la queue exponentielle jusqu'à $2^{p/2}$ ; seul l'analogue $\mathbb{F}_2[T]$ (où le critère est $\operatorname{ord}_p(2) = p-1$, linéaire en $p$) cède à ERH. |
| **M4 — Fossé heuristique-rigueur de Lenstra–Pomerance–Wagstaff** | La prédiction $\frac{e^\gamma}{\log 2}\log x$ repose sur l'indépendance des événements $\operatorname{ord}_q(2) = p$ sur toute la bande exponentielle $(c\,p\log p,\, 2^{p/2}]$. | `lpw_heuristic_sum_diverges_log` + `mersenne_minFac_gt_p_log_p_density_arbitrary` **`[PROVED IN LEAN]`** + **`[OPEN BARRIER]`** | Notre crible de Selberg rigorise le bas de bande jusqu'à $c\,p\log p$ ; tout l'intervalle $(c\,p\log p, 2^{p/2}]$ reste hors portée analytique. |

### Pistes spéculatives frontières (Axe E — toutes **`[OPEN BARRIER]`**)

1. **Analogues corps de fonctions & modules de Drinfeld** (`arXiv:2512.08060`, Alexis Lucas, déc. 2025) : notre preuve formelle de l'infinité sur $\mathbb{F}_2[T]$ sous ERH montre l'exacte séparation entre Frobenius polynomial et spécialisation à $T = 2$.
2. **Décompositions bilinéaires / multilinéaires pour suites exponentielles** : franchir M1 exigerait un analogue exponentiel des sommes de type II de Friedlander–Iwaniec / Maynard (entièrement inexistant à ce jour).
3. **Tours de Catalan–Mersenne / doubles-Mersenne** : coprimalité par paires prouvée (`catalanMersenne_pairwise_coprime`), mais heuristiquement **fini** (`double_mersenne_heuristic_sum_converges`).
4. **Hypothèse H de Schinzel / Bateman–Horn** : strictement polynomiale ; impliquerait l'infinité des $M_p$ **composés** (via Sophie Germain $p \equiv 3 \pmod 4$, également ouverte !), pas celle des $M_p$ premiers.

---

## 5. Matrice complète des ponts `Even/Mersenne ↔ OPN` (6 percées vérifiées + 4 réfutations)

### 5.1 Les 6 ponts authentiques formalisés en Lean `v4.37.0`

| # | Pont (`Sens`) | Théorèmes Lean clés vérifiés | Apport concret & statut |
| :-: | :--- | :--- | :--- |
| **1** | **Loi QR de Mersenne $\to$ Graphe $\sigma$, Tier C & Lock B (`Even → OPN`)** | [`EvenPerfectToOPNBridges.lean:814-953`](../strategy/Strategy/Proofs/EvenPerfectToOPNBridges.lean#L814-L953) (`tier_C_a_eq_one_q0_mod_twelve_eq_one`, `opn_no_two_cycle_of_mersenne_primes`) + [`EvenPerfectLockBQRBridge.lean:73-468`](../strategy/Strategy/Proofs/EvenPerfectLockBQRBridge.lean#L73-L468) (`opn_euler_gen_set_qr_density_collapse`, `opn_p_mod_three_eq_two_not_three_euler_gen`, `opn_euler_gen_missing_small_prime_of_ankeny_grh`) | **`[PROVED IN LEAN]`** (incond.) + **`[CONDITIONAL]`** (Ankeny GRH) : **`q₀ % 12 = 1`** dans Tier C $a = 1$, $p \equiv 2 \pmod 3 \implies 3 \notin S_p$, effondrement $2^{-|T|}$ du sous-groupe QR de $P.p$ sur Lock B, et borne $O(\log^2 P.p)$ sous GRH d'Ankeny. |
| **2** | **Chaînes de Mersenne $(M_q, M_{mq})$ $\to$ Mur 2 `Poly = 0` (`Even → OPN`)** | [`EvenPerfectABCAndBarriers.lean:1423`](../strategy/Strategy/Proofs/EvenPerfectABCAndBarriers.lean#L1423) (`jointRadicalBound_poly_degreeOf_ge_of_mersenne_chains`) | **`[PROVED IN LEAN]`** : prouve **$\deg_Y(P) \ge \lceil 1/\eta\rceil - 3 = \Omega(1/\eta)$** pour tout témoin de `JointRadicalBoundStmt` ($k = 2$), renforçant strictement `LockCJointRadical`. |
| **3** | **Dualité de Wieferich–Silverman (`Even → OPN`)** | [`EvenPerfectToOPNBridges.lean:201-659`](../strategy/Strategy/Proofs/EvenPerfectToOPNBridges.lean#L201-L659) (`geom_sum_sq_dvd_imp_wieferich`, `opn_isolated_prime_is_wieferich`, `opn_nonWieferich_prime_must_collide`, `silverman_opn_colliding_sqfree_mass_of_abc`, `silverman_opn_weak_abc_theta_lt_two`) | **`[PROVED IN LEAN]`** + **`[CONDITIONAL]`** : tout isolé $\ell \ne P.p$ ($\ell \nmid 2e+1$) est base-$q$ Wieferich ; sous `EffectiveABC` (ou *weak abc* $\theta < \frac{2e+1}{e+2}$), collision massive $U_q \gg q^{(2e-2-\varepsilon')/(1+\varepsilon)}$ dès $e \ge 2$ ; anti-*spoof* `descartesSpoof` (`61 ∥ σ(13²)`) & Voight (`σ(3⁴) = 11²`). |
| **4** | **Ramanujan–Nagell & Goormaghtigh–OPN (`Even ↔ OPN`)** | [`RamanujanNagellPure.lean:720-844`](../strategy/Strategy/Proofs/RamanujanNagellPure.lean#L720-L844) (`ramanujan_nagell_nat`, `sigma_odd_prime_sq_eq_mersenne_iff`), [`EvenPerfectToOPNBridges.lean:1032-1100`](../strategy/Strategy/Proofs/EvenPerfectToOPNBridges.lean#L1032-L1100) (`goormaghtigh_opn_abc_effective_finiteness`), [`MersenneSelbergLPWAndGoormaghtigh.lean:1626`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneSelbergLPWAndGoormaghtigh.lean#L1626) | **`[PROVED IN LEAN]`** ($e=1$ exact $q=5,k=5$ ; $e \ge 2$ fixé fini via Thue–Mahler ; lois $2$-adiques/mod 8) + **`[CONDITIONAL]`** ($q^{2e-3} < K(1/3)$ pour tout $e \ge 2$ via $(q-2)+q^{2e+1} = (q-1)2^k$). |
| **5** | **Facteurs $M_r \mid n$ & dichotomie mur radical $1/2$ (`Even ↔ OPN`)** | [`EvenPerfectToOPNBridges.lean:1210-1614`](../strategy/Strategy/Proofs/EvenPerfectToOPNBridges.lean#L1210-L1614) (`mersenne_prime_sigma_sq_anatomy`, `opn_mersenne_prime_factor_forces_three_dvd_and_mod_12r`, `even_perfect_exact_radical_identity`, `tier_C_iff_even_perfect_radical_dichotomy`, `infinite_even_perfect_obstructs_all_perfect_sub_half_radical`) | **`[PROVED IN LEAN]`** : $M_r \equiv 7 \pmod{24}$, $v_3(\sigma(M_r^2)) = 1$, $\ell \equiv 1 \pmod{6r}$, $3 \nmid n \implies M_r^4 \mid n$, $P.p \equiv 1 \pmod{12r}$ ; bande exacte $6n \le \operatorname{rad}(n)^2 < 8n$ vs Tier C $\operatorname{rad}(n)^2 < n$. |
| **6** | **Moteurs analytiques unifiés GRH/ERH/Pasten/Selberg (`OPN ↔ Even`)** | [`MersenneGRHDirectDischarge.lean:650`](../overnight/tauceti_lab/OvernightLab/Track4/MersenneGRHDirectDischarge.lean#L650) (`criticalStrip_grh_mersenne_and_opn_unified_master`), [`Track4MasterSynthesis.lean:857-915`](../overnight/tauceti_lab/OvernightLab/Track4/Track4MasterSynthesis.lean#L857-L915) | **`[PROVED IN LEAN]`** (Selberg, Kovač–Luca, `∑ 1/q`) + **`[CONDITIONAL]`** (GRH littéral unifiant exclusion $50\,\%$ Mersenne/OPN + Linnik simultané + mod $8p$ + Super-Norton OPN ; Pasten `rad ≥ 6` ; `C_BT = 3` + `abc`). |

### 5.2 Les 4 fausses pistes réfutées et écartées (`[REFUTED + COUNTEREXAMPLE]`)

| # | Fausse piste / hypothèse candidate | Contre-exemple ou réfutation exacte | Certifié en Lean / Python |
| :-: | :--- | :--- | :---: |
| **R1** | Omettre $\ell \nmid 2e+1$ dans le théorème de Wieferich généralisé | **`(q=23, e=10, ℓ=7)`** ($7^2 \mid \sigma(23^{20}), 7 \nmid 22, 23^6 \not\equiv 1 \pmod{49}$), **`(q=7, e=4, ℓ=3)`**, et base 2 **`(2, 10, 7)`** ($7^2 \mid M_{21}$). | **`[PROVED IN LEAN]`** (`even_odd_bridges_anti_spoof_and_sharpness_filter`) |
| **R2** | Remplacer `abc` par Pasten déc. 2026 dans Silverman ou dans la masse de collision OPN | Le seuil exact de *weak abc* ($c < K R^\theta$) est **$\theta < \frac{2e+1}{e+2} < 2$** (`silverman_opn_weak_abc_theta_lt_two`). À $\theta \ge 2$ (donc sous Pasten sous-exponentiel), une partie purement puissante $V_q = \sigma(q^{2e})$ satisfait déjà $R \approx c^{1/2}$. | **`[PROVED IN LEAN]`** (`EvenPerfectToOPNBridges.lean:659`) |
| **R3** | Caractériser inconditionnellement les parfaits pairs par $\operatorname{rad}(n)^2 \ge 4n$ (ou $\ge 6n$) ou interdire tout $2$-cycle dans $G(n)$ | Le record mondial `37/62` autorise encore $n^{37/62} > \sqrt{8n}$ ; `descartesSpoof` vérifie exactement **$\operatorname{rad}(N)^2 = 61\,N > 8N$** ; et $3 \leftrightarrow 13$ est un $2$-cycle valide ($13 \equiv 1 \pmod 4$). | **`[PROVED IN LEAN]`** (`EvenPerfectToOPNBridges.lean:1667`) |
| **R4** | Déduire Artin/Hooley depuis GRH de Dirichlet seul (`TauCeti.GRH`), ou casser le Mur 1 OPN via Silverman–OPN | Hooley (1967) exige ERH pour $\zeta_{K_k}$ sur des corps de Kummer non abéliens ; l'adversaire biparti `$s$-Split $Q$-Regular` du Mur 1 vérifie déjà $V_q = 1$ avec degré entrant $Q/2 \to \infty$. | **`[REFUTED + COUNTEREXAMPLE]`** (Agents 2, 3, 4) |

---

## 6. Feuille de route priorisée : meilleurs lemmes à démontrer ensuite (2027)

| Priorité | Axe & cible concrète | Prérequis / briques prêtes | Impact attendu (Pairs / OPN) | Statut |
| :-: | :--- | :--- | :--- | :---: |
| **H1-1** | **Intégration dans `Strategy/Proofs.lean` & `scripts/verify_all.sh` + découpe Palomar** | Nos 7 modules racine (`100 %` pur Mathlib, `133/133` purs, `< 1 810` lignes chacun) | Intégration propre dans la CI et préparation de 2 soumissions **Palomar 2027** (1. *Ramanujan–Nagell + Goormaghtigh–OPN + Mersenne-QR Tier C* ; 2. *Selberg LPW $(1-\delta)\pi(x)$ + Barrières M2/M3 + `JRB` $\deg_Y(P) \ge \lceil 1/\eta\rceil - 3$*). | Prêt (`~1 h`) |
| **H1-2** | **Décharge directe d'`AnkenyGRHLeastNonResidueStmt` depuis `TauCeti.GRH`** | `OvernightLab/Track2/GRHToEffectiveLinnik.lean` + caractère quadratique $\chi_{P.p}$ | Élimine la dernière hypothèse intermédiaire sur `opn_euler_gen_missing_small_prime_of_ankeny_grh` : lie directement GRH littéral à Lock B OPN ($S_p$ ne peut contenir tous les petits premiers $\le C\log^2 P.p$). | `[OPEN BARRIER]` (~400 LOC `TauCeti`) |
| **H1-3** | **Couplage Lock B : effondrement QR $2^{-\|S_p\|}$ + crible de Selberg / GRH sur `P.p`** | `EvenPerfectLockBQRBridge.lean` + `MersenneGRHDirectDischarge.lean` | Borner la taille de $|S_p|$ en fonction de $\log P.p$ dans `ResLockBAlpha5` / `ResLockBNot3` / `ResLockBAlphaGe17` via l'effondrement exponentiel $2^{-|S_p|}$ des classes résiduelles admissibles ! | `[OPEN BARRIER]` (piste OPN majeure) |
| **H1-4** | **Décharge inconditionnelle de Hasse $7/24$ dans `TauCeti` (sans ERH !)** | `TauCeti/NumberTheory/Chebotarev/Density/Chebotarev.lean` + tours de Kummer $L_{a,b}$ | Rend le théorème de Hasse $7/24$ et l'exclusion Mersenne à $17/24$ **100 % inconditionnels** (densité de Dirichlet / naturelle asymptotique) sur `TauCeti` ! | `[OPEN BARRIER]` (~500 LOC `TauCeti`) |
| **H1-5** | **Extension des certificats Lucas–Lehmer ($p \le 4423$) et borne de Stewart sur $P^+(M_p)$ via `LinearForms2Log`** | `LinearForms2Log/ComplexTwoLog.lean` + `EvenPerfectMersenneStructure.lean` | Rendre effective et inconditionnelle une croissance $P^+(M_p) > p \exp(c \frac{\log p}{\log\log p})$ (ou version 2-log simplifiée) en pur Mathlib. | `[OPEN BARRIER]` (~600–1 200 LOC) |
| **H2-1** | **Preuve complète de Hooley (1967) depuis `EffectiveChebotarevKummerERHStmt` + `BrunTitchmarsh` + grand crible (`TauCeti`)** | `TauCeti/Analysis/Fourier/LargeSieve` + `BrunTitchmarshEffectiveOPN` + `EvenPerfectGRHAndERH.lean` | Décharge `HooleyArtinPrimitiveRootERHStmt` directement depuis Chebotarev ERH, fermant la boucle complète ERH $\implies$ Artin $\implies$ infinité de $\Phi_p(T) \in \mathbb{F}_2[T]$ irréductibles ! | `[OPEN BARRIER]` (~1 500 LOC `TauCeti`) |
| **H2-2** | **Portage `v4.34.1 → v4.37.0` du pont ERH (`openai/math` Famille 384) & décharge de `PastenDec2026ABCStmt` via `TauCeti/Height/Arakelov/*`** | `external/bridges/CheckERH.lean` + `TauCeti/NumberTheory/Height/Arakelov/{BombieriVaaler,PolynomialValues}` | Décharge la chaîne ERH $\to$ Chebotarev effectif sur $K_{a,b}$ et rend inconditionnels nos théorèmes super-polynomiaux Pasten sur $\operatorname{rad}(M_n)$ et $\operatorname{rad}(n)$ OPN. | `[OPEN BARRIER]` (chantier 2027) |
| **H3** | **Briser les barrières M1–M4 (Mersenne) et Mur 1 / Mur 2 (OPN)** | Frontière mondiale ouverte | Exige des idées fondamentalement nouvelles au-delà de la théorie actuelle des cribles, de *abc*/Vojta et de GRH/ERH. | **`[OPEN BARRIER]`** |
