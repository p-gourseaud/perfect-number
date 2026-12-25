# Rapport de campagne 2h — Assaut conditionnel sur le Mur 1 & le Mur 2 (`OddPerfect`)

**Date :** 25 décembre 2026 (`21h07–23h00 CET`, branche `feat/categorical-bridges-opn`)  
**Dépôt racine :** [`perfect-number`](../README.md) — **Lean `v4.37.0` + Mathlib `v4.37.0`** (`100 %` pur Mathlib, zéro dépendance `TauCeti` dans [`lakefile.toml`](../lakefile.toml))  
**Vérification complète indépendante (`proof-auditor` : `PASS`) :** [`scripts/verify_all.sh`](../scripts/verify_all.sh) — exit code `0`, `lake build` (**8 635 jobs**), **164 modules** sous `-DwarningAsError=true`, **258 fichiers `.lean` cœur** (`0` primitive interdite, strictement les **2 `sorry` ouverts** `OddPerfect.lean:17` et `EvenPerfect.lean:364`), **922 / 922 vérifications `#print axioms`** strictement incluses dans `[propext, Classical.choice, Quot.sound]`, `0` nouvelle `instance` globale (`IMP-06`), `0` hypothèse *ad hoc* (`IMP-12`).

---

## Convention épistémique stricte

- **`[PROVED IN LEAN]`** : théorème 100 % inconditionnel compilé sous `-DwarningAsError=true`, `0 sorry`, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
- **`[CONDITIONAL — PROVED IN LEAN]`** : implication ou impossibilité démontrée en Lean `v4.37.0` (mêmes garanties de pureté) sous hypothèses **strictement standards** de la littérature (`ABCConjectureStmt`, `EffectiveABCConjectureStmt`, `JointRadicalBoundStmt`, `TruncatedVojtaSigmaSurfaceStmt`, `ExplicitGRHThetaAPStmt`, `PastenDec2026ABCStmt`, `OchemRaoUpdatedLowerBoundStmt`), **zéro prédicat OPN caché**.
- **`[NUMERICALLY VERIFIED]`** : vérification Python/SymPy bornée (jamais présentée comme preuve).
- **`[REFUTED + COUNTEREXAMPLE]`** : énoncé, piste ou conjecture réfuté (y compris formellement en Lean 4) — conservé comme garde-fou anti-hallucination.
- **`[OPEN BARRIER]`** : frontière mathématique ouverte subsistant à l’issue de la campagne.

---

## 1. Verdict honnête sur le problème principal

| Cible de la campagne | Verdict au 25 décembre 2026 | Étiquette |
| :--- | :--- | :---: |
| Résolution globale de `PerfectNumber.no_odd_perfect` | **NON PROUVÉE.** [`PerfectNumber/OddPerfect.lean`](../PerfectNumber/OddPerfect.lean#L17) reste strictement intact. | **`[OPEN BARRIER]`** |
| **Mur 1** — Destruction du monstre canonique iso-scalaire `(6, 10)`-birégulier (et de tout cœur biparti $(2e_A, 2e_B)$ avec $e_A < e_B$, uniformément en $\omega(n) \to \infty$ et à maille arbitraire) | **PROUVÉ EN LEAN** : 100 % inconditionnel (pur `ℕ`/`ZMod`) pour arêtes simples (`IsoScalarCyclotomicPeelingAndAvalanche`) et à **valuations arbitraires** sous `ABCConjectureStmt` + `JRB` rang 2 (`IsoScalarDirectedExcessAndJRBKill`), plus kill sans échelle de tout 2-cœur orienté borné ($\delta^- \ge 2$). *(Frontière résiduelle rétrécie aux graphes $\ge 3$-couleurs sous-additifs type `(6, 10, 12)` et cascades à fuites.)* | **`[PROVED IN LEAN]`** + **`[CONDITIONAL — PROVED IN LEAN]`** |
| **Mur 2** — Fermeture 0-`Poly` de Lock C ($\omega(d) = 3$, Mur structurel #2) & mur radical `1/2` / Tranche (ii) `3 ∤ n` | **PROUVÉ EN LEAN** : fermeture **100 % 0-`Poly`** de `q₀ = q_min` (`EffectiveABC` seul), du **Mur structurel #2** ($\omega(d)=3, e_0=3, q_0=q_{\max}$, zéro `JRB`), et de **tout $e_0 \ne 2$** à $g$ non borné ; record global 0-`Poly` `H1` **`4/7 + δ`** (`6/11 + δ` dès $e_0 \ge 3$) ; fermeture totale 0-`Poly` de la Tranche (ii) `3 ∤ n` pour $e_0 \ge 5$ (sans borne $s/g$, et **`→ False`** sous Ochem–Rao + `EffectiveABC` pour tout $e_0$ non borné) ; élimination `k = 2, 3` des trinômes sous `EffectiveABC` seul. *(Boîte noire `Poly = 0` générale en $k \ge 2$ formellement réfutée via Zhang / van der Corput / `CE-5`.)* | **`[CONDITIONAL — PROVED IN LEAN]`** + **`[REFUTED + COUNTEREXAMPLE]`** |
| **Lock B (`5 → 3` verrous)** & modèle *Staircase* | **Élimination totale de `ResLockBNot3` / `ResLockBAlphaGe17` NON PROUVÉE** (bloquée par le *Staircase* mixte et `P_η = 0`). **Percées prouvées** : télescopage de branches $\mathbb{Z}_p$ pur `ℕ` (perte réduite de $O(L^2)$ à $O(L)$), kill biparti du graphe de cofacteurs `$U_{\text{out}}$`, preuve 5 lignes $q \nmid (p+1)/2$, division par 2 du plafond sur $F_1, F_2$, et `JRB` rang `2, 3` indépendant de $|S_p|$ tuant le *Self-Feeding Staircase*. | **`[PROVED IN LEAN]`** + **`[CONDITIONAL — PROVED IN LEAN]`** + **`[OPEN BARRIER]`** |
| **Asymptotique $\omega(n) \to \infty$ / `$m$-Smooth`** | **PROUVÉ EN LEAN** : mur `$m$-Smooth` **`2/3`** sous `EffectiveABC` seul ($v_q+1 \le C_\delta P_1^{1/2+\delta}$, $P_1 \ge c_\delta (\log n)^{2/3-\delta}$), **décharge pur Mathlib zéro-intégrale des 3 ponts Super-Norton** depuis `ExplicitGRHThetaAPStmt c` (généralisée aux exposants $\mathcal{P}$-lisses non bornés), couloir global 0-`Poly` $c_\delta (\log n)^{2/3-\delta} \le P_1(n) \le C_\delta n^{4/13+\delta}$, et mur **100 % inconditionnel** hors Tier C $P.p \le p_1^{3 p_1} \implies p_1 \le 356 \land \omega \le 1554$. | **`[PROVED IN LEAN]`** + **`[CONDITIONAL — PROVED IN LEAN]`** |

---

## 2. Inventaire des 9 nouveaux modules formalisés (`13 894` lignes, `95` théorèmes publics, `0 sorry`)

| # | Front | Module (`.lean`) | Lignes | Thms | Pureté | Percées clés |
| :-: | :---: | :--- | ---: | ---: | :---: | :--- |
| 1 | **F1** | [`IsoScalarCyclotomicPeelingAndAvalanche.lean`](../strategy/Strategy/Proofs/IsoScalarCyclotomicPeelingAndAvalanche.lean) | `561` | `8` | `8/8` | **`[PROVED IN LEAN]`** (pur `ℕ`/`ZMod`, `0 ℝ`) : **kill du monstre `(6, 10)`-birégulier** (arêtes simples, tout $\omega$), *Dyadic Peeling* (`L_q = 1`), avalanche $\ell$-adique, bipartition forcée |
| 2 | **F1** | [`IsoScalarDirectedExcessAndJRBKill.lean`](../strategy/Strategy/Proofs/IsoScalarDirectedExcessAndJRBKill.lean) | `712` | `7` | `7/7` | **`[CONDITIONAL]`** : **kill complet `(6, 10)` à valuations arbitraires** (`ABC` + `JRB` rang 2), compression radicale orientée, **kill sans échelle des 2-cœurs orientés ($\delta^- \ge 2$)**, excès biparti iso-scalaire ($K_{2,3}$) |
| 3 | **F2** | [`LockCOmegaThreeZeroPolyHirzebruch.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyHirzebruch.lean) | `2 322` | `7` | `7/7` | **`[CONDITIONAL]`** : fermeture **100 % 0-`Poly`** de `q₀ = q_min` (`EffectiveABC` seul), **Mur structurel #2** (`e₀ = 3, q₀ = q_max`, zéro `JRB`), et **tout $e_0 \ne 2$** à $g$ non borné ; effondrement unifié de `ResLockCOmegaGe3G1 ∪ ResLockCOmegaGe3GGt1` |
| 4 | **F2** | [`RadicalWallHalfZeroPolyHirzebruch.lean`](../strategy/Strategy/Proofs/RadicalWallHalfZeroPolyHirzebruch.lean) | `2 284` | `8` | `8/8` | **`[PROVED]` + `[CONDITIONAL]`** : record global `H1` 0-`Poly` **`4/7 + δ`** (`6/11 + δ` dès $e_0 \ge 3$), déduplication `s_g` fermant **`3 ∤ n` Tranche (ii) $e_0 \ge 5$** sans borne $s/g$ (`TruncatedVojta` et `EffectiveABC` seul, **`→ False`** sous Ochem–Rao pour tout $e_0$ non borné), saut `+4` en `3 ∣ n` ($e_0 = 3$), Tranche (i) $2\operatorname{rad}^2 < 27 n$, Tranche (iii) Cas 1b `1/2 + δ` |
| 5 | **F2** | [`PolyDimThreeTrinomialAndRefutation.lean`](../strategy/Strategy/Proofs/PolyDimThreeTrinomialAndRefutation.lean) | `1 304` | `22` | `22/22` | **`[PROVED]` + `[CONDITIONAL]`** : miracle $q_i$-adique Pattern-A & borne archimédienne (tout $k$), élimination des trinômes dim `2, 3` sous `EffectiveABC` seul (couvrant `(7, 3, 3)`), **réfutations formelles Zhang, van der Corput et `CE-5`** |
| 6 | **F3** | [`LockBTelescopingAndCofactorGraph.lean`](../strategy/Strategy/Proofs/LockBTelescopingAndCofactorGraph.lean) | `2 468` | `13` | `13/13` | **`[PROVED]` + `[CONDITIONAL]`** : télescopage $\mathbb{Z}_p$ pur `ℕ` (perte $O(L)$), kill biparti graphe de cofacteurs `$U_{\text{out}}$`, preuve 5 lignes $q \nmid (p+1)/2$, plafond divisé par 2 sur $F_1, F_2$, `JRB` rang `2, 3` (constante `1/2` universelle), témoin $p = 1801$ |
| 7 | **F4** | [`CyclotomicOrderABCSmoothWall.lean`](../strategy/Strategy/Proofs/CyclotomicOrderABCSmoothWall.lean) | `1 135` | `8` | `8/8` | **`[PROVED]` + `[CONDITIONAL]`** : éclatement d’ordre cyclotomique $\sqrt{Y\log Y\log q}$, **mur `$m$-Smooth` `2/3`** sous `EffectiveABC` seul (finitude directe $\theta < 2/3$), Pasten $\log\log n \le c_0 \sqrt{P_1}\log P_1$ à $\tau(v_q+1) \le T_0$ |
| 8 | **F4** | [`GRHSuperNortonDischargeAndSmoothFiniteness.lean`](../strategy/Strategy/Proofs/GRHSuperNortonDischargeAndSmoothFiniteness.lean) | `2 525` | `18` | `18/18` | **`[PROVED]` + `[CONDITIONAL]`** : **décharge pur Mathlib zéro-intégrale des 3 ponts Super-Norton** depuis `ExplicitGRHThetaAPStmt c`, généralisation aux exposants $\mathcal{P}$-lisses non bornés, finitude $(1-\varepsilon)p_1^2$ & $D < 2$, et **mur inconditionnel hors Tier C $P.p \le p_1^{3 p_1} \implies p_1 \le 356 \land \omega \le 1554$** |
| 9 | **All** | [`WallOneConditionalSynthesis.lean`](../strategy/Strategy/Proofs/WallOneConditionalSynthesis.lean) | `583` | `4` | `4/4` | **Convergence (Synergie inter-fronts + Parties X, Y, Z)** : couloir global 0-`Poly` $c_\delta (\log n)^{2/3-\delta} \le P_1(n) \le C_\delta n^{4/13+\delta}$ + trilemme GRH × Pasten × `abc` **0 hypothèse pont OPN** + filtres anti-*spoof* unifiés |
| **Total** | **F1–F4** | **9 modules (tous `< 2 600` L)** | **`13 894`** | **`95`** | **`95/95`** | **`0 sorry`, `0` warning, `922/922` axiomes purs dans `verify_all.sh`** |

---

## 3. Garde-fous anti-hallucination & réfutations majeures `[REFUTED + COUNTEREXAMPLE]`

La discipline *Devil's Advocate* systématique (3 probers + audit noyau Lean) a intercepté et réfuté **8 fausses pistes et 2 bogues `IMP-12` critiques** avant toute intégration :

1. **`TruncatedVojtaHirzebruchStmt`** *(supprimé de [`ExternalConjectures.lean`](../assumptions/Assumptions/ExternalConjectures.lean))* : réfuté directement dans le noyau Lean (`F(x) = x^4, x = 2^k, g = x^4 ⇒ 2^{2k} ≤ 4 C`). Seul `TruncatedVojtaSigmaSurfaceStmt` (vérifié optimal à `2e - 1` par famille de Pell sur $e = 4$) a été conservé.
2. **`SiegelTwoVarPowerCurveStmt`** *(`PolyPlaneEliminationTwoVar.lean` archivé dans `proofs_or_notes/scratch/`)* : réfuté inconditionnellement par `zhangPoly` (Zhang 2014 / Maynard–Tao 2013) et implique la finitude des nombres premiers jumeaux (`blackbox_two_var_poly_elim_imp_finite_twin_primes`).
3. **Élimination boîte noire `Poly = 0` en dim $k = 3$ & `JRB` sans polynôme en dim $k = 2$** : formellement réfutés dans [`PolyDimThreeTrinomialAndRefutation.lean`](../strategy/Strategy/Proofs/PolyDimThreeTrinomialAndRefutation.lean) par `threeAPPolyThreeVar` (van der Corput 1939) et **`CE-5`** (`not_poly_free_jrb_dim2_at_one_eighteenth`, chaînes cyclotomiques $q_1 = q_0^2 + q_0 + 1$ à $q_0 - 1$ lisse).
4. **Frey/Szpiro (`LockBFreyCurve`) & Rédei 4-rang + Littlewood GRH sur Lock B** : réfutés par analyse d’échelle ($s_A, s_B \approx p^k \implies N(E)^6 \gg |\Delta|$ et $\max_d 4^{\omega(d)}/\sqrt{d} = 23{,}6 \ll \sqrt{d_A}$).
5. **Relèvements de Hensel petits en $\mathbb{Z}_p$** : contre-exemple algébrique exact $p = 1801$ ($d_0 = 73, d_1 = 147, d_2 = 441, d_3 = 1470 < 1801$), certifié dans `LockBTelescopingAndCofactorGraph.lean`.
6. **Réciprocité locale (`2, 3, 4`-ième), `UniformMordell` seul & `CyclotomicInDegreeBarrier` sur sommet générique** : insuffisants seuls contre les graphes iso-scalaires `(6, 10)` (ratio empirique Poisson `0,92–1,01` sur `5 132` premiers), ce qui a orienté Front 1 vers la percée du **sommet maximal $r_{\max}$** + *Dyadic Peeling* (`L_q = 1`).
7. **Couplage naïf `L_q ≤ 2^(2e_A)` × coquilles dyadiques** : contre-exemple exact `(r = 43, r_max = 83)` intercepté avant formalisation, corrigé par `L_q = 1` dans `iso_scalar_dyadic_bandwidth_peeling`.
8. **Modèles jouets survivants exactement cartographiés (`[OPEN BARRIER]`)** :
   - **Mur 1 résiduel** : graphes iso-scalaires $\ge 3$-couleurs sous-additifs à grande maille (type tripartite `(6, 10, 12)`), cascades à fuites $|A_{\text{leak}}| \ge 2(e_B - e_A)$ sur bandes polynomiales larges, et cœurs monochromatiques à $v_\ell(n) \to \infty$.
   - **Lock B résiduel** : *Staircase* mixte à chemins de longueur 2 asymétriques ($v_a, v_b = O(1), v_c = L$) + lieu exceptionnel `P_η = 0`.
   - **Asymptotique `$m$-Smooth` résiduel** : étalement super-quadratique dans Tier C ($D > 2$, $|H_K| \ge p_1^2$), frontière exacte `2/3` ($Y \approx (\log n)^{2/3}$), et petit $p_1 \in \{3, 5, 7\}$ fixé avec $\omega(n) \to \infty$.
   - **Exact Tier C résiduel** : Tranche (i) $v = 1$ (repunit base 3, $1$-restreint), Tranche (ii) $e_0 \in \{2, 3\}$ ($3 \nmid n$) ou $P.v = 1$ ($3 \mid n$), et Tranche (iii) Cas 1b (type Wieferich $q_0^2 \mid \Phi_5(r)$, 0 solution trouvée jusqu’à $q_0 \le 200\,000$).
