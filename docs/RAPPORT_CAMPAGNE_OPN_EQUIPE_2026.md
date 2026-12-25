# Rapport de campagne multi-agents sur les nombres parfaits impairs (OPN)

**Date :** 25 décembre 2026  
**Dépôt racine :** [`perfect-number`](../README.md) — **Lean `v4.37.0` + Mathlib `v4.37.0`** (`100 %` pur Mathlib dans `strategy/`, `0` axiome non standard)  
**Vérification complète :** [`scripts/verify_all.sh`](../scripts/verify_all.sh) — `lake build` (**8137 jobs**), **104 modules** sous `-DwarningAsError=true`, **200 fichiers Lean principaux** (`0` primitive interdite, strictement les **2 `sorry` ouverts**), **445 vérifications `#print axioms`** strictement incluses dans `[propext, Classical.choice, Quot.sound]`, et double audit indépendant zéro-confiance (`proof-auditor` : **PASS**).

---

## Convention épistémique stricte

- **`[PROVED IN LEAN]`** : théorème 100 % inconditionnel compilé sous `-DwarningAsError=true`, `0 sorry`, `0` primitive interdite, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
- **`[CONDITIONAL — PROVED IN LEAN]`** : implication formellement démontrée en Lean 4 (mêmes garanties de pureté axiomatique) sous hypothèse explicite non masquée.
- **`[NUMERICALLY VERIFIED]`** : calcul Python/C/GMP/SymPy vérifié sur un domaine fini explicitement borné (jamais présenté comme preuve).
- **`[REFUTED + COUNTEREXAMPLE]`** : piste ou conjecture réfutée par contre-exemple ou analyse structurelle.
- **`[OPEN BARRIER]`** : conjecture ouverte ou mur structurel non franchi.

---

## 1. Verdict honnête sur `PerfectNumber.no_odd_perfect`

| Question | Verdict au 25 décembre 2026 | Statut |
| :--- | :--- | :---: |
| Résolution inconditionnelle de `PerfectNumber.no_odd_perfect` | **NON PROUVÉE.** [`PerfectNumber/OddPerfect.lean`](../PerfectNumber/OddPerfect.lean) et [`PerfectNumber/EvenPerfect.lean`](../PerfectNumber/EvenPerfect.lean) restent strictement intacts. | **`[OPEN BARRIER]`** |
| Fermeture conditionnelle via `abc` / `EffectiveABC` / `JRB` / `Baker` / `RH`–`GRH`–`ERH` / Ochem–Rao ($N > 10^{2200}$) sur les 6 verrous résiduels | **NON PROUVÉE.** Les 5–6 verrous résiduels capturent le régime de rang non borné ($\alpha, |S_p|, \omega(d) \to \infty$), la borne finie $B$ de `AssemblyStatus` Part A dépasse $10^{10^{210}} \gg 10^{2200}$, et GRH/ERH ne borne que $p_1$/Linnik, pas $\omega(n)$ par le haut. | **`[OPEN BARRIER]`** |
| Audit de `SelfContainedOddProductABCStmt` (`TierCCorridorCrushAndNoOpnReduction` Block 5) | **Hypothèse quasi-tautologique** : elle implique la finitude des carrés impairs $\sigma$-clos ($v_2 = 0$), une borne sur $p$ pour $\alpha \ge 5$, et la bande étroite de Dris pour $\alpha = 1$ ; de plus, les systèmes $\sigma$-clos impairs ($v_2 \in \{0, 1\}$) sont empiriquement **vides** pour $q \le 10^6, a \le 12$. | **`[CONDITIONAL — PROVED IN LEAN]`** + **`[NUMERICALLY VERIFIED]`** |

---

## 2. Résultats majeurs formalisés en Lean 4 (**18 modules, 9 011 lignes, 261 théorèmes**)

### 2.1 Percées inconditionnelles autour de la conjecture de Dris et du pivot d'Euler (`[PROVED IN LEAN]`)

- **[`NoTwoCycleDrisD1.lean`](../strategy/Strategy/Proofs/NoTwoCycleDrisD1.lean)** *(881 lignes, 15 théorèmes)* :
  - **`notwo_D1`** *(tout NPI, tout $\alpha \equiv 1 \pmod 4$, tout $|S_p|$)* :
    $$4 \cdot 9^{\alpha - 1}\, p^{2\alpha + 1} < 625 \cdot 16^{\alpha - 1}\, m^4.$$
  - **`notwo_D2_alpha_five`** *(tout NPI avec $\alpha = 5$, tout $|S_p|$)* :
    $$p^{11} < 1561\, m^4 \qquad \text{et} \qquad p^{21} < 1561\, n^2$$
    (soit $p < 1{,}42\, n^{2/21}$, améliorant l'exposant trivial $n^{1/5}$ d'un facteur $2{,}1\times$ sans aucune hypothèse sur $|S_p|$).
  - **`notwo_B2_large_q_dris`** *(pivot unique $S_p = \{q\}$, $\alpha \ge 5$, $q \ge p + 2$)* : **$p^\alpha < m$** (inégalité complète de Dris).
- **[`NoTwoCycleDris.lean`](../strategy/Strategy/Proofs/NoTwoCycleDris.lean)** *(832 lignes, 20 théorèmes)* :
  - **`notwo_A3`** *(tout $\alpha \ge 5$, absence de 2-cycle $H = \prod_{q \in S_p} q^{v_q(\sigma(p^\alpha)/2)} = 1$)* : **$p^\alpha < m$**.
  - **`notwo_general`** *(identité et inégalité générales pour tout $H \ge 1$)* : $H \cdot K \cdot \sigma(b^2) = Q^2 T$ et $K T p^{2\alpha} < 4 H m^2$.
  - **`notwo_B1` & `notwo_B2`** *(pivot unique $S_p = \{q\}$, $\alpha \ge 5$)* : $q^{v_q(h)} \mid (q-1)k + p$ dans $\mathbb{Z}$, et $p^{2\alpha - 1} < 6 m^2$ ($< 5 m^2$ dès $q \ge 5$).
- **[`EulerPrimePivotPack.lean`](../strategy/Strategy/Proofs/EulerPrimePivotPack.lean)** *(331 lignes, 22 théorèmes)* :
  - Exploite directement la primalité de $p$ (échoue sur le *spoof* de Descartes) : ordre $d = \operatorname{ord}_p(q) \mid 2e+1$, $d > 1 \implies 4d \mid p - 1$ et $p \ge 13$ (`pivot_pack_b`), $q$ puissance $2^k$-ième modulo $p$ pour tout $k$ (`pivot_pow_two_pow`, `pivot_fourth_power`), formule exacte LTE `pivot_valuation`, et unicité du pivot pour $\alpha = 1$ (`pivot_params_unique_pivot`).

### 2.2 Flux des nombres premiers de Fermat, barrière multi-$\ell$ et connexité forte du graphe $\sigma$ (`[PROVED IN LEAN]`)

- **[`EulerSupportAndFlowLaws.lean`](../strategy/Strategy/Proofs/EulerSupportAndFlowLaws.lean)** *(347 lignes, 9 théorèmes)* :
  - **`exists_odd_val_sigma_euler_of_alpha_ge_five`** : pour $\alpha \ge 5$, $\sigma(p^\alpha)$ possède toujours un diviseur premier impair $r \ne p$ de valuation impaire.
  - **`fermat_flux_law`** : loi de conservation exacte pour tout nombre premier de Fermat $F = 2^k + 1$ ($k > 0$) :
    $$v_F(n) = \mathbf{1}_{p \equiv -1\,[F]}\, v_F(p+1) + \mathbf{1}_{p \equiv \pm 1\,[F]}\, v_F(\alpha+1) + \sum_{q \mid n,\, q \ne p,\, q \equiv 1\,[F]} v_F(a_q + 1).$$
- **[`FermatFluxBounds.lean`](../strategy/Strategy/Proofs/FermatFluxBounds.lean)** *(535 lignes, 13 théorèmes)* :
  - **`max_primeFactor_ne_fermat`** & **`fermat_lt_exists_primeFactor`** *(sans aucune hypothèse sur $p \bmod F$)* : le plus grand facteur premier $P_1(n)$ d'un NPI n'est **jamais** un premier de Fermat ; plus précisément $F \mid n \implies \exists r \mid n,\; 2F - 1 \le r$ ($2F+1 \le r$ pour $F \ge 5$, $6F-1 \le r$ pour $F \ge 17$).
  - **`fermat_size_bound_sharp`** : si $F \mid n$, $F \ne p$, $p \not\equiv \pm 1 \pmod F$, alors $F^2 (2F+1)^{2(F-1)} \le n$ ($6F+1$ pour $F \ge 17$) et $\Omega(n) \ge 2F + 1$.
  - **`fermat_17_sharp_bounds`** : $17^2 \cdot 103^{32} \le n$, **$10^{66} < n$**, **$\Omega(n) \ge 35$**.
  - **`fermat_257_sharp_bounds`** : $257^2 \cdot 1543^{512} \le n$, **$10^{1637} < n$**, **$\Omega(n) \ge 515$**.
- **[`SigmaGraphConnectivityAndFlow.lean`](../strategy/Strategy/Proofs/SigmaGraphConnectivityAndFlow.lean)** *(418 lignes, 11 théorèmes)* :
  - **`sigma_graph_strongly_connected_of_perfect`** : le graphe orienté des diviseurs $\sigma$ sur les facteurs premiers de tout nombre parfait est **fortement connexe**.
  - **`exists_prime_dvd_mod_one`** & **`prod_sigmaQ_dvd`** : loi de flux cyclotomique modulo tout premier impair $\ell \nmid n$.
- **[`MultiEllSmoothBarrier.lean`](../strategy/Strategy/Proofs/MultiEllSmoothBarrier.lean)** *(271 lignes, 16 théorèmes)* & **[`MultiEllCorollaries.lean`](../strategy/Strategy/Proofs/MultiEllCorollaries.lean)** *(169 lignes, 10 théorèmes)* :
  - **`partPow_avoidSet_dvd_euler_form`** : pour tout ensemble fini $\mathcal{P}$ de premiers impairs ($2 \notin \mathcal{P}$), la partie $\prod_{r \in S_{\text{av}}(\mathcal{P})} r^{a_r}$ (où $r \notin \mathcal{P}$ et $r \not\equiv 1 \pmod \ell$) ne dépend que des parties $\mathcal{P}$-libres $b_q$ de $a_q + 1$.
  - **`pivot_not_mem_avoidSet`** : pour $\alpha = 1$ et exposants $\mathcal{P}$-friables hors $p$, le pivot unique $q^*$ ne peut appartenir à $S_{\text{av}}(\mathcal{P})$.

### 2.3 Incidence $\sigma$, orientation QR, lois de parité, ablation de primalité et modules Mur-1 (`[PROVED IN LEAN]`)

- **[`SigmaIncidence.lean`](../strategy/Strategy/Proofs/SigmaIncidence.lean)** *(229 lignes, 9 théorèmes)* : `valuation_conservation`, `even_val_of_ne_euler`, `parity_cover`, `support_nonempty` (via Ljunggren pour $q \ge 5$), `pivot_parity`, `collision_or_pivot`.
- **[`SigmaQROrientation.lean`](../strategy/Strategy/Proofs/SigmaQROrientation.lean)** *(89 lignes, 5 théorèmes)* : `legendreSym_eq_one_of_dvd_sigma_even` et `no_two_cycle_odd_perfect` (aucun 2-cycle entre premiers $\equiv 3 \pmod 4$).
- **[`CharacterParityLaws.lean`](../strategy/Strategy/Proofs/CharacterParityLaws.lean)** *(511 lignes, 23 théorèmes)* : loi de parité mod 8 (`parity_law_mod8`), existence forcée d'un premier $\equiv 3 \pmod 4$ divisant $m$ (`forced_three_mod_four_prime`), loi mod 3 pour $3 \nmid n$ (`mod_three_law`), critères exacts $3 \mid \sigma(q^{2e})$ et $5 \mid \sigma(q^{2e})$.
- **[`ClassicalGapFillers.lean`](../strategy/Strategy/Proofs/ClassicalGapFillers.lean)** *(264 lignes, 23 théorèmes)* : obstructions locales unifiées $\ell \nmid n$ pour $\ell \in \{3, 5, 7\}$ sur $p$, $\alpha$ et $m$ (`euler_prime_of_not_three_dvd`, `three_not_dvd_forces_exponent_class`, etc.).
- **[`PrimalityAblation.lean`](../strategy/Strategy/Proofs/PrimalityAblation.lean)** *(176 lignes, 8 théorèmes)* : structure `FormalParams` sans primalité de $p$, instanciation machine-vérifiée du *spoof* de Descartes (`198585576189 = 22021 \cdot 3003^2`) prouvant que `formal_valuation_conservation` est *spoof-valide* tandis que `even_val_of_ne_euler` échoue en $r = 61$, plus vérification signée du *spoof* de Voight (`P = -127`).
- **[`DeficiencyIdentity.lean`](../strategy/Strategy/Proofs/DeficiencyIdentity.lean)** *(43 lignes, 2 théorèmes)* : identité de déficience $\sigma(m^2) + d\,\sigma(p^{\alpha - 1}) = 2 m^2$.
- **[`SelfContainedSigmaGraphObstructions.lean`](../strategy/Strategy/Proofs/SelfContainedSigmaGraphObstructions.lean)** *(1 367 lignes, 12 théorèmes)* & **[`PrimePowerCyclotomicConservation.lean`](../strategy/Strategy/Proofs/PrimePowerCyclotomicConservation.lean)** *(1 691 lignes, 23 théorèmes)* : obstructions constructives Mur-1 (`selfContained_card_ge_three`, `odd_perfect_divisors_card_le_omega`, `selfContained_v2_zero_radical_cube_lt_prod_sq`, `odd_perfect_universal_ell_flux`, `odd_perfect_alpha_one_unique_leaked_prime`).

### 2.4 Audit formel de la couche conditionnelle (`[CONDITIONAL — PROVED IN LEAN]`)

- **[`SelfContainedParetoAndShape.lean`](../strategy/Strategy/Proofs/SelfContainedParetoAndShape.lean)** *(608 lignes, 23 théorèmes)* & **[`ConditionalAuditSupplement.lean`](../strategy/Strategy/Proofs/ConditionalAuditSupplement.lean)** *(249 lignes, 17 théorèmes)* :
  - **Courbe de Pareto** sur le record radical $37/62$ (`odd_perfect_pareto_of_selfContainedOddProductABC`, seuil $\eta < 25/99 \approx 0{,}2525$ : $C_0 \le 10^{535}$ à $\eta = 1/10$, $10^{184}$ à $1/5$, $10^8$ à $1/4$).
  - **Audit de force de l'hypothèse $H$** : $H(\eta < 1/3, C_0)$ implique la finitude de tous les carrés impairs $\sigma$-clos (`selfContained_closed_odd_squares_finite`), borne $p^{4-6\eta} < C_0$ pour $\alpha \ge 5$ (`selfContained_euler_alpha_ge_five_bound`), et impose la bande étroite $m^{1-3\eta} < C_0 p^{2\eta}$ pour $\alpha = 1$ (`selfContained_euler_alpha_one_narrow_band`), avec formes contraposées explicites de réfutabilité (`not_selfContainedOddProductABC_of_infinite_sigmaClosedOddSquares`, `not_selfContainedOddProductABC_of_euler_alpha_ge_five_large`) et restriction `SelfContainedEulerABCStmt` explicitement étiquetée `[CONJECTURE / near-tautological]`.

---

## 3. Synthèse des sondages numériques vérifiés (`[NUMERICALLY VERIFIED]`)

- **Élimination des systèmes $\sigma$-clos impairs ($q \le 10^6, 1 \le a \le 12$)** : sur `71 029` nœuds (`27 196` à $v_2 = 0$, `43 833` à $v_2 = 1$), le point fixe exact donne **0** système survivant à $v_2 = 0$ et **0** pivot survivant à $v_2 = 1$ (sur `3 876` pivots candidats ; plus longue chaîne non vide de taille 4 avant échec de fermeture). L'élagage $\Phi_3$ donne également **0** survivant pour $X \in \{10^4, 10^5, 10^6\}$.
- **Recensement $\alpha = 1$ ($m < 2 \times 10^6$, $0 < D = 2m^2 - \sigma(m^2) \mid m^2$)** : exactement 2 solutions, $m = 1$ ($P = 1$) et le *spoof* de Descartes $m = 3003$ ($P = 22021 = 19^2 \cdot 61$). Bande étroite de Dris (`80 835` candidats scannés) : **0** solution.
- **Équation $2x^2 = p^3 + 1$ ($p \le 10^6$)** : seul premier $p = 23 \equiv 3 \pmod 4$.
- **Contrôles de cohérence** : `0 / 65 642 828` violations de la loi mod 8 ; `0 / 192 907` violations de la loi mod 3 ; `0 / 19 136` violations du pack pivot ; `0` 2-cycle QR parmi les `619` premiers $\equiv 3 \pmod 4 < 10^4$ ; `0 / 69 251` écarts sur la loi de flux de Fermat.
