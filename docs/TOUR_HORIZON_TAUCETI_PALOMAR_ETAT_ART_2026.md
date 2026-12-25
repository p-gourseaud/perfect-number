# Tour d'horizon technique 2026 : bibliothèques formelles (`TauCeti v4.37.0`, `riemann-hypothesis`, `openai/math`), registre `Palomar 2026` et état de l'art (2010–2026) pour le problème des nombres parfaits impairs

**Date :** 24 décembre 2026  
**Dépôt de référence :** [`perfect-number`](../README.md) (`Lean v4.37.0` + `Mathlib v4.37.0` `@ b19a33db3379`)  
**Sources primaires consolidées :**
- Audit approfondi `TauCeti v4.37.0` (`@ 8da081f38942`, `5 966` modules) & veille `Palomar 2026` : [`p1_miner_tauceti_palomar.md`](../overnight/grand_attack/p1_miner_tauceti_palomar.md)
- Audit approfondi `openai/math` (`@ d8a83e95f278`, Familles 383 & 384) & Mur 2 (`Poly = 0`) : [`p1_miner_openai_vojta.md`](../overnight/grand_attack/p1_miner_openai_vojta.md)
- Audit des preuves externes & analyse transversale antérieure : [`AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md), [`2026_Analysis-RH-abc-Techniques-for-OddPerfect.md`](../literature/2026_Analysis-RH-abc-Techniques-for-OddPerfect.md)
- Résultats vérifiés de la campagne « Grand Attack » (4 h) : [`GrandAttackSynthesis.lean`](../strategy/Strategy/Proofs/GrandAttackSynthesis.lean), [`phase4_integration.json`](../overnight/grand_attack/phase4_integration.json), [`phase4_audit.json`](../overnight/grand_attack/phase4_audit.json), et les 4 nouveaux modules `OvernightLab` dans `overnight/tauceti_lab/`.

---

## Convention épistémique stricte

Chaque énoncé, théorème, infrastructure ou piste de cette note permanente porte exactement l'un des quatre marqueurs épistémiques suivants :

- **`[PROVED IN LEAN]`** : théorème **inconditionnel** compilé par le noyau Lean `v4.37.0` (`0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, `-DwarningAsError=true`), avec `#print axioms` vérifié strictement inclus dans `[propext, Classical.choice, Quot.sound]` et aucune nouvelle `instance` globale (`IMP-06`).
- **`[CONDITIONAL — PROVED IN LEAN]`** : implication **formellement vérifiée par le noyau Lean** (mêmes exigences de pureté axiomatique et `0 sorry`), dépendant explicitement en paramètre d'une conjecture ou borne publiée (`EffectiveABCConjectureStmt`, `ABCConjectureStmt`, `FourTermABCConjectureStmt`, `JointRadicalBoundStmt`, `BakerExplicitABCStmt`, `TauCeti.GRH` / `GeneralizedRiemannHypothesisStmt`, `PastenDec2026ABCStmt`, `OchemRao*`, `PlattRecord`, etc.).
- **`[OPEN BARRIER]`** : obstacle mathématique ouvert, lacune d'infrastructure formelle manquante dans une bibliothèque externe, ou *specification gap* humain non encore clôturé.
- **`[REFUTED + COUNTEREXAMPLE]`** : conjecture, lemme candidat ou direction stratégique **réfuté** (formellement en Lean ou par contre-exemple arithmétique/symbolique explicite vérifié).

> **Discipline de transparence :** Les deux conjectures classiques du dépôt — `PerfectNumber.no_odd_perfect` ([`OddPerfect.lean`](../PerfectNumber/OddPerfect.lean#L16)) et `PerfectNumber.infinite_even_perfect` ([`EvenPerfect.lean`](../PerfectNumber/EvenPerfect.lean#L363)) — demeurent **`[OPEN BARRIER]`** (uniques `2` `sorry` parmi les `158` fichiers `.lean` du cœur). Aucun théorème ci-dessous ne prétend les résoudre inconditionnellement.

---

## Table des matières

1. [Synthèse exécutive & carte d'interopérabilité (2010–2026)](#1-synthèse-exécutive--carte-dinteropérabilité-20102026)
2. [`TauCeti v4.37.0` (`5 966` modules) : joyaux récoltés, réserves exploitables et impasses](#2-tauceti-v4370-5-966-modules--joyaux-récoltés-réserves-exploitables-et-impasses)
3. [`external/riemann-hypothesis` (`v4.37.0`) et fermeture complète du pont analytique GRH](#3-externalriemann-hypothesis-v4370-et-fermeture-complète-du-pont-analytique-grh)
4. [`external/openai-math` (`v4.34.1`, Familles 383 & 384) : moteur Vojta/ABC, Mur 2 (`Poly = 0`) et réfutations majeures](#4-externalopenai-math-v4341-familles-383--384--moteur-vojtaabc-mur-2-poly--0-et-réfutations-majeures)
5. [Veille `Palomar 2026` et état de l'art de la littérature OPN (2010–2026)](#5-veille-palomar-2026-et-état-de-lart-de-la-littérature-opn-20102026)
6. [Matrice décisionnelle des prochaines récoltes (Feuille de route 2027)](#6-matrice-décisionnelle-des-prochaines-récoltes-feuille-de-route-2027)

---

## 1. Synthèse exécutive & carte d'interopérabilité (2010–2026)

L'année 2026 a profondément transformé l'outillage formel disponible autour du problème des nombres parfaits impairs (*Odd Perfect Numbers*, OPN) grâce à la convergence de cinq sources distinctes :

1. **`TauCeti v4.37.0`** (`5 966` modules partageant exactement `Lean v4.37.0` et `Mathlib @ b19a33db3379`) : fournit des moteurs diophantiens et analytiques complets (théorème du sous-espace de Vojta, équations aux $S$-unités à 2 variables, Thue–Mahler, crible de Selberg, hauteurs d'Arakelov / Bombieri–Vaaler, multiplicité cyclotomique LTE, trous de puissances exponentiels, bornes effectives sur $h_K, R_K$, zéros vérifiés de Platt).
2. **`external/riemann-hypothesis`** (Alpöge / Anthropic, `827` fichiers, `489 727` lignes, `v4.37.0`) : fournit `Main.riemannHypothesis` et `Main.LFunction_eq_zero_re` (définitionnellement égaux à `RiemannHypothesisStmt` et `GeneralizedRiemannHypothesisStmt`), ainsi que des outils Lean `v4.37.0` immédiatement portables (`Magnitudes.lean`, `Speed.lean`, `GaussValuation.lean`, `ImaginaryQuadraticField.lean`, `TwistedLattice.lean`).
3. **`external/openai-math`** (OpenAI, `v4.34.1`, compilé 100 % depuis les sources sur `585` + `1 075` + `1 081` modules dans nos bancs isolés) : fournit `ABC`, `EffectiveABC`, `MinimalFourTermException`, `SharpHigherAbc`, `LinearForms.jointRadicalBound`, `ERH`/Hecke/Artin, `TruncatedVojta`/`UnboundedVojta` et la bibliothèque autonome `PadicLogarithms` (déjà portée 1-à-1 dans [`strategy/Strategy/Proofs/PadicLog/`](../strategy/Strategy/Proofs/PadicLog/Def.lean)).
4. **Registre `Palomar 2026` et prépublications 2026** : percées sur les OPN (Ochem–Zelinsky juil. 2026, Hughes nov./déc. 2026, Taylor déc. 2026, Deng déc. 2026) et sur *abc* inconditionnel (Pasten déc. 2026 `arXiv:2612.02284`, généralisation aux corps de nombres `PALOMAR-2026-12-12-000033`, repliement de Belyi `PALOMAR-2026-12-19-000062`), auxquelles s'ajoutent nos propres dépôts Palomar certifiés (`PALOMAR-2026-12-22-000137`, `PALOMAR-2026-12-23-000143`, `PALOMAR-2026-12-24-000091`).
5. **Littérature OPN 2010–2026** : Luca–Pomerance (2010), Acquaah–Konyagin (2012), Ochem–Rao (2012, 2014, mises à jour $10^{2200}$), Nielsen (2003, 2015), Klurman (2016), Zelinsky (2019), Bibby–Vyncke–Zelinsky (2021), Andersen–Nielsen (2022, *spoofs*), Clayton–Hansen (2023), Stone (2024).

```mermaid
flowchart LR
  subgraph TC["TauCeti v4.37.0 (5 966 modules)"]
    TC_V["Vojta Subspace + Thue-Mahler + 2-var S-unit"]
    TC_S["SelbergSieve (ResidueClasses, DensitySum, UpperBound)"]
    TC_M["Multiplicity (LTE) + ExponentialEquation/Gap"]
    TC_A["Height/Arakelov (BombieriVaaler, PolynomialValues)"]
    TC_E["EffectiveBounds + PlattRecord + Sylvester"]
  end

  subgraph RH["riemann-hypothesis (v4.37.0)"]
    RH_G["LFunction_eq_zero_re (Dirichlet GRH)"]
    RH_T["Magnitudes / Speed / GaussValuation / TwistedLattice"]
  end

  subgraph OAI["openai/math (v4.34.1, source-compiled)"]
    OAI_J["LinearForms.jointRadicalBound & MinimalFourTermException"]
    OAI_P["PadicLogarithms (porte 1-a-1)"]
    OAI_TV["TruncatedVojta / UnboundedVojta"]
  end

  subgraph LAB["Acquis verifies (Campagne Grand Attack)"]
    L_K["KRestrainedNotThreeFinite [PROVED IN LEAN]"]
    L_SU["MultiVarSUnitAndPowerGapOPN [PROVED IN LEAN]"]
    L_GRH["GRHToEffectiveLinnik + GRHToExplicitPNTAP + GRHSuperNortonKExplosion [CONDITIONAL — PROVED IN LEAN]"]
    L_ZOG["ZeroOmegaSelbergGRHAbcCoupling [CONDITIONAL — PROVED IN LEAN]"]
    L_ROOT["GrandAttackSynthesis: 43/72, 1-restrained, Lock B/C 0-Poly, P1, Tier C"]
  end

  subgraph RES["Reserve 2027 [OPEN BARRIER]"]
    R_P["Decharge inconditionnelle PastenDec2026ABCStmt"]
    R_D["Borne Deng 5/6 & Super-Norton Platt q <= 400000"]
    R_H["Pont TruncatedVojta sur Hirzebruch F_{2e0}"]
  end

  TC_V ==> L_K
  TC_V ==> L_SU
  TC_M ==> L_SU
  TC_S ==> L_GRH
  RH_G ==> L_GRH
  L_GRH ==> L_ZOG
  OAI_J ==> L_ROOT
  OAI_P ==> L_ROOT
  RH_T --> L_ROOT
  TC_A -.-> R_P
  TC_E -.-> R_D
  OAI_TV -.-> R_H
```

### Bilan des 6 découvertes architecturales majeures de l'audit

| # | Découverte / Rectification | Statut épistémique | Impact concret dans `perfect-number` |
| :-: | :--- | :---: | :--- |
| **1** | `TauCeti.IsUnitEquationCoverBound` n'est **pas déchargé** dans `TauCeti` — **mais il n'est pas nécessaire** pour prouver la finitude inconditionnelle de tous les OPN $(\ell, k)$-restreints avec $\ell \nmid n$ (et $k$-restreints avec $3 \nmid n$). | `[OPEN BARRIER]` (ESS02) + **`[PROVED IN LEAN]`** (contournement) | Réalisé inconditionnellement dans [`KRestrainedNotThreeFinite.lean`](../overnight/tauceti_lab/OvernightLab/Track3/KRestrainedNotThreeFinite.lean#L1013) (`0` conjecture, `0` `IsUnitEquationCoverBound`). |
| **2** | La finitude qualitative inconditionnelle des équations aux $S$-unités à **$n$ variables** sur tout corps de nombres $K$ (et tout sous-groupe de type fini $\Gamma \le K^\times$) s'assemble directement depuis 4 théorèmes précompilés de `TauCeti`. | **`[PROVED IN LEAN]`** | Formalisé inconditionnellement dans [`MultiVarSUnitAndPowerGapOPN.lean`](../overnight/tauceti_lab/OvernightLab/Track3/MultiVarSUnitAndPowerGapOPN.lean#L465) avec obstructions cyclotomiques/Heegner et trous de puissances. |
| **3** | La lacune analytique `DirichletGRH ⇒ EffectiveLinnikERHStmt` et `DirichletGRH ⇒ ExplicitGRHThetaAPBound` (encore notée ouverte dans [`AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md#L129)) est **intégralement comblée** et prolongée jusqu'à la première borne sous-$\sqrt{\log N}$ sur $p_1(N)$. | **`[CONDITIONAL — PROVED IN LEAN]`** | Vérifié dans [`GRHToEffectiveLinnik.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHToEffectiveLinnik.lean#L1053), [`GRHToExplicitPNTAP.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHToExplicitPNTAP.lean#L1356) et [`GRHSuperNortonKExplosion.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHSuperNortonKExplosion.lean#L2754). |
| **4** | Les énoncés `MinimalJointRadicalException2Stmt` et `MinimalJointRadicalException3Stmt` ([`LockCMinimalExceptionDim3.lean`](../strategy/Strategy/Proofs/LockCMinimalExceptionDim3.lean#L4535)) sont **faux** (`→ False`), même restreints aux triples de forme OPN ($a_i = 1, c_i = \square$). | **`[REFUTED + COUNTEREXAMPLE]`** & **`[PROVED IN LEAN]`** | Réfutation formalisée dans [`LockCOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean#L358) (`not_minimalJointRadicalException2_and_3`, `chebyshev_unit_square_counterexample_not_minimal2`) ; remplace le Mur 2 par `MinimalVojtaBelyiDim2Stmt`. |
| **5** | Généraliser le bloc 3 de [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean) à `FourTermABC` sur $K = \mathbb{Q}(\sqrt{-3})$ est formellement simple (~180 LOC), mais **ne produit aucune inégalité nouvelle** sur Lock B (`0/120` sous-ensembles en PL) ni sur Lock C (théorème universel d'impossibilité de Mason–Stothers en 4 lignes). | **`[REFUTED + COUNTEREXAMPLE]`** | Économie de cycles de formalisation ; les approches rationnelles `EffectiveABC` + Belyi–Granville + `JointRadicalBound` dominent strictement. |
| **6** | Le crible de Selberg **simultané** sur $\prod_{r \le 2K_0+1} \Phi_r(X)$ pour Front 8 souffre d'une inversion logique ($\bigcup$ vs $\bigcap$) et d'une explosion du reste $(\log z)^{3K_0^2} \gg p_1^2$ ; seul le crible **individuel + borne d'union** fonctionne. | **`[REFUTED + COUNTEREXAMPLE]`** (simultané) + **`[CONDITIONAL — PROVED IN LEAN]`** (individuel) | Corrigé avant formalisation par Oracle 2 ; l'architecture par borne d'union compile intégralement dans `GRHSuperNortonKExplosion.lean`. |

---

## 2. `TauCeti v4.37.0` (`5 966` modules) : joyaux récoltés, réserves exploitables et impasses

Toutes les déclarations ci-dessous ont été vérifiées directement dans l'arborescence `/home/pg/projects/perfect-number/overnight/tauceti_lab/.lake/packages/TauCeti/TauCeti/NumberTheory/` (`@ 8da081f38942`, `0 sorry`, `0 axiom`, `0 native_decide`).

### 2.1 Équations aux $S$-unités, théorème du sous-espace de Vojta et statut exact d'`IsUnitEquationCoverBound`

Une recherche exhaustive sur l'ensemble des `5 966` modules de `TauCeti` clarifie définitivement le statut de la borne quantitative d'Evertse–Schlickewei–Schmidt (ESS02) :

| Composante `TauCeti/NumberTheory/` | Fichier et déclaration vérifiée | Statut épistémique | Portée exacte et goulot d'étranglement |
| :--- | :--- | :---: | :--- |
| **Prédicat ESS02** | `UnitEquation/SubspaceCover.lean:132` (`IsUnitEquationCoverBound`) | **`[OPEN BARRIER]`** *(hypothèse seule)* | N'est **déchargé nulle part** dans `TauCeti` (apparaît uniquement en hypothèse dans `SubspaceCover.lean`, `SolutionCount.lean`, `ZeroCount.lean`). |
| **Petites hauteurs ESS02** | `UnitEquation/SmallSolutions/{Homogeneous:126, Algebraic:73, Cover:45}` | **`[PROVED IN LEAN]`** | Complet et inconditionnel : borne les solutions non dégénérées de hauteur affine $\le 4n\log n$ par $\lfloor \exp((4n)^{3n}) \rfloor$ (indépendant de $K, S$). |
| **Recouvrement tordu (grandes hauteurs)** | `UnitEquation/TwistedHeightCover.lean:48` (`exists_finset_forall_twistedHeight_le_of_large_height`) | **`[PROVED IN LEAN]`** | Produit $\le (1 + 8n^2)^r$ systèmes de formes linéaires de hauteur tordue $\le Q^{-\delta}$ ($Q > n^{2/\delta}$). |
| **Filtration pénultième** | `DiophantineApproximation/Subspace/Penultimate/Finite.lean:69,118` | **`[PROVED IN LEAN]`** *(seuil $q_0$ ineffectif)* | Nombre de fenêtres explicite indépendant de $\#S_0$, mais seuil $q_0$ encore ineffectif via `Subspace/Exceptional.lean` (manque ESS02 Prop. 10.1 **`[OPEN BARRIER]`**). |
| **$S$-unités à 2 variables** | `UnitEquation/TwoVariables.lean:151` (`TauCeti.NumberField.finite_setOf_unit_add_unit_eq_one`) | **`[PROVED IN LEAN]`** | Finitude qualitative inconditionnelle sur tout corps de nombres $K$ et tout ensemble fini de places $S$. |
| **Thue–Mahler** | `UnitEquation/Thue/Mahler.lean:287` (`finite_setOf_isCoprime_eval_homogenize_eq_mul_of_forall_finite`) | **`[PROVED IN LEAN]`** | Finitude qualitative inconditionnelle pour toute forme binaire à $\ge 3$ racines distinctes sur $K$. |
| **Skolem–Mahler–Lech** | `UnitEquation/SkolemMahlerLech.lean:105,134` | **`[PROVED IN LEAN]`** | Finitude qualitative inconditionnelle des zéros de récurrences linéaires non dégénérées. |
| **Théorème du sous-espace de Vojta** | `DiophantineApproximation/Subspace/Vojta.lean:45` (`exists_finset_submodule_of_generalProd_le`) | **`[PROVED IN LEAN]`** | Théorème du sous-espace qualitatif complet sur tout corps de nombres $K$. |
| **Récolte Grand Attack #1 : $S$-unités à $n$ variables** | [`MultiVarSUnitAndPowerGapOPN.lean`](../overnight/tauceti_lab/OvernightLab/Track3/MultiVarSUnitAndPowerGapOPN.lean#L465) (`finite_setOf_isNondegenerateSolution_{general_,fg_,}unconditional`) | **`[PROVED IN LEAN]`** | **Assemblé et compilé durant la campagne** à partir de `Subspace.{GeneralProd,Theorem}`, `Height.{Northcott,Primitive,SInteger}`, `Dual.GeneralPosition`, `Unit.FiniteSupport`, `Finset.Powerset`. `#print axioms` : `[propext, Classical.choice, Quot.sound]`. |
| **Récolte Grand Attack #2 : contournement d'ESS02 pour $k$-restreints** | [`KRestrainedNotThreeFinite.lean`](../overnight/tauceti_lab/OvernightLab/Track3/KRestrainedNotThreeFinite.lean#L1013) (`finite_odd_perfect_not_dvd_bounded_non_cyclotomic_exp`, `finite_k_restrained_not_three_dvd`) | **`[PROVED IN LEAN]`** | **Contournement intégral d'`IsUnitEquationCoverBound`** : sous-suite de Dickson + `FixedSupportIndexFinite.finite_geom_sum_prime_mem_factoredNumbers` (s'appuyant sur `TwoVariables` et `Thue/Mahler`) + queue d'Euler lisse finie par récurrence. |

### 2.2 Tier 1 — Moteurs `TauCeti` récoltés ou immédiatement réutilisables pour les OPN

| Famille `TauCeti` | Déclarations phares vérifiées | Statut dans `perfect-number` | Usage concret / recette OPN |
| :--- | :--- | :---: | :--- |
| **`SelbergSieve/`** (18 fichiers) | `ResidueClasses.lean:88,165,187` (`BoundingSieve.ofResidueClasses`, `siftedSum_ofResidueClasses`, `abs_rem_ofResidueClasses_Ioc_floor_le`) ; `UpperBound.lean` (`siftedSum_le_totalMass_div_diagonalMass_add_sum_three_pow`) ; `DensitySum.lean:201,244` (borne de **Greaves 2001** sur $G(z^{s/2})$) ; `BrunTitchmarsh.lean:173,253,374` (Brun–Titchmarsh explicite en PA avec $C = 906$, et en intervalles courts avec constante $2$) ; `Rankin.lean:242` ; `Prime/Pairs.lean:677,741` (théorème de Brun). | **Partiellement récolté** (`UpperBound` dans [`GRHSuperNortonKExplosion.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHSuperNortonKExplosion.lean)) **`[CONDITIONAL — PROVED IN LEAN]`** | `UpperBound` + `AbelSummation` déjà exploités pour l'explosion GRH de $K$ et la borne sous-$\sqrt{\log N}$ sur $p_1(N)$. **En réserve :** `BrunTitchmarsh` ($C = 906$) pour raffiner sans GRH les sommes réciproques sur $q \equiv 1 \pmod \ell$, et `DensitySum` (Greaves) pour simplifier les bornes de masse diagonale. |
| **`Multiplicity.lean` & `PrimitivePrimeDivisors/`** (8 fichiers) | `Multiplicity.lean:116,165,197,226` (`Nat.geom_sum_not_dvd_prime_pow`, `Nat.not_sq_dvd_geom_sum`, LTE impair, `two_pow_dvd_three_pow_sub_one_iff`) ; `Cyclotomic.lean:72,87` ; `Multiplicity.lean:75`. | **Récolté** dans [`MultiVarSUnitAndPowerGapOPN.lean`](../overnight/tauceti_lab/OvernightLab/Track3/MultiVarSUnitAndPowerGapOPN.lean#L537) **`[PROVED IN LEAN]`** | Démontre `opn_component_sigma_not_prime_pow_of_prime_dvd_odd_exp` : si $\ell$ est premier impair, $q \equiv 1 \pmod \ell$ et $\ell \mid (2e+1)$, alors $\sigma(q^{2e})$ ne divise **aucune** puissance de nombre premier ($\omega(\sigma(q^{2e})) \ge 2$, notamment pour $q \equiv 1 \pmod 3, 3 \mid 2e+1$). |
| **`ClassNumberOne/HeegnerQuartic.lean`** | `L86,131,170,271` : solutions complètes de $x^3 = 2y^2+1$, $m^6+1 = 2s^2$, $s^2 = 8m^6+1$, $y^2 = 2u(u^3+1)$. | **Récolté** (preuve autonome dans $\mathbb{Z}[\sqrt{-2}]$) dans [`MultiVarSUnitAndPowerGapOPN.lean`](../overnight/tauceti_lab/OvernightLab/Track3/MultiVarSUnitAndPowerGapOPN.lean#L754) **`[PROVED IN LEAN]`** | Établit `opn_heegner_quartic_diophantine_obstructions` et `opn_euler_prime_heegner_quartic_obstructions` : $p^3 \ne 2y^2+1$, $p^6+1 \ne 2y^2$, $y^2 \ne 8p^6+1$ pour tout premier d'Euler $p$. |
| **`ExponentialEquation/Gap.lean` & `SmoothNumbers/`** | `Gap.lean:70,104,144,213` (`max_pow_mul_rpow_neg_le_abs_pow_sub_pow`, `max_le_of_pow_ne_pow`, `finite_setOf_pow_sub_pow_eq`, `div_mul_rpow_le_sub_of_mem_factoredNumbers`) ; `LeviBenGershon.lean` ; `SmoothNumbers/Rankin.lean:77` ($\Psi(x,y) \le x^\sigma \prod_{p \le y}(1-p^{-\sigma})^{-1}$). | **Récolté** dans [`MultiVarSUnitAndPowerGapOPN.lean`](../overnight/tauceti_lab/OvernightLab/Track3/MultiVarSUnitAndPowerGapOPN.lean#L1072) **`[PROVED IN LEAN]`** | Convertit directement toute minoration de 2 logarithmes (telle que notre pile inconditionnelle [`LinearForms2Log/ComplexTwoLog.lean`](../strategy/Strategy/Proofs/LinearForms2Log/ComplexTwoLog.lean)) en bornes explicites d'exposants sur $\sigma(q^{2e}) = r^b$, $|p^a - q^b| = |k|$ et les écarts entre nombres $S$-lisses (`opn_component_fixed_prime_pow_sigma_effective_exp_bound`, `opn_mersenne_power_gap_explicit_bound`, `opn_smooth_component_gap_bound`). |
| **`Height/Arakelov/`** (15 fichiers) | `BombieriVaaler.lean:87,146,170` (théorème 2 de Bombieri–Vaaler sur $\mathbb{Z}$) ; `PolynomialValues.lean:166` (lemme 1.5 de Yu 1990 : Siegel sur valeurs de polynômes multivariés) ; `RelativeSiegel.lean:339,377` ; `Subspace/Submodularity.lean:173`. | **En réserve stratégique** (`[PROVED IN LEAN]` dans TauCeti) | **Moteur prioritaire 2027** pour décharger inconditionnellement `PastenDec2026ABCStmt` (interpolation pondérée + contraction de déterminant, sans méthode de Baker !) et affiner le lemme de Siegel dans `LinearForms2Log/`. |
| **`EffectiveBounds/`** (15 fichiers) | `ClassNumber/Basic.lean:80,175` ($h_F \le |d_F|\,4^{[F:\mathbb{Q}]}$, $h_K \le 64|a|$) ; `ClassNumber/Cyclotomic.lean:63` ; `UnitHeight.lean:108` ; `Regulator.lean:58` (minoration explicite de $R_K$ ne dépendant que du degré et du rang) ; `IdealCount/NormFiber.lean:248,276`. | **En réserve** (`[PROVED IN LEAN]` dans TauCeti) | Rend effectives toutes les descentes algébriques dans $\mathbb{Q}(\sqrt{-3})$, $\mathbb{Q}(\sqrt{D})$ ou $\mathbb{Q}(\zeta_\ell)$ (élimination des constantes ineffectives de Northcott). |
| **`ExplicitBounds/VerifiedZeros/Platt.lean`** | `L52,135,152,208,233` : `PlattRecord` ($2 \le q \le 400\,000$), `PlattCentralRecord` ($L(1/2,\chi) \ne 0$, $q \le 2\,000\,000$), `LFunction_ne_zero_of_platt_of_conductor_le`. | **En réserve** (`[CONDITIONAL — PROVED IN LEAN]` dans TauCeti) | Permet des sauts Super-Norton effectifs à conducteurs bornés ($q \le 400\,000$) **sans supposer GRH complet**, sous de seuls certificats finis de zéros vérifiés. |
| **`Mertens/*`, `PrimeFactors/Bounds.lean`, `LucasSequence/Divisibility.lean`, `Pell/Negative.lean`, `SylvesterSequence.lean`** | `Mertens/ThetaTransfer.lean:235`, `Mertens/Totient.lean:83` ($n/\varphi(n) \ll \log\log n$), `PrimeFactors/Bounds.lean:77` ($C^{\omega(n)} \le K n^\varepsilon$), `LucasSequence/Divisibility.lean:170` ($\gcd(U_m, U_n) = U_{\gcd(m,n)}$), `SylvesterSequence.lean` + `EgyptianFraction.lean`. | **En réserve** (`[PROVED IN LEAN]` dans TauCeti) | `SylvesterSequence` + `EgyptianFraction` ouvrent la formalisation rapide de la borne $5/6$ de Haowen Deng (déc. 2026) ; `LucasSequence` simplifie les cribles de Pell-7 / Lucas en Lock B/C. |

### 2.3 Tier 2 (infrastructure partielle) et Tier 3 (impasses confirmées à ne pas poursuivre)

1. **`Transcendental/Waldschmidt/Interpolation/*` (17 fichiers) & `Transcendental/Baker/*` (8 fichiers) — `[OPEN BARRIER]`** :
   - **Déjà prouvé dans `TauCeti` :** ~90 % du chapitre 9 de Waldschmidt (2000) (`waldschmidtInterpolationMatrix`, `waldschmidtDelta`, `Denominator`, `Liouville`, `Residual`, `Rank`, `Obstruction`), les lemmes $p$-adiques 2–3 de Baker (`Baker/Padic/Arithmetic.lean`), le lemme de Schwarz polydisque, ainsi que la transcendance qualitative complète (**Hermite–Lindemann**, **Lindemann–Weierstrass**, **Gelfond–Schneider**).
   - **Pièce manquante explicite** (`Rank.lean:28`, `Obstruction.lean:45`) : l'**estimation de zéros de Philippon sur $W \times \mathbb{G}_m$** (Waldschmidt Ch. 5) et l'extrapolation de Baker ne sont pas encore prouvées. `TauCeti` ne fournit donc **pas encore** de minoration inconditionnelle de formes linéaires en $m \ge 3$ logarithmes (Matveev/Baker–Wüstholz).
2. **`GeometricSieve/` & `Chebotarev/` (63 fichiers) — `[OPEN BARRIER]` pour les OPN** :
   - `GeometricSieve` prouve la moitié « petits premiers » ($M < p \le r$) du théorème 3.3 de Bhargava (`arXiv:1402.0031`), mais manque la queue $p > r$, et les bornes de densité générique ne contrôlent pas un ensemble creux de densité nulle comme les OPN.
   - `Chebotarev` établit le théorème de densité de Chebotarev complet de manière inconditionnelle, mais purement asymptotique (sans terme d'erreur effectif).
3. **Répertoires Tier 3 audités et écartés (`[OPEN BARRIER]` / faible ROI immédiat)** :
   - `EllipticDivisibilitySequence/` (identités algébriques pures, sans diviseur primitif de Silverman ni croissance de hauteur) ;
   - `BinaryQuartic/` (invariants $I, J, \Delta$ et éligibilité locale, sans moyenne de 2-Selmer ni solveur Thue quartique) ;
   - `ProgressionPowers/` (courbes de Frey de Bennett–Siksek sans modularité ni abaissement de niveau de Ribet) ;
   - `Burgess/` (sans HR de Weil sur $\mathbb{F}_p$, et dominé par GRH) ;
   - `LawrenceVenkatesh/` (`115` lignes, loin de Faltings/Mordell) ;
   - `Chebyshev/SiegelWalfisz.lean` (définition seule `SiegelWalfiszBound : Prop`, non démontrée).

---

## 3. `external/riemann-hypothesis` (`v4.37.0`) et fermeture complète du pont analytique GRH

### 3.1 État vérifié du sous-module et mise à jour critique de l'audit du 18 décembre 2026

- **Référence :** `leanprover-community/riemann-hypothesis` (`@ 406bf42fd1aadbe53b8eb5dc31d6796bfd4dd0e6`, `827` fichiers `.lean`, `489 727` lignes, `0 sorry`, même toolchain `Lean v4.37.0` et même commit `Mathlib @ b19a33db3379` que `perfect-number`).
- **Pont vérifié :** [`external/bridges/CheckRH_GRH.lean`](../external/bridges/CheckRH_GRH.lean#L40) prouve l'égalité définitionnelle (`rfl`) entre `Main.riemannHypothesis` / `Main.LFunction_eq_zero_re` et `Assumptions.RiemannHypothesisStmt` / `Assumptions.GeneralizedRiemannHypothesisStmt`, avec `#print axioms` strictement égal à `[propext, Classical.choice, Quot.sound]`.
- **Note de sécurité (`CACHE.md`) :** la vérification locale du 18 décembre 2026 a utilisé la restauration cryptographiquement vérifiée (SHA-256) des caches publics `TauCeti` + `grh-lean` ; une recompilation indépendante depuis les sources reste disponible via `./scripts/verify_external_proofs.sh --rh --from-source` (`[OPEN BARRIER]` en temps machine).

> **Rectification majeure par rapport à [`external/AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md#L129) :** l'audit du 18 décembre 2026 signalait que la déduction analytique uniforme `DirichletGRH ⇒ EffectiveLinnikERHStmt` et `ExplicitGRHThetaAPBound` manquait encore (estimée à 1 500–3 000 lignes). Cette lacune est désormais **100 % fermée `[CONDITIONAL — PROVED IN LEAN]`** dans `overnight/tauceti_lab/OvernightLab/Track2/`, et prolongée jusqu'au théorème 5.1 (explosion de $K$ et borne sous-$\sqrt{\log N}$ sur $p_1(N)$) durant la campagne « Grand Attack » !

### 3.2 Chaîne complète vérifiée `GRH → Linnik effectif → PNT explicite en PA → Explosion de K → Sous-√(log N)`

| Maillon | Fichier & déclaration exacte | Statut épistémique | Mécanisme prouvé |
| :--- | :--- | :---: | :--- |
| **Équivalence GRH** | [`GRHToEffectiveLinnik.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHToEffectiveLinnik.lean#L76) (`tauceti_grh_iff_criticalStrip`) | **`[PROVED IN LEAN]`** | `TauCeti.GRH ↔ GeneralizedRiemannHypothesisStmt`. |
| **GRH $\Rightarrow$ Linnik effectif** | [`GRHToEffectiveLinnik.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHToEffectiveLinnik.lean#L1041) (`effectiveLinnikERH_of_tauceti_grh`, `effectiveLinnikERH_of_criticalStrip_grh` L1053) | **`[CONDITIONAL — PROVED IN LEAN]`** | Déduit `Assumptions.EffectiveLinnikERHStmt` ($p \le C(\varphi(q)\log q)^2$) par différences de Riesz à 3 points (`diff3 r s`) sur `DirichletCharacter.Primitive.Riesz.ExplicitFormula` + comptage de zéros `TauCeti`. |
| **GRH $\Rightarrow$ PNT explicite en PA ($\psi$ et $\theta$)** | [`GRHToExplicitPNTAP.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHToExplicitPNTAP.lean#L1348) (`exists_explicitGRHPsiAPBound_of_criticalStrip_grh`, `exists_explicitGRHThetaAPBound_of_criticalStrip_grh` L1356) | **`[CONDITIONAL — PROVED IN LEAN]`** | Prouve $\exists c > 0,\ |\theta(x;q,a) - x/\varphi(q)| \le c\sqrt{x}(\log(qx))^2$ ($\forall q \ge 1, x \ge 3$) via l'opérateur aux différences d'Euler–Legendre `eulerDiff0` + `IntervalKernel`. |
| **GRH $\Rightarrow$ Super-Norton mod 3 / mod 21 / $K=1$** | [`GRHToExplicitPNTAP.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHToExplicitPNTAP.lean#L1364) (`super_norton_mod3_const_jump_of_criticalStrip_grh`, `...mod21...`, `super_polynomial_omega_K1_filtered_of_criticalStrip_grh`) | **`[CONDITIONAL — PROVED IN LEAN]`** | Sauts constants mod 3 et mod 21 et croissance super-polynomiale de $\omega$ pour $K = 1$ filtré. |
| **GRH $\Rightarrow$ Explosion $K$ & borne sous-$\sqrt{\log N}$** | [`GRHSuperNortonKExplosion.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHSuperNortonKExplosion.lean#L2734) (`tauceti_grh_super_norton_K_explosion_and_sub_sqrt_log`, `criticalStrip_grh_super_norton_K_explosion_and_sub_sqrt_log` L2754) | **`[CONDITIONAL — PROVED IN LEAN]`** | **Acquis Grand Attack :** $\Omega(n) \ge c_0 p_1^2/\log\log p_1$, $\log n \ge c_0 p_1^2 \log p_1 / \log\log p_1$, $p_1(n) \le 8000\sqrt{\log n \cdot \log\log\log n / \log\log n}$ (et pincement Tier C en $\log p$), `#print axioms` strictement `[propext, Classical.choice, Quot.sound]`. |
| **GRH × `abc` × Pasten Dec 2026** | [`ZeroOmegaSelbergGRHAbcCoupling.lean`](../overnight/tauceti_lab/OvernightLab/Track3/ZeroOmegaSelbergGRHAbcCoupling.lean#L540) (`grh_abc_growing_exp_component_radical_dichotomy`, `criticalStrip_grh_pasten_tier_C_master` L812) | **`[CONDITIONAL — PROVED IN LEAN]`** | **Acquis Grand Attack :** dichotomie/trichotomie à exposant croissant $c_2 \log p_1 / \log\log p_1$ sans plafond sur $\omega(n)$ ni dépendance en $R$. |

*(Note d'intégration : relier `OvernightLab.Track2.ExplicitGRHThetaAPBound` à `Strategy.Proofs.ExplicitGRHThetaAPStmt` dans [`SuperNortonPastenCoupling.lean`](../strategy/Strategy/Proofs/SuperNortonPastenCoupling.lean) est une réécriture triviale de ~10 lignes entre `Nat.primesLE ⌊x⌋₊` et `(Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime`, non requise tant que la racine demeure 100 % pur Mathlib sans `TauCeti`.)*

### 3.3 Outils réutilisables de `riemann-hypothesis` (`v4.37.0`) en pur Mathlib

Issus de l'audit source ([`2026_Analysis-RH-abc-Techniques-for-OddPerfect.md`](../literature/2026_Analysis-RH-abc-Techniques-for-OddPerfect.md)), les modules suivants restent des références permanentes de haute rentabilité :

- **`src/New/Reduction/Data/Magnitudes.lean`** (cœur ~180 lignes `[Pure Mathlib]`) : classe `HasLogBound` + tactiques `scale_arith` / `scale_split` pour automatiser les chaînes d'inégalités multi-échelles sur `OddPerfectParams n` ; **piège Lean `v4.37.0` documenté** : `grind` sur `ℝ` échoue sur les grands littéraux numériques ($> 1000$).
- **`src/Lib/Speed.lean`** (`110` lignes `[Pure Mathlib]`) : abaissement de priorité de `SetLike.GradeZero`, idiome persistant `attribute [simp ←, simp]` pour désactiver les lemmes `simp` coûteux, `IsVoid`, et recensement des tactiques déjà présentes dans notre Mathlib `v4.37.0` (`IntervalDyadicReal.{Exp,Log,Sqrt}`, `NormNum.{LegendreSymbol,IsCoprime,IsSquare,ModEq}`).
- **`src/Lib/General/NumberTheory/{GaussValuation,ImaginaryQuadraticField,SUnitsAndClassNumber}.lean`** : valuations $\ell$-adiques de sommes géométriques et $\zeta^j - 1$ (`le_ellVal_geom_sum`), factorisation en idéaux premiers dans $\mathbb{Q}(\sqrt{-d})$ ($d \equiv 3 \pmod 4$), et principe d'annulation globale d'entiers algébriques (`eq_zero_of_forall_norm_lt_one`).
- **`src/New/Reduction/Lattices/TwistedLattice.lean`** : patron de déterminant d'interpolation de Laurent (1994) / Bost (2001) (`covolume_add_index_nonneg`) — déjà adapté en pur Mathlib dans notre pile inconditionnelle [`strategy/Strategy/Proofs/LinearForms2Log/TwistedLattice.lean`](../strategy/Strategy/Proofs/LinearForms2Log/TwistedLattice.lean).
- **Impasses confirmées dans `riemann-hypothesis`** : `Primes.lean` (fenêtre de Newman–Zagier à base fixée $M^k$, ne donne pas Linnik uniforme) et la machinerie adélique ($U(p,q)$, correspondance thêta, variétés de Shimura, modules de Kisin), inapplicables aux verrous OPN.

---

## 4. `external/openai-math` (`v4.34.1`, Familles 383 & 384) : moteur Vojta/ABC, Mur 2 (`Poly = 0`) et réfutations majeures

### 4.1 Transparence de provenance et statut de vérification

Le sous-module `external/openai-math` (`@ d8a83e95f2784780115951f4e26343f0de305676`, `Lean v4.34.1`) est configuré en `update = none` (le dépôt complet de `12 Go` a été purgé après la vérification locale intégrale du 18 décembre 2026). L'audit de la campagne s'appuie sur quatre sources primaires vérifiables sur disque :
1. Les ponts Lean compilés `100 %` depuis les sources : [`CheckABC.lean`](../external/bridges/CheckABC.lean), [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean) (`1 772` lignes, `0 sorry`), [`CheckERH.lean`](../external/bridges/CheckERH.lean) ;
2. Les 4 manifestes exacts de clôture transitive (`2 022` modules `OAI.*` uniques, `0` primitive interdite) dans [`external/verify-abc/`](../external/verify-abc/) (`abc_sparse_paths.txt` `585` modules, `four_term_sparse_paths.txt` `850` modules, `higher_abc_sparse_paths.txt` `883` modules, `erh_sparse_paths.txt` `1 081` modules) ;
3. Les résultats de compilation source complète (`15 min 17 s` + `34 min 16 s` + `33 min 49 s`) et `#print axioms` strictement `[propext, Classical.choice, Quot.sound]` consignés dans [`external/AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md) ;
4. Les vérifications symboliques/numériques Python/SymPy/SciPy et preuves Lean réalisées durant cette campagne.

> **Avertissement *specification gap* (`[OPEN BARRIER]`):** La compilation complète depuis les sources par le noyau Lean `v4.34.1` garantit l'absence de `sorry` et d'axiome non standard, mais l'audit humain complet de la fidélité sémantique interne des preuves d'`openai/math` reste en cours dans la communauté mathématique. En conséquence, `perfect-number` conserve **toutes** ces conjectures comme paramètres explicites (`ABCConjectureStmt`, `EffectiveABCConjectureStmt`, `FourTermABCConjectureStmt`, `JointRadicalBoundStmt`, `GeneralizedRiemannHypothesisStmt`) sans jamais les ériger en axiomes globaux.

### 4.2 Anatomie exacte du Mur 2 (`Poly = 0`) : `LinearForms/` vs `Four/`

L'audit des `265` modules de `OAI/NumberTheory/Vojta/Unbounded/` révèle une asymétrie architecturale fondamentale :

- **Moteur `LinearForms/` (`106` modules)** — prouve `uniformFormsBound`, `jointRadicalBound` et `sharp_higher_abc` :
  - `jointRadicalBound (Fin k) η hη` (consommé à [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean#L1601)) renvoie **exclusivement** un polynôme existentiel non nul `P : MvPolynomial (Fin k) ℚ` (`P ≠ 0`), construit comme certificat d'obstruction de comptage de jets / polynômes de Witt (`JetCount/{InitialPolynomial,WittPolynomial,ExceptionalPolynomial,Degree}.lean`).
  - **Pourquoi une borne sur $\deg P$ ne brise jamais le Mur 2 (`[OPEN BARRIER]`) :** d'une part le vrai polynôme minimal $P_{\min}$ a lui-même un degré $\Theta(1/\eta) \to \infty$ (courbes de Tchebychev et cylindres cyclotomiques forcés) ; d'autre part multiplier $P$ par n'importe quel polynôme $Q$ s'annulant sur les points OPN laisse l'énoncé valide. `LinearForms/` n'effectue **aucune** décomposition en composantes irréductibles ni aucun calcul de genre sur $Z(P)$.
  - Par ailleurs, `ABC/Effective/ParameterChoice.lean` définit `cutoff δ` comme une **tour à 4 exponentielles** ($s = 2^{\lceil 64000/\eta\rceil} \to k = 2^{s^{50}} \to h_0 = 2^{k^3} \to 3^{h_0}$), rendant la borne effective d'`openai/math` numériquement inaccessible pour les seuils d'Ochem–Rao ($10^{1500} / 10^{2200}$).
- **Moteur `Four/` (`84` modules)** — prouve `minimal_four_term_exception` sur la surface $(\mathbb{P}^2, D_4)$ :
  - Fonctionne en **2 étapes** : (1) `UniformBound` fournit une courbe brute $Z(P) \subset \mathbb{P}^2$ ; (2) `FunctionField/{Hurwitz,WeakRiemannRoch}` + `Sufficiency/CurveEstimate.lean` élimine toute composante irréductible hors de la boîte minimale
    $$\operatorname{Box}(c, s) \;\Longleftrightarrow\; \big(s.g = 0 \;\wedge\; s.m \ge c(s.r - 2)\big) \;\vee\; \big(s.g = 1 \;\wedge\; s.m \ge c \cdot s.r\big).$$
  - Pour $c > 3$, le moteur Wronskien $3 \times 3$ de [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean#L428) (blocs 1–2) prouve sur $\overline{\mathbb{Q}}$ que $\operatorname{Box}(c)$ ne contient **que les 3 droites de sous-sommes nulles**.
  - **Pourquoi cela ne se transporte pas tel quel à `JointRadicalBound` (`[OPEN BARRIER]`) :** sur $(\mathbb{P}^1)^2$, $(K + D)^2 = 2$ (non log-isomorphe à $(\mathbb{P}^2, D_4)$ où $(K+D)^2 = 1$), et tout $\eta \in (0, 1/2)$ tombe dans le régime non linéaire $c = \frac{1}{1-\eta} \in (1, 2)$ peuplé de courbes de Belyi/Tchebychev ; sur $(\mathbb{P}^1)^3$, $Z(P)$ est une **surface** pouvant contenir des familles à 1 paramètre de courbes rationnelles (cylindres $C \times \mathbb{P}^1$ et surfaces réglées non cylindriques).

### 4.3 Réfutation formelle de `MinimalJointRadicalException{2,3}Stmt` (`[REFUTED + COUNTEREXAMPLE]` & `[PROVED IN LEAN]`)

L'audit de [`LockCMinimalExceptionDim3.lean`](../strategy/Strategy/Proofs/LockCMinimalExceptionDim3.lean#L4493-L4557) a mis au jour une découverte critique (qui a évité une violation grave d'`IMP-12` par preuve *ex falso*) : les deux hypothèses candidates `MinimalJointRadicalException2Stmt` et `MinimalJointRadicalException3Stmt` — qui listaient à la main 4 familles exceptionnelles (D1 dénominateur borné, D2 binomiale $Y_i^a = Y_j^b$, D3 cylindre cyclotomique $H^{(a,b)}$ avec $a, b \ge 2$, D4 cylindre $\Phi_6$) — sont **provablement fausses (`→ False`)**.

Trois contre-exemples gradués ont été construits et vérifiés :
1. **Contre-exemple 1 (KO élémentaire en 15 lignes, formalisé dans `not_minimalJointRadicalException2_and_3`)** : pour $m = 6j+1$ assez grand et $\eta = 1/6$,
   $$(a_0, b_0, c_0) = (1,\, 2^{2m}-1,\, 2^{2m}), \qquad (a_1, b_1, c_1) = (1,\, 2^m,\, 2^m+1)$$
   viole `JointRadicalBound` (ratio $\to 2/3 < 5/6$), tandis que $v_3(2^{6j+1} + 1) = 1$ (car $2^{6j+1} + 1 \equiv 3 \pmod 9$) exclut instantanément toute puissance $r$-ième ($r \ge 2$) en D3/D4, et $v_2$ tue D2.
2. **Contre-exemple 2 (courbe non cyclotomique $C_A : x_0(2 - x_1)^2 = x_1^2$)** : $(1, 2^{2m}-1, 2^{2m})$ et $(2, 2^m-1, 2^m+1)$, qui réfute même un prédicat élargi autorisant $b = 1$ en D3/D4.
3. **Contre-exemple 3 (courbe de Tchebychev $C_B : x_1(2 - x_0)^2 = x_0^2$, formalisé dans `chebyshev_unit_square_counterexample_not_minimal2`)** : pour $m = 3j+2$,
   $$(a_0, b_0, c_0) = \big(1,\, 2^{2m}-1,\, 2^{2m}\big), \qquad (a_1, b_1, c_1) = \big(1,\, 2^{2m+2}(2^{2m}-1),\, (2^{2m+1}-1)^2\big)$$
   vérifie **$a_i = 1$ et $c_i = \square$** (forme exacte des triples OPN !) avec ratio $(2g-2+r)/(d_0+d_1) = 4/6 = 2/3$ (et $4/7$ en chaîne de dimension 3), démontrant qu'**aucune liste finie manuelle** de cylindres monomiaux et cyclotomiques ne peut caractériser le locus exceptionnel de `JointRadicalBound`.

**Théorèmes Lean vérifiés** ([`LockCOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean#L358)) :
- `Strategy.Proofs.not_minimalJointRadicalException2_and_3` **`[PROVED IN LEAN]`** (`#print axioms`: `[propext, Classical.choice, Quot.sound]`).
- `Strategy.Proofs.chebyshev_unit_square_counterexample_not_minimal2` **`[PROVED IN LEAN]`** (`#print axioms`: `[propext, Classical.choice, Quot.sound]`).

### 4.4 Véritables remplacements géométriques du Mur 2

1. **Locus minimal de Vojta–Belyi sur $(\mathbb{P}^1)^2$ (`MinimalVojtaBelyiDim2Stmt`)** : défini dans [`LockCOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean) par la condition purement géométrique `InVojtaBox η (d₀ + d₁) g r` :
   $$g \in \{0, 1\} \quad\text{et}\quad (1 - \eta)(d_0 + d_1) \;\ge\; 2g - 2 + r.$$
   - Capture toutes les courbes forcées connues ($x_0^b = x_1^a$, $H^{(a,b)}$, $\Phi_6$, $C_A$, $C_B$) sans mentionner $\sigma$ ni les OPN (audit anti-`IMP-12` validé).
   - **Théorème d'excès nul exact des courbes OPN $W_{e,k}$** (`opn_curve_W_ek_zero_vojta_excess`, **`[PROVED IN LEAN]`**) : pour tout $e \ge 1$ et tout $k \in \mathbb{Q}_{>0}$, le bord $B = X(X-1)\sigma_{2e}(X)(\sigma_{2e}(X)+k)$ est sans facteur carré de degré $4e+2$, d'où $d_0+d_1 = 4e+1 = 2g - 2 + r$, soit **$\neg \mathrm{InVojtaBox}\;\eta\;(4e+1)\;0\;(4e+3)$ pour tout $\eta > 0$**.
   - **Dichotomie en dimension 3** (`opn_chain_dim3_vojta_excess_dichotomy`, **`[PROVED IN LEAN]`**) : pour $c_1 \in \mathbb{N}_{\ge 1}$ (restriction entière indispensable, Oracle 2 ayant exhibé le contre-exemple rationnel $c_1 = 3/4$ où $\sigma_2(X) - 3/4 = (X+1/2)^2$ possède une racine double), l'excès est nul hors $c_1 \in \{1, 2e_1+1\}$.
2. **Pont direct `TruncatedVojta` / `UnboundedVojta` sur les surfaces de Hirzebruch $\mathbb{F}_{2e_0}$ (`[OPEN BARRIER]` pour le pont `v4.34.1`, `[PROVED IN LEAN]` pour l'exclusion Riemann–Hurwitz)** :
   - `OAI.ComparatorChallenges.{TruncatedVojta,UnboundedVojta}` (Famille 383) donne la 1-troncation sur variétés lisses projectives à diviseur SNC ; sur $X = \mathbb{F}_{2e_0}$ ($K+D = H-F$, $(K+D)^2 = 2e_0 - 2 > 0$), cela donne l'exposant $4/7 + \varepsilon$ sur `H1` ($e_0 = 2$) et $6/11 + \varepsilon$ ($e_0 = 3$), tandis que l'exclusion polynomiale des courbes rationnelles à $k$ constant est déjà **`[PROVED IN LEAN]`** (`hirzebruch_F2e0_poly_param_square_degree_bound`, [`LockCOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean#L881)). *(Notons de plus que notre campagne a déjà obtenu **`4/7 + δ` sur `H1 (e₀=2, g=1)` à zéro `Poly = 0` sous le seul `EffectiveABC`** par Belyi–Granville !)*

### 4.5 Verdict négatif définitif sur `FourTermABC` sur $K = \mathbb{Q}(\sqrt{-3})$ et bilan des autres sous-systèmes `openai/math`

- **`FourTermABC` sur $K = \mathbb{Q}(\sqrt{-3})$ pour Lock B et Lock C — `[REFUTED + COUNTEREXAMPLE]`** :
  - *Faisabilité formelle :* ~180 LOC sur `CheckHigherABC.lean` (blocs 1–2 déjà sur $\overline{\mathbb{Q}}$, $\mathbb{Z}[\omega]$ euclidien).
  - *Puissance OPN strictement nulle :*
    - **Lock B** : balayage PL exhaustif (SciPy HiGHS) sur les **$120$ sous-ensembles non vides** de $\{P, P\pm 1, P\pm\omega, P\pm\bar\omega\}$ à $k = 1, 3$, même au plafond théorique $c = 1+\varepsilon$ hors $\operatorname{Box}(1+\varepsilon)$ : **`0 / 120` sous-ensembles** ne battent les bornes rationnelles 3-termes R1–R4 existantes (car $p^k \in \mathbb{Z}$ paie $\log p$ entier contre seulement $1/3$ de la hauteur rationnelle).
    - **Lock C (un premier)** : preuve universelle en 4 lignes par Mason–Stothers : pour tout $S \subseteq \{q, q\pm 1, q\pm\omega, q\pm\bar\omega\}$ et toute identité primitive de degré $d$ hors $\operatorname{Box}(c)$ ($c > 1$), $d < c(r-2) \le c(|S|-1)$, tandis que $\operatorname{rad}_K(S) \ge (|S| - 1 + x/2)\log q$, donc $h_K < c \cdot \operatorname{rad}_K(S)$ **pour tout $c > 1$ et tout $x \ge 0$**.
    - **Lock C (deux premiers $q_1 > q_2$)** : l'élimination de $\omega$ donne $\alpha_1 + \bar\alpha_2 = \bar\pi M$ avec $\operatorname{rad}_K/h_K \ge 1 + \frac{\frac{1}{2}\log(q_1 q_2 / p)}{h_K} > 1$ car $p \mid q_2^2 + q_2 + 1 \implies q_1 q_2 / p > 1$.
    - **Principe de dominance rationnelle** : scinder $\Phi_3(x)$ dans $\mathbb{Q}(\omega)$ réduit le poids interne des nœuds de $M_x(S)-1$ à $M_x(S)-2$ et détruit le télescopage de couches de `JointRadicalBound`.
- **Autres sous-systèmes `openai/math` (`2 022` modules épars)** :
  - `Transcendence/PadicLogarithms/Log/` (`6` fichiers, `864` lignes) : **déjà porté 1-à-1** en pur Mathlib `v4.37.0` dans [`strategy/Strategy/Proofs/PadicLog/`](../strategy/Strategy/Proofs/PadicLog/Def.lean) **`[PROVED IN LEAN]`**.
  - `Transcendence/Arith/{SUnit,SUnitDirichlet,Geometry/Transference}` (~30 fichiers) : réserve modérée-haute si une future extension vise les formes en **3 logarithmes** ou des réseaux de $S$-unités (les 2-logs étant déjà formalisés dans `LinearForms2Log/`).
  - `ExtendedRiemannHypothesis/Primes/Gaussian/*` (`43` fichiers) : formule explicite gaussienne sur rectangles finis, **ne fournit pas** `EffectiveLinnikERHStmt` uniforme en $q$ (`[OPEN BARRIER]` — désormais rendu superflu grâce à la fermeture complète sur `TauCeti` dans `OvernightLab/Track2/GRHToEffectiveLinnik.lean`!).
  - `Transcendence/Schanuel/` (`40` fichiers) : **impasse `[REFUTED + COUNTEREXAMPLE]`** pour les OPN (indépendance algébrique qualitative sans minoration quantitative de $|\Lambda|$).

---

## 5. Veille `Palomar 2026` et état de l'art de la littérature OPN (2010–2026)

Le tableau ci-dessous confronte les jalons publiés ou enregistrés entre 2010 et décembre 2026 aux théorèmes formellement vérifiés dans `perfect-number` (état post-campagne du 24 décembre 2026).

| Axe / Domaine | État de l'art 2010–2026 (littérature & `Palomar 2026`) | Statut dans `perfect-number` (24 déc. 2026) | Statut épistémique |
| :--- | :--- | :--- | :---: |
| **Borne globale sur le radical $\operatorname{rad}(n)$** | Luca–Pomerance (2010) : $2 n^{17/26}$ ; Klurman (2016) : $O(n^{9/14})$ ; **Taylor** (`hexagon:2612.01892v1`, déc. 2026, Lean 4) : $\operatorname{rad}(n)^{122} \le 2^{100049} n^{73}$ ($73/122 \approx 0.59836$). | **Record mondial global** : $\operatorname{rad}(n)^{72} < n^{43}$ ($43/72 \approx 0.59722$, const. `1`) pour tout OPN et tout parfait $n > 8128$ (+ $2^{75}$ universel) dans [`RadicalRegimeWorldRecord43_72.lean`](../strategy/Strategy/Proofs/RadicalRegimeWorldRecord43_72.lean#L406), surclassant `49/82`, `55/92`, `11/18`, `5/8` (`PALOMAR-2026-12-22-000137`) et Taylor sans aucun point de croisement. Plus `9/16` pour $3 \nmid n$ et `15/26` sur `H1`. | **`[PROVED IN LEAN]`** |
| **Borne radicale sous `1/2` (Mur $1/2$)** | Ouvert inconditionnellement ; `abc` seul bloque à $\omega(n) \to \infty$. | **Tier B asymptotique** $\operatorname{rad}(n) \le A n^{1/2 + \delta}$ sous `JointRadicalBoundStmt` (hors `Poly r = 0` indépendant de $\omega$), **4/7 + $\delta$ à 0 `Poly`** sur `H1 (e₀=2, g=1)` sous `EffectiveABC`, **Atlas Exact Tier C** ($\operatorname{rad}^2 < n$) incluant l'élimination inconditionnelle de $q_0^2 \mid s v^2$ (`a ≥ 2`), et **Couloir minimal Tier C à 12 invariants** ([`RadicalTierCConditionalCorridor.lean`](../strategy/Strategy/Proofs/RadicalTierCConditionalCorridor.lean#L999)). | **`[PROVED IN LEAN]`** (Atlas, `a≥2`) / **`[CONDITIONAL — PROVED IN LEAN]`** (Tier B, Couloir) |
| **Plus grands facteurs premiers $P_1, P_2, P_3, P_k$** | Acquaah–Konyagin (2012) : $P_1 < (3n)^{1/3}$ ; Zelinsky (2019) : $P_2 < n^{1/5}, P_3 < n^{1/6}, P_1 P_2 < n^{1/2}$ ; Bibby–Vyncke–Zelinsky (2021) : $P_1 P_2 P_3 < n^{3/5}$. | **Records inconditionnels** : $P_2^{21} < 2700 n^4$, $P_3^{13} < 28 n^2$, $P_k^{4k+1} < 8k^3 n^2$, $(P_1 P_2)^{25} < 2^{25} n^{12}$, $(P_1 P_2 P_3)^{50} < 2^{50} n^{29}$, $p^{13} < 6561 n^4$ ($q_0 \equiv 2\pmod 3, e_0=1$), $p \le C n^\delta$ (Fermat $q_0$). **Conditionnel :** rupture sub-cubique à 0 `Poly` (`9/29`, `47/157`, `8/25`, Pell-7 `3/10`) sous `EffectiveABC` + borne globale **$P_1(n) \le A n^{1/4+\delta}$** sous `JRB` ([`TopPrimeSubCubicUnconditionalAndABC.lean`](../strategy/Strategy/Proofs/TopPrimeSubCubicUnconditionalAndABC.lean#L3390)). | **`[PROVED IN LEAN]`** / **`[CONDITIONAL — PROVED IN LEAN]`** |
| **Facteurs $1$-restreints et $k$-restreints** | **Ochem–Zelinsky** (`arXiv:2607.19746`, *Integers* 26 #A1, 2026) : $1$-restreint $\implies q_0 = 3$ et $v_3(n) \ge 23 \cdot 10^9$. **Hughes** (`PALOMAR-2026-11-24-000017` / Hexagon déc. 2026) : exclusion d'exposants égaux $r-1$ pour $3 \le r \le 167$. | **Finitude inconditionnelle de TOUS les $(\ell,k)$-restreints avec $\ell \nmid n$** (donc tous les $k$-restreints $3 \nmid n$) dans [`KRestrainedNotThreeFinite.lean`](../overnight/tauceti_lab/OvernightLab/Track3/KRestrainedNotThreeFinite.lean#L1543) ; structure 3-adique complète tout $\alpha \ge 1$ des $1$-restreints ($p \equiv 1 \pmod{12}$, $3 \mid v \iff 9 \mid \alpha+1$, $3\omega \le 8e_3 + 4\alpha + 5$, finitude $v_3 \le V$, $\alpha=5 \implies \gcd(\prod S_p, v)=1$, $n > 10^{503\cdot 10^9}$ sous $v_3 \ge 23\cdot 10^9$) dans [`OneRestrainedCompleteAttack.lean`](../strategy/Strategy/Proofs/OneRestrainedCompleteAttack.lean) ; finitude $(k, V)$-restreinte en pur Mathlib sous `JRB`. | **`[PROVED IN LEAN]`** / **`[CONDITIONAL — PROVED IN LEAN]`** |
| **Relations linéaires $\Omega(n)/\omega(n)$ & $p_1(n)$** | Clayton–Hansen (*Integers* 2023) : $\frac{99}{37}\omega - \frac{187}{37}$ et $\frac{51}{19}\omega - \frac{46}{19}$ ($3\nmid n$) ; Stone (*Integers* 2024) : $p_1 < \frac{3}{7}\omega + O(1)$. | **Records inconditionnels** : $\frac{51}{19}\omega - \frac{96}{19}$ et $\frac{78}{29}\omega - \frac{69}{29}$ (`PALOMAR-2026-12-24-000091`), $1128 p_1 < 250\omega + 13113$ ; **sous GRH** : **première borne formelle sous-$\sqrt{\log n}$** $p_1(n) \le 8000\sqrt{\log n \cdot \log\log\log n / \log\log n}$ ([`GRHSuperNortonKExplosion.lean`](../overnight/tauceti_lab/OvernightLab/Track2/GRHSuperNortonKExplosion.lean#L2618)). | **`[PROVED IN LEAN]`** / **`[CONDITIONAL — PROVED IN LEAN]`** |
| **Majoration globale $N$ en fonction de $\omega(N)$** | Nielsen (2003) : $N < 2^{4^{\omega(N)}}$ ; **Haowen Deng** (`PALOMAR-2026-12-18-000132`, déc. 2026, Lean 4) : **$N^6 < 2^{5 \cdot 4^{\omega(N)}}$** (améliorant $7/8$ de Taylor et $1$ de Nielsen). | Nielsen (2003) déjà **`[PROVED IN LEAN]`** (`Assumptions.Proofs.Nielsen`). Portage de Deng (`5/6`) identifié comme cible rapide à fort ROI (`TauCeti` possède déjà `SylvesterSequence.lean` + `EgyptianFraction.lean`). | **`[PROVED IN LEAN]`** (Nielsen) / **`[OPEN BARRIER]`** (portage Deng) |
| **Bornes computationnelles de taille et d'exposants** | Goto–Ohno (2008) : $P_1 > 10^8$ ; Ochem–Rao (*Math. Comp.* 2012, 2014) : $N > 10^{1500}$, $\Omega \ge 101$, $p^\alpha > 10^{62}$ (et $p > 10^{60}$ si $\operatorname{rad}(N) \ge \sqrt{N}$), mise à jour $N > 10^{2200}$ ; Nielsen (2015) : $\omega \ge 10$. | $N \ge 10^{17}$, $\omega \ge 6$, $\Omega \ge 15$ prouvés inconditionnellement en Lean ; bornes Ochem–Rao paramétrées proprement en `Assumptions` et exploitées pour des impossibilités directes (`→ False`) sous `EffectiveABC`/`Baker`/`FourTermABC` ([`Voie5BakerOchemImpossibilities.lean`](../strategy/Strategy/Proofs/Voie5BakerOchemImpossibilities.lean)) et explosion $\omega$ sans `abc` sous `JRB`. | **`[PROVED IN LEAN]`** ($10^{17}$) / **`[CONDITIONAL — PROVED IN LEAN]`** (Ochem–Rao) |
| **Bornes *abc* inconditionnelles (Pasten 2026) & Belyi** | **Pasten** (`arXiv:2609.17390`, sept. 2026) : Szpiro $\log\Delta \ll N\log\log N$ (trop faible pour Frey *abc*). **Pasten** (`arXiv:2612.02284`, déc. 2026) : $\log\log c \ll \log R / \log\log R$. **Palomar** (`PALOMAR-2026-12-12-000033`) : extension aux corps de nombres par interpolation pondérée (0 Baker !). **Laniewski–Müller** (`arXiv:2610.26490`, oct. 2026) : décomposition en gains. **Palomar Erdős #137/#212** (`PALOMAR-2026-12-19-000062`) : repliement `exists_belyi` + `jointRadicalBound`. | `PastenDec2026ABCStmt` exploité pour la minoration globale super-polynomiale $\operatorname{rad}(n) \ge c_B (\log n)^B$ couplée au record `43/72` et à GRH (`tauceti_grh_pasten_tier_C_master`). Belyi–Granville explicite formalisé inconditionnellement en `Polynomial ℚ` pour $\Phi_5(q)+1$ dans [`LockCOmegaThreeZeroPolyClosure.lean`](../strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyClosure.lean#L2009). Décharge inconditionnelle de `PastenDec2026ABCStmt` via `TauCeti/Height/Arakelov/*` reste un projet 2027. | **`[CONDITIONAL — PROVED IN LEAN]`** (couplages) / **`[OPEN BARRIER]`** (décharge Pasten) |
| **Barrière des *spoofs*** | Descartes (1638) : $198\,585\,576\,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021$ ($22021 = 19^2 \cdot 61$) ; Andersen–Nielsen et al. (2022) : 21 *spoofs* primitifs ($k < 7$). | **Filtre anti-*spoof* certifié en `ℕ` pur** dans chaque module de la campagne et unifié dans `GrandAttackSynthesis.descartesSpoof_grand_attack_master_filter` (Partie N), prouvant formellement la séparation authentique OPN vs *spoof*. | **`[PROVED IN LEAN]`** |

---

## 6. Matrice décisionnelle des prochaines récoltes (Feuille de route 2027)

| Priorité | Piste / Récolte technique | Sources & briques prêtes | Coût estimé | Statut actuel | Filtre anti-*spoof* |
| :-: | :--- | :--- | :---: | :---: | :---: |
| **P1** | **Portage de la borne $5/6$ de Haowen Deng ($N^6 < 2^{5 \cdot 4^{\omega(N)}}$)** | `PALOMAR-2026-12-18-000132` + `TauCeti/{SylvesterSequence,EgyptianFraction}.lean` (ou pur Mathlib) | ~300–500 LOC | `[OPEN BARRIER]` *(très mûr)* | Valide pour toute solution de $\sum 1/d = 2$ (majoration globale sur $N$ vs $\omega(N)$). |
| **P2** | **Super-Norton effectif sans GRH complet via `PlattRecord` ($q \le 400\,000$)** | `TauCeti/NumberTheory/ExplicitBounds/VerifiedZeros/Platt.lean` + `OvernightLab/Track2/` | ~400–600 LOC | `[OPEN BARRIER]` *(conditionnel à calcul fini)* | Passe (utilise la clôture cyclotomique $\Phi_r(q) \mid 2n$ pour $q$ premier). |
| **P3** | **Décharge inconditionnelle de `PastenDec2026ABCStmt` en Lean `v4.37.0`** | Pasten `arXiv:2612.02284` + `PALOMAR-2026-12-12-000033` + `TauCeti/Height/Arakelov/{BombieriVaaler,PolynomialValues,RelativeSiegel}.lean` | ~2 500–4 000 LOC | `[OPEN BARRIER]` *(projet majeur 2027)* | N/A (théorème général sur *abc*, qui rendrait inconditionnel $\operatorname{rad}(n) \gg_B (\log n)^B$). |
| **P4** | **Pont direct `TruncatedVojta` / `UnboundedVojta` sur Hirzebruch $\mathbb{F}_{2e_0}$** | `OAI.ComparatorChallenges.{TruncatedVojta,UnboundedVojta}` + `hirzebruch_F2e0_poly_param_square_degree_bound` | ~600–1 000 LOC *(en `v4.34.1` ou après portage `v4.37.0`)* | `[OPEN BARRIER]` | Passe (repose sur `p.Prime` et $e_0 \ge 2$). |
| **P5** | **Repliement de Belyi + `JRB` sur courbes $y^2 = \Phi_r(q)$ (style Palomar Erdős #137/#212)** | `PALOMAR-2026-12-19-000062` + technique `CritIn` de `LockCOmegaThreeZeroPolyClosure.lean` | Exploratoire | `[OPEN BARRIER]` | Passe (véritable radical des valeurs polynomiales). |
| **NON** | **Implémenter `FourTermABC` sur $\mathbb{Q}(\sqrt{-3})$ pour Lock B/C** | `p1_miner_openai_vojta.md` §3.2 | — | **`[REFUTED + COUNTEREXAMPLE]`** | **À ne PAS poursuivre** (`0/120` Lock B, Mason–Stothers no-go Lock C). |
| **NON** | **Utiliser `MinimalJointRadicalException{2,3}Stmt` ou `deg(P)` (`JetCount`) pour le Mur 2** | `not_minimalJointRadicalException2_and_3`, `chebyshev_unit_square_counterexample_not_minimal2` | — | **`[REFUTED + COUNTEREXAMPLE]`** | **À ne PAS poursuivre** (`→ False`, piège `IMP-12`). |
| **NON** | **Crible simultané $\prod \Phi_r$, `Schanuel/`, `F6A-0` naïf, fermeture Mur 1 par `JRB` à rang borné seul** | `p2_oracle1.md`, `p2_oracle2.md` | — | **`[REFUTED + COUNTEREXAMPLE]`** | **À ne PAS poursuivre** (contre-exemples explicites vérifiés). |
