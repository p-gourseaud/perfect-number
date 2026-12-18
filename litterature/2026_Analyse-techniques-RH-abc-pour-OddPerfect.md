# Analyse des techniques de preuve et théorèmes intermédiaires de RH et *abc* réexploitables pour `no_odd_perfect`

- **Date de l'analyse** : `18 décembre 2026`
- **Sources Lean 4 auditées directement (lecture du code source, 0 extrapolation)** :
  1. **`external/riemann-hypothesis`** (Alpöge / Anthropic, édition `grh-lean` @ `406bf42fd1aa`, **Lean `v4.37.0`**, même commit Mathlib que `perfect-number`, `827` fichiers, `489 727` lignes, `0 sorry`).
  2. **`external/openai-math`** (OpenAI Families 383 & 384 @ `d8a83e95f278`, **Lean `v4.34.1`**, `ABC` `330` fichiers / `35 959` l., `Vojta/Unbounded` `265` fichiers / `28 450` l., `Transcendence` `628` fichiers / `192 564` l., `ExtendedRiemannHypothesis` `631` fichiers / `78 078` l., `0 sorry`, `0` dépendance externe hors Mathlib).
- **Cibles de référence dans `perfect-number`** : les **6 verrous résiduels** de [`AssemblyStatusV4.lean`](../strategy/Strategy/Proofs/AssemblyStatusV4.lean) (`hResB_not3`, `hResB_alpha5`, `hResB_alpha_ge17`, `hResC_alpha_ge5_tight`, `hResC_omega_ge3_g1_tight`, `hResC_omega_ge3_g_gt1_tight`), la piste `T12` ([`t12_lock_c_omega_ge3_tight_notes.md`](../proofs_or_notes/track_b/t12_lock_c_omega_ge3_tight_notes.md)) et les chantiers inconditionnels ($\operatorname{rad}(n) < n^{3/5}$, $\omega(n) \ge 7$, exposants pairs).

---

## 1. Synthèse exécutive — Les 6 enseignements majeurs

> **Convention anti-hallucination** : chaque affirmation ci-dessous distingue explicitement **[PROUVÉ DANS LA SOURCE]** (vérifié dans le `.lean` cité), **[PISTE TRANSFÉRABLE]** (stratégie mathématique à formaliser dans `perfect-number`), et **[OBSTRUCTION / ÉCART]** (limite théorique ou technique réelle).

1. **Un théorème puissant d'`openai/math` encore inexploité pour le Verrou C : `Vojta.Unbounded.LinearForms.jointRadicalBound`** *(**[PROUVÉ DANS LA SOURCE]**, compilé 100 % depuis les sources)* — Contrairement à *abc* appliqué équation par équation (qui multiplie les facteurs premiers partagés de $\operatorname{rad}(d)$ par $k = \omega(d)$ et bloque sur le mur `k = 3, e_max = 1` de `T12`), **`JointRadicalBound`** applique une borne *abc* simultanée à $k$ équations en ne comptant le **radical joint** $\operatorname{rad}(\operatorname{lcm}_i(a_i b_i c_i))$ qu'**une seule fois** (hors d'un polynôme exceptionnel $P \ne 0$). Pour les $k$ équations $q_i^{2e_i+1} - 1 = (q_i - 1)\sigma(q_i^{2e_i})$ du Verrou C ($\alpha = 1$), l'excédent net devient $\sum_{i \neq 0} (2e_i - 1)\log q_i - \log q_0$, **strictement positif même pour $e_1 = e_2 = 1$** dès que $q_1 q_2 > q_0^{1+\delta}$ *(**[PISTE TRANSFÉRABLE]** sous réserve de contrôler l'hypersurface $P = 0$ à $k$ fixé)*.
2. **Descente sur corps de nombres fixés ($K = \mathbb{Q}(\sqrt{-3})$) dans le Verrou B** — `sharp_higher_abc`, `uniformFormsBound` et `minimal_four_term_exception` valent sur **tout corps de nombres $K$** avec erreur $C \cdot \operatorname{cost}_u(K) = C [K:\mathbb{Q}]^u (1 + \frac{\log|D_K|}{[K:\mathbb{Q}]})$ *(**[PROUVÉ DANS LA SOURCE]**)*. Sur des corps fixés comme $\mathbb{Q}(\sqrt{-3})$ ($hResB\_alpha5$, $hResB\_alpha\_ge17$ : factorisation de $p^2 \pm p + 1 = (p \pm \omega)(p \pm \bar{\omega})$), $\operatorname{cost}_u(K) = O(1)$ ; côté `riemann-hypothesis`, `ImaginaryQuadraticField.lean` fournit déjà en `v4.37.0` la factorisation en idéaux premiers de $\mathbb{Q}(\sqrt{-d})$ *(**[PISTE TRANSFÉRABLE]**, passe le filtre anti-*spoof*)*.
3. **Une pile quasi complète pour formaliser des formes linéaires en 2 logarithmes (Laurent / Bugeaud–Laurent) *inconditionnellement* (sans *abc*)** — `openai/math` contient une bibliothèque autonome de **`864` lignes, 100 % pur Mathlib** : **`PadicLogarithms/Log/*`** (`Padic.log`, `PadicComplex.log`, `expRadius`, `norm_log`), complétée par **`Transcendence/Arith/AlgHeight/*`** (hauteurs de Weil, Liouville, `MvSize`, `mvSize_det`), **`GaussValuation.lean`** (`le_ellVal_geom_sum`, valuations $\ell$-adiques de $\zeta^j - 1$), et le patron de déterminant d'interpolation **`TwistedLattice.covolume_add_index_nonneg`** (Laurent 1994) dans `riemann-hypothesis` *(**[PISTE TRANSFÉRABLE]** à fort impact pour le Verrou B et Nagell–Ljunggren/Goormaghtigh)*.
4. **Pourquoi `EffectiveABC` d'`openai/math` ne ferme PAS la borne finie $B$ de `AssemblyStatusV4.lean`** *(**[PROUVÉ DANS LA SOURCE]**)* — L'inspection de `ABC/Effective/{Statement,ParameterChoice}.lean` montre que `cutoff δ` est une **tour de 4 exponentielles** : $s = 2^{\lceil 64000/\eta \rceil} \to k = 2^{s^{50}} \to h_0 = 2^{k^3} \to \operatorname{cutoff}(\delta) = 3^{h_0}$. Injecter `K = cutoff + 1` dans `no_odd_perfect_of_effective_abc_and_locks_v4` produit un seuil $B$ numériquement inaccessible, confirmant pourquoi **seules** des bornes explicites de type Baker/Laurent ou des réductions sans borne finie permettent d'abaisser $B$ vers un seuil vérifiable.
5. **Gains d'ingénierie Lean `v4.37.0` exploitables immédiatement (ROI maximal, 100 % pur Mathlib)** — `riemann-hypothesis` apporte le framework **`HasLogBound` + `scale_arith` / `scale_split`** (`Magnitudes.lean`), les optimisations **`Speed.lean`** (`attribute [simp ←, simp]`, `IsVoid`, priorité `GradeZero`), la documentation d'un piège Lean 4.37 (`grind` sur `ℝ` à grands numéraux), et révèle des tactiques **déjà dans notre Mathlib `v4.37.0`** (`IntervalDyadicReal.{Exp,Log,Sqrt}`, `SelbergSieve`, `Chebyshev`). Côté `openai/math`, **`Transcendence/Arith/Scl.lean`** propose la tactique log-linéaire `scl`.
6. **Limites structurelles assumées (anti-gaspillage)** — La machinerie centrale des deux preuves (groupes unitaires $U(p,q)$, correspondance thêta, séries discrètes, Shimura, Kisin, cohomologie cristalline, `GlobalSieve` côté RH ; `TensorHeight`, `Pressure`/`Activation`/`Perceptron`/`SpectralBooks`, `Transcendence/Eff` côté OpenAI) est **inapplicable** aux 6 verrous diophantiens d'`OddPerfect` et **ne casse pas la barrière des *spoofs***. De même, `Primes.lean` de `riemann-hypothesis` ne prouve pas `EffectiveLinnikERHStmt` (3 obstructions indépendantes).

```mermaid
flowchart LR
  subgraph RH["external/riemann-hypothesis (v4.37.0)"]
    RH_T["Magnitudes (HasLogBound, scale_arith) & Speed.lean"]
    RH_N["GaussValuation, ImaginaryQuadraticField, SUnits, ValuativeIntegrality"]
    RH_D["TwistedLattice (Laurent 1994), SiegelLemma, RootLemma (gaussFiltration)"]
    RH_A["LFunctionGrowth, Tauberian (Gamma), PolyaVinogradov, sum_Icc_vonMangoldt"]
  end

  subgraph OAI["external/openai-math (v4.34.1)"]
    OAI_J["Vojta.LinearForms: jointRadicalBound & uniformFormsBound"]
    OAI_P["PadicLogarithms/Log (864 l., pur Mathlib)"]
    OAI_H["Transcendence/Arith: AlgHeight, Gauge/Minkowski, Geometry/Count, Scl"]
    OAI_W["ABC/Zero/Wronskian & FrobeniusComparison (sans char 0)"]
  end

  subgraph OP["Cibles perfect-number"]
    LB["Verrou B (alpha >= 5, m < p^alpha, Phi_d(p), s v^2)"]
    LC["Verrou C (alpha = 1, omega(d) >= 3, T12)"]
    UN["Inconditionnel (rad(n), omega >= 7, exposants pairs)"]
    ENG["Ingénierie Lean v4.37.0 (tactiques & perfs)"]
  end

  OAI_J ==>|"Radical joint compte rad(d) 1 fois"| LC
  OAI_J -->|"Corps fixés Q(sqrt(-3))"| LB
  OAI_P ==>|"Formes lin. en 2 log p-adiques"| LB
  OAI_H -->|"Hauteurs Weil / Liouville / Siegel"| LB
  RH_N -->|"Valuations LTE & Z[omega]"| LB
  RH_N -->|"Z[omega] / Q(sqrt(-d))"| LC
  RH_D -->|"Déterminants d'interpolation"| LB
  RH_A -->|"Borne psi(x), L'/L, Taubérien"| UN
  RH_T ==>|"Adoption immédiate"| ENG
  OAI_H -->|"Tactique scl"| ENG
```

---

## 2. Audit approfondi de `external/riemann-hypothesis` (Lean `v4.37.0`)

### 2.1 Point critique de portabilité : `Mathlib` vs `TauCeti`
Bien que `external/riemann-hypothesis` partage exactement Lean `v4.37.0` et le même commit Mathlib (`b19a33db3379`) que `perfect-number`, son `lakefile.toml` dépend de **`TauCeti` (`v4.37.0`, ~5 966 modules)**. Plusieurs fichiers de `src/Lib/` sont des passerelles vers `TauCeti`. Les tableaux ci-dessous distinguent systématiquement :
- **`[Pur Mathlib]`** : copiable/adaptable directement dans `perfect-number` sans aucune nouvelle dépendance ;
- **`[Dépend TauCeti]`** : technique et énoncé inspirants, mais nécessite soit une réécriture courte en pur Mathlib, soit un portage sélectif ;
- **`[Couplé New]`** : intégré aux données adéliques de GRH (`Data P`, `CMType`, `HasEnoughRootsOfUnity E 5040`).

### 2.2 Théorie analytique (`src/Lib/Analytic/` & `src/New/Reduction/Zeros/`)

| Fichier (lignes) | Déclarations clés (vérifiées) | Statut & Dépendances | Utilité réelle pour `OddPerfect` |
| :--- | :--- | :--- | :--- |
| `src/New/Reduction/Zeros/PrimeNumberTheorem.lean` (229 l.) | `New.sum_Icc_vonMangoldt_le_six_mul` ($\sum_{n \le z} \Lambda(n) \le 6 \lfloor z \rfloor$), `New.abs_primeRemainder_sub_le_log`, `New.eventually_abs_primeRemainder_exp_le_inv_pow` | `sum_Icc_vonMangoldt_le_six_mul` = **`[Pur Mathlib]`** (4 l. via `Chebyshev.psi_le_const_mul_self`) ; reste `[Dépend TauCeti]` | Copiable en 4 lignes pour toute borne élémentaire sur $\psi(x)$ / $\theta(x)$ (ex. estimations de produits de premiers). |
| `src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` (274 l.) | `New.regularL`, `New.norm_regularL_le_linear` ($\le 8 N |s|$ en $\operatorname{Re} s \ge 1/2$), `New.norm_regularL_le_sq` ($\le l^2$ explicite via Hadamard 3-lignes), `New.norm_deriv_regularL_le` ($\le 2 l^3$) | `[Dépend TauCeti]` (`LFunction.Bounds`) + Hadamard Mathlib | **Utile seulement si l'on formalise `GRH ⇒ EffectiveLinnikERHStmt`** (bornes explicites en $N$ et $|s|$). |
| `src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean` (359 l.) | `New.eventually_abs_le_inv_pow_of_transform` (Post–Widder / loi Gamma, **sans intégrale de contour**), `New.abs_sub_le_of_unit_steps` | `abs_sub_le_of_unit_steps` = **`[Pur Mathlib]`** ; théorème principal `[Dépend TauCeti]` | Patron Lean élégant pour éviter Perron si l'on veut un théorème taubérien / asymptotique sur des sommes de premiers. |
| `src/Lib/Analytic/PolyaVinogradov.lean` (78 l.) & `QuadraticTwist.lean` (801 l.) | `New.polya_vinogradov` ($\|\sum_{v \le X} \chi(v)\| \le 2\sqrt{q}(1 + \log q)$), `two_pow_omega_le_two_mul_sqrt` ($2^{\omega(r)} \le 2\sqrt{r}$), `New.dirichletCharacter_jacobiSym_ne_one`, `New.norm_sum_jacobiSym_le` | `[Dépend TauCeti]` (`PolyaVinogradov`, `Quadratic.*`) | Secondaire : utile pour contrôler des sommes de symboles de Jacobi dans le graphe $G(N)$ ou $2^{\omega(r)}$ ; ne touche pas les 6 verrous. |
| `src/Lib/Analytic/Primes.lean` (426 l.) | `New.exists_prime_modEq_one_log_mem` ($\forall^{\infty} W,\ \forall k > 1,\ M^k \le W^A \implies \exists p \equiv 1 \pmod{M^k},\ \log p \in [U, U+W]$) via coupure gaussienne de Newman–Zagier sans contour | `[Dépend TauCeti]` (`GaussianCutoff`, `PowerLevel`) | **Ne prouve PAS `EffectiveLinnikERHStmt`** (voir diagnostic ci-dessous). Patron Newman–Zagier instructif. |

**Pourquoi `Primes.lean` ne donne pas `EffectiveLinnikERHStmt`** *(**[OBSTRUCTION / ÉCART]**)* :
1. Quantificateur asymptotique ineffectif (`∀ᶠ W in atTop`) ;
2. Module restreint aux puissances `M ^ k` d'une base **fixée** `M` (permettant d'évacuer les zéros de Siegel par descente au module fixe `M ^ 2`) ;
3. Uniquement la classe `1 mod M^k` et sans borne uniforme $O((\varphi(q)\log q)^2)$.

### 2.3 Cyclotomie, corps quadratiques, $S$-unités et valuations $\ell$-adiques

| Fichier (lignes) | Déclarations clés (vérifiées) | Statut & Dépendances | Utilité réelle & filtre anti-*spoof* |
| :--- | :--- | :--- | :--- |
| `src/Lib/General/NumberTheory/GaussValuation.lean` (475 l.) | `New.Selmer.le_ellVal_geom_sum` ($v(\alpha - 1) \ge \rho \le 1 \Rightarrow v(\sum_{i < \ell^n} \alpha^i) \ge n\rho$), `New.Selmer.ellVal_sub_one_of_isPrimitiveRoot` ($v(\zeta - 1) = 1/\varphi(\ell^{h+1})$), `New.Selmer.ellVal_pow_sub_one_of_isPrimitiveRoot` ($v(\zeta^j - 1) = \ell^{v_\ell(j)}/\varphi(\ell^{h+1})$), `gaussVal_mul`, `gaussVal_eq_add_sum_roots` | `[Dépend TauCeti]` + `SelmerModules`, mais les preuves de `le_ellVal_geom_sum` et des racines de l'unité sont courtes (**~40–60 l. réécrivibles en pur Mathlib**) | **Forte (Verrou B & C)** : capture exactement les valuations $\ell$-adiques des sommes géométriques $\sigma(p^\alpha)$ et de $\Phi_d(p) = \prod(\zeta - p)$. **Passe le filtre anti-*spoof*** (vraies valuations $v_\ell$). |
| `src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean` (590 l.) | `New.totient_mul_totient_le_finrank`, `New.QuadField d` ($\mathbb{Q}(\sqrt{-d})$ pour $d \equiv 3 \pmod 4$), `New.QuadField.embOfPrimitiveRoot`, `different_eq_span_and_adjoin_betaK` ($\mathcal{O}_K = \mathbb{Z}[\frac{1+\sqrt{-d}}{2}]$), `span_eq_or_exists_span_eq_mul`, `prime_inert_or_eq_mul` | Noyau **`[Pur Mathlib]`** (quelques lemmes via `TauCeti.NumberTheory.Multiquadratic`) | **Forte (Verrou B `hResB_alpha5` / `hResB_alpha_ge17` & Axe 3)** : factorisation explicite de $p^2 \pm p + 1 = s_i z_i^2$ dans $\mathbb{Z}[\omega]$ ($d = 3$) et de $x^2 + d y^2$ dans $\mathcal{O}_K$. **Passe le filtre anti-*spoof*** (factorisation unique en idéaux premiers de $\mathcal{O}_K$). |
| `src/Lib/General/NumberTheory/SUnitsAndClassNumber.lean` (149 l.) | `New.exists_ideal_pow_eq_span_singleton`, `New.eq_zero_of_forall_norm_lt_one` (entier algébrique $< 1$ à toute place infinie $= 0$), `New.SUnit.dirichlet_unit_theorem` | Les 2 premiers **`[Pur Mathlib]`** ; `SUnit` `[Dépend TauCeti]` | **Bonne (socle algébrique)** : passage des équations de Verrou B / Nagell–Ljunggren en équations en $S$-unités dans $\mathbb{Q}(\sqrt{-d})$ ou $\mathbb{Q}(\zeta_d)$. |
| `src/Lib/General/Algebra/ValuativeIntegrality.lean` (32 l.) & `FrobeniusOrbits.lean` (255 l.) | `RingHom.isIntegralElem_iff_forall_valuationSubring` (32 l.), `FiniteField.finrank_dvd_iff_forall_pow_card_eq`, `New.natDegree_eq_div_gcd_of_common_root` | `ValuativeIntegrality` = **`[Pur Mathlib]`** ; `FrobeniusOrbits` mixte | Briques légères utiles pour la décomposition de $\Phi_d(X) \bmod p$. |
| `src/Lib/ClassField/Global/ArtinReciprocity.lean` (645 l.) | `New.exists_prime_dvd_orderOf` (via `TauCeti` Zsigmondy), `New.artin_reciprocity`, `New.map_eq_one_iff_pos` | CFT adélique lourde + `TauCeti` | **Redondant / surdimensionné** : `perfect-number` possède déjà `Strategy.zsigmondy_primitive_divisor` en pur Mathlib (`CyclotomicAndGraph.lean`). |

### 2.4 Géométrie des nombres, déterminants d'interpolation & filtrations de Gauss

| Fichier (lignes) | Déclarations clés (vérifiées) | Statut & Dépendances | Utilité réelle pour `OddPerfect` |
| :--- | :--- | :--- | :--- |
| `src/New/Reduction/Lattices/TwistedLattice.lean` (512 l.) & `Colength.lean` (139 l.) | `New.TwistedLattice.covolume_add_index_nonneg` ($0 \le c + 2\delta + n'(b_{\text{short}} + b_{\text{denom}}) + b_{\text{volume}}$ : taille archimédienne vs divisibilité $p$-adique, inspiré de **Bost 2001 / Laurent 1994**), `CovolumeLe.sumElim` (Fischer), `New.ColengthDvd` | `[Couplé New]` + `[Dépend TauCeti]` | **Très fort patron conceptuel** : la version spécialisée sur $\mathbb{Q}$ (sans twists par place : formule du produit sur $\mathbb{Q}$ + Hadamard) est le cœur de la **méthode des déterminants d'interpolation de Laurent (1994)** pour les formes linéaires en 2 logarithmes (Verrou B, Goormaghtigh). |
| `src/New/Spanning/RemainingTerms/SiegelLemma.lean` (749 l.) & `MinkowskiTheorems.lean` (696 l.) | `New.Filling.siegel_lemma` (Bombieri–Vaaler adélique), `New.minkowski_first`, `New.Core.minkowski_second_theorem` | `[Couplé New]` + `[Dépend TauCeti]` | Méthodologie utile, mais sur $\mathbb{Z}$ un lemme de Siegel élémentaire par principe des tiroirs (~50 l. pur Mathlib) suffit largement. |
| `src/New/UpperBound/ElementaryDivisors/RootLemma.lean` (249 l.) | `New.gaussFiltration`, `New.algHom_sub_mem_gaussFiltration_of_gain` (préservation de la filtration de Gauss pondérée sur `MvPolynomial σ R` sous perturbation de gain $\delta \ge 0$) | Wrapper `[Dépend TauCeti]` (`MvPolynomial.GaussFiltration`) | La partie `FrobeniusCycle` est spécifique à RH, mais le patron `gaussFiltration` (~50 l. pur Mathlib) est transférable aux **lemmes de zéros** / méthode polynomiale de Stepanov. |
| `src/Lib/General/LinearAlgebra/{IntegralLattices,HermiteForm}.lean` (931 + 263 l.) | `New.exists_generalized_inverse`, `New.exists_mul_add_mul_eq_one`, `New.v_matrix_mul_le`, `New.mem_intGL_iff_det` (**`[Pur Mathlib]`**) ; SNF/HNF (`[Dépend TauCeti]`) | Mixte | Briques d'algèbre linéaire valuée mobilisables pour réseaux/matrices entières. |

### 2.5 Outillage Lean `v4.37.0` immédiatement adoptable (`Magnitudes.lean` & `Speed.lean`)

1. **`src/New/Reduction/Data/Magnitudes.lean` (725 l., noyau ~180 l. 100 % `[Pur Mathlib]`)** :
   - Définit `class HasLogBound (D : Data P) (u : Bool) (F : ℝ) (l : outParam ℝ)` (`if u then |F| ≤ exp l else exp l ≤ F`) où l'exposant `l` est synthétisé automatiquement sur l'arbre syntaxique (`1`, `exp c`, `ℕ`, `^`, `√`, `*`, `+`, `/`, `∑`, `log`, `A!`).
   - Les macros **`scale_arith D`** et **`scale_split D`** déchargent des inégalités multi-échelles (`F < G`, `A ≤ B`) en **une seule ligne** (`D.nat_le_of_hasLogBound`), évitant l'explosion combinatoire des `max`/`min` imbriqués.
   - **Piège Lean `v4.37.0` documenté l. 188–190** : le noyau Lean 4.37 rejette les preuves `grind` sur `ℝ` contenant de trop grands numéraux (d'où `scale_grind` restreint aux numéraux $\le 1000$ et le basculement vers `scale_arith`/`scale_split`).
   - **Gain concret sur `perfect-number`** : applicable directement à `OddPerfectParams n` pour automatiser les dizaines d'inégalités d'exposants dans `LockBTightBounds.lean`, `LockCOmegaGeThreeDeep.lean`, `DrisNarrowBandTight.lean` et `AssemblyStatusV4.lean`.
2. **`src/Lib/Speed.lean` (110 l., 100 % `[Pur Mathlib]`, 0 axiome)** :
   - Baisse la priorité des instances `SetLike.GradeZero.inst*` (`attribute [instance 20]`).
   - Astuce **`attribute [simp ←, simp]`** : retire de manière **persistante** (propagée aux fichiers importateurs, contrairement à `attribute [-simp]`) 46 lemmes `simp` coûteux.
   - **`New.IsVoid`** (`@[simp 1001] lemma isEmpty_iff_isVoid : IsEmpty α ↔ IsVoid α := .rfl`) pour court-circuiter la recherche d'instances `IsEmpty` dans `simp`.
   - **Tactiques déjà présentes dans notre Mathlib `v4.37.0`** (repérées via `Speed.lean`) : **`Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.{Exp,Log,Sqrt}`** (bornes numériques certifiées sur `exp`/`log`/`sqrt` sans bricolage manuel !), `Mathlib.Tactic.NormNum.{IsCoprime,IsSquare,LegendreSymbol,ModEq,NatLog,NatSqrt,Prime}`, `Mathlib.NumberTheory.SelbergSieve`, `Mathlib.NumberTheory.Chebyshev`, `Mathlib.RingTheory.Radical.NatInt`.

---

## 3. Audit approfondi de `external/openai-math` (Lean `v4.34.1`, `@ d8a83e95f`)

### 3.1 Architecture globale et mécanique réelle d'`ABC` / `ABC/Effective`
Contrairement aux attentes habituelles (IUT / théorie de Mochizuki), la preuve d'OpenAI repose sur une **contradiction entre décodage de paquets mod $p$ et économie adélique de prix tensoriel** (sans aucune dépendance externe hors Mathlib `d13f23b7`) :
1. **Développement en base $e^{H/k}$ & sondes** (`ABC/Rational/ProbesMain.lean`, `ABC/Effective/Rational/Deduction.lean`) : un contre-exemple $(a,b,c)$ à $(1-\eta)\log c < \log\operatorname{rad}(abc)$ ($H = \log c$) fournit 3 blocs matriciels $M_0, M_1, M_2$ à supports de lignes disjoints réalisant une économie adélique `Saving (σ.zeta * H)`.
2. **Du qualitatif à l'effectif (`Effective/Params.lean`, `Effective/Fold/SimultaneousTransport.lean`)** : pour un contre-exemple isolé, on fabrique des substituts bon marché congrus mod $\ell^s$ pour tous les premiers $\ell \in [H^{50}, H^{100}]$ mais de hauteur $T X^{995} \ll T X^{1000}$, repliés par `Fold.simultaneous_transport`.
3. **Polarisation, Décodeur, Witt & Wronskien sans caractéristique $0$** (`ABC/Polar.lean`, `ABC/Decoder/Main.lean`, `ABC/Zero/{Wronskian,Main}.lean`, `ABC/Effective/Line/{FrobeniusExtraction,FrobeniusComparison,ValuedZeroEstimate}.lean`) :
   - **`ABC/Zero/Wronskian.lean`** (`131` l.) : `wronskian_kill` élimine $Q = D^{[p]}$ sans supposer $\operatorname{char} = 0$ via $\det(D^{[i]}(Q^{[j]} f))$, puis `Zero.project` descend les slots de Witt (`badBound` $\le (8a)^{2^s}$).
   - **`FrobeniusExtraction.lean` & `FrobeniusComparison.lean`** : extraction gloutonne `Root.greedy` ($f \mapsto D^{[p-1]}(f X^a)$) préservant une première log-valuation $v$ tout en bornant la perte dans une seconde log-valuation $w$ (`Root.comparison`), amplifiée par `Valued.amplify` ($x \mapsto x^H$) pour prouver `Line.nonvanishing`.
4. **Prix tensoriel & saut de prix** (`ABC/HeightPrice/{Spec,Close}.lean`, `ABC/Cost/Main.lean`, `Effective/Price/RepeatedTarget.lean`) : un `ColdPrice K` satisfait simultanément un rabais de prix adélique (`HeightPrice.Menu`) et une formule du produit (`Cost.Recovery`), forçant un saut strict $> 1/(2\sigma.\text{mstar})$ à chaque sonde jusqu'à contredire une fenêtre bornée.

**Anatomie exacte de la tour de 4 exponentielles (`ABC/Effective/Statement.lean` & `ParameterChoice.lean`)** :
$$\eta(\delta) = \frac{\delta}{1+2\delta}, \quad s = \operatorname{wittLength}(\eta) = 2^{\lceil 64000/\eta \rceil}, \quad k = \operatorname{digitCount}(\eta) = 2^{s^{50}}, \quad h_0 = \operatorname{heightThreshold}(\eta) = 2^{k^3}, \quad \operatorname{cutoff}(\delta) = 3^{h_0}.$$
Bien que `EffectiveBound` fournisse même un algorithme primitif récursif (`primrec_threshold`, `primrec_winners`, `primrec_optimum`) pour le multiplicateur optimal, `cutoff(2/11)` est astronomiquement hors de portée de toute énumération finie — ce qui explique pourquoi la réduction `no_odd_perfect_of_effective_abc_and_locks_v4` avec `K = cutoff + 1` ne produit pas une borne finie $B$ vérifiable, contrairement à ce qu'offrirait `BakerExplicitABCStmt` ou des bornes directes de type Laurent/Matveev.

### 3.2 Les théorèmes encore inexploités de `Vojta/Unbounded` (`265` fichiers, déjà compilés 100 % depuis les sources)

| Fichier (`external/openai-math/lean/`) | Déclarations exactes | Contenu mathématique précis | Effet potentiel sur `OddPerfect` |
| :--- | :--- | :--- | :--- |
| `OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean` & `Bounds.lean` | **`LinearForms.jointRadicalBound`** (`JointRadicalBound`, `jointRad`) | $\forall \iota$ fini, $\forall \eta > 0$, $\exists P \in \mathbb{Q}[\iota] \setminus \{0\}$, $\forall u > 0$, $\exists C$, $\forall K$ corps de nombres, $\forall z : \iota \to K \setminus \{0,1\}$ avec $P(z) \ne 0$ : $(1 - \eta)\sum_{i \in \iota} h(z_i) \le \operatorname{mean}(\operatorname{jointRad}(z)) + C\cdot \operatorname{cost}_u(K)$. | **PERCÉE POTENTIELLE SUR VERROU C (`ω(d) ≥ 3, e_i = 1`)** : voir calcul détaillé en §4.2 ci-dessous ! Compte $\operatorname{rad}(d)$ **une seule fois** sur $k$ équations couplées. |
| `OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean` & `Bounds.lean` | **`LinearForms.uniformFormsBound`** (`UniformFormsBound`, `factor`, `JetCount.exceptionalDegree`) | Version uniforme sur tout corps de nombres $K$ du théorème du sous-espace à radical pour des changements de bases $M_b \in \mathrm{GL}_\alpha(\mathbb{Z})$, avec borne de degré calculable (`Primrec`) sur le polynôme homogène exceptionnel $P \in \mathbb{Q}[\alpha]$. | **Verrou B & C sur corps de nombres fixés** (ex. $\mathbb{Q}(\sqrt{-3})$ pour `hResB_alpha5` / `hResB_alpha_ge17`), mais ineffectif en $C$ et non uniforme en $d$ sur $\mathbb{Q}(\zeta_d)$ ($\operatorname{cost}_u \asymp \varphi(d)^u \log d$). |
| `OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean` & `ExceptionalLocus.lean` | `minimal_four_term_exception`, `Four.curve_degree_bound`, `Box`, `Smallest`, `Estimate`, `Forced` | Pour tout $c > 1$, lieu exceptionnel minimal exact `exceptional c` = union finie (calculable !) des courbes planes vérifiant `Box c s` ($g=0 \land m \ge c(r-2)$ ou $g=1 \land m \ge cr$). Hors ce lieu, $h(\operatorname{coords} x) \le c\cdot\operatorname{rad}_E(\operatorname{coords} x) + C\cdot\operatorname{cost}_u(E)$ sur **tout** corps de nombres $E$. | Déjà ponté sur $\mathbb{Q}$ pour $c = 3 + \varepsilon$ dans [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean) ; **généralisable sur corps quadratiques fixés** $E = \mathbb{Q}(\sqrt{-3})$ (même argument Brownawell–Masser, car `exceptional_gt_three_imp_subsum` vaut sur $\overline{\mathbb{Q}}$ !) pour des sommes à 4 termes dans $\mathbb{Z}[\omega]$. |
| `OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean` & `FieldTerms.lean` | `sharp_higher_abc`, `cost`, `charge`, `ProjectiveRadical.{tupleHeight,radical}` | Pour $n \ge 2$, $[F(\operatorname{ratioField} F\ a) : F] \le b$ et $P(a) \ne 0$, $h_{\text{proj}}(a) \le (1+\varepsilon)(\operatorname{rad}(a) + \operatorname{charge}(F, E)) + C\cdot\operatorname{cost}_u(F)$ ($P = 1$ pour $n = 2$). | Explique l'obstruction géométrique réelle pour $n \ge 3$ : `Four/Necessity/ForcedCurves.lean` (`Four.necessity`) prouve l'existence de suites infinies violant la borne sur chaque courbe de `Box c`. |

### 3.3 Briques autonomes à fort levier dans `Transcendence` (`Arith`, `PadicLogarithms`, `Shared`)

| Module (`external/openai-math/lean/OAI/NumberTheory/Transcendence/`) | Volume & Autonomie | Déclarations clés (vérifiées) | Utilité directe pour `OddPerfect` |
| :--- | :--- | :--- | :--- |
| **`PadicLogarithms/Log/{Def,Series,Approximation,Basic,Disc,Exp}.lean`** | **6 fichiers, `864` lignes — 100 % pur Mathlib (`0` import OAI)** | `Padic.log`, `PadicComplex.log`, `PadicLogarithms.logCorrect`, `PadicComplex.expRadius` ($p^{-1/(p-1)}$), `expRadiusCorrect`, `norm_log` ($\|\log_p x\| = \|x-1\|$), `log_exp`, `exp_log`, `log_eq_zero`, `PadicComplex.exists_power_close` | **PRIORITÉ #1 de portage** (`< 1` session en `v4.37.0`) : socle manquant de Mathlib pour formaliser **inconditionnellement** les formes linéaires en 2 logarithmes $p$-adiques (Bugeaud–Laurent 1996) sur Verrou B ($\sigma(p^\alpha)/2 = sv^2$), Nagell–Ljunggren et $q^{2e+1} - 1 = (q - 1)d_q$. |
| **`Arith/AlgHeight/{Defs,Basic,Int,Operations,Roots,Mv}.lean`** (+ `Arith/Place/*`) | `8` fichiers (`1 937` l.) + `16` fichiers `Place` (`5 022` l.) — indépendant des 4 grands moteurs | `projectiveHeight`, `affineHeight`, `height`, `*_map`, `*_eq`, **Liouville** (`Emb.le_abv`, `le_norm_map`), `height_root_le`, `affineHeight_minpoly_le`, `MvSize`, **`mvSize_det`** (taille d'un déterminant polynomial), `norm_aeval_qbar_le`, `intMvSize_clear` | **PRIORITÉ #2 pour un programme diophantien inconditionnel** : fournit exactement l'API de hauteurs de Weil et de déterminants d'interpolation nécessaire aux preuves de Baker / Laurent / Matveev. |
| **`Arith/Gauge/*` & `Arith/Geometry/*`** | `9` + `9` fichiers (`5 994` l.) — autonome au-dessus de `Place` | `IsGauge.exists_auerbach`, `Pivot.entry_le` (Plücker), `MinkowskiLaws.assemblyStep` (**sans volume adélique en grande dim.**), `GoN.short_basis` (base courte par parité mod 2), `MahlerCompact.assemblyStep`, `TransferLaws.assemblyStep`, `Hermite.dual_small` | Socle propre pour LLL / réduction de réseaux / lemme de Siegel effectif sur corps de nombres. |
| **`Arith/Scl.lean`** (7 fichiers) | `4 716` lignes — autonome | Tactique **`scl`** (programmation log-linéaire pour `exp`/`log`/`rpow`/`atTop`) | **Haute valeur d'ingénierie** (complémentaire à `HasLogBound` de `riemann-hypothesis`, plus lourd à porter en `v4.37.0`). |
| **`Shared/FieldDerivation.lean`** | `1` fichier, `254` lignes — **100 % pur Mathlib** | `extend_derivation`, `derivation_of_independent`, `isAlgebraic_iff_deriv_zero`, `algebraicIndependent_iff_deriv` | Compact et propre ; déjà utilisé dans notre [`CheckHigherABC.lean`](../external/bridges/CheckHigherABC.lean) (méthode Wronskien / Mason–Stothers). |

### 3.4 Aperçu ciblé de `ExtendedRiemannHypothesis` (`631` fichiers, `78 078` lignes)
- `Main.lean` et `FormalConjectures.lean` prouvent `dedekindZeta_criticalLine`, `riemannHypothesis`, `exists_heckeLFunction`, `exists_artinLFunction`, `GRH.generalized_riemann_hypothesis` et `ERH.extended_riemann_hypothesis`.
- Briques classiques identifiées : `Zeta/RiemannReal.lean` (`riemannZeta_real_ne_zero` via Mellin de $\{t\}$), `Zeta/Continuation.lean` (`dedekindZeta_meromorphicContinuation`), `Primes/Gaussian/Spec.lean` (`Primes.Gaussian.Explicit`, formule explicite gaussienne sur rectangle fini), `Primes/Chebotarev.lean` (qualitatif).
- Le cœur (`Pressure`, `Activation`, `SpectralBooks`, `Perceptron/Sphere/GaussianPolar.lean`, `Comparison/CriticalLine.lean`) est couplé au moteur monolithique `TensorHeight`/`ColdPrice` (>100k lignes) et ne vise que la contradiction d'un excès de premiers issu d'un zéro hors ligne : **non transférable** aux équations diophantiennes ponctuelles d'`OddPerfect`.

---

## 4. Matrice croisée : Techniques & Théorèmes $\times$ Cibles de `perfect-number`

### 4.1 Vue d'ensemble par verrou de [`AssemblyStatusV4.lean`](../strategy/Strategy/Proofs/AssemblyStatusV4.lean)

| Cible `perfect-number` | Obstruction mathématique actuelle | Techniques / Théorèmes sources pertinents | Filtre anti-*spoof* (`descartesSpoof`) | Effet réaliste |
| :--- | :--- | :--- | :--- | :--- |
| **Verrou C : `hResC_omega_ge3_g1_tight` & `hResC_omega_ge3_g_gt1_tight`** ($\alpha = 1, \omega(d) \ge 3$, murs `T12` dont `k = 3, e_max = 1`) | Appliquer *abc* séparément aux $k$ équations $q_i^{2e_i+1}-1=(q_i-1)\sigma(q_i^{2e_i})$ compte $\operatorname{rad}(d)$ **$k$ fois** ; les solutions de Pell `(3, 181, 313)` satisfont $q_1 q_2 > q_3$ et bloquent *abc* mono-équation. | **`Vojta.LinearForms.jointRadicalBound`** (`openai/math`) + `T12` compression | ✅ **Passe** (finitude des solutions à grande hauteur ; `descartesSpoof` a $d = 819$, sous la borne finie) | **Fort sur le régime `k` fixé & $q_0 < \prod_{i \neq 0} q_i^{2e_i-1}$** (détail §4.2) ; reste à gérer l'hypersurface $P = 0$ et le régime $\omega(d) \to \infty$ |
| **Verrou B : `hResB_alpha5` & `hResB_alpha_ge17`** ($3 \mid \frac{\alpha+1}{2}$, $p^2 \pm p + 1 = s_i z_i^2$, $s_i > S$) | Équations quadratiques/exponentielles couplées $p^{2k} \pm p^k + 1 = s_i z_i^2$ et $p^{3k} + 1 = 2 s_B y^2$ à grande partie sans carré ($s_i > S$, $(p^\alpha)^a < s^b$). | **`ImaginaryQuadraticField.lean`** (`riemann-hypothesis`, $\mathbb{Z}[\omega]$) + **`MinimalFourTermException` / `uniformFormsBound` sur $K = \mathbb{Q}(\sqrt{-3})$** + **`PadicLogarithms` + `TwistedLattice` (Laurent 1994)** | ✅ **Passe** (factorisation unique dans $\mathbb{Z}[\omega]$ + valuations $v_\ell$ exactes) | **Moyen à fort** : scission linéaire de $\Phi_3, \Phi_6$ dans $\mathbb{Z}[\omega]$ et formes linéaires en 2 log $p$-adiques ; *ne supprime pas seul le cas où tous les $s_i$ croissent comme $p^{\text{max}}$* |
| **Verrou B : `hResB_not3`** ($9 \le \alpha, 3 \nmid \frac{\alpha+1}{2}, s_A, s_B > S$) & **Verrou C : `hResC_alpha_ge5_tight`** | Facteurs cyclotomiques $\Phi_d(p) \mid \sigma(p^\alpha)$ d'exposant $\alpha$ arbitraire et $s_A, s_B > S$ avec $(p^\alpha)^a < s^b$. | **`GaussValuation.lean`** (`le_ellVal_geom_sum`, $v_\ell(\zeta^j - 1)$) + **`PadicLogarithms/Log`** + **`AlgHeight`** (Bugeaud–Laurent / formes lin. en 2 log $p$-adiques) | ✅ **Passe** (primalité réelle de $p$ et ordre exact mod $\ell^k$) | **Moyen** : permet des bornes **inconditionnelles** sur $\alpha$ quand $s$ ou $\omega(s)$ est contrôlé ; reste insuffisant pour un $s$ totalement générique à $(p^\alpha)^a < s^b$ |
| **Chantiers inconditionnels** ($\operatorname{rad}(n) < n^{3/5}$, $\omega(n) \ge 7$, $N > 10^{17}$, Axe 3) | Analyse de cas d'exposants pairs et bornes de produits de premiers / inégalités logarithmiques lourdes. | **`HasLogBound` / `scale_arith`** (`Magnitudes.lean`), **`IntervalDyadicReal.{Exp,Log,Sqrt}`** (Mathlib `v4.37.0`), `sum_Icc_vonMangoldt_le_six_mul`, `ImaginaryQuadraticField` ($\mathbb{Z}[\omega]$ pour Hagis–McDaniel cubique $q_0 \equiv 1 \pmod 3$ de `T5` !) | ✅ **Passe** (`T5` cubique & $\operatorname{rad}(n)$ testés sur `descartesSpoof`) | **Gain immédiat** pour `T5` (`EvenExponentsTight`) et la rapidité de preuve sur `RadicalRegimeTight` / `OmegaSix` |
| **EvenPerfect / Mersenne** (`Silverman`, `2^p - 1`) | Lacunarité exponentielle de $2^p - 1$. | **`PadicLogarithms/Log`** + `SUnitsAndClassNumber` (`dirichlet_unit_theorem`) | N/A | Utile sur les propriétés $p$-adiques de $2^p - 1$ (Wieferich), mais ne résout pas l'infinité des premiers de Mersenne |

### 4.2 Zoom mathématique : `JointRadicalBound` appliqué au Verrou C (`α = 1`, $\omega(d) = k \ge 3$)

Considérons un nombre parfait impair du Verrou C avec $\alpha = 1$, $d = \sigma(m^2)/p$, $\omega(d) = k \ge 3$, et notons $q_0, q_1, \dots, q_{k-1}$ les $k$ facteurs premiers distincts de $d$ (avec exposants $e_i = v_{q_i}(m) \ge 1$ et $p \mid \sigma(q_0^{2e_0}) = g p$, donc $q_0^{2e_0+1} - 1 = g (q_0 - 1) p$). Pour chaque $i \in \{0, \dots, k-1\}$, posons :
$$z_i := q_i^{2e_i + 1} \in \mathbb{Q} \setminus \{0, 1\}, \qquad z_i - 1 = (q_i - 1)\,\sigma(q_i^{2e_i}).$$
Puisque tout diviseur premier de $\sigma(q_i^{2e_i})$ divise $\sigma(m^2) = p d$, **tous les facteurs premiers de $\prod_{i=0}^{k-1} \sigma(q_i^{2e_i})$ sont contenus dans $\{p, q_0, \dots, q_{k-1}\}$**. En appliquant **`Vojta.Unbounded.LinearForms.jointRadicalBound`** sur $K = \mathbb{Q}$ ($\operatorname{cost}_u(\mathbb{Q}) = 1$) :
- **Membre de gauche** : $\sum_{i=0}^{k-1} h(z_i) = \sum_{i=0}^{k-1} (2e_i + 1)\log q_i$.
- **Membre de droite (`jointRad z`)** : chaque premier $r$ où un $z_i$ ou $1 - z_i$ n'est pas de valuation $1$ divise $p \cdot \prod_{i=0}^{k-1} q_i(q_i - 1)$, donc est compté **une seule fois** :
  $$\operatorname{mean}(\operatorname{jointRad}(z)) \le \log p + \sum_{i=0}^{k-1} \log\big(q_i(q_i - 1)\big) < 2e_0 \log q_0 + 2 \sum_{i=0}^{k-1} \log q_i.$$
- **Bilan des exposants** (hors de l'hypersurface exceptionnelle $P(z_0, \dots, z_{k-1}) = 0$) :
  $$(1 - \eta)\sum_{i=0}^{k-1} (2e_i + 1)\log q_i - 2e_0 \log q_0 - 2\sum_{i=0}^{k-1} \log q_i \le C,$$
  c'est-à-dire, en séparant $i = 0$ et $i \ge 1$ :
  $$\sum_{i=1}^{k-1} \big(2e_i - 1 - \eta(2e_i + 1)\big)\log q_i \;-\; \big(1 + \eta(2e_0 + 1)\big)\log q_0 \;\le\; C.$$
- **Conséquence directe (`[PISTE TRANSFÉRABLE]`)** :
  - Chaque premier $q_i$ ($i \ge 1$) apporte un poids **strictement positif** $\approx (2e_i - 1) \ge 1$, **y compris lorsque $e_i = 1$** !
  - Dès que $\prod_{i=1}^{k-1} q_i^{2e_i - 1} \ge q_0^{1 + \delta}$ (ce qui inclut **en particulier tout le régime $q_0 < q_{\max}$ pour $k \ge 3$**, où `T12` Test 3B se heurtait aux solutions de Pell `(3, 181, 313)`), l'inégalité **borne simultanément tous les $q_i$ et $p$** hors de $P(z) = 0$ !
- **Obstacles restants à traiter honnêtement (`[OBSTRUCTION / ÉCART]`)** :
  1. **Lieu exceptionnel $P(q_0^{2e_0+1}, \dots, q_{k-1}^{2e_{k-1}+1}) = 0$** : nécessite de montrer (ou de restreindre à $k = 3$) qu'un tel polynôme non nul ne contient pas une famille infinie de puissances de nombres premiers distincts satisfaisant la contrainte multiplicative $\sigma(q_i^{2e_i}) \mid pd$ (ou de récurrer par dimension sur les sous-variétés de $P = 0$).
  2. **Régime $q_0 \gg \prod_{i \ge 1} q_i^{2e_i-1}$** : lorsque $q_0$ domine largement les autres premiers, l'excédent redevient négatif (exactement le régime déjà partiellement capturé par `IsLockCOmegaThreeCaptured` + `T12` Mur 1 pour $e_0 \ge 3$, mais encore ouvert pour $e_0 \in \{1, 2\}$).
  3. **Ineffectivité et dépendance en $k = \omega(d)$** : $P$ et $C$ dépendent de $k$, donc cette piste ferme des strates à $\omega(d) = k$ fixé, pas $\omega(d) \to \infty$.

---

## 5. Feuille de route priorisée de réexploitation

### Priorité P1 — Quick wins immédiats (100 % pur Mathlib `v4.37.0`, < 1 journée chacun)
1. **Micro-bibliothèque `HasLogBound` + `scale_arith` / `scale_split`** (adaptée de `external/riemann-hypothesis/src/New/Reduction/Data/Magnitudes.lean`, ~180 l. pur Mathlib) : simplifier radicalement les chaînes d'inégalités sur `OddPerfectParams` dans les futurs modules (`LockCOmegaGeThreeTight` `T12`, `RadicalRegimeTight`, `AssemblyStatusV5`), et tirer parti de **`IntervalDyadicReal.{Exp,Log,Sqrt}`** déjà présent dans Mathlib `v4.37.0`.
2. **Adoption sélective des astuces `Speed.lean`** : documenter dans `docs/03-proof-engineering.md` le piège `grind` grands numéraux sur `ℝ` (Lean `v4.37.0`), `attribute [simp ←, simp]` et `IsVoid` pour les futurs modules lourds.
3. **Énoncé `JointRadicalBoundStmt` dans `assumptions/Assumptions/ExternalConjectures.lean` + pont vérifié dans `external/bridges/CheckHigherABC.lean`** *(zéro recompilation d'`openai/math` : `LinearForms/Bounds.lean` est déjà dans les `1 075` modules compilés 100 % depuis les sources !)* : permet d'explorer rigoureusement en Lean `v4.37.0` la piste §4.2 sur `Verrou C` (`k = 3, e_max = 1`) avant tout portage lourd.

### Priorité P2 — Briques algébriques et $p$-adiques ciblées (fort levier inconditionnel, 1–3 sessions)
4. **Portage autonome de `PadicLogarithms/Log/*`** (`864` l., 0 import OAI, `v4.34.1 → v4.37.0`) + adaptation courte en pur Mathlib de **`GaussValuation.lean`** (`le_ellVal_geom_sum`, $v_\ell(\zeta^j - 1)$) : prépare une formalisation inconditionnelle de **formes linéaires en 2 logarithmes $p$-adiques** (Bugeaud–Laurent) pour attaquer Nagell–Ljunggren, Goormaghtigh et les équations cyclotomiques du Verrou B.
5. **Portage sélectif d'`ImaginaryQuadraticField.lean`** (cas $d = 3$, $\mathbb{Z}[\omega]$) : accélère la piste **`T5` (`EvenExponentsTight.lean`)** pour Hagis–McDaniel cubique ($q_0 \equiv 1 \pmod 3$, $\sigma(q_0^2) = q_0^2 + q_0 + 1 = (q_0 - \omega)(q_0 - \bar{\omega})$) ainsi que l'analyse de `hResB_alpha5` ($p^2 \pm p + 1$).

### Priorité P3 — Chantiers exploratoires (seulement si une réduction mathématique est validée sur papier / Python)
6. **Déterminant d'interpolation de Laurent (1994) sur $\mathbb{Q}$** : combiner le schéma conceptuel de `TwistedLattice.covolume_add_index_nonneg` (`riemann-hypothesis`) avec `AlgHeight/{Operations,Mv}.lean` (`mvSize_det`, `le_norm_map` d'`openai/math`) et un lemme de Siegel élémentaire sur $\mathbb{Z}$ pour borner $|a\log p - b\log q|$ sans *abc*.
7. **Extension de `CheckHigherABC.lean` à $K = \mathbb{Q}(\sqrt{-3})$** : notre lemme `exceptional_gt_three_imp_subsum` vaut déjà sur $\overline{\mathbb{Q}}$ ; seul le Bloc 3 (hauteur/radical sur $\mathbb{Z}[\omega]$) serait à dupliquer pour obtenir une borne à 4 termes directement dans $\mathbb{Z}[\omega]$.
8. **Portage de la tactique `Arith/Scl.lean`** (`4 716` l.) : utile seulement si `HasLogBound` + `scale_arith` se révèle insuffisant pour les futurs modules.

---

## 6. Fausses pistes explicitement écartées (NE PAS INVESTIR)

Pour préserver l'effort des contributeurs et éviter les impasses à ROI nul :

1. **Machinerie automorphe et cohomologique de `external/riemann-hypothesis`** : groupes unitaires $U(p,q)$, séries discrètes (`Lib/DiscreteSeries`), correspondance thêta (`Lib/Weil`, `Lib/SiegelWeil`), variétés de Shimura (`Lib/Shimura`), représentations galoisiennes (`Lib/GaloisRep`), modules de Kisin et comparaison cristalline (`Lib/PadicHodge`, `Lib/PadicComparison`, `Lib/Cohomology`). Aucun pont conceptuel connu vers une solution ponctuelle de $\sigma(N) = 2N$ (absence de motif/courbe de Frey à $\omega(N)$ arbitraire).
2. **`GlobalSieve` / `OneSidedPoisson` (`riemann-hypothesis`)** : crible harmonique adélique pour le second moment de séries de Poincaré, sans lien avec les cribles multiplicatifs classiques sur $q \equiv 1 \pmod d$ (utiliser directement `Mathlib.NumberTheory.SelbergSieve`).
3. **`Voronoi`, `Stickelberger`, `Grunwald`, `Chebotarev` qualitatif (`riemann-hypothesis`)** : couplés à la CFT adélique / `TauCeti`, ineffectifs ou dédiés aux bornes de $|\text{Ш}^{\text{odd}}|$.
4. **Tenter de déduire `EffectiveLinnikERHStmt` depuis `Primes.lean`** : structurellement impossible sans nouvelle théorie analytique (1 500–3 000 l.) et inutile tant que `EffectiveLinnikERHStmt` a **0 consommateur** dans `strategy/`.
5. **Moteur monolithique d'`openai/math`** : ne pas tenter de porter `ABC`, `Vojta/Unbounded`, `ERH`, `Pressure`, `Activation`, `SpectralBooks`, `Perceptron` ou `Schanuel/TensorHeight` en Lean `v4.37.0` (cône couplé $> 150\,000$–$250\,000$ lignes), ni `Transcendence/Eff` (calculabilité `Partrec` sans objet pour `no_odd_perfect`).
6. **Branchement direct en `[[require]]` de `external/riemann-hypothesis`** dans `perfect-number/lakefile.toml` : ajouterait ~16 Go (`TauCeti` + `grh-lean`) au build de chaque contributeur pour décharger deux hypothèses (`RH`, `GRH`) qui ne ferment aucun des 6 verrous résiduels (`IMP-07`).
