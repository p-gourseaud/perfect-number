# Guide de passation (`HANDOVER.md`) — Projet `perfect-number` (Lean `v4.37.0`)

Ce document résume l'état exact du dépôt à l'issue des **Runs #1 → #6** (tag Git `swarm` sur `main`) afin de permettre à des collègues mathématiciens / Lean 4 de reprendre immédiatement le projet en toute confiance.

---

## 1. Vérification déterministe en 2 minutes

Le **compilateur Lean est juge déterministe** : toute preuve validée compile sans `sorry`, sans avertissement (`-DwarningAsError=true`) et dépend exclusivement de `[propext, Classical.choice, Quot.sound]`.

```bash
# 1. Récupérer le cache Mathlib v4.37.0 et compiler l'ensemble du dépôt
lake exe cache get
lake build

# 2. Vérifier l'absence de sorry/axiom/admit/unsafe/native_decide hors les 2 conjectures ouvertes
grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' \
  PerfectNumber.lean PerfectNumber/ assumptions/ strategy/

# 3. Inspecter les axiomes du point d'entrée maître v4
lake env lean --stdin <<'EOF'
import Strategy
#print axioms Strategy.Proofs.odd_perfect_unconditional_master_summary_v4
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_locks_v4
#print axioms Strategy.Proofs.kuhnel_omega_ge_six
#print axioms Strategy.Proofs.no_odd_perfect_below_10_pow_17
#print axioms Strategy.Proofs.odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine
EOF
```

Les **seuls 2 `sorry` du dépôt** sont les deux conjectures ouvertes cibles :
- [PerfectNumber/OddPerfect.lean](PerfectNumber/OddPerfect.lean) (`PerfectNumber.no_odd_perfect`) ;
- [PerfectNumber/EvenPerfect.lean](PerfectNumber/EvenPerfect.lean) (`PerfectNumber.infinite_even_perfect`).

---

## 2. Architecture du dépôt et acquis formels (`0 sorry`)

| Bibliothèque / Dossier | Contenu | Volume & Statut |
| :--- | :--- | :--- |
| `PerfectNumber/` | Socle `Nat.Perfect`, **Euclide–Euler** (`Basic.lean`), cibles `OddPerfect` & `EvenPerfect` (équivalence Mersenne prouvée) | Complet (2 `sorry` cibles) |
| `assumptions/` (`Assumptions`) | **20 énoncés** issus de `litterature/` encodés en `Prop`/`class` (zéro `axiom` global) ; **9/20 prouvés & déchargés par `instance`** dans `Assumptions/Proofs/` | **9/9 théorèmes théoriques classiques prouvés** : Euler, Touchard, Sylvester (`105 ∤ n`), Sylvester (`5 ≤ ω`), Acquaah–Konyagin (`P₁³ < 3n`), Nielsen (`n < 2^(4^ω)`), Dickson, Silverman (*abc*), Hornfeck–Wirsing |
| `strategy/` (`Strategy`) | Plan d'attaque en 5 axes + `Reductions.lean` + **41 modules de preuves** dans `Strategy/Proofs/` (incl. `LogBounds`, `LockCJointRadical`, `PadicLogarithms`, `CyclotomicValuations`, `EisensteinDescent`) | **0 `sorry`**, **0 `axiom` custom**, `7 795` jobs Lake, point d'entrée maître : **[AssemblyStatusV4.lean](strategy/Strategy/Proofs/AssemblyStatusV4.lean)** |
| `litterature/` | **20 fiches bibliographiques** vérifiées (17 classiques + 3 IA/Lean 2026) avec références DOI | Synchronisé |
| `external/` | **2 git submodules isolés** (`riemann-hypothesis` `v4.37.0` + `openai-math` `v4.34.1`), **4 ponts vérifiés** (`CheckRH_GRH`, `CheckABC`, `CheckHigherABC` dont pont complet `NTermABC` `k = 4`, `CheckERH`), harnais `verify-abc/` et audit [AUDIT_EXTERNAL_PROOFS.md](external/AUDIT_EXTERNAL_PROOFS.md) | Isolé du build racine (`./scripts/verify_external_proofs.sh`) |
| `proofs_or_notes/` | DAGs mathématiques et scripts Python/SymPy en arithmétique exacte (hors Lake) | Indexé par statut dans [proofs_or_notes/README.md](proofs_or_notes/README.md) |
| `reports/` & `state/` | Rapports sprint par sprint (`sprint_01..18`) et file de priorités [state/backlog.md](state/backlog.md) | Complet |
| `docs/` & `.agents/` | Guides Lean `v4.37.0` (`01` à `06`), règles `AGENTS.md`, 5 agents et 4 skills Lean | Prêt à l'emploi |

### Résultats phares prouvés **inconditionnellement** en Lean 4 (`100 % ℕ`)
1. **Kühnel (1949) complet** — `Strategy.Proofs.kuhnel_omega_ge_six` ([OmegaSixComplete.lean](strategy/Strategy/Proofs/OmegaSixComplete.lean)) : $\forall n,\ \mathrm{Odd}(n) \land \mathrm{Perfect}(n) \implies 6 \le \omega(n)$ (et $8 \le \omega(n)$ si $3 \nmid n$, $15 / 27 \le \omega(n)$ si $3,5 / 3,5,7 \nmid n$).
2. **Borne inférieure $10^{17}$** — `Strategy.Proofs.no_odd_perfect_below_10_pow_17` ([OmegaSixLowerBoundTight.lean](strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean)) : `instance : GoalNoOddPerfectBelow (10 ^ 17)` ($100\,\%$ algébrique, $984\,555 \le m$, $15 \le \Omega(n)$, $5 \le \alpha \Rightarrow 19 \le \Omega(n)$).
3. **Percée sur le radical $\operatorname{rad}(n)$** — `Strategy.Proofs.odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine` ([RadicalRegimeTight.lean](strategy/Strategy/Proofs/RadicalRegimeTight.lean)) :
   $$\operatorname{rad}(n)^{62} < n^{39} \qquad \left(\frac{39}{62} \approx 0{,}6290 < \frac{9}{14} \approx 0{,}6429 \text{ de Klurman 2016}\right)$$
   ainsi que $\operatorname{rad}(n)^8 < n^5$ pour $\alpha \ge 5$, Branche H et Cas C2, et $\operatorname{rad}(n)^{62} < 2^{62} n^{39}$ pour **tout** nombre parfait.
4. **Exposants pairs & structure** — **Ljunggren (1943)** ($s = 1 \Rightarrow 3p^\alpha < 2m^2$, [NagellLjunggren.lean](strategy/Strategy/Proofs/NagellLjunggren.lean)), **Brauer (1943) complet**, **Kanold (1941)**, **McDaniel (1970)** ([SteuerwaldExtended.lean](strategy/Strategy/Proofs/SteuerwaldExtended.lean), [EvenExponentsObstructions.lean](strategy/Strategy/Proofs/EvenExponentsObstructions.lean)), **Grün (1952)**, **Zelinsky (2019)** ($P_k^{2k-1} < n$), **Roberts (2008)**, **Chen–Chen (2012)**, **$15 \operatorname{rad}(m) \le m$**, et relèvements universels $\alpha = 1$ ($3\,315 \le m_0$, $10\,989\,227 \le d$, $3 \le \omega(d) \Rightarrow 345 \le \operatorname{rad}(d)$, LTE $g = g_{\text{ram}} g_{\text{unram}}$, rigidité $g \in \{3, 5\}$).

### Résultats phares prouvés **sous la conjecture *abc*** (`EffectiveABC` / `ABC` / `NTermABC` / `BakerExplicitABC`)
1. **Pont `BakerExplicitABC → EffectiveABC → ABC`** ([ResidualLocksTight.lean](strategy/Strategy/Proofs/ResidualLocksTight.lean)).
2. **Fermeture à 100 % du Verrou A (`m < p`)** sous borne finie / `OchemRao` / seuil $K(2/11)$ ([DrisNarrowBandTight.lean](strategy/Strategy/Proofs/DrisNarrowBandTight.lean)).
3. **Fermeture à 100 % de toute la strate $\alpha = 1 \land \omega(d) = 2$** (sans aucune condition sur $g$, $s$, $e_0$ ni $q_0$, via Goormaghtigh + Nagell–Ljunggren + $\varepsilon = 1/239$, [LockCOmegaTwoComplete.lean](strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean)).
4. **Finitude globale unifiée v4** (`global_captured_odd_perfect_finite_v4_of_abc`, [AssemblyStatusV4.lean](strategy/Strategy/Proofs/AssemblyStatusV4.lean)) : finitude effective dès que $\operatorname{rad}(d) \le R$, $d$ est $S$-friable, $m < p$, $\alpha = 1 \land \omega(d) = 2$, $s_B / s_A / s_0 / s_1 / s_2 \le S$, $s^b \le (p^\alpha)^a$ ($5a < 3b$), `IsLockCOmegaThreeCaptured`, ou $\omega(d) = k$ avec $k + 4 \le 2 e_0$.
5. **Percées issues des techniques RH / *abc* (`P1–P2`, Lean `v4.37.0`)** :
   - **`LockCJointRadical.lean`** (sous `JointRadicalBoundStmt`) : fermeture paramétrique du Verrou C sur `d` (`100 %` indépendante de $\omega(v)$ et $\omega(m)$) dès $q_{i_0}^{1+\delta} \le B$ et $e_{i_0} \le E_0$, brisant le mur mono-équation `k = 3, e_0 ≤ 3, e₁ = e₂ = 1` (`q₀ = q_min` ou `e_j ≥ 2`, hors hypersurface `P = 0`), plus borne polynomiale universelle en $C$ pour le système complet à $K + 1$ équations ($\forall \alpha \equiv 1 \pmod 4$, $\forall e_i \ge 1$) ;
   - **`PadicLogarithms.lean` + `CyclotomicValuations.lean`** : portage autonome `Padic.log` / `PadicComplex.log` / `expRadius` (`v4.37.0`), preuve LTE exacte via `Padic.norm_log` et critère exact $\ell \mid P.s \iff \operatorname{Odd}(v_\ell(P.\alpha + 1))$ pour tout premier impair $\ell \mid (P.p - 1)$ sur le Verrou B ;
   - **`EisensteinDescent.lean`** : division euclidienne dans $\mathbb{Z}[\omega]$, théorème de Fermat–Euler pour tout $r \equiv 1 \pmod 3$, descente normique $u^2 + uv + v^2$ et $4M = A^2 + 3B^2$ sur $s_1, s_2, s_1 s_2$ dans `hResB_alpha5` / `hResB_alpha_ge17` et sur le socle cubique `T5` ;
   - **`LogBounds.lean`** : micro-bibliothèque `HasLogBound` (`scoped instance` uniquement, `IMP-06`) + macros `log_scale_arith` / `log_scale_split`.

---

## 3. Les 6 verrous résiduels exacts (`AssemblyStatusV4.lean`)

Le théorème maître **`Strategy.Proofs.no_odd_perfect_of_effective_abc_and_locks_v4`** (strictement anti-`IMP-12`, avec une **unique** vérification finie `GoalNoOddPerfectBelowStmt B`) réduit `OddPerfectTarget` à exactement **6 verrous résiduels disjoints** (3 dans le Verrou B, 3 dans le Verrou C) :

1. **Verrou B ($\alpha \ge 5$, grand facteur d'Euler $m < p^\alpha$, $\operatorname{rad}(d) > R$, $(p^\alpha)^a < s^b$)** :
   - `hResB_not3` : $9 \le \alpha$, $3 \nmid k$, $s_A > S$, $s_B > S$ ;
   - `hResB_alpha5` : $\alpha = 5$, $p \ge 13$, $3 \mid n$, 3-factorisation $(s_0, s_1, s_2, s_B)$ avec $s_B > S$ ;
   - `hResB_alpha_ge17` : $17 \le \alpha$, $3 \mid k$, tous les 5 facteurs $s_0, s_1, s_2, s_A, s_B > S$.
2. **Verrou C ($p^\alpha < m$, petit facteur d'Euler, $\operatorname{rad}(d) > R$, $\omega(d) = 2$ déjà 100 % fermé !)** :
   - `hResC_alpha_ge5_tight` : $5 \le \alpha$, $p^\alpha < m$, $1\,575\,289 \le d$, et soit $\omega(d) > K_d$, soit $(p^\alpha)^a < s^b$ et facteurs $> S$ ;
   - `hResC_omega_ge3_g1_tight` : $\alpha = 1$, $3 \le \omega(d)$, $g = 1$, $345 \le \operatorname{rad}(d)$, $3\,315 \le m_0$, $10\,989\,227 \le d$, `¬ IsLockCOmegaThreeCaptured P q₀`, et ($\omega(d) \le K_d \land 3 \le e_0 \Rightarrow M < s$) ;
   - `hResC_omega_ge3_g_gt1_tight` : $\alpha = 1$, $3 \le \omega(d)$, $1 < g$, $345 \le \operatorname{rad}(d)$, $3\,315 \le m_0$, $32\,967\,681 \le d$, rigidité $g \in \{3, 5\}$, `¬ IsLockCOmegaThreeCaptured P q₀`, et ($\omega(d) \le K_d \land 3 \le e_0 \Rightarrow M < g \cdot s$).

---

## 4. Pistes prêtes à reprendre pour les collègues

1. **Piste T12 (`LockCOmegaGeThreeTight.lean`, Verrou C `3 ≤ ω(d)`)** — **prête à formaliser** : script exact déjà vérifié en `0.44 s` ([sprint_18_trackB_t11_falsify.py](proofs_or_notes/scripts/sprint_18_trackB_t11_falsify.py)) et note complète [t12_lock_c_omega_ge3_tight_notes.md](proofs_or_notes/track_b/t12_lock_c_omega_ge3_tight_notes.md) :
   - Suppression de `q₀ = max(d.pf)` dès `k + 1 ≤ 2 e_max` (`k = 3, e_max ≥ 2 → rad(d) < M₀⁴`) ;
   - Fermeture du dernier cas `ω(d) = 3, g = 1, e₀ = 3` via coupe `ε ≤ 1/28` ;
   - Élimination universelle de `1 < g_unram` en divisant par `G = gcd(q₀^(2e₀+1), g(q₀ - 1) - 1)`.
2. **Piste T5 réduite (`EvenExponentsTight.lean`, Axe 3)** — archivée dans [t5_even_exponents_handoff_notes.md](proofs_or_notes/track_b/t5_even_exponents_handoff_notes.md) : Hagis–McDaniel cubique complet (`q₀ ≡ 1 [MOD 3]`) et Kanold `e_q = 5 / 6`.
3. **Relèvement `ω(n) ≥ 7` / borne $> 10^{17}$** ou **pont vers `EvenPerfect.lean`** (infinité des premiers de Mersenne, volet indépendant).
4. **Vérification des preuves externes (RH/GRH, ERH, *abc* & `NTermABC` `k = 4`)** : voir [external/AUDIT_EXTERNAL_PROOFS.md](external/AUDIT_EXTERNAL_PROOFS.md) et `./scripts/verify_external_proofs.sh --rh` / `--abc` / `--four-term --higher-abc` / `--erh` (submodules isolés, 4 ponts de signatures vérifiés + `#print axioms`).

---

## 5. Pièges & impasses déjà réfutés (NE PAS REJOUER)

Consignés en détail dans [PROGRESS.md](PROGRESS.md) (section 3, `IMP-01` à `IMP-14`) et [strategy/README.md](strategy/README.md) :
- **`IMP-06`** : éviter les `instance` globales non nommées en double (tous les nouveaux modules `Strategy.Proofs` utilisent `0 instance` sauf `OmegaSixLowerBoundTight.instGoalNoOddPerfectBelow_10_pow_17`).
- **`IMP-07`** : exposants pairs mixtes `{2, 4}` (`GoalGRHBoundedEvenExponentsImpossible 2`) = problème ouvert.
- **`IMP-08`** : `Assumptions.LucaPomeranceRadicalStmt` (`8 * n < rad(n)^3`) est inversé par rapport au vrai Luca–Pomerance (2010) ; utiliser `LucaPomeranceUpper` / `RadicalRegimeTight`.
- **`IMP-12`** : jamais d'hypothèse `∀ B, GoalNoOddPerfectBelowStmt B` (tautologique) ni de conclusion `∃ B, GoalNoOddPerfectBelowStmt B → OddPerfectTarget` (vacueuse) ; toujours fixer une **unique** borne `B`.
- **`IMP-13`** : pour $\alpha = 5$, contre-exemples `p = 313` (`s_A = 3`) et `p = 5` (`P.s ≠ s₀ s₁ s₂`).
- **`IMP-14`** : en Lean `v4.37.0`, éviter `decide` sur grands premiers / récursions profondes (`maxRecDepth`) ; préférer `powModK6` (`fuel : ℕ`) et `norm_num` par paquets.
