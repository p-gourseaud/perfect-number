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

# 3. Inspecter les axiomes du point d'entrée maître v5 (Volets A & B)
lake env lean --stdin <<'EOF'
import Strategy
#print axioms Strategy.Proofs.odd_perfect_unconditional_master_summary_v4
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_locks_v5
#print axioms Strategy.Proofs.odd_perfect_bounded_of_effective_abc_and_joint_radical_and_locks_v5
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
| `strategy/` (`Strategy`) | Plan d'attaque en 5 axes + `Reductions.lean` + **45 modules de preuves** dans `Strategy/Proofs/` (incl. `P1–P2` + **Lots 1–4** : `LockBAlphaFiveAndPadicTight`, `LockCOmegaGeThreeTight`, `LockCJointRadicalTight`, `AssemblyStatusV5`) | **0 `sorry`**, **0 `axiom` custom**, `7 803` jobs Lake, point d'entrée maître : **[AssemblyStatusV5.lean](strategy/Strategy/Proofs/AssemblyStatusV5.lean)** |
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
5. **Percées `P1–P2` & `AssemblyStatusV5` (`Lots 1–4`, Lean `v4.37.0`)** :
   - **`LockBAlphaFiveAndPadicTight.lean` + `CyclotomicValuations.lean`** (*Lot 1*, `EffectiveABC` seul) : brise le mur de genre 1 (Sprint 05) à `α = 5` en fermant `s₁·s₂ ≤ S` (`p³⁸`) et `s₀·s₂ ≤ S` (`p¹³`) à `ε = 1/24` (même `B_S` / `X_S`) → `S³ < 81·s²`, `p ≡ 1 [3] ⇒ 3 ∣ s ∧ sB = s₀ s₁ ∧ S³ < s²`, plus extension **`Padic.log` LTE duale** sur `a^k + 1` (`ℓ ∣ p ± 1` sur `sA, sB, x, y`) et descente d'Eisenstein (`u² + uv + v²`) ;
   - **`LockCOmegaGeThreeTight.lean`** (*Lot 2 — **T12 clos***, `EffectiveABC` seul, **0 `Poly = 0`**) : ferme 100 % de `ω(d) = 3, q₀ = q_max, e₀ = 3, g = 1` (éliminant les 5 clauses résiduelles), 100 % de `ω(d) = 3, q₀ = q_max, 5 ≤ e₀` pour **tout `g ≥ 1`** (y compris `1 < g_unram`, via le lemme maître `G = gcd(q₀^(2e₀+1), g(q₀-1)-1)`), 100 % de `ω(d) = 3, q₀ < q_max, 2 ≤ e_max`, et les familles paramétriques `k + 1 ≤ 2 e_max` et `3k + 3 ≤ 2 e₀` ;
   - **`LockCJointRadicalTight.lean`** (*Lot 3*, `JointRadicalBoundStmt` + `T12.3`) : **(3A)** ferme 100 % de `5 ≤ α ∧ ω(d) ≤ K_d` sous `JointRadicalBoundStmt` SEUL (`η = 1/12`, indépendant de `ω(v)`) ; **(3B)** couple `T12.3 + JRB` (`ε = η = 1/48`) pour fermer 100 % de `ω(d) = k ∧ 5 ≤ e₀` (tout `k, q₀, g`), plus `e₀ = 4` (`e_j ≥ 2`) et `e₀ = 3` (`e_j ≥ 3`) ; **(3C)** ferme **100 % de `α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max`** hors **un seul `Poly ≠ 0`** ;
   - **`AssemblyStatusV5.lean`** (*Lot 4*) : **Volet A** (`EffectiveABC` / `NTermABC` / `BakerExplicitABC`, 0 `Poly = 0`), **Volet B** (`+ JointRadicalBound`, hors `Poly = 0`) et finitude globale **`CapturedV5`**.

---

## 3. Les 6 verrous résiduels exacts (`AssemblyStatusV5.lean`)

1. **Volet A (`no_odd_perfect_of_effective_abc_and_locks_v5`, `EffectiveABC` seul, 0 `Poly = 0`, strictement anti-`IMP-12`)** :
   - **Verrou B (`m < p^α`)** : `ResLockBNot3V5` (+ `Padic.log` dual), `ResLockBAlpha5V5` (+ `S < s₁·s₂`, `S < s₀·s₂`, `S³ < 81·s²`, `p ≡ 1 [3] ⇒ 3 ∣ s ∧ S³ < s²`, Eisenstein, `Padic.log` dual), `ResLockBAlphaGe17V5` (+ Eisenstein, `Padic.log` dual) ;
   - **Verrou C (`p^α < m`, `ω(d) = 2` déjà 100 % fermé)** : `ResLockCAlphaGe5V5` (+ coupes `S < s₁·s₂`, `S < s₀·s₂` à `α = 5` via Nielsen), `ResLockCOmegaGe3G1V5` & `ResLockCOmegaGe3GGt1V5` (remplaçant `¬ IsLockCOmegaThreeCaptured` par **`¬ IsLockCOmegaThreeCapturedV2`**).
2. **Volet B (`odd_perfect_bounded_of_effective_abc_and_joint_radical_and_locks_v5`, `+ JointRadicalBound`, hors `Poly = 0`)** :
   - **`hResC_alpha_ge5_J`** s'effondre en **uniquement `K_d < omega P.index`** ;
   - Les 3 sous-verrous Verrou B gagnent **`K_d < omega P.index`** ;
   - Les 2 sous-verrous Verrou C gagnent **`ω(d) = 3 → ∀ q ∈ d.pf, q ≤ q₀`** et **`ω(d) ≤ K_d → e₀ ≤ 4`**.

---

## 4. Pistes prêtes à reprendre pour les collègues

1. **Front de recherche ouvert sur les 6 verrous v5** :
   - Mur `ω(d) = 3, q₀ = q_max, e₀ ∈ {1, 2}` (familles de Pell `(3, 181, 313)`, même sous `JointRadicalBound`) ;
   - Régime `ω(d) → ∞` (Verrou B & `hResC_alpha_ge5_J`) et élimination de l'hypersurface exceptionnelle `Poly = 0` dans `JointRadicalBound` ;
   - Cas résiduels `ω(d) ≥ 4, e₀ ≤ 4`.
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
