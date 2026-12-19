# perfect-number

Formalisation en **Lean `v4.37.0`** + **Mathlib `v4.37.0`** de la théorie des **nombres parfaits** (`Nat.Perfect n`, i.e. $\sigma(n) = 2n$), structurée autour de deux conjectures ouvertes strictement séparées :

1. **Inexistence des nombres parfaits impairs** — [`PerfectNumber/OddPerfect.lean`](PerfectNumber/OddPerfect.lean) :
   `PerfectNumber.no_odd_perfect : ∀ n : ℕ, Odd n → ¬ Nat.Perfect n`.
2. **Infinité des nombres parfaits pairs** — [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean) :
   `PerfectNumber.infinite_even_perfect` et son équivalence prouvée avec l'infinité des nombres premiers de Mersenne (`PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes`).

Le théorème d'**Euclide–Euler** caractérisant les nombres parfaits pairs est intégralement prouvé dans [`PerfectNumber/Basic.lean`](PerfectNumber/Basic.lean).

> **Transparence formelle :** seules les deux conjectures ouvertes (`PerfectNumber/OddPerfect.lean:17` et `PerfectNumber/EvenPerfect.lean:71`) contiennent `sorry`. Les **95 fichiers Lean** du dépôt (**114 389 lignes**, dont **61 modules** de preuves dans `strategy/Strategy/Proofs/`) compilent avec **0 `axiom`**, **0 `admit`**, **0 `unsafe`**, **0 `native_decide`** et des axiomes strictement standards `[propext, Classical.choice, Quot.sound]`.

## Vérification rapide (2 minutes)

```bash
lake exe cache get
lake build
```

Vérification de pureté des axiomes sur la synthèse maîtresse [`AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean) :

```bash
lake env lean --stdin <<'EOF'
import Strategy
#print axioms Strategy.Proofs.odd_perfect_unconditional_master_summary
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_locks
#print axioms Strategy.Proofs.odd_perfect_bounded_of_joint_radical_and_five_locks
#print axioms Strategy.Proofs.global_captured_odd_perfect_finite_of_abc
EOF
```

## Principaux résultats formalisés (0 `sorry`, axiomes standards)

Le point d'entrée mathématique unique pour parcourir l'ensemble des théorèmes est **[`strategy/Strategy/Proofs/AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean)** (6 structures résiduelles nommées, 8 théorèmes maîtres).

### 1. Résultats 100 % inconditionnels (`Volet 0`, zéro conjecture externe)

| Domaine | Résultat clé prouvé en Lean 4 | Module |
| :--- | :--- | :--- |
| **Classiques déchargés** | Euclide–Euler, Euler (`p^α m^2`), Sylvester (`105 ∤ n`, `ω(n) ≥ 5`), Touchard, Dickson, Acquaah–Konyagin (`p < (3n)^{1/3}`), Nielsen (`n < 2^{4^ω}`) | [`assumptions/Assumptions/Proofs/`](assumptions/Assumptions/Proofs.lean) |
| **Kühnel & minorations** | **`ω(n) ≥ 6`** complet, **`n ≥ 10^{17}`**, **`m ≥ 984\,555`**, `15 · rad(m) ≤ m`, `Ω(n) ≥ 15` (`≥ 19` si `α ≥ 5`), Grün, `3 ∤ n ⇒ ω(n) ≥ 8` | [`OmegaSixComplete.lean`](strategy/Strategy/Proofs/OmegaSixComplete.lean), [`OmegaSixLowerBoundTight.lean`](strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean), [`GrunAndMinFac.lean`](strategy/Strategy/Proofs/GrunAndMinFac.lean) |
| **Régime radical serré** | **`2\,621\,440 \cdot \mathrm{rad}(n)^8 < n^5`** (impairs), **`2^{21} \cdot \mathrm{rad}(n)^8 < n^5`** pour **tout parfait $n > 33\,550\,336$** (optimalité duale exacte), dichotomie $\mathrm{rad}(n)^{50} < n^{31} \lor 327 K^4 \mathrm{rad}(n)^8 < n^5$, et `α ≥ 5 ⇒ rad(n)^{50} < n^{31}` | [`RadicalRegimeTight.lean`](strategy/Strategy/Proofs/RadicalRegimeTight.lean), [`RadicalRegimeCore.lean`](strategy/Strategy/Proofs/RadicalRegimeCore.lean) |
| **Exposants uniformes** | Exclusion inconditionnelle des **10 exposants uniformes** $e \in \{5, 10, 12, 16, 17, 25, 31, 34, 49, 62\}$ (Kanold / `ZMod`) + `e_q = 1` (Steuerwald) et obstructions paires | [`KanoldUniformExponents.lean`](strategy/Strategy/Proofs/KanoldUniformExponents.lean), [`V2`](strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean), [`V3`](strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean), [`EvenExponentsTight.lean`](strategy/Strategy/Proofs/EvenExponentsTight.lean) |
| **Outillage structurel** | `ω(n) + Ω(g) ≤ Ω(d) + 2`, `σ(t^{2e}) ≠ 3^a`, miracle produit universel (`ω(d) = 3, q₀ = q_max`), `49 ∤ Φ₇`, descente d'Eisenstein $\mathbb{Z}[\omega]$, critère dual `Padic.log` LTE | [`LockCEoOneCore.lean`](strategy/Strategy/Proofs/LockCEoOneCore.lean), [`LockCOmegaThreeEoFourComplete.lean`](strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean), [`EisensteinDescent.lean`](strategy/Strategy/Proofs/EisensteinDescent.lean), [`CyclotomicValuations.lean`](strategy/Strategy/Proofs/CyclotomicValuations.lean) |

### 2. Réductions conditionnelles sous *abc* et `JointRadicalBound`

- **Volet A (*abc* seul, 0 hypersurface `Poly = 0`, anti-`IMP-12`)** — `no_odd_perfect_of_effective_abc_and_locks`, `no_odd_perfect_of_nterm_abc_and_locks`, `odd_perfect_bounded_and_finite_of_baker_abc_and_locks` :
  - **100 %** de la bande étroite de Dris ($m < p$), **100 %** de $\alpha = 1 \land \omega(d) = 2$ ([`LockCOmegaTwoComplete.lean`](strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean)), **100 %** de $\alpha = 1 \land \omega(d) = 3 \land e_0 \in \{1, 4\}$ ([`LockCEoOneOmegaThreeB5Complete.lean`](strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean), [`LockCOmegaThreeEoFourAllQ0Complete.lean`](strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean)) et **100 %** de $9 \le \alpha \land p \equiv 2 \pmod 3$ ([`LockBProductMiracleAndVoletA.lean`](strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean)) sont clos sous *abc* effectif seul.
  - Le problème est réduit à **6 verrous résiduels plats** (`ResLockBNot3`, `ResLockBAlpha5`, `ResLockBAlphaGe17`, `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) et une unique borne finie `B`.
- **Volet B (`JointRadicalBoundStmt` seul, 0 `Poly_plane`)** — `odd_perfect_bounded_of_joint_radical_and_five_locks` :
  - **`ResLockBAlpha5` est 100 % éliminé** (`6 → 5` verrous résiduels, [`LockBAlphaFiveJointRadical.lean`](strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean)).
  - **100 %** de $\omega(d) \le \max(K_d, 3)$ est clos pour tout $K_d \in \mathbb{N}$ (tous $\alpha \ge 1, e_0 \ge 1, g \ge 1$, [`LockCEoOneAllKComplete.lean`](strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean)) : tous les 5 verrous résiduels vérifient $4 \le \omega(d)$ et $K_d < \omega(d)$ (ainsi que $K_p < |S_p|$ sur les deux verrous `B`).
- **Volet C (`global_captured_odd_perfect_finite_of_abc`)** : finitude unifiée de tous les régimes capturés (0 `Poly = 0`) sous les 4 variantes d'*abc*.
- **Volet D (`descartesSpoof_assembly_status_filter`)** : certification symbolique anti-*spoof* sur $198\,585\,576\,189 = 22021 \cdot 3003^2$.

### 3. Ce qui reste ouvert (frontière honnête)

La conjecture `PerfectNumber.no_odd_perfect` demeure ouverte. Les verrous irréductibles identifiés portent sur :
1. le régime non borné $\omega(d) \to \infty$ et $|S_p| \to \infty$ (au-delà de tout plafond fini $K_d, K_p$) ;
2. la présence inévitable d'hypersurfaces exceptionnelles `Poly = 0` pour $k \ge 2$ dans `JointRadicalBoundStmt` (démontrée en boîte noire dans [`LockCJointRadical.lean`](strategy/Strategy/Proofs/LockCJointRadical.lean)) ;
3. sous *abc* seul (Volet A), les résidus `ω(d) = 3, e₀ ∈ {2, 3}` (dont $e_0 = 2$ unique à $g = 1, q_0 = q_{\max}$) et la croissance simultanée des parties sans carré `s₀, s₁, s₂, sA, sB > S` en Verrou B.

## Architecture du dépôt

```text
.
├── PerfectNumber.lean           # Point d'entrée racine
├── PerfectNumber/               # Basic (Euclide–Euler), OddPerfect (conjecture), EvenPerfect (conjecture + Mersenne)
├── assumptions/                 # Énoncés littérature (...Stmt / Assume...) + preuves déchargées (0 sorry)
├── strategy/                    # 5 axes, 61 modules de preuves & synthèse plate AssemblyStatus.lean (0 sorry)
├── docs/GUIDE_LEAN4.md          # Conventions Lean 4.37, système module et commandes d'audit
├── litterature/                 # Revue bibliographique chronologique (DOI, théorèmes, feuille de route)
├── external/                    # Submodules Git isolés (RH/GRH, openai/math abc/HigherABC/ERH) + ponts & audit
├── scripts/                     # Vérification externe (verify_external_proofs.sh) & orchestration essaim
├── AGENTS.md & .agents/         # Règles et configuration des agents spécialisés Lean 4
├── lean-toolchain               # leanprover/lean4:v4.37.0
└── lakefile.toml                # Bibliothèques Lake : PerfectNumber, Assumptions, Strategy
```

## Documentation et vérification externe

- **[`strategy/README.md`](strategy/README.md)** : carte détaillée des 5 axes, des 61 modules et des 6 verrous plats.
- **[`docs/GUIDE_LEAN4.md`](docs/GUIDE_LEAN4.md)** : conventions Lean `v4.37.0`, système `module`, garde-fous et commandes d'audit.
- **[`litterature/README.md`](litterature/README.md)** : revue scientifique et références DOI.
- **[`external/AUDIT_EXTERNAL_PROOFS.md`](external/AUDIT_EXTERNAL_PROOFS.md)** : audit indépendant des preuves externes (RH/GRH, ERH, *abc* & `HigherABC`) :
  ```bash
  ./scripts/verify_external_proofs.sh --rh
  ./scripts/verify_external_proofs.sh --abc
  ./scripts/verify_external_proofs.sh --four-term --higher-abc
  ```
- **Archive pré-nettoyage** : l'historique complet des sprints et journaux d'exploration avant consolidation de publication est préservé sur le tag Git `archive/pre-cleanup-v11`.
