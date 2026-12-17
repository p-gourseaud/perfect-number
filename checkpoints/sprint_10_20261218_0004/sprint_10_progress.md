# Rapport d'avancement — Sprint 10 (Cycle 36)

- **Horodatage** : `2026-12-18T00:02:11+01:00`
- **Branche** : `exp/swarm-oddperfect-run6` (base `1817f24`)
- **Voies actives** : Track A (Lean `xhigh`, **T1a — `OmegaSixRegimes.lean` Slices 2–3**) | Track B (Math+SymPy `planner`, **T8 — `LockCOmegaTwoDeep.lean`**)
- **Statut compilation Lean** : **VALIDÉ par le compilateur Lean (`statut Lean=1`)** — `lake build` (`7 609` jobs, code `0`, durée pistes `1 202 s`, `A=0, B=3, C=0`), `0` `sorry` nouveau (uniquement les 2 `sorry` ouverts de `PerfectNumber/OddPerfect.lean:16` et `PerfectNumber/EvenPerfect.lean:70`), vérification ciblée de `strategy/Strategy/Proofs/OmegaSixRegimes.lean` OK, intégrité syntaxique Lean vérifiée (`0` primitive interdite, signatures intactes), `#print axioms` vérifié en lecture seule = `[propext, Classical.choice, Quot.sound]` sur tous les nouveaux théorèmes publics.

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **T1a COMPLET — Clôture intégrale de `strategy/Strategy/Proofs/OmegaSixRegimes.lean` (Slices 0–3, Régimes 1–3)** :
  - **Fichier** : `strategy/Strategy/Proofs/OmegaSixRegimes.lean` (`3 105` lignes au total, **`+1 948` lignes nettes** au Sprint 10 par rapport aux `1 157` lignes du Sprint 09, déjà exporté par `public import Strategy.Proofs.OmegaSixRegimes` dans `strategy/Strategy/Proofs.lean`, `100 % ℕ / ZMod`, zéro `ℝ`, zéro `instance` [`IMP-06`], zéro `sorry`).
  - **Nouveaux vérificateurs `@[expose] def` (`+9`, total `16` `@[expose] def`)** : `hasKillerEdgeK6R`, `hasKillerWitnessK6R`, `checkRegime2aQCheckK6R`, `checkRegime2aPairK6R`, `checkRegime2bRangeK6R`, `anyPrimeRangeK6R`, `allPrimeRangeK6R`, `checkRegime3V5TwoPairK6R`, `checkRegime3V5Ge6PairK6R`.
  - **Nouveaux théorèmes publics (`+3`, total `11` théorèmes publics)** :
    - **Slice 2 (Régime 2 : `P.p = 5 ∧ P.α = 1`)** : **`Strategy.Proofs.regime2_euler_five_alpha_one_contra_k6r`** (couvrant les branches `2a` en `9` lots `by decide` pour `q₃ = 13` et `17 ≤ q₃`, et `2b` en `8` lots `by decide` via `checkRegime2bRangeK6R` pour `q₃ = 11, q₄ ∈ {17, 19, 23, 29, 31}`).
    - **Slice 3 (Régime 3 : `P.p ∈ {q₃, q₄} ∧ P.α = 1`)** : **`Strategy.Proofs.regime3_euler_q3_q4_alpha_one_contra_k6r`** (lemmes $5$-adiques/cyclotomiques `not_euler_11_or_13_of_five_primes_k6r`, `five_dvd_exp_of_five_dvd_sigma_k6r`, `twentyfive_dvd_exp_of_twentyfive_dvd_sigma_k6r`, `cyclotomic_five_two_contra_k6r`, et `18` lots `by decide` pour `v₅ = 2` et `6 ≤ v₅`).
    - **Théorème unifié final de T1a (Régimes 1–3)** : **`Strategy.Proofs.five_primes_forces_euler_eq_q5_k6r`** (`n.primeFactors = {3, 5, q₃, q₄, q₅} → 5 < q₃ → q₃ < q₄ → q₄ < q₅ → P.p = q₅`).
  - **Verdict validation compilateur & audit axiomes** : **`PASS` (`statut Lean=1`)** — `lake build` (`7 609` jobs), vérification isolée de `OmegaSixRegimes.lean`, contrôle intégrité hôte (`0` primitive interdite), `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur `regime1_euler_alpha_ge_five_contra_k6r`, `regime2_euler_five_alpha_one_contra_k6r`, `regime3_euler_q3_q4_alpha_one_contra_k6r` et `five_primes_forces_euler_eq_q5_k6r`.

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **Track B (T8 — `proofs_or_notes/scripts/sprint_10_trackB_t8_verify.py`, `831` lignes, `int`/`Fraction`/`sympy`, zéro `float`, `exit 0`)** :
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — Battery 1.1 (Nagell–Ljunggren & `rad^9 < c_abc^8`)** : scan exhaustif sur tous les premiers impairs $q \le 500$ et $1 \le e \le 20$ ($2e+1 \le 41$) pour $\sigma(q^{2e}) = r^c$, identité d'exposants symbolique `8*(2e+1) - 3*(2e+6) = 10e - 10 ≥ 0` ($e \ge 1$) et vérification exacte de `rad_ub^3 < q^(2e+6)` et `rad_ub^9 < c_abc^8` sur les cas extrêmes (`0` échec).
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — Battery 1.2 (LTE $v_{q_1}(\sigma(q_0^{2e_0})) = v_{q_1}(2e_0 + 1)$)** : vérifié sans contre-exemple pour tous les couples premiers $(q_1, e_1, q_0 = \sigma(q_1^{2e_1}))$ avec $q_1 \le 50$, $2e_1+1 \le 23$, $1 \le e_0 \le 100$ et en direct pour $q_1 \le 50, q_0 \le 300, q_0 \equiv 1 \pmod{q_1}, e_0 \le 30$.
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — Battery 1.3 (Propriété universelle `c₁ = 1` & 4 survivants S1–S4)** :
    - **`¬ (q₀ ∣ q₁^b + 1)`** vérifié sans exception sur toute la branche $c_1 = 1$ ($q_0 = \sigma(q_1^{2e_1})$, puisque $\operatorname{ord}_{q_0}(q_1) \mid 2e_1+1$ impair), donnant gratuitement **`D = gcd(a, b) = 1`** dans Branche 2b et **`P.s ∈ {1, q₁}`** partout.
    - **`P.s = 1` forcé inconditionnellement sur les 4 survivants S1–S4** :
      - **S1** ($g = 1, e_0 = 1$) : $q_0^2 + q_0 + 2 \equiv 4 \pmod{q_1} \implies P.s = 1 \implies q_0 \equiv 15 \pmod{16}$, $q_0 \equiv 47 \pmod{48}$, $q_1 \equiv 1 \pmod{12}$, $2e_1+1 \equiv 11 \pmod{12}$, $e_1 \ge 5$, $q_0 > 13^{10}$, $p > 13^{20}$.
      - **S2** ($g = 1, e_0 = 2$) : $q_0^4 + q_0^3 + q_0^2 + q_0 + 2 \equiv 6 \pmod{q_1}$, branche `P.s = q₁ = 3` tuée inconditionnellement (mod `81` pour $e_1 \ge 2$, $v_3(30942) = 4$ pair pour $e_1 = 1$) $\implies$ force `P.s = 1`, `q₀ % 8 = 7`, `q₁ % 4 = 1`, `q₁ ≥ 13`, `Odd e₁`.
      - **S3** ($g = 3, e_0 = 1, q_1 = 3$) : mod `9` ($v_3 = 1$) et mod $q_0$ forcent `P.s = 1` ; mod `16` force `q₀ % 16 = 1` $\iff$ `(2e₁+1) % 8 = 1` ($e_1 \ge 8$).
      - **S4** ($g = 5, e_0 = 2, q_1 = 5$) : mod `25` ($v_5 = 1$) et mod $q_0$ forcent `P.s = 1` ; mod `3` force `3 ∤ n` ; mod `16 + 11 + 17` force `(2e₁+1) % 80 = 1` ($2e_1+1 \ge 241, e_1 \ge 120$).
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — Battery 2.1 & 2.2 (Exposants *abc* exacts à $\varepsilon = 1/24$)** :
    - Branches 1 & 2a : $(8/9)(25/24) = 25/27$, gap $2/27$, `c_abc^2 < K(1/24)^27` et `2*(q*r)^3 < c_abc^2` $\implies$ `q*r < K(1/24)^9`.
    - Branche 2b ($1 < g = q_1^b, e_0 \ge 3$) : `(2e₀+1)^3 ≤ 7^3 * q₀^(e₀-3)` vérifié sur $3 \le e_0 \le 200$ ; Model 1 donne `q₀^18 < K(1/24)^24 * 7^25` (`q₀ < 15 * K(1/24)^(4/3)`) et Model 1b donne `q₀^36 < K(1/24)^48 * 7^25` (`q₀ < 4 * K(1/24)^(4/3)`) ; bonus `1 + 8 = 9` ($9^{24} > 6^{25}$) implique `1 < K(1/24)` automatiquement.
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — 3 sondes Lean `v4.37.0` lecture seule (`3.92–7.18 s`, `0 sorry`, `0 warning`)** : validées par `computational-prober`, avec détection de la dépréciation de `padicValNat.pow_sub_pow` (remplacé par `Nat.multiplicity_pow_sub_pow` dans `Mathlib.NumberTheory.Multiplicity`).
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]` (Pièges & branches réfutées sur T8)** :
    1. **Omission de `hq₀.Prime` dans LTE** : réfutée par `q₀ = 49` (`q₁ = 3, e₀ = 2`, $v_3(\sigma(49^4)) \ne v_3(5)$) et `q₀ = 1` ($v_3(\sigma(1)) = 0 \ne v_3(3) = 1$).
    2. **Sous-branches S2 (`P.s = q₁`, `q₀ % 4 = 1`, `q₀ % 8 = 3`)** : totalement réfutées (mod `81` interdit `27` dans `{(6*v^2) % 81}` pour tout $e_1 \ge 2$, et $e_1 = 1$ donne $p + 1 = 30942 = 2 \cdot 3^4 \cdot 191$ avec $v_3$ pair).
    3. **Élimination purement congruencielle de S3 ou S4** : réfutée structurellement car $2e_1+1 \equiv 1 \pmod M$ produit toujours $q_0 \equiv 1 \pmod \ell$ et $\text{lhs} \equiv 2g \cdot 1^2 \pmod \ell$ (résidu quadratique trivial pour tout module $\ell$).

## 3. Avancées exploratoires en parallèle (Track B / Track C)
- **T8 (`LockCOmegaTwoDeep.lean` — Verrou C `α = 1 ∧ ω(d) = 2`)** :
  - **Statut actuel** : **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (script `proofs_or_notes/scripts/sprint_10_trackB_t8_verify.py` + 3 sondes Lean OK) mais **`[CONJECTURE / NON PROUVÉ]`** côté DAG formel — Track B a atteint `print_timeout` (`20m0s`, `code=3`, `DEADLINE_EXCEEDED`) pendant l'attente du rapport `math-strategist`, de sorte que **`proofs_or_notes/track_b/sprint_10_trackB_dag.md` n'a pas encore été écrit sur disque**.
- **Fiches DAG déjà complètes et prêtes pour Track A (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** :
  - `proofs_or_notes/track_b/sprint_08_trackB_dag.md` (**T1b — `OmegaSixComplete.lean`, `kuhnel_omega_ge_six`** — désormais **100 % débloqué** par la clôture de T1a !).
  - `proofs_or_notes/track_b/sprint_02_trackB_dag.md` (**T2 — `OmegaSixLowerBoundTight.lean`**, cible $B = 10^{17}$).
  - `proofs_or_notes/track_b/sprint_09_trackB_dag.md` (**T7 — `AssemblyStatusV3.lean`**).
- **Statut `[CONJECTURE / NON PROUVÉ]`** : les 2 conjectures ouvertes du dépôt (`no_odd_perfect`, `infinite_even_perfect`), les 4 survivants S1–S4 de T8 (au-delà des obstructions locales), le DAG non encore rédigé de T8, et la piste `T5` (`EvenExponentsTight.lean`, maintenue `blocked`).

## 4. Gain réel par rapport au sprint précédent
- **Clôture intégrale de T1a (`OmegaSixRegimes.lean`, `3 105` l., `11` théorèmes publics, `PASS`)** : les **Slices 2 et 3** (Régimes 2 et 3 + **`five_primes_forces_euler_eq_q5_k6r`**) sont entièrement **`[PROUVÉ LEAN]`** et validées par `lake build` (`7 609` jobs). La piste **T1a** passe à **`proved`**, ne laissant plus que le Régime 4 (`P.p = q₅`, **T1b**, `~730` l. déjà benchmarkées en `7.73 s`) avant la preuve inconditionnelle complète de **Kühnel (1949) `6 ≤ omega n`** !
- **Renforcements majeurs découverts et vérifiés numériquement sur T8 (`LockCOmegaTwoDeep.lean`)** : même malgré le timeout Track B avant écriture du DAG Markdown, les `831` lignes exactes de `sprint_10_trackB_t8_verify.py` ont établi `¬ (q₀ ∣ q₁^b + 1)` (`D = 1` automatique), forcé `P.s = 1` sur tous les survivants S1–S4 (tuant définitivement `P.s = q₁` en S2 via mod `81`), et validé les bornes *abc* $\varepsilon = 1/24$ de Branche 1 / 2a / 2b + les 3 sondes Lean (`Nat.multiplicity_pow_sub_pow`).

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 11)** : **`T1b` (`strategy/Strategy/Proofs/OmegaSixComplete.lean`)** — formaliser le Régime 4 (`P.p = q₅`), `not_five_primes_three_five_k6` et le théorème inconditionnel **`kuhnel_omega_ge_six`** (`6 ≤ omega n`) à partir du DAG benchmarké `proofs_or_notes/track_b/sprint_08_trackB_dag.md` et de `five_primes_forces_euler_eq_q5_k6r` (désormais `[PROUVÉ LEAN]`), puis exporter dans `Strategy/Proofs.lean`. Enchaînement ensuite : **T2 ($10^{17}$)** → **T7 (`AssemblyStatusV3.lean`)**.
- **Track B (Sprint 11)** : **Finaliser le DAG de `T8` (`proofs_or_notes/track_b/sprint_10_trackB_dag.md` → `sprint_11_trackB_dag.md`)** en réutilisant directement `proofs_or_notes/scripts/sprint_10_trackB_t8_verify.py` (sans relancer de long calcul SymPy) pour rédiger le DAG 4 blocs prêt pour Lean avant le budget 20 min (attention : `sprints_bloques = 1` sur T8 ; rotation obligatoire si le DAG n'est pas livré au Sprint 11).
