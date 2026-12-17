# Track B — Sprint 02 (Cycle 28) : DAG complet pour **T2** (`OmegaSixLowerBoundTight.lean`, $B = 10^{17}$)

- **Piste sélectionnée dans `state/backlog.md`** : **T2** (`Track B (Math+SymPy) → Track A`, priorité `P2`, statut `todo`) — *Relèvement `GoalNoOddPerfectBelow` au-delà de $10^{15}$* (`strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean`).
- **Script d'audit exact (0 `float`)** : `proofs_or_notes/scripts/sprint_02_trackB_t2_audit.py` (code sortie `0`, `0.02s`) + vérifications additionnelles friables / Roberts / sondes `lake env lean --stdin`.
- **Statut global de livraison** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`** — DAG prêt à formaliser par **Track A** dès que **T1b (`kuhnel_omega_ge_six`)** est compilé (Blocs 0–3 peuvent même être compilés *avant* T1b en paramétrant par `hk6 : ∀ n, Odd n → Nat.Perfect n → 6 ≤ omega n`).

---

## 1. Arbitrage stratégique : $B = 10^{17}$ vs $10^{16}$ vs $10^{18}$ (et dépendance T1b)

| Métrique exacte (`sprint_02_trackB_t2_audit.py`) | $10^{16}$ | **$10^{17}$ (Retenu)** | $10^{18}$ |
| :--- | ---: | ---: | ---: |
| `k_max` (branches `B2`/`B4` non scindées) | `667` | `2 105` | `6 653` |
| `k_max` (scindé `P.p = 17` vs `29 ≤ P.p`) | `597` | **`1 883`** | `5 953` |
| Coupure `large_prime_in_m` ($r \ge$) | `754` | **`2 384`** | `7 539` |
| Coupure `large_prime_dvd_n` ($r \ge$, avec $m \ge 984\,555$) | `10 317` | **`103 163`** | `1 031 621` |
| Coupure `large_q_dvd_k` ($q \ge$, sans $\sigma$) | `67` | **`113`** | `197` |
| Nb premiers `mid_q` dans $[17, q_{\text{cut}})$ | `12` | **`23`** | `38` |
| Nb premiers `mid_q` `HARD` (hors Groupes A/B/C) | `0` | **`0`** | `3` (`53, 59, 163`) |
| Nb cas `q_sq` ($q^2 < k_{\max}$) | `3` | **`8`** (`3` via $\sigma$ + `2` Roberts + `3` directs) | `15` |
| Nb cas `q_cu` ($q^3 < k_{\max}$) | `0` | **`0`** | `1` (`17^3`) |
| Nb entiers friables $\{3,5,7,11,13\}$ impairs composés | `53` | **`95`** (`< 1883`) | `154` |
| Plus grand témoin premier requis en Lean | `25 646 167` | **`48 037 081`** *(avec Roberts)* | `153 436 090 543` |
| Bornes Zelinsky ($n < B$) : $P_2 \le$ / $P_3 \le$ | `1 584` / `464` | `2 511` / `681` | `3 981` / `999` |

### Verdicts comparatifs
1. **Cible retenue : $B = 10^{17}$ (`10 ^ 17`)** — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` : relèvement d'un facteur **`> 5 118 ×`** par rapport à `19 538 715 893 697` (`OmegaSixAndLowerBound.lean`), avec **zéro** cas `HARD`, **zéro** `q_cu`, et un témoin premier maximal à `48 037 081` (`< 2 s` sous `norm_num`).
2. **Pourquoi rejeter $B = 10^{18}$ pour un sprint Lean** — `[RÉFUTÉ + CONTRE-EXEMPLE]` :
   - `5 ≤ P.α` échoue en ligne de base : `13^5 * (15 * 74613)^2 = 4.65e17 < 10^18`, `17^5 * (15 * 40755)^2 = 5.31e17 < 10^18`.
   - Introduit `3` cas `HARD` (`q ∈ {53, 59, 163}`), `17^3 = 4913 < 5953`, `154` friables et le témoin `σ(73^6) → 153 436 090 543` qui **échoue** dans Lean `norm_num` par défaut (`(kernel) deep recursion detected`, `[BENCHMARK LEAN KO]`).
3. **Dépendance incontournable envers T1b (`6 ≤ ω(n)`)** — `[VÉRIFIÉ NUMÉRIQUEMENT]` : sans `kuhnel_omega_ge_six`, `B1`/`B2` (`5 ≤ ω(n)`) montent `k_min` à `19 393` (`B1`) et `35 757` (`B2`), et même `k = 27` en `B1` (`3*11*13*757`) ne donne que `3.84e14 < 10^17`.

---

## 2. Failles découvertes dans l'ébauche Sprint 01 (`sprint_01_trackB_verify_10e17_dag.py`) et correctifs

L'audit adversarial de `sprint_01_trackB_verify_10e17_dag.py` a révélé **5 failles exactes** (`[RÉFUTÉ + CONTRE-EXEMPLE]`), toutes corrigées dans ce DAG :

1. **Faille `5 ≤ P.α` sous `P.p = 5, P.α = 5` (`verify_10e17_dag.py` l. 63–67)** `[RÉFUTÉ + CONTRE-EXEMPLE]` :
   - `5^5 * (15 * 138567)^2 = 13 500 571 984 453 125 < 10^17` même avec `6 ≤ ω(n)` (et `546975 = 15 * 36465` est invalide lorsque `P.p ∈ {5, 13}`).
   - **Correctif `[ESQUISSE COMPLÈTE]`** : sous `3 ∣ n ∧ P.p = 5`, `P.α = 5` est impossible car `σ(5^5) = 3906 = 2 * 3^2 * 7 * 31` force `7 ∣ n`, contredisant `sylvester_not_dvd_105` (`105 ∤ n`). Donc `9 ≤ P.α` et `5^9 * 984555^2 ≥ 10^17` ; pour `13 ≤ P.p`, `13^5 * 984555^2 ≥ 10^17`.
2. **Faille `m ≥ 984555` pour `k = 19` en `B2` et `B3/B4` (l. 45, 52)** `[RÉFUTÉ + CONTRE-EXEMPLE]` :
   - En `B2` (`17 ≤ P.p`), `19 * (3*5*11*13*19) = 774 345 < 984 555` (`53295` supposait faussement `13 ∉ P.m`).
   - En `B3/B4` (`5 ∤ n`), `19 * 51051 = 969 969 < 984 555`.
   - **Correctif `[ESQUISSE COMPLÈTE]`** : puisque `19 ∈ P.m.primeFactors` et `k = 19` est premier (`v₁₉(m) = 2`), `σ(19^4) = 151 * 911` (`911 % 4 = 3 ⇒ 911 ∈ P.m`), donnant `19 * (3 * 5 * 11 * 19 * 911) = 54 263 715 ≥ 984 555` (et `19 * (3 * 19 * 911 * 35) = 34 531 455 ≥ 984 555` sous `5 ∤ n`).
3. **Mélange `P.p = 17` / `17 ∈ 36465` et abaissement de `k_max` à `1883` (l. 110–111)** `[ESQUISSE COMPLÈTE]` :
   - `B2a` (`13 ≤ P.p, ¬(7 ∣ n), 3,5 ∣ n`) est vacueux car `P.p = 13 ⇒ 7 ∣ σ(13^α) ∣ 2n`.
   - Scinder `B2` en **`B2_17` (`P.p = 17`, `rad ≥ 3*5*11*13*19 = 40755`, `k_min = 1883`)** et **`B2_29` (`29 ≤ P.p`, `rad ≥ 3*5*11*13*17 = 36465`, `k_min = 1611`)**, et de même `B4` en **`B4_17` (`57057`)** / **`B4_29` (`51051`)**, évite toute confusion et abaisse **`k_max` de `2 105` à `1 883`**.
4. **Hypothèses illicites `5 ∈ P.m ∧ 7 ∈ P.m` simultanées dans `Group C` et friables (l. 228–297)** `[RÉFUTÉ + CONTRE-EXEMPLE]` :
   - Ex. `v₁₁(k) = 1, P.p = 3221` : `3221 * (33 * 3*5*11*179)^2 = 7.65e16 < 10^17`, tandis que `{3, 5, 11, 179} ⊆ P.m.primeFactors` implique l'existence d'un 5e facteur premier `≥ 7` (`3221 * (33 * 3*5*11*179*7)^2 = 1.50e17 ≥ 10^17`).
   - **Correctif `[ESQUISSE COMPLÈTE]`** : 3 lemmes généraux en Bloc 0 basés uniquement sur `5 ≤ omega P.m` (`rad_ge_mul_five_of_four_mem_lt17`, `rad_ge_mul_seven_of_three_five_mem_lt17`, `rad_ge_mul_thirtyfive_of_three_mem_lt17`).
5. **Hypothèse illicite `11 ∈ P.m` pour `k = 31^2 = 961` et témoins à 9 chiffres (`88M`, `917M`, `113M`)** `[RÉFUTÉ + CONTRE-EXEMPLE]` :
   - `917 087 137` échoue en `norm_num` (`[BENCHMARK LEAN KO]`).
   - **Correctif `[ESQUISSE COMPLÈTE]`** :
     - Pour **`q ∈ {37, 41, 43}`**, aucune factorisation de `σ(q^6)` ni Roberts n'est requise : `17 * (q^2 * q * 2145)^2 ≥ 2.00e17 ≥ 10^17` directement !
     - Pour **`q ∈ {29, 31}`**, `3 * q^2 ≥ 2523 ≥ 1883` force `3 ∤ k`, donc `P.m.factorization 3 = 1`, et **`roberts_touchard_congruence_refinement`** force `13 ∣ n` :
       - `P.p = 13 ⇒ 7 ∣ n ∧ ¬(5 ∣ n)` ⇒ `{3, 7, q}` + 2 premiers `≥ 11, 17` (`13 * (q^2 * 3*7*11*17*q)^2 ≥ 1.19e17 ≥ 10^17`) ;
       - `P.p ≠ 13 ⇒ 13 ∈ P.m ⇒ 61 ∣ σ(13^2) ∣ 2n` :
         - `P.p = 61 ⇒ 31 ∣ 62 ∣ 2n` : si `q = 29`, `31 ∈ P.m` donne `61 * (841 * 5*3*13*31*29)^2 = 1.32e18 ≥ 10^17` *(attention : sans `31 ∈ P.m`, `61 * (841 * 3*13*29*35)^2 = 6.76e16 < 10^17` !)* ; si `q = 31`, `{3, 13, 31}` + `35` donne `61 * (961 * 3*13*31*35)^2 = 1.0087e17 ≥ 10^17` ;
         - `P.p ≠ 61 ⇒ {3, 13, q, 61} ⊆ P.m` ⇒ `5 * (q^2 * 5*3*13*q*61)^2 ≥ 4.20e17 ≥ 10^17` (zéro hypothèse `11 ∈ P.m`).

*(Note d'exactitude sur `zelinsky_first_two_primes_sq_mul_lt` : sous `n < 10^17`, `P₁ * P₂ < √(10^17) ≈ 316 227 766` (9 chiffres), donc `19 * 70841 = 1 345 979` ne suffit pas par Zelinsky seul ; `q = 19` ferme directement via `70841 * (361 * 2145)^2 = 4.24e19 ≥ 10^17` quand `70841 = P.p` et `large_prime_in_m` sinon.)*

---

## 3. Modules importés et conventions (`IMP-01` à `IMP-14`)

- **Fichier cible** : `strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean`, exporté par `public import Strategy.Proofs.OmegaSixLowerBoundTight` dans `strategy/Strategy/Proofs.lean`.
- **Imports exacts** (vérifiés par `lake env lean --stdin`) :
  ```lean
  module

  public import Assumptions.Proofs.Sylvester
  public import Strategy.Proofs.OmegaSixBase
  public import Strategy.Proofs.EvenExponentsObstructions
  public import Strategy.Proofs.ZelinskyAndRoberts
  public import Strategy.Proofs.MultiComponentABC
  -- Ajouter `public import Strategy.Proofs.OmegaSixComplete` au Bloc 4 dès T1b compilé
  import Mathlib.Tactic.NormNum.Prime
  ```
- **Règles Lean `v4.37.0` vérifiées** :
  - Préfixer/suffixer tous les privés en **`_lt17`** (`IMP-06`).
  - `GoalNoOddPerfectBelowStmt` et `GoalNoOddPerfectBelow` sont dans `Strategy` (`open Strategy Strategy.Proofs Assumptions Assumptions.Proofs`).
  - Nommer explicitement l'instance finale : **`instance instGoalNoOddPerfectBelow_10_pow_17 : GoalNoOddPerfectBelow (10 ^ 17)`** (`IMP-06`).
  - Pour les `59` témoins premiers distincts (max `48 037 081`) :
    - `≤ 30 941` (`40` premiers) : **1 seul `decide`** sur `List.all isPrimeK6` via `isPrimeK6_sound` (`[BENCHMARK LEAN OK]`, `1.15s` user) ;
    - `≥ 45 319` (`19` premiers, de `45 319` à `48 037 081`) : **19 lemmes `private theorem p_<r> : Nat.Prime <r> := by norm_num` séparés** (jamais dans un unique `∧` de 52 clauses qui déclenche `(kernel) deep recursion`, `[BENCHMARK LEAN OK]`).

---

## 4. DAG atomique complet (`4` blocs + décharge T1b, `~1 650` lignes Lean)

### Bloc 0 — Socle `_lt17`, témoins premiers & partition en 5+1 branches (~350 l.) `[ESQUISSE COMPLÈTE]`
1. Helpers `_lt17` : `m_pos_lt17`, `index_odd_lt17`, `odd_of_dvd_odd_lt17`, `euler_mul_m_sq_le_n_lt17`, `sigma_m_component_dvd_two_mul_lt17`, `sigma_p_dvd_two_mul_lt17`, `odd_prime_dvd_n_of_dvd_two_mul_lt17`, `odd_prime_mem_m_of_dvd_n_ne_p_lt17`, `sigma_one_pow_{2,4,6,8,10,12,14}_lt17`.
2. `div_radical_m_spec_lt17` : exploite `fifteen_mul_radical_m_le`, `no_odd_perfect_brauer`, `brauer_three_dvd`, `no_odd_perfect_brauer_of_not_mod_three_eq_one` pour donner `k * radical P.m = P.m`, `15 ≤ k`, `¬ k.Prime`, `∀ q ∣ k, q.Prime → 3 * q ≤ k`, `k.factorization 3 = 0 → P.m.factorization 3 = 1`.
3. Lemmes `rad_ge_*_lt17` (sans jamais supposer `5 ∈ P.m` et `7 ∈ P.m` ensemble) :
   - `rad_ge_prod_four_of_mem_lt17`, `rad_ge_prod_five_of_mem_lt17` ;
   - `rad_ge_mul_five_of_four_mem_lt17` (`5 ≤ omega P.m`, `S ⊆ P.m.primeFactors`, `S.card = 4`, `3 ∈ S` ⇒ `5 * ∏ S ≤ radical P.m`) ;
   - `rad_ge_mul_seven_of_three_five_mem_lt17` (`5 ≤ omega P.m`, `S.card = 4`, `{3, 5} ⊆ S` ⇒ `7 * ∏ S ≤ radical P.m`) ;
   - `rad_ge_mul_thirtyfive_of_three_mem_lt17` (`5 ≤ omega P.m`, `S.card = 3`, `3 ∈ S` ⇒ `35 * ∏ S ≤ radical P.m`).
4. `radical_m_ge_branches_lt17` (sous `hk6 : ∀ n, Odd n → Nat.Perfect n → 6 ≤ omega n`) :
   - `B1` : `3 ∣ n ∧ 5 ∣ n ∧ ¬(7 ∣ n) ∧ P.p = 5 ∧ 7293 ≤ rad4 ∧ 138567 ≤ rad(P.m)`
   - `B2_17` : `3 ∣ n ∧ 5 ∣ n ∧ ¬(7 ∣ n) ∧ P.p = 17 ∧ 2145 ≤ rad4 ∧ 40755 ≤ rad(P.m)`
   - `B2_29` : `3 ∣ n ∧ 5 ∣ n ∧ ¬(7 ∣ n) ∧ 29 ≤ P.p ∧ 2145 ≤ rad4 ∧ 36465 ≤ rad(P.m)`
   - `B3_13` : `3 ∣ n ∧ ¬(5 ∣ n) ∧ 7 ∣ n ∧ P.p = 13 ∧ 3927 ≤ rad4 ∧ 74613 ≤ rad(P.m)`
   - `B4_17` : `3 ∣ n ∧ ¬(5 ∣ n) ∧ P.p = 17 ∧ 3003 ≤ rad4 ∧ 57057 ≤ rad(P.m)`
   - `B4_29` : `3 ∣ n ∧ ¬(5 ∣ n) ∧ 29 ≤ P.p ∧ 3003 ≤ rad4 ∧ 51051 ≤ rad(P.m)`
   - `B5` : `¬(3 ∣ n) ∧ 5 ≤ P.p ∧ 37182145 ≤ rad(P.m)` *(fermé immédiatement : `5 * (25 * 37182145)^2 ≥ 10^17`)*.
5. `40` petits témoins via `isPrimeK6_sound` + `19` lemmes séparés `p_<r> : Nat.Prime r := by norm_num`.

### Bloc 1 — `m ≥ 984555`, `d ≥ 1136867`, `5 ≤ P.α` & coupures `10^17` (~380 l.) `[ESQUISSE COMPLÈTE]`
- **`theorem m_ge_984555_of_omega_ge_six`** :
  `(hk6 : ∀ n, Odd n → Nat.Perfect n → 6 ≤ omega n) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) : 984555 ≤ P.m`
  *(Preuve : `B1` via `15 * 138567` ; `B2` via `27 ≤ k` ou `k ∈ {15,17,19,21,23,25}` avec `σ(5^4)=11*71`, `σ(19^4)=151*911`, `σ(5^6)=19531` ; `B3/B4` via `21 ≤ k` ou `k = 19` via `σ(19^4)=151*911` + `rad_ge_mul_thirtyfive` ; `B5` via `25 * 37182145`.)*
- **`theorem alpha_one_index_ge_1136867_of_omega_ge_six`** :
  `(hk6 : ...) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) : 1136867 ≤ P.index ∧ 1136867 * P.p < 2 * P.m ^ 2`
  *(Via `alpha_one_dris_window_unconditional` : `4 * 984555^2 = 3877394192100 > 3877389495270 = 3 * 1136865^2 + 3 * 1136865`.)*
- **`private theorem alpha_ge_five_forces_n_ge_10e17_lt17`** (`5 ≤ P.α → 10^17 ≤ n`) :
  - `3 ∣ n ∧ P.p = 5 → P.α ≠ 5` (`σ(5^5) = 3906 = 2 * 3^2 * 7 * 31 → 7 ∣ n → 105 ∣ n`), donc `9 ≤ P.α` et `5^9 * 984555^2 ≥ 10^17` ;
  - `3 ∣ n ∧ P.p ≠ 5 → 13 ≤ P.p` et `13^5 * 984555^2 ≥ 10^17` ; `¬(3 ∣ n)` déjà `≥ 10^17`.
- **`private theorem large_prime_in_m_forces_n_ge_10e17_lt17`** (`r ∈ P.m.primeFactors → 2384 ≤ r → 10^17 ≤ n`) : `17 * (15 * 2145 * 2384)^2 = 100 007 603 803 560 000 ≥ 10^17` (et toutes autres branches `B1/B3/B4` supérieures).
- **`private theorem large_prime_dvd_n_forces_n_ge_10e17_lt17`** (`r.Prime → 103163 ≤ r → r ∣ n → 10^17 ≤ n`) : `103163 * 984555^2 = 100 000 904 259 903 075 ≥ 10^17` si `r = P.p`, sinon `large_prime_in_m`.
- **`private theorem large_q_dvd_k_forces_n_ge_10e17_lt17`** (`q.Prime → 113 ≤ q → q ∣ k → 10^17 ≤ n`) : `¬ k.Prime ⇒ 3 * q ≤ k`, `17 * (3 * 2145 * 113^2)^2 = 115 436 081 774 476 125 ≥ 10^17`.

### Bloc 2 — Premiers intermédiaires `17 ≤ q ≤ 109` divisant `k` (~450 l.) `[ESQUISSE COMPLÈTE]`
- **`private theorem mem_primes_17_to_109_lt17`** : via `decide` sur `List.range 96` + `isPrimeK6_sound`, tout premier `q ∈ [17, 112]` appartient aux `23` premiers `[17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]`.
- **`private theorem q_sq_dvd_k_forces_n_ge_10e17_lt17`** (`k < 1883`, `2 ≤ k.factorization q`, `q ∈ [17..43]`) :
  - `q ∈ {37, 41, 43}` : direct via `q^2 ≤ k` et `q * rad4 ≤ rad(P.m)` (`17 * (37^3 * 2145)^2 ≥ 2.00e17`) ;
  - `q ∈ {29, 31}` : `3 * q^2 ≥ 2523 ≥ 1883 ⇒ 3 ∤ k ⇒ P.m.factorization 3 = 1` ⇒ `roberts_touchard_congruence_refinement` (3 cas `P.p = 13`, `P.p = 61` avec `31 ∈ P.m` pour `q = 29`, `P.p ≠ 13, 61`) ;
  - `q ∈ {17, 19, 23}` : `σ(17^6) % 25646167 = 0` et `σ(23^6) % 5336717 = 0` (`≥ 103163`), et `σ(19^6) % 70841 = 0` (`70841 * (361 * 2145)^2 ≥ 10^17` si `70841 = P.p`, sinon `large_prime_in_m`).
- **`private theorem mid_prime_vq_one_forces_n_ge_10e17_lt17`** (`k < 1883`, `k.factorization q = 1`, `q ∈ [17..109]`) :
  - **Groupe A (`13` premiers)** : `(q, r)` avec `r ∣ σ(q^4)` via `powModK6 q 5 r = 1` (`IMP-14`) : si `r ≠ P.p` ⇒ `large_prime_in_m` (`2384 ≤ r`) ; si `r = P.p` ⇒ `B2/B3/B4` donne `36465 ≤ rad(P.m)` et `r * (3 * q * 36465)^2 ≥ 10^17` ;
  - **Groupe B (`5` premiers : `31, 37, 61, 103, 107`)** : `r ∣ σ(q^4)` avec `r % 4 = 3 ∧ 2384 ≤ r` ⇒ `r ∈ P.m` ⇒ `large_prime_in_m` ;
  - **Groupe C (`5` premiers : `19, 59, 71, 89, 101`)** : `t₁, t₂ ∣ σ(q^4)` avec `t₁, t₂ % 4 = 3` ⇒ `{3, q, t₁, t₂} ⊆ P.m.primeFactors` ⇒ `rad_ge_mul_five_of_four_mem_lt17` ⇒ `5 * (3 * q * 5 * 3 * q * t₁ * t₂)^2 ≥ 10^17`.

### Bloc 3 — Friables `{3, 5, 7, 11, 13}` (`k < 1883`) & théorème paramétré (~420 l.) `[ESQUISSE COMPLÈTE]`
Tous les `95` entiers friables `< 1883` traités en 5 lemmes dans l'ordre strict (`13 ∣ k`, `11 ∣ k`, `7 ∣ k`, `5 ∣ k`, `k = 3^a`), avec `rad_ge_mul_*` :
- `friable_13_dvd_k_lt17` : `v₁₃(k) ∈ {1, 2}` (`30941` + `191 ∣ 30942` ; `5229043 % 4 = 3`) ;
- `friable_11_dvd_k_lt17` : `v₁₁(k) ∈ {1, 2, 3}` (`3221` + `179 ∣ 3222` + `rad_ge_mul_seven` ; `43 * 45319` + `rad_ge_mul_thirtyfive` ; `1772893 ≥ 103163`) ;
- `friable_7_dvd_k_lt17` : `v₇(k) ∈ {1, 2, 3}` (`2801` + `467` ; `29 * 4733` + `263` + `rad_ge_mul_five` ; `19 * 1063` + `rad_ge_mul_five`) ;
- `friable_5_dvd_k_lt17` : `v₅(k) ∈ {1, 2, 3, 4}` (`71 ∣ σ(5^4)` + `71 ∤ k` ⇒ `σ(71^2) = 5113` / `2557` ; `19531` ; `19 * 31 * 829` / `83` ; `12207031`) ;
- `friable_k_pow_3_lt17` : `a ∈ {3, 4, 5, 6}` (`k = 27`: `13 * 757` + `379` ou `14713` via `rad_ge_mul_thirtyfive` ; `k = 81`: `3851` ; `k = 243`: `797161` ; `k = 729`: `4561` via `rad_ge_mul_thirtyfive`).
- **`theorem no_odd_perfect_below_10_pow_17_of_omega_ge_six`** :
  ```lean
  theorem no_odd_perfect_below_10_pow_17_of_omega_ge_six
      (hk6 : ∀ n : ℕ, Odd n → Nat.Perfect n → 6 ≤ omega n) :
      GoalNoOddPerfectBelowStmt (10 ^ 17)
  ```

### Bloc 4 — Décharge T1b, `instance` nommée & filtre anti-*spoof* (~60 l.) `[ESQUISSE COMPLÈTE]`
*(Dès que `kuhnel_omega_ge_six` est exporté par T1b `OmegaSixComplete.lean`)* :
- **`theorem no_odd_perfect_below_10_pow_17 : GoalNoOddPerfectBelowStmt (10 ^ 17)`**
  `:= no_odd_perfect_below_10_pow_17_of_omega_ge_six kuhnel_omega_ge_six`
- **`instance instGoalNoOddPerfectBelow_10_pow_17 : GoalNoOddPerfectBelow (10 ^ 17) := ⟨no_odd_perfect_below_10_pow_17⟩`** *(nommé explicitement, `IMP-06`)*
- **`theorem descartesSpoof_tight_lower_bound_filter`** :
  ```lean
  theorem descartesSpoof_tight_lower_bound_filter :
      (spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
      omega (spoofValue descartesSpoof).natAbs = 6 ∧
      57057 < 984555 ∧
      819 < 1136867 ∧
      (spoofValue descartesSpoof).natAbs < 10 ^ 17
  ```

---

## 5. Résultats des sondes Lean (`lake env lean --stdin`) `[BENCHMARK LEAN OK/KO]`

1. **Signatures & imports vérifiés (`lake env lean --stdin`, exit `0`)** : `fifteen_mul_radical_m_le`, `roberts_touchard_congruence_refinement`, `alpha_one_dris_window_unconditional`, `isPrimeK6_sound`, `powModK6_eq`, `no_odd_perfect_brauer`, `brauer_three_dvd`, `no_odd_perfect_brauer_of_not_mod_three_eq_one`, `twentyfive_mul_radical_m_le_of_not_three_dvd`, `eight_le_omega_of_not_three_dvd`, `sylvester_not_dvd_105`, `Strategy.GoalNoOddPerfectBelowStmt`, `Strategy.GoalNoOddPerfectBelow`.
2. **Témoins premiers (`lake env lean --stdin`, `real 3.52s`, `user 1.15s`, exit `0`)** :
   - `(List.range 96).map (· + 17)` + 40 témoins `≤ 30 941` via `isPrimeK6` (`by decide`) : **OK**. *(Ne pas utiliser `Finset.all`, inexistant en Mathlib `v4.37.0`, et ne pas inclure `≥ 45 319` dans `decide` : `maximum recursion depth` à `262 321`.)*
   - 19 témoins `45 319 .. 48 037 081` en lemmes séparés `by norm_num` : **OK** (`[BENCHMARK LEAN OK]`, `< 2s`).
3. **Échecs préventifs écartés (`[BENCHMARK LEAN KO]`)** : `norm_num : Nat.Prime 917087137` (`10^17` sans Roberts), `norm_num : Nat.Prime 153436090543` (`10^18`), et conjonction unique de 52 `norm_num` déclenchent `(kernel) deep recursion detected`. Tous éliminés par notre DAG.
4. **Calculs `σ(q^{2e})`, `powModK6` (`103, 83, 41`) & seuils quadratiques** : **OK** (`4.35s` real, `1.14s` user, exit `0`).
