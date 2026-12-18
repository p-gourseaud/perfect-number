# `proofs_or_notes/` — Brouillons mathématiques, DAGs & scripts de sondage

Ce répertoire héberge tout le travail préparatoire et computationnel de l'essaim **en dehors des bibliothèques Lake** (`PerfectNumber/`, `assumptions/`, `strategy/`), afin de garantir **zéro conflit de compilation** entre la voie Lean (`Track A`) et les voies d'exploration parallèles (`Track B` / `Track C` / `computational-prober`).

## Règle anti-hallucination
Tout fichier dans `proofs_or_notes/` est considéré comme `[ESQUISSE]` ou `[VÉRIFIÉ NUMÉRIQUEMENT]`, **jamais** comme `[PROUVÉ LEAN]` tant que le théorème correspondant n'est pas compilé sans `sorry` et audité (`#print axioms`) dans `strategy/Strategy/Proofs/` ou `assumptions/Assumptions/Proofs/`.

---

## Index complet des pistes (`track_b/` & `scripts/`)

### 1. Pistes déjà formalisées et prouvées en Lean 4 (`✅ [PROUVÉ LEAN]`)
Ces DAGs et scripts ont abouti à des modules compilés, exportés et audités dans `strategy/Strategy/Proofs/` (conservés pour traçabilité scientifique et reproductibilité des vérifications SymPy/Python) :

| Piste | Fiche DAG (`track_b/`) | Script(s) de vérification (`scripts/`) | Module Lean 4 prouvé |
| :---: | :--- | :--- | :--- |
| **T1a** | [t1a_modular_regimes_dag.md](track_b/t1a_modular_regimes_dag.md) | `kuhnel_190_verify.py`, `sprint_08_t1a_edge_verify.py` | `OmegaSixBase.lean` + `OmegaSixRegimes.lean` |
| **T1b** | [sprint_08_trackB_dag.md](track_b/sprint_08_trackB_dag.md) | `sprint_08_trackB_t1b_verify.py` | `OmegaSixComplete.lean` (**Kühnel `6 ≤ ω(n)`**) |
| **T2** | [sprint_02_trackB_dag.md](track_b/sprint_02_trackB_dag.md) | `sprint_01_trackB_*.py`, `sprint_02_trackB_t2_audit.py`, `sprint_12_t2_exact_check.py` | `OmegaSixLowerBoundTight.lean` (**`Below 10^17`**) |
| **T3** | [sprint_03_trackB_dag.md](track_b/sprint_03_trackB_dag.md) | `sprint_01_trackC_probe1.py`, `sprint_03_trackB_t3_{probe,verify}.py` | `LockCStrataTight.lean` |
| **T4** | [sprint_05_trackB_dag.md](track_b/sprint_05_trackB_dag.md) | `sprint_03_trackC_t4_probe.py`, `sprint_05_trackB_t4_verify.py` | `LockBTightBounds.lean` |
| **T6** | [t6_radical_regime_tight_dag.md](track_b/t6_radical_regime_tight_dag.md) | `sprint_06_trackC_t6_probe.py`, `sprint_07_trackC_t6_verify.py` | `RadicalRegimeTight.lean` (**`rad(n)^62 < n^39`**) |
| **T7** | [sprint_09_trackB_dag.md](track_b/sprint_09_trackB_dag.md) | `sprint_09_trackB_t7_verify.py` | `AssemblyStatusV3.lean` |
| **T8** | [sprint_12_trackB_dag.md](track_b/sprint_12_trackB_dag.md) | `sprint_10_trackB_t8_verify.py`, `sprint_11_trackB_t8_probes.py`, `sprint_12_trackB_t8_verify.py` | `LockCOmegaTwoDeep.lean` |
| **T9** | [sprint_15_trackB_dag.md](track_b/sprint_15_trackB_dag.md) | `sprint_13_trackB_t9_{probe,verify}.py`, `sprint_15_trackB_t9_{falsify,lean_probes}.py` | `LockCOmegaGeThreeDeep.lean` |
| **T10** | [sprint_17_trackB_dag.md](track_b/sprint_17_trackB_dag.md) | `sprint_16_trackB_t10_*.py`, `sprint_17_trackB_t10_*.py` | `LockCOmegaTwoComplete.lean` (**100 % `ω(d) = 2` sous *abc***) |
| **P1–P2** | [2026_Analyse-techniques-RH-abc-pour-OddPerfect.md](../litterature/2026_Analyse-techniques-RH-abc-pour-OddPerfect.md) | `verify_joint_radical_lock_c.py` | `LogBounds.lean`, `LockCJointRadical.lean`, `PadicLogarithms.lean`, `CyclotomicValuations.lean`, `EisensteinDescent.lean` |

### 2. Piste exploratoire prête à reprendre (`🔬 [VÉRIFIÉ NUMÉRIQUEMENT]`, non formalisée)
| Piste | Note de reprise (`track_b/`) | Script exact (`scripts/`) | Cible future |
| :---: | :--- | :--- | :--- |
| **T12** | [t12_lock_c_omega_ge3_tight_notes.md](track_b/t12_lock_c_omega_ge3_tight_notes.md) | `sprint_18_trackB_t11_falsify.py` (`0.44 s`, `exit 0`) | `LockCOmegaGeThreeTight.lean` (`q₀ < q_max`, `ω(d) = 3, e₀ = 3, g = 1` à `ε ≤ 1/28`, `1 < g_unram`) |

### 3. Piste archivée / en pause (`📦 blocked`, anti-`IMP-07`)
| Piste | Note d'archivage (`track_b/`) | Scripts associés (`scripts/`) | Statut |
| :---: | :--- | :--- | :--- |
| **T5** | [t5_even_exponents_handoff_notes.md](track_b/t5_even_exponents_handoff_notes.md) | `sprint_05_trackC_t5_*.py`, `sprint_06_trackB_t5_audit.py`, `sprint_07_trackB_t5_verify.py` | `blocked` (`15 ≤ Ω` déjà absorbé dans `AssemblyStatusV3/V4` ; reste éventuellement Hagis–McDaniel cubique complet / Kanold `e_q = 5, 6`) |
