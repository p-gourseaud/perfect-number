# Note d'archivage et de reprise — T5 : `EvenExponentsTight.lean` (Axe 3, `blocked` depuis Sprint 07)

- **Statut dans `state/backlog.md`** : **`blocked`** (`sprints_bloques = 2`, rotation activée au Sprint 07, voir [`reports/sprint_07_blockers.md`](../../reports/sprint_07_blockers.md)).
- **Scripts exploratoires associés dans `proofs_or_notes/scripts/`** (6 fichiers, Sprints 05–07, conservés pour traçabilité) :
  - `sprint_05_trackC_t5_probe.py`, `sprint_05_trackC_t5_refine.py`, `sprint_05_trackC_t5_verify.py`, `sprint_05_trackC_t5_extra.py`
  - `sprint_06_trackB_t5_audit.py`
  - `sprint_07_trackB_t5_verify.py`

## 1. Ce qui est DÉJÀ prouvé en Lean 4 sur l'Axe 3 (`[PROUVÉ LEAN]`)

Avant toute reprise de T5, noter que l'essentiel du socle de l'Axe 3 est déjà **intégralement prouvé sans `sorry`** :
- [`SteuerwaldExtended.lean`](../../strategy/Strategy/Proofs/SteuerwaldExtended.lean) : Steuerwald (`E = 0, 1`), **Kanold (1941)** (`e_q = 2`, `e_q = 7`, `e_q ≡ 7 [MOD 15]`), **McDaniel (1970)** (`e_q ≡ 1 [MOD 3]`, `4 [MOD 9]`, uniformes `e_q = 4`).
- [`EvenExponentsObstructions.lean`](../../strategy/Strategy/Proofs/EvenExponentsObstructions.lean) : **Kanold (`e_q = 3`)**, **McDaniel (`e_q ≡ 13 [MOD 27]`, `e_q = 13`)**, **Hagis–McDaniel cubique** (partiel), **Brauer (1943) COMPLET** (tout `q₀`), **`15 * rad(m) ≤ m`**, **`2ω(n) + 3 ≤ Ω(n)`**.
- [`AssemblyStatusV3.lean`](../../strategy/Strategy/Proofs/AssemblyStatusV3.lean) / [`AssemblyStatusV4.lean`](../../strategy/Strategy/Proofs/AssemblyStatusV4.lean) : **`15 ≤ bigOmega n`** (et `5 ≤ α → 19 ≤ bigOmega n`), qui était l'un des objectifs initiaux de T5, a été **absorbé gratuitement** via Kühnel complet (`6 ≤ ω(n)`) + `2ω(n) + 3 ≤ Ω(n)`.

## 2. Pourquoi T5 a été mis en pause (et comment le reprendre proprement)

- **Piège ouvert `IMP-07`** : le cas des exposants pairs **mixtes** dans `{2, 4}` (`GoalGRHBoundedEvenExponentsImpossible 2`, même sous `3 ∤ n`) reste un **problème ouvert** (ping-pong `{Φ₃, Φ₅}`), à ne pas rejouer.
- **Cause du blocage Sprint 05–07** : dérive vers un périmètre trop large (~8 familles simultanées dans des scripts Python de >1 200 lignes) sans écriture préalable d'un DAG réduit.
- **Périmètre propre recommandé pour une reprise par un collègue** : isoler au plus **2 théorèmes autonomes** dans un futur `EvenExponentsTight.lean` en rédigeant d'abord un DAG court (`≤ 150` lignes) :
  1. **Hagis–McDaniel cubique complet** (cas `q₀ ≡ 1 [MOD 3]` avec un unique `e_{q₀} = 3`, tous les autres `e_q = 1`) ;
  2. **Kanold uniforme `e_q = 5` ($M^{10}$) ou `e_q = 6` ($M^{12}$)** (en vérifiant d'abord les factorisations exactes de `Φ₁₁(5) = 12 207 031` premier et des petits premiers signalés dans `sprint_07_trackB_t5_verify.py`).
