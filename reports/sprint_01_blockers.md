# Rapport de blocages — Sprint 01 (Cycle 27)

- **Horodatage** : `2026-12-17T17:32:00Z`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim.

---

## Blocage 1 — `T1a : Découpage IMP-11 & +30 paires bornées manquantes (q₃ ∈ {11, 13}) dans le DAG de Cycle 25`

- **Sous-problème visé** : Classification complète des quintuplets `{3, 5, q₃, q₄, q₅}` et fermeture des Régimes 1–3 (`P.p ∈ {5, q₃, q₄}`) dans `strategy/Strategy/Proofs/OmegaSixBase.lean` (`[ESQUISSE COMPLÈTE]` + Bloc A `[PROUVÉ LEAN]`, Bloc B reporté au Sprint 02).
- **Compteur de stagnation** : `sprints_bloques = 0` *(Bloc A de `1 168` lignes compilé et exporté dès le Sprint 01 ; aucun blocage mathématique)*.
- **Chaîne déductive atteinte** :
  1. Bloc A (`OmegaSixBase.lean`, `1 168` lignes) `[PROUVÉ LEAN]` : abondance sur `ℕ`, successeurs *killers*, découpage cyclotomique `div_sigma_prime_pow_cyclotomic_k6`, `phi5_not_square_k6`, congruences mod `9`/`25`, et checkers `fuel : ℕ` (`powModK6`, `isPrimeK6`, `smoothListK6`, `smoothUpToK6`) avec leurs preuves `sound`.
  2. Vérification `SPEC.md` + `kuhnel_190_verify.py` `[VÉRIFIÉ NUMÉRIQUEMENT]` : `190` paires (`98` non bornées + `92` bornées) + **`30` paires bornées supplémentaires** (`20` pour `q₃ = 11` sous `P.p = 5, P.α = 1` + `10` pour `q₃ = 13` sous `v₃ = 2`), et `0` survivant dans les Régimes 1–3.
- **Point de rupture (le « mur »)** :
  1. **Faille du DAG Cycle 25 détectée en revue Stage-1 (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : la liste de `190` paires de Cycle 25 omettait `20` paires bornées pour `q₃ = 11` (`q₄ ∈ [101..197]`, ex. `(11, 101, 103)` avec `1030095/510000 > 2`) et `10` paires bornées pour `q₃ = 13` (`q₄ ∈ [47..89]`, ex. `(13, 47, 53)` avec `2104895/1033344 > 2`), ainsi que `p ∈ {61, 509}` dans le filtre brut de Régime 3.
  2. **Coupe temporelle obligatoire `IMP-11`** : à `17:30Z` (~13 min après démarrage du sprint de 15 min), Bloc A venait de compiler ; démarrer Bloc B aurait violé la marge d'audit de ≥ 5 min.
- **Tentatives écartées** :
  - Formaliser la classification sur les seules `190` paires sans traiter `(11, 101..197)` et `(13, 47..89)` (écarté avant toute écriture Lean grâce à la revue Stage-1 + `kuhnel_190_verify.py`).
  - Lancer Bloc B avec < 5 min restantes avant fin de sprint (écarté selon `IMP-11`).
- **Action suivante proposée** : Au Sprint 02, **CONTINUER `strategy/Strategy/Proofs/OmegaSixBase.lean`** (sans modifier les `1 168` lignes déjà compilées de Bloc A) en ajoutant **Bloc B** basé sur les tables vérifiées de `proofs_or_notes/scripts/kuhnel_190_verify.py` (`220` paires + Régimes 1–3).
