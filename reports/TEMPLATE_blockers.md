# Rapport de blocages — Sprint XX (Cycle NN)

- **Horodatage** : `<ISO-8601>`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim.

---

## Blocage 1 — `<ID backlog : Nom du sous-problème>`

- **Sous-problème visé** : *(énoncé mathématique / Lean précis, statut `[CONJECTURE / NON PROUVÉ]` ou `[BLOQUÉ LEAN]`)*
- **Compteur de stagnation** : `sprints_bloques = <1 ou 2>`
- **Chaîne déductive atteinte** :
  1. Étape 1 (`[PROUVÉ LEAN]` / `[ESQUISSE COMPLÈTE]`)
  2. ...
  3. Étape $k$ validée
- **Point de rupture (le « mur »)** : *(inégalité insuffisante, congruence manquante, `goals` Lean exacts, `maxHeartbeats` / `maxRecDepth`, ou hypothèse manquante)*
- **Tentatives écartées** : *(ce qui a été testé, pourquoi cela échoue, contre-exemple exact de `computational-prober` ou borne défaillante si applicable)*
- **Action suivante proposée** : *(changer d'angle / affaiblir l'énoncé / sonder numériquement / réallouer l'essaim vers `<ID>`)*
