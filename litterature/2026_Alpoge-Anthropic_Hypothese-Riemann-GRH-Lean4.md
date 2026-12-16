# Avancée IA + Lean 4 (Alpöge / Anthropic, nov. 2026) — Vérification formelle en Lean 4 de RH et GRH

- **Date :** Novembre 2026 (communiqué conjoint Lean FRO & Mathlib Initiative du 21 novembre 2026)
- **Auteurs :** Levent Alpöge (Anthropic), avec assistance du modèle Claude
- **Volet :** Théorie analytique des nombres (RH / GRH) — outil potentiel pour les nombres parfaits pairs et impairs
- **Statut de validation :** **Vérifié par le noyau Lean 4** (confirmé officiellement par Lean FRO & Mathlib Initiative : compilation propre, 0 `sorry`, axiomes standards uniquement) ; **extraction de la compréhension humaine en cours** (« *proof indigestion* », Terence Tao, déc. 2026)

---

## Descriptif

En novembre 2026, le mathématicien Levent Alpöge (Anthropic), en collaboration avec le modèle **Claude**, a publié une formalisation massive en Lean 4 (~17 millions de lignes réparties sur plusieurs milliers de fichiers) établissant l'**Hypothèse de Riemann (RH)** et l'**Hypothèse de Riemann Généralisée (GRH)** pour les fonctions $L$ de Dirichlet.

Le 21 novembre 2026, la **Lean Focused Research Organization (Lean FRO)** et la **Mathlib Initiative** ont confirmé que des vérifications indépendantes avaient recompilé l'archive intégrale sans aucun `sorry` et uniquement à partir des axiomes standards de Lean (`propext`, `Classical.choice`, `Quot.sound`). Toutefois, comme l'a souligné Terence Tao en décembre 2026, la communauté travaille encore à extraire une démonstration humainement lisible et à auditer l'ensemble des définitions intermédiaires.

**Exploitabilité pour notre projet :**
- **Ce que GRH apporte** :
  - Des **bornes effectives** sur le plus petit nombre premier dans une progression arithmétique $p \equiv a \pmod q$ ($p \ll (\varphi(q) \log q)^2$), utiles pour contraindre les facteurs premiers des polynômes cyclotomiques $\Phi_d(q)$ divisant $\sigma(q^{2e})$ dans le volet impair (`OddPerfect.lean`).
  - La validité du **théorème d'Artin sur les racines primitives** (Hooley, 1967), qui contrôle la distribution des ordres multiplicatifs de $2 \pmod q$ (et donc les diviseurs premiers des nombres de Mersenne $2^p - 1$).
- **Ce que GRH ne résout pas seul** : ni RH ni GRH n'impliquent directement `no_odd_perfect` ni `infinite_even_perfect` (la suite $2^p - 1$ reste trop lacunaire pour les méthodes de fonctions $L$).

---

## Énoncé formel (LaTeX)

Pour tout caractère de Dirichlet $\chi \pmod q$ et tout zéro non trivial $\rho \in \mathbb{C}$ de la fonction $L$ de Dirichlet $L(s, \chi)$ (avec $0 < \operatorname{Re}(\rho) < 1$) :

$$
L(\rho, \chi) = 0 \quad \Longrightarrow \quad \operatorname{Re}(\rho) = \frac{1}{2}.
$$

En particulier, pour le caractère trivial ($\zeta(s)$), tous les zéros non triviaux de la fonction zêta de Riemann vérifient $\operatorname{Re}(\rho) = \frac{1}{2}$.

---

## Chaîne des preuves

- **Dépendances amont :** Théorie analytique des fonctions $L$ de Dirichlet ; formalisation Lean 4 / Mathlib.
- **Résultats aval :** Bornes effectives sur les facteurs cyclotomiques de $\sigma(p^a)$ ([1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md)) et distribution des ordres de $2 \pmod q$ ([1983_Wagstaff_Heuristique-premiers-Mersenne.md](1983_Wagstaff_Heuristique-premiers-Mersenne.md)).

---

## Référence bibliographique

- Lean FRO & Mathlib Initiative (2026, 21 novembre). *Lean Verification of the Riemann Hypothesis* (rapport de vérification de la preuve Lean 4 de Levent Alpöge / Anthropic). URL : <https://lean-fro.org/blog/2026/11/21/lean-verification-of-the-riemann-hypothesis/>
