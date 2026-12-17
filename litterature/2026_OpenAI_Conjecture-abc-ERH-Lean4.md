# Avancée IA + Lean 4 (OpenAI, déc. 2026) — Conjecture *abc* effective, ERH et Schanuel sur `openai/math`

- **Date :** 12 décembre 2026
- **Auteurs :** OpenAI (modèle interne non publié ; dépôt `openai/math`)
- **Volet :** Géométrie diophantienne et théorie analytique des nombres (*abc*, ERH, Schanuel) — levier majeur potentiel pour les nombres parfaits
- **Statut de validation :** **Compilation Lean 4 vérifiée multi-noyaux** (Andrew Sutherland, MIT & Michael Rubinstein, Waterloo — `leanchecker`, `lean4lean`, `con-leche`, `con-ron`, `nanoda` : 0 erreur, 0 `sorry`, axiomes standards uniquement sur **Family 383** *abc* et **Family 384** ERH) ; **⚠️ Relecture humaine et audit sémantique de correspondance des définitions formelles (*specification gap*) encore en cours au 17 décembre 2026**

---

## Descriptif

Le 12 décembre 2026, OpenAI a publié sur son dépôt GitHub public `openai/math` un ensemble de **12 preprints** accompagnés de plus de **4,5 millions de lignes de code Lean 4**, reposant sur un cadre unifié appelé *Arithmetic Tensor Geometry* et revendiquant des démonstrations complètes pour plusieurs conjectures majeures :
- la **conjecture *abc*** (sur $\mathbb{Z}$ et les corps de nombres, avec **bornes effectives explicites** — manuscrit de 82 pages + formalisation Lean 4) ;
- l'**Hypothèse de Riemann Étendue (ERH)** pour les fonctions zêta de Dedekind ;
- la **conjecture de Schanuel** (et des cibles associées comme Vojta, Mumford–Tate, Leopoldt).

**Audit de validité détaillé (état au 17 décembre 2026) :**
- **Ce qui est vérifié mécaniquement :**
  - **ERH (`Family 384`, 1 081 modules / 199 784 lignes Lean 4)** — fonctions zêta de Dedekind, caractères de Dirichlet généralisés, fonctions $L$ de Hecke/Artin : recompilé en sandbox isolé par Andrew Sutherland (MIT) et Michael Rubinstein (Waterloo) et validé à l'unanimité par **5 vérificateurs indépendants** (`leanchecker`, `lean4lean`, `con-leche`, `con-ron`, `nanoda`), zéro `sorry`, axiomes strictement `[propext, Classical.choice, Quot.sound]`.
  - **Conjecture *abc* et variantes fortes (`Family 383`, 1 189 modules / 248 201 lignes Lean 4)** — couvre `ClassicalABC`, **`EffectiveABC`** (constante explicite de type tour d'exponentielles $\operatorname{tow}_6(\varepsilon)$), **`SharpHigherABC`** (bornes de hauteur renforcées / *abc* multi-termes de type Vojta) et **`MinimalFourTermException`** : validé par le noyau Lean (après ajustement d'alignement d'instances sur `MinimalFourTermException`), zéro `sorry`, axiomes standards uniquement.
  - *(Pour comparaison : l'annonce parallèle de Levent Alpöge / Anthropic du 7 décembre 2026 visant *abc* sur corps de nombres, Szpiro et Vojta en 41 fichiers contenait initialement des `sorry`, contrairement à sa preuve RH/GRH de novembre 2026 vérifiée par Lean FRO.)*
- **Prudence indispensable (*specification gap*) :** le noyau Lean garantit la cohérence logique interne vis-à-vis des définitions écrites dans `openai/math`, mais **pas encore** que ces définitions coïncident sans décalage subtil avec les énoncés mathématiques classiques (d'autant que 3 autres articles du lot initial de >700 papiers ont dû être rétractés suite à une erreur de signe). **Usage recommandé dans ce dépôt :** exposer ERH ou des variantes fortes d'*abc* (`SharpHigherABC` / *n*-termes) uniquement comme **propositions/typeclasses explicites** (`abbrev ...Stmt` / `class Assume... : Prop`), jamais comme `axiom` global.
- **Point technique Mathlib `v4.37.0` pour ERH :** dans `Mathlib.NumberTheory.NumberField.DedekindZeta`, `NumberField.dedekindZeta K s` vaut `0` par valeur par défaut pour `Re(s) ≤ 1` (pas encore de prolongement méromorphe dans la bande critique). Contrairement à `GRH` (qui utilise `DirichletCharacter.LFunction`, déjà prolongée dans Mathlib), formaliser ERH dans `Assumptions` demande soit de passer par ses **conséquences effectives** (Chebotarev effectif / plus petit premier décomposé dans un corps cyclotomique $\mathbb{Q}(\zeta_d)$), soit d'introduire un témoin explicite de prolongement analytique.

**Exploitabilité pour notre projet :**
- **Volet impair (`PerfectNumber.no_odd_perfect`)** : une version **effective** de la conjecture *abc* est l'outil le plus prometteur de toute la littérature récente pour attaquer les équations exponentielles issues de $\sigma(p^a) = \frac{p^{a+1}-1}{p-1}$ et pour **briser la barrière des *spoofs*** ([2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md)), car *abc* fait intervenir le **vrai radical** $\operatorname{rad}(abc)$ (cf. [2010_Luca-Pomerance_Radical-nombres-parfaits.md](2010_Luca-Pomerance_Radical-nombres-parfaits.md)). Elle ne prouve toutefois **pas** `no_odd_perfect` de manière immédiate : un pont théorique nouveau reste nécessaire.
- **Volet pair (`PerfectNumber.infinite_even_perfect`)** : via [1988_Silverman_Wieferich-et-conjecture-abc.md](1988_Silverman_Wieferich-et-conjecture-abc.md), *abc* rendrait inconditionnelle l'infinité des nombres premiers non-Wieferich en base $2$ et contrôlerait la partie sans carré des nombres de Mersenne $2^p - 1$, mais **ne suffit pas** à prouver qu'une infinité de $2^p - 1$ sont premiers.

---

## Énoncé formel (LaTeX)

**Conjecture *abc* (forme standard sur $\mathbb{Z}$) :**

$$
\forall \varepsilon > 0,\quad \exists K_\varepsilon > 0,\quad
\forall a, b, c \in \mathbb{N}^*,\quad
\Bigl(a + b = c \;\land\; \gcd(a, b) = 1\Bigr)
\;\Longrightarrow\;
c < K_\varepsilon \cdot \operatorname{rad}(abc)^{\,1 + \varepsilon},
$$

où $\operatorname{rad}(n) = \prod_{p \mid n} p$ désigne le radical de $n$. Le preprint d'OpenAI revendique en outre une **version effective** (avec constante $K_\varepsilon$ explicite) et son extension aux corps de nombres, ainsi que l'ERH pour les fonctions zêta de Dedekind.

---

## Chaîne des preuves

- **Dépendances amont :** Cadre *Arithmetic Tensor Geometry* ; formalisation Lean 4 (`openai/math`).
- **Résultats aval :** [1988_Silverman_Wieferich-et-conjecture-abc.md](1988_Silverman_Wieferich-et-conjecture-abc.md) (premiers non-Wieferich et nombres de Mersenne), [2010_Luca-Pomerance_Radical-nombres-parfaits.md](2010_Luca-Pomerance_Radical-nombres-parfaits.md) (radical des nombres parfaits), piste d'attaque contre [2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md).

---

## Référence bibliographique

- OpenAI (2026, 12 décembre). *OpenAI Math Research Repository* (12 preprints et formalisations Lean 4 : conjecture *abc*, ERH, conjecture de Schanuel). Dépôt GitHub : <https://github.com/openai/math>
