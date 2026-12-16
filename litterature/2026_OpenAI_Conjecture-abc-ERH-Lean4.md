# Avancée IA + Lean 4 (OpenAI, déc. 2026) — Conjecture *abc* effective, ERH et Schanuel sur `openai/math`

- **Date :** 12 décembre 2026
- **Auteurs :** OpenAI (modèle interne non publié ; dépôt `openai/math`)
- **Volet :** Géométrie diophantienne et théorie analytique des nombres (*abc*, ERH, Schanuel) — levier majeur potentiel pour les nombres parfaits
- **Statut de validation :** **Compilation Lean 4 vérifiée indépendamment** (Andrew Sutherland, MIT — 0 `sorry`, axiomes standards uniquement sur les modules *abc* et ERH) ; **⚠️ Relecture humaine et audit de correspondance des définitions formelles encore en cours au 16 décembre 2026**

---

## Descriptif

Le 12 décembre 2026, OpenAI a publié sur son dépôt GitHub public `openai/math` un ensemble de **12 preprints** accompagnés de plus de **4,5 millions de lignes de code Lean 4**, reposant sur un cadre unifié appelé *Arithmetic Tensor Geometry* et revendiquant des démonstrations complètes pour plusieurs conjectures majeures :
- la **conjecture *abc*** (sur $\mathbb{Z}$ et les corps de nombres, avec **bornes effectives explicites** — manuscrit de 82 pages + formalisation Lean 4) ;
- l'**Hypothèse de Riemann Étendue (ERH)** pour les fonctions zêta de Dedekind ;
- la **conjecture de Schanuel** (et des cibles associées comme Vojta, Mumford–Tate, Leopoldt).

**Audit de validité (état au 16 décembre 2026) :**
- **Ce qui est confirmé :** le mathématicien Andrew Sutherland (MIT) a recompilé et audité indépendamment (en sandbox isolé) les modules Lean 4 pour *abc* et ERH : ils compilent sans `sorry` et ne dépendent que des axiomes standards de Lean.
- **Prudence indispensable :** comme le rappellent les experts en vérification formelle, le noyau Lean garantit la cohérence logique interne, mais **pas encore** que les définitions encodées dans le code Lean correspondent sans subtil décalage aux énoncés mathématiques usuels ni que le texte PDF coïncide fidèlement avec le code. **Tant que l'audit humain complet des énoncés n'est pas clos, ce résultat doit être traité avec rigueur comme un preprint vérifié en Lean en cours d'évaluation par les pairs.**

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
