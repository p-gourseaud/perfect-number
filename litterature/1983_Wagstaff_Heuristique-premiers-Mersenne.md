# Fiche 08 (Conjecture) — Heuristique de Lenstra–Pomerance–Wagstaff sur les nombres premiers de Mersenne

- **Date :** 1983
- **Auteur :** Samuel S. Wagstaff, Jr. (modèle heuristique dit de Lenstra–Pomerance–Wagstaff)
- **Volet :** Nombres parfaits pairs (nombres premiers de Mersenne)
- **Nature :** Conjecture heuristique (**non démontrée**, à ne pas confondre avec un théorème)
- **Statut dans ce dépôt Lean :** Conjecture ouverte (`PerfectNumber.infinite_even_perfect`)

---

## Descriptif

Bien qu'il ne s'agisse **pas d'un théorème démontré** mais d'une **conjecture heuristique** fondée sur le théorème de Mertens et les propriétés prouvées des diviseurs de $M_p = 2^p - 1$ (tout diviseur premier $q$ de $2^p - 1$ vérifie $q \equiv 1 \pmod{2p}$ et $q \equiv \pm 1 \pmod 8$), l'article de Wagstaff (1983) — prolongé par le modèle de Lenstra–Pomerance–Wagstaff — constitue la référence scientifique standard sur la fréquence attendue des nombres premiers de Mersenne (et donc, par Euclide–Euler [1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md), des nombres parfaits pairs).

Le modèle prédit que le nombre d'exposants premiers $p \le x$ tels que $2^p - 1$ est premier croît comme $\frac{e^\gamma}{\ln 2} \ln x$, ce qui implique qu'il devrait exister **une infinité de nombres parfaits pairs**, avec en moyenne $e^\gamma \approx 1{,}78$ nouveaux nombres premiers de Mersenne par intervalle dyadique $[x, 2x]$ d'exposants.

**Exploitabilité :** Fournit une prédiction remarquablement cohérente avec les 52 nombres premiers de Mersenne découverts, mais reste entièrement heuristique : aucune méthode de crible actuelle ne permet de démontrer l'infinité de nombres premiers dans une suite aussi lacunaire que $(2^p - 1)$.

---

## Énoncé formel (LaTeX)

$$
\text{Conjecture (Lenstra–Pomerance–Wagstaff) :}\qquad
\#\bigl\{\, p \le x \;\big|\; p \in \mathbb{P} \;\land\; (2^p - 1) \in \mathbb{P} \,\bigr\}
\;\sim\;
\frac{e^{\gamma}}{\ln 2}\,\ln x
\qquad (x \to +\infty),
$$

où $\gamma \approx 0{,}57721\dots$ est la constante d'Euler–Mascheroni. Par [1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md), cela équivaut pour le comptage des nombres parfaits pairs $P_{\text{pair}}(X) \le X$ à :

$$
P_{\text{pair}}(X) \;\sim\; \frac{e^{\gamma}}{\ln 2}\,\ln\ln X.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euclide-Euler_Caracterisation-parfaits-pairs.md](1849_Euclide-Euler_Caracterisation-parfaits-pairs.md) (Euclide–Euler) ; contraintes $q \equiv 1 \pmod{2p}$ et $q \equiv \pm 1 \pmod 8$ sur les diviseurs de $2^p - 1$ ; théorème de Mertens.
- **Résultats aval :** Cadre théorique de référence pour la conjecture `PerfectNumber.infinite_even_perfect`.

---

## Référence bibliographique

- Wagstaff, S. S., Jr. (1983). Divisors of Mersenne numbers. *Mathematics of Computation*, 40(161), 385–397. DOI : <https://doi.org/10.1090/S0025-5718-1983-0679454-X>
