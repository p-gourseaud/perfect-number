# Théorème (Luca–Pomerance, 2010) — Majoration du radical d'un nombre parfait

- **Date :** 2010 (renforcé en 2016 par Oleksiy Klurman)
- **Auteurs :** Florian Luca ; Carl Pomerance (et Oleksiy Klurman, 2016)
- **Volet :** Nombres parfaits (pairs et impairs) — majoration du radical $\operatorname{rad}(N)$
- **Statut dans ce dépôt Lean :** **Vraie majoration prouvée inconditionnellement** dans [LucaPomeranceUpper.lean](../strategy/Strategy/Proofs/LucaPomeranceUpper.lean) (`luca_pomerance_perfect_upper_bound` : $\operatorname{rad}(N)^{26} < 2^{26} N^{17}$, `luca_pomerance_odd_perfect_upper_bound` : $\operatorname{rad}(N)^{26} < N^{17}$, et **Klurman 2016** `klurman_odd_perfect_radical_bound` : $\operatorname{rad}(N)^{14} < N^9$, 0 `sorry`).
  > **⚠️ Erratum important (`IMP-08`) :** l'ancien énoncé `Assumptions.LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) dans [OddPerfect.lean](../assumptions/Assumptions/OddPerfect.lean) **inversait** le sens du théorème de Luca–Pomerance (2010) : une minoration $8 N < \operatorname{rad}(N)^3$ est en réalité un **problème ouvert majeur** (elle impliquerait $8 p^{\alpha - 3} < m$). La signature existante est conservée intacte par discipline d'intégrité (`AGENTS.md`), mais ne doit pas être confondue avec le théorème de 2010.

---

## Descriptif

Le **radical** (ou noyau sans facteur carré) d'un entier $N \ge 1$ est défini par $\operatorname{rad}(N) = \prod_{p \mid N} p$. Dans cet article, Florian Luca et Carl Pomerance démontrent une **majoration non triviale** de $\operatorname{rad}(N)$ pour tout nombre parfait $N$ : $\operatorname{rad}(N) < 2 N^{17/26}$ (l'exposant a ensuite été amélioré à $9/14$ par Oleksiy Klurman en 2016, puis renforcé à $N^{17/26}$ et $N^{9/14}$ sans le facteur $2$ dans le cas impair).

**Exploitabilité stratégique (lien avec la barrière des *spoofs*) :**
- Contrairement aux arguments purement multiplicatifs sur $\tilde{\sigma}$ qui échouent face aux *spoofs* ([2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md)), la preuve de Luca–Pomerance / Klurman exploite la **primalité réelle** du premier d'Euler $p$ dans le cas $\alpha = 1$ (la factorisation formelle du *spoof* de Descartes viole l'inégalité de Klurman et de Luca–Pomerance, fait certifié par `descartesSpoof_formal_violates_klurman_and_luca_pomerance` dans [LucaPomeranceUpper.lean](../strategy/Strategy/Proofs/LucaPomeranceUpper.lean)).
- Couplée à la **conjecture *abc* effective** ([2026_OpenAI_Conjecture-abc-ERH-Lean4.md](2026_OpenAI_Conjecture-abc-ERH-Lean4.md)), toute majoration forte de $\operatorname{rad}(N)$ (notamment $\operatorname{rad}(N)^{12} < 4 N^7$ dans la bande étroite de Dris, prouvée dans [DrisNarrowBandABC.lean](../strategy/Strategy/Proofs/DrisNarrowBandABC.lean)) fournit un levier puissant contre les régimes à grand premier d'Euler.

---

## Énoncé formel (LaTeX)

Soit $\operatorname{rad}(N) = \prod_{p \mid N} p$ le radical de $N$.

**Théorème de Luca–Pomerance (2010, Proposition 1) :** pour tout nombre parfait $N$ (pair ou impair) :
$$
\operatorname{rad}(N) < 2\, N^{17/26}
\qquad \Longleftrightarrow \qquad
\operatorname{rad}(N)^{26} < 2^{26}\, N^{17}.
$$

**Renforcement de Klurman (2016) :** pour tout nombre parfait $N$ :
$$
\operatorname{rad}(N)^{14} < 2^{14}\, N^9
\qquad \text{(et pour } N \text{ impair : } \operatorname{rad}(N)^{14} < N^9\text{)}.
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler), [2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md](2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md) ($P_1(N)^3 < 3N$), [1888_Sylvester_Facteurs-premiers-parfaits-impairs.md](1888_Sylvester_Facteurs-premiers-parfaits-impairs.md) ($\omega(N) \ge 5$).
- **Résultats aval :** [LucaPomeranceUpper.lean](../strategy/Strategy/Proofs/LucaPomeranceUpper.lean) (Klurman 2016 + Luca–Pomerance 2010 prouvés en Lean), [DrisNarrowBandABC.lean](../strategy/Strategy/Proofs/DrisNarrowBandABC.lean) ($\operatorname{rad}(N)^{12} < 4 N^7$ et finitude effective sous *abc* du régime $m < p$).

---

## Références bibliographiques

1. Luca, F., & Pomerance, C. (2010). On the radical of a perfect number. *New York Journal of Mathematics*, 16, 23–30. URL : <https://nyjm.albany.edu/j/2010/16-3.html>
2. Klurman, O. (2016). Radical of perfect numbers and perfect numbers among polynomial values. *International Journal of Number Theory*, 12(3), 585–591. DOI : <https://doi.org/10.1142/S1793042116500366>
