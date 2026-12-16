# Théorème (Luca–Pomerance, 2010) — Sur le radical d'un nombre parfait

- **Date :** 2010
- **Auteurs :** Florian Luca ; Carl Pomerance
- **Volet :** Nombres parfaits (pairs et impairs) — pont vers la conjecture *abc*
- **Statut dans ce dépôt Lean :** Non formalisé

---

## Descriptif

Le **radical** (ou noyau sans facteur carré) d'un entier $N \ge 1$ est défini par $\operatorname{rad}(N) = \prod_{p \mid N} p$. Dans cet article, Florian Luca et Carl Pomerance étudient la taille minimale possible de $\operatorname{rad}(N)$ pour un nombre parfait $N$, ainsi que le comportement des solutions d'équations diophantiennes liées à $\sigma(N) = 2N$.

Ils montrent en particulier que le radical d'un nombre parfait impair $N$ est minoré de manière non triviale en fonction de $N$ (inconditionnellement $\operatorname{rad}(N) > 2 N^{1/3}$ pour tout nombre parfait impair $N$ assez grand, voire des bornes explicites reliées à la forme d'Euler $N = p^\alpha m^2$), et soulignent comment les contraintes sur $\operatorname{rad}(\cdot)$ — précisément l'objet central de la **conjecture *abc*** — restreignent fortement les factorisations admissibles de $\sigma(p^a) = \frac{p^{a+1}-1}{p-1}$.

**Exploitabilité stratégique (lien avec la barrière des *spoofs*) :**
- Contrairement aux arguments purement multiplicatifs sur $\tilde{\sigma}$ qui échouent face aux *spoofs* ([2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md)), la conjecture *abc* fait intervenir le **vrai radical** $\operatorname{rad}(abc)$ (produit des *vrais* facteurs premiers distincts). Sur un *spoof* comme celui de Descartes ($22021 = 19^2 \cdot 61$), le vrai radical chute par rapport au radical formel.
- Une version **effective** de la conjecture *abc* ([2026_OpenAI_Conjecture-abc-ERH-Lean4.md](2026_OpenAI_Conjecture-abc-ERH-Lean4.md)) constitue donc l'un des rares leviers théoriques susceptibles, combiné aux bornes sur $\operatorname{rad}(N)$, d'attaquer la barrière des *spoofs* pour `PerfectNumber.no_odd_perfect` — même si aucune déduction directe en une étape n'est connue à ce jour.

---

## Énoncé formel (LaTeX)

Soit $\operatorname{rad}(N) = \prod_{p \mid N} p$ le radical de $N$. Pour tout nombre parfait impair $N$ :

$$
N = p^\alpha m^2 \text{ (forme d'Euler)}
\quad \Longrightarrow \quad
\operatorname{rad}(N) = p \cdot \operatorname{rad}(m) \le \sqrt{p N},
$$

et Luca–Pomerance établissent une minoration structurelle non triviale sur la croissance du radical des nombres parfaits :

$$
\text{Pour tout nombre parfait impair } N \text{ assez grand :}\qquad
\operatorname{rad}(N) > 2\, N^{1/3}
\quad (\text{avec raffinements sous } abc).
$$

---

## Chaîne des preuves

- **Dépendances amont :** [1849_Euler_Forme-parfaits-impairs.md](1849_Euler_Forme-parfaits-impairs.md) (forme d'Euler), [2026_OpenAI_Conjecture-abc-ERH-Lean4.md](2026_OpenAI_Conjecture-abc-ERH-Lean4.md) (renforcements sous *abc*).
- **Résultats aval :** Travaux ultérieurs sur $\operatorname{rad}(N)$ et sur le contournement de la barrière des *spoofs* ([2022_Andersen-Nielsen_Factorisations-spoof-impaires.md](2022_Andersen-Nielsen_Factorisations-spoof-impaires.md)).

---

## Référence bibliographique

- Luca, F., & Pomerance, C. (2010). On the radical of a perfect number. *New York Journal of Mathematics*, 16, 23–30. URL : <https://nyjm.albany.edu/j/2010/16-3.html>
