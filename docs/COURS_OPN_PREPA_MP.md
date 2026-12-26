# Cours sur les nombres parfaits impairs (OPN)

> **Niveau :** Math Sup / Math Spé (prépa MP / MP\*)  
> **Prérequis :** arithmétique de $\mathbb{Z}$ (Gauss, Bézout, théorème chinois, petit théorème de Fermat, valuations $p$-adiques), polynômes (polynômes cyclotomiques $\Phi_d$), suites et séries élémentaires.

---

## Table des matières

1. [Fondations : fonction $\sigma$, abondance $I$ et cas pair (Euclide–Euler)](#1-fondations--fonction-sigma-abondance-i-et-cas-pair-euclideeuler)
2. [Le théorème d'Euler (1747) et la paramétrisation canonique](#2-le-théorème-deuler-1747-et-la-paramétrisation-canonique)
3. [Théorèmes classiques : abondance, congruences, cyclotomie et Steuerwald](#3-théorèmes-classiques--abondance-congruences-cyclotomie-et-steuerwald)
4. [Théorèmes majeurs : finitude, grands facteurs premiers et radical](#4-théorèmes-majeurs--finitude-grands-facteurs-premiers-et-radical)
5. [Difficultés particulières : pourquoi le problème résiste-t-il encore ?](#5-difficultés-particulières--pourquoi-le-problème-résiste-t-il-encore-)
6. [Exercices d'entraînement (niveau MP / MP\*) et corrigés synthétiques](#6-exercices-dentraînement-niveau-mp--mp-et-corrigés-synthétiques)
7. [Correspondance avec la formalisation Lean 4 de ce dépôt](#7-correspondance-avec-la-formalisation-lean-4-de-ce-dépôt)

---

### Notations utilisées dans tout le cours

| Notation | Définition |
| :--- | :--- |
| $\sigma(n)$ | Somme des diviseurs positifs de $n$ : $\sigma(n) = \sum_{d \mid n} d$ |
| $I(n)$ | Indice d'abondance de $n$ : $I(n) = \dfrac{\sigma(n)}{n} = \sum_{d \mid n} \dfrac{1}{d}$ |
| $v_p(n)$ | Valuation $p$-adique de $n$ (exposant du premier $p$ dans $n$) |
| $p^a \mid\mid n$ | $p^a$ divise exactement $n$, c'est-à-dire $v_p(n) = a$ |
| $\omega(n)$ | Nombre de facteurs premiers **distincts** de $n$ |
| $\Omega(n)$ | Nombre de facteurs premiers de $n$ comptés **avec multiplicité** : $\Omega(n) = \sum_{p \mid n} v_p(n)$ |
| $\operatorname{rad}(n)$ | Radical de $n$ : $\operatorname{rad}(n) = \prod_{p \mid n} p$ |
| $\varphi(n)$ | Indicatrice d'Euler de $n$ |
| $P_k(n)$ | $k$-ième plus grand facteur premier de $n$ ($P_1(n) > P_2(n) > \dots$) |
| $\Phi_d(X)$ | $d$-ième polynôme cyclotomique : $\Phi_d(X) = \prod_{\substack{1 \le j \le d \\ \gcd(j,d)=1}} \left(X - e^{2i\pi j/d}\right) \in \mathbb{Z}[X]$ |

---

## 1. Fondations : fonction $\sigma$, abondance $I$ et cas pair (Euclide–Euler)

### 1.1 Définitions

Un entier $n \in \mathbb{N}^*$ est dit :
- **parfait** s'il est égal à la somme de ses diviseurs stricts, c'est-à-dire
  $$\sigma(n) = 2n \iff I(n) = 2 \iff \sum_{d \mid n} \frac{1}{d} = 2 ;$$
- **déficient** si $I(n) < 2$, et **abondant** si $I(n) > 2$.

Un **nombre parfait impair** — **OPN** (*Odd Perfect Number*) — est un entier impair et parfait.

Les premiers nombres parfaits connus sont tous pairs : $6, 28, 496, 8128, 33\,550\,336, \dots$ (52 connus à ce jour).

> **Conjecture (ouverte depuis l'Antiquité).** Il n'existe aucun nombre parfait impair.

### 1.2 Propriétés fondamentales de $\sigma$ et $I$

#### Proposition 1.1 (Multiplicativité)
Si $a, b \in \mathbb{N}^*$ vérifient $\gcd(a, b) = 1$, alors
$$\sigma(ab) = \sigma(a)\sigma(b) \qquad \text{et} \qquad I(ab) = I(a)I(b).$$

*Démonstration.* L'application $(u, v) \mapsto uv$ est une bijection de $\mathcal{D}(a) \times \mathcal{D}(b)$ sur $\mathcal{D}(ab)$ (où $\mathcal{D}(k)$ désigne l'ensemble des diviseurs positifs de $k$). En effet, si $d \mid ab$, on pose $u = \gcd(d, a)$ et $v = \gcd(d, b)$ : comme $\gcd(a, b) = 1$, on a $d = uv$, et cette décomposition est unique. Par conséquent :
$$\sigma(ab) = \sum_{d \mid ab} d = \sum_{u \mid a} \sum_{v \mid b} uv = \left(\sum_{u \mid a} u\right)\left(\sum_{v \mid b} v\right) = \sigma(a)\sigma(b).$$
En divisant par $ab$, on obtient $I(ab) = I(a)I(b)$. $\blacksquare$

#### Proposition 1.2 (Sur les puissances de nombres premiers)
Pour tout nombre premier $p$ et tout entier $a \ge 1$ :
$$\sigma(p^a) = \sum_{j=0}^a p^j = \frac{p^{a+1} - 1}{p - 1}, \qquad I(p^a) = \frac{p^{a+1} - 1}{p^a(p - 1)} = \frac{p}{p - 1}\left(1 - \frac{1}{p^{a+1}}\right).$$
En particulier :
1. $\gcd(p, \sigma(p^a)) = 1$ (puisque $\sigma(p^a) \equiv 1 \pmod p$) ;
2. $a \mapsto I(p^a)$ est **strictement croissante** ;
3. on dispose de l'encadrement clé :
   $$1 + \frac{1}{p} \le I(p^a) < \frac{p}{p - 1}.$$

#### Proposition 1.3 (Monotonie pour la divisibilité et inégalité sur le radical)
1. Si $d \mid n$ et $d < n$, alors **$I(d) < I(n)$**.
   *Conséquence :* aucun diviseur strict d'un nombre parfait ne peut être parfait ou abondant ($I(d) < 2$), et aucun multiple strict d'un nombre abondant ($I(d) \ge 2$) ne peut être parfait.
2. Pour tout nombre parfait $n$ (pair ou impair) :
   $$2 < \prod_{p \mid n} \frac{p}{p - 1} = \frac{\operatorname{rad}(n)}{\varphi(\operatorname{rad}(n))}, \qquad \text{soit} \qquad 2\,\varphi(\operatorname{rad}(n)) < \operatorname{rad}(n).$$

*Démonstration.*
1. Si $d \mid n$ avec $d < n$, alors $\mathcal{D}(d) \subsetneq \mathcal{D}(n)$ (car $n \in \mathcal{D}(n) \setminus \mathcal{D}(d)$), d'où $I(d) = \sum_{k \mid d} \frac{1}{k} < \sum_{k \mid n} \frac{1}{k} = I(n)$.
2. Par multiplicativité et Proposition 1.2 : $2 = I(n) = \prod_{p \mid n} I(p^{v_p(n)}) < \prod_{p \mid n} \frac{p}{p-1}$. Or $\varphi(\operatorname{rad}(n)) = \prod_{p \mid n} (p - 1)$. $\blacksquare$

### 1.3 Rappel : le cas pair (théorème d'Euclide–Euler)

#### Théorème 1.4 (Euclide ~300 av. J.-C. ; Euler 1747)
Un entier pair $n \ge 2$ est parfait si et seulement s'il existe un entier $r \ge 2$ tel que $M_r = 2^r - 1$ soit premier (nombre premier de Mersenne) et
$$n = 2^{r-1}(2^r - 1).$$
*(En particulier, $r$ est lui-même nécessairement premier.)*

*Démonstration.*
- ($\Leftarrow$) Si $M_r = 2^r - 1$ est premier, il est impair, donc $\gcd(2^{r-1}, M_r) = 1$, et :
  $$\sigma(n) = \sigma(2^{r-1})\sigma(M_r) = (2^r - 1)(M_r + 1) = (2^r - 1) \cdot 2^r = 2n.$$
- ($\Rightarrow$) Écrivons un nombre parfait pair sous la forme $n = 2^{r-1} m$ avec $r \ge 2$ et $m$ impair. Par multiplicativité :
  $$(2^r - 1)\sigma(m) = \sigma(2^{r-1})\sigma(m) = \sigma(n) = 2n = 2^r m.$$
  Comme $\gcd(2^r - 1, 2^r) = 1$, le lemme de Gauss impose $(2^r - 1) \mid m$ : posons $m = (2^r - 1) d$ avec $d \in \mathbb{N}^*$. On obtient :
  $$\sigma(m) = 2^r d = (2^r - 1)d + d = m + d.$$
  Or $r \ge 2 \implies 2^r - 1 \ge 3 > 1 \implies d < m$. Ainsi $m$ et $d$ sont deux diviseurs positifs **distincts** de $m$ dont la somme vaut déjà $\sigma(m)$ : $m$ n'a aucun autre diviseur ! Nécessairement $d = 1$ (car $1 \mid m$) et $m = 2^r - 1$ n'a que $1$ et lui-même comme diviseurs, donc $m$ est premier. Enfin, si $r = ab$ avec $a, b \ge 2$, alors $(2^a - 1) \mid (2^{ab} - 1)$ avec $1 < 2^a - 1 < 2^r - 1$, donc $r$ doit être premier. $\blacksquare$

> **Pourquoi le cas impair est-il radicalement différent ?**  
> Dans le cas pair, la puissance de $2$ isole immédiatement le facteur $2$ de $\sigma(n) = 2n$ et force $m$ à n'avoir que deux diviseurs. Pour un OPN, $2 \nmid n$ : l'unique facteur $2$ de $\sigma(n) = 2n$ doit provenir d'un seul premier impair, sans jamais réduire la partie restante à un nombre premier.

---

## 2. Le théorème d'Euler (1747) et la paramétrisation canonique

### 2.1 Forme d'Euler

#### Théorème 2.1 (Euler, 1747, publié en 1849)
Si $n$ est un nombre parfait impair, il existe un unique nombre premier $p$ (appelé **premier spécial** ou **premier d'Euler**), un entier $\alpha \ge 1$ et un entier impair $m \ge 1$ tels que :
$$n = p^\alpha m^2, \qquad \gcd(p, m) = 1, \qquad p \equiv 1 \pmod 4, \qquad \alpha \equiv 1 \pmod 4.$$

*Démonstration.* Écrivons $n = \prod_{i=1}^k p_i^{a_i}$ avec $p_i$ premiers impairs distincts et $a_i \ge 1$. Alors
$$2n = \sigma(n) = \prod_{i=1}^k \sigma(p_i^{a_i}).$$
Comme $n$ est impair, $v_2(2n) = 1$. Par additivité de la valuation $2$-adique, exactement **un** facteur $\sigma(p_i^{a_i})$ vérifie $v_2(\sigma(p_i^{a_i})) = 1$ (soit $\sigma(p_i^{a_i}) \equiv 2 \pmod 4$), et tous les autres sont impairs ($v_2 = 0$). Notons $p$ ce premier exceptionnel et $\alpha$ son exposant.

1. **Pour tout autre premier $q \mid n$ d'exposant $b$ :** comme $q$ est impair,
   $$\sigma(q^b) = \sum_{j=0}^b q^j \equiv \sum_{j=0}^b 1 = b + 1 \pmod 2.$$
   Puisque $\sigma(q^b)$ est impair, $b + 1$ est impair, donc **$b$ est pair**. La partie de $n$ copremière à $p$ est donc un carré $m^2$.

2. **Pour le premier spécial $p$ :** on doit avoir $\sigma(p^\alpha) \equiv 2 \pmod 4$.
   - Si $p \equiv 3 \equiv -1 \pmod 4$, alors
     $$\sigma(p^\alpha) = \sum_{j=0}^\alpha p^j \equiv \sum_{j=0}^\alpha (-1)^j \equiv \begin{cases} 1 \pmod 4 & \text{si } \alpha \text{ est pair,} \\ 0 \pmod 4 & \text{si } \alpha \text{ est impair.} \end{cases}$$
     Jamais congru à $2 \pmod 4$ : impossible.
   - Donc nécessairement **$p \equiv 1 \pmod 4$**. Alors
     $$\sigma(p^\alpha) = \sum_{j=0}^\alpha p^j \equiv \sum_{j=0}^\alpha 1 = \alpha + 1 \pmod 4.$$
     La condition $\sigma(p^\alpha) \equiv 2 \pmod 4$ équivaut alors à **$\alpha \equiv 1 \pmod 4$**. $\blacksquare$

### 2.2 Corollaires immédiats et paramétrisation canonique $(p, \alpha, s, u, v)$

À partir de $n = p^\alpha m^2$, l'équation $\sigma(n) = 2n$ se réécrit :
$$\frac{\sigma(p^\alpha)}{2} \cdot \sigma(m^2) = p^\alpha m^2.$$

#### Proposition 2.2 (Paramétrisation canonique et fenêtre de Dris)
Pour tout OPN $n = p^\alpha m^2$ :
1. **Congruence mod 4 :** $n \equiv 1 \pmod 4$.
2. **Indice $d$ :** comme $\gcd\left(p^\alpha, \frac{\sigma(p^\alpha)}{2}\right) = 1$, il existe un entier impair $d \ge 1$ (l'**indice** ou *component*) tel que :
   $$\sigma(m^2) = d \, p^\alpha \qquad \text{et} \qquad m^2 = d \, \frac{\sigma(p^\alpha)}{2}.$$
   De plus, $\alpha$ étant impair, $(p + 1) \mid \sigma(p^\alpha)$, donc **$\dfrac{p+1}{2} \mid m^2$**.
3. **Paramétrisation $(p, \alpha, s, u, v)$ :** en décomposant $d = s u^2$ où $s \ge 1$ est sans facteur carré et $u \ge 1$, on a $s u \mid m$. En posant $v = \dfrac{m}{s u} \in \mathbb{N}^*$, on obtient :
   $$m = s u v, \qquad d = s u^2, \qquad \frac{\sigma(p^\alpha)}{2} = s v^2, \qquad \sigma(m^2) = p^\alpha s u^2.$$
4. **Bornes d'abondance :** $I(p^\alpha) < \dfrac{p}{p-1} \le \dfrac{5}{4}$ (car $p \ge 5$) et **$I(m^2) = \dfrac{2}{I(p^\alpha)} > \dfrac{8}{5}$** ; en particulier $m > 1$ (un OPN n'est jamais une puissance de premier, ni un carré).
5. **Cas critique $\alpha = 1$ ($n = p m^2$) :**
   - $m$ détermine **uniquement** le premier spécial par la formule :
     $$p = \frac{\sigma(m^2)}{2m^2 - \sigma(m^2)} = \frac{I(m^2)}{2 - I(m^2)} ;$$
   - comme $\frac{p+1}{2} = s v^2$, on a $p = 2 s v^2 - 1$, et la comparaison entre $m$ et $p$ vérifie l'équivalence (**fenêtre de Dris**) :
     $$m < p \iff u < 2v.$$

*Démonstration des points 3 et 5.*
- **Point 3 :** puisque $s u^2 = d \mid m^2$, pour tout premier $q$ on a $v_q(s) + 2 v_q(u) \le 2 v_q(m)$. Si $v_q(s) = 0$, alors $v_q(u) \le v_q(m)$. Si $v_q(s) = 1$, comme $2 v_q(m)$ est pair, l'inégalité stricte $2 v_q(u) + 1 \le 2 v_q(m)$ impose $2 v_q(u) + 2 \le 2 v_q(m)$, soit $1 + v_q(u) \le v_q(m)$. Dans les deux cas $v_q(su) \le v_q(m)$, donc $su \mid m$. En posant $v = m/(su)$, on obtient $m^2 = (su^2)(sv^2) = d (sv^2)$, d'où $\sigma(p^\alpha)/2 = sv^2$.
- **Point 5 :** $(p+1)\sigma(m^2) = 2pm^2 \iff p(2m^2 - \sigma(m^2)) = \sigma(m^2)$. Pour la fenêtre de Dris, on a $p - m = (2sv^2 - 1) - suv = sv(2v - u) - 1$. Si $u \ge 2v$, $p - m \le -1 < 0$. Si $u \le 2v - 1$, alors $p - m \ge sv - 1$ ; or $sv^2 = (p+1)/2 \ge 3$ (car $p \ge 5$), donc $sv \ge 2$, d'où $p - m \ge 1 > 0$. $\blacksquare$

---

## 3. Théorèmes classiques : abondance, congruences, cyclotomie et Steuerwald

### 3.1 Méthode de l'abondance : Sylvester (1888), Servais (1887) et Grün (1952)

#### Théorème 3.1 (Sylvester, 1888)
Pour tout OPN $n$ :
1. **$105 \nmid n$** (aucun OPN n'est divisible simultanément par $3$, $5$ et $7$).
2. Si $3 \nmid n$, alors **$\omega(n) \ge 7$**.
3. Dans tous les cas, **$\omega(n) \ge 4$** (Sylvester a ensuite poussé l'analyse à $\omega(n) \ge 5$, et Kühnel en 1949 à $\omega(n) \ge 6$).

*Démonstration.*
1. Supposons $105 = 3 \cdot 5 \cdot 7 \mid n$. Comme $3 \equiv 7 \equiv 3 \pmod 4$, ni $3$ ni $7$ ne peuvent être le premier spécial $p$ : leurs exposants dans $n$ sont pairs, donc $3^2 \mid n$ et $7^2 \mid n$. Ainsi $3^2 \cdot 5 \cdot 7^2 \mid n$, et par croissance de $I$ :
   $$I(n) \ge I(3^2)I(5)I(7^2) = \frac{13}{9} \cdot \frac{6}{5} \cdot \frac{57}{49} = \frac{26}{15} \cdot \frac{57}{49} = \frac{26 \cdot 19}{5 \cdot 49} = \frac{494}{245} > 2,$$
   contradiction.

2. Si $3 \nmid n$ et $\omega(n) \le 6$, les facteurs premiers de $n$ sont supérieurs ou égaux aux $6$ premiers impairs $\ge 5$ ($5, 7, 11, 13, 17, 19$). Par décroissance de $x \mapsto \frac{x}{x-1}$ sur $]1, +\infty[$ :
   $$I(n) < \frac{5}{4} \cdot \frac{7}{6} \cdot \frac{11}{10} \cdot \frac{13}{12} \cdot \frac{17}{16} \cdot \frac{19}{18} = \frac{323\,323}{165\,888} < 2$$
   (puisque $2 \times 165\,888 = 331\,776 > 323\,323$). Contradiction.

3. **Preuve complète de $\omega(n) \ge 4$ :**
   - Si $\omega(n) \le 2$ : $I(n) < \frac{3}{2} \cdot \frac{5}{4} = \frac{15}{8} < 2$.
   - Si $\omega(n) = 3$ : par (2), on a forcément $3 \mid n$. Par (1), $5$ et $7$ ne peuvent pas diviser $n$ tous les deux.
     - Si $5 \nmid n$, les deux autres premiers sont au moins $7$ et $11$ : $I(n) < \frac{3}{2} \cdot \frac{7}{6} \cdot \frac{11}{10} = \frac{77}{40} < 2$.
     - Donc $5 \mid n$ et $7 \nmid n$. Si le troisième premier $q$ vérifie $q \ge 17$, alors $I(n) < \frac{3}{2} \cdot \frac{5}{4} \cdot \frac{17}{16} = \frac{255}{128} < 2$.
     - Il ne subsiste que deux triplets de facteurs premiers : $\{3, 5, 11\}$ et $\{3, 5, 13\}$.
       - **Cas $\{3, 5, 11\}$ :** comme $3 \equiv 11 \equiv 3 \pmod 4$, on a $p = 5$ et $11^{2c} \mid\mid n$ ($c \ge 1$). Or $\sigma(11^{2c}) = \sum_{j=0}^{2c} 11^j \equiv \sum_{j=0}^{2c} (-1)^j = 1 \pmod 3$, donc $3 \nmid \sigma(11^{2c})$. Comme $\sigma(11^{2c}) > 1$ est impair, premier à $11$ et divise $2n$, tous ses facteurs premiers sont dans $\{3, 5, 11\}$ : c'est donc une puissance de $5$. En particulier $5 \mid \sigma(11^{2c}) \equiv 2c + 1 \pmod 5$ (car $11 \equiv 1 \pmod 5$), donc $5 \mid (2c + 1)$. Par suite $(11^5 - 1) \mid (11^{2c+1} - 1)$, donc $\sigma(11^4) \mid \sigma(11^{2c}) \mid 2n$. Or
         $$\sigma(11^4) = 1 + 11 + 121 + 1331 + 14641 = 16\,105 = 5 \times 3221,$$
         et $\gcd(3221, 3 \cdot 5 \cdot 11) = 1$ (en fait $3221$ est premier) : absurde !
       - **Cas $\{3, 5, 13\}$ :** si $p = 13$, alors $14 = p + 1 \mid \sigma(13^\alpha) \mid 2n \implies 7 \mid n$, absurde. Donc $p = 5$ et $13^{2c} \mid\mid n$. Comme $13 \equiv 3 \pmod 5$ et que $2c + 1$ est impair, on a $13^{2c+1} \equiv 3$ ou $2 \pmod 5$, donc $5 \nmid (13^{2c+1} - 1)$, d'où $5 \nmid \sigma(13^{2c})$. Ainsi $\sigma(13^{2c}) > 1$ est une puissance de $3$, donc $3 \mid \sigma(13^{2c}) \equiv 2c + 1 \pmod 3$, d'où $3 \mid (2c + 1)$ et $\sigma(13^2) = 1 + 13 + 169 = 183 = 3 \times 61$ divise $2n$, imposant $61 \mid n$ : absurde ! $\blacksquare$

#### Théorème 3.2 (Servais 1887 ; Grün 1952 — majoration du plus petit facteur premier)
Soit $p_1$ le plus petit facteur premier d'un OPN $n$, et $k = \omega(n)$. Alors :
1. (**Servais**) $p_1 \le k$ (valable pour tout nombre parfait, pair ou impair) ;
2. (**Grün**) **$p_1 < \dfrac{2}{3}\,k + 2$**.

*Démonstration (produits télescopiques).* Notons $3 \le p_1 < p_2 < \dots < p_k$ les facteurs premiers de $n$.
1. On a $p_{i+1} \ge p_1 + i$, donc
   $$2 = I(n) < \prod_{i=0}^{k-1} \frac{p_1 + i}{p_1 + i - 1} = \frac{p_1 + k - 1}{p_1 - 1},$$
   d'où $2(p_1 - 1) < p_1 + k - 1$, soit $p_1 < k + 1$, c'est-à-dire $p_1 \le k$.
2. Comme tous les $p_i$ sont **impairs**, on a même $p_{i+1} \ge p_1 + 2i$. Or pour tout $x > 2$, $x(x - 2) < (x - 1)^2$ s'écrit $\left(\frac{x}{x-1}\right)^2 < \frac{x}{x-2}$. En élevant au carré :
   $$4 = I(n)^2 < \prod_{i=0}^{k-1} \left(\frac{p_1 + 2i}{p_1 + 2i - 1}\right)^2 < \prod_{i=0}^{k-1} \frac{p_1 + 2i}{p_1 + 2i - 2} = \frac{p_1 + 2k - 2}{p_1 - 2}.$$
   Donc $4(p_1 - 2) < p_1 + 2k - 2 \iff 3 p_1 < 2k + 6 \iff p_1 < \frac{2}{3}\,k + 2$. $\blacksquare$

*(Remarque : en exploitant les classes modulo $6$ ou $210$ des nombres premiers, on obtient des pentes encore meilleures, par exemple $p_1 < 0{,}222\,\omega(n) + 12$.)*

---

### 3.2 Congruences locales : Touchard (1953) et raffinement de Rameswar Rao / Roberts

#### Théorème 3.3 (Touchard 1953 ; preuve élémentaire de Holdener 2002 ; raffinement de Roberts 2008)
Tout OPN $n$ vérifie :
1. (**Touchard**) $n \equiv 1 \pmod{12}$ ou $n \equiv 9 \pmod{36}$.
2. (**Raffinement de Rameswar Rao 1972 / Roberts 2008**) Plus précisément :
   $$n \equiv 1 \pmod{12}, \qquad \text{ou} \qquad n \equiv 117 \pmod{468}, \qquad \text{ou} \qquad n \equiv 81 \pmod{324}.$$

*(Note historique : Touchard avait obtenu (1) en 1953 via des identités issues des séries de Lambert et des fonctions elliptiques ; Judy Holdener en a donné en 2002 la démonstration purement arithmétique ci-dessous.)*

*Démonstration.* On sait déjà par Euler que $n = p^\alpha m^2 \equiv 1 \pmod 4$. Distinguons trois cas selon $v_3(n)$ (qui est pair car $3 \equiv 3 \pmod 4 \implies 3 \ne p$) :
1. **$v_3(n) = 0$ (i.e. $3 \nmid n$) :** alors $p \equiv 1$ ou $2 \pmod 3$. Si $p \equiv 2 \pmod 3$, alors $3 \mid (p + 1) \mid \sigma(p^\alpha) \mid 2n$, donc $3 \mid n$, absurde. Donc $p \equiv 1 \pmod 3$. Comme $3 \nmid m$, on a $m^2 \equiv 1 \pmod 3$, d'où $n = p^\alpha m^2 \equiv 1 \pmod 3$. Par le théorème chinois avec $n \equiv 1 \pmod 4$, on obtient **$n \equiv 1 \pmod{12}$**.
2. **$v_3(n) = 2$ (i.e. $3^2 \mid\mid n$) :** alors $9 \mid n$, et $\sigma(3^2) = 1 + 3 + 9 = 13$ divise $\sigma(n) = 2n$, donc $13 \mid n$. Par le théorème chinois sur $(4, 9, 13)$ (deux à deux premiers entre eux, de produit $468$), le système $n \equiv 1 \pmod 4$, $n \equiv 0 \pmod 9$, $n \equiv 0 \pmod{13}$ a pour unique solution modulo $468$ l'entier $117 = 9 \times 13 \equiv 1 \pmod 4$ : donc **$n \equiv 117 \pmod{468}$** (et en particulier $n \equiv 9 \pmod{36}$).
3. **$v_3(n) \ge 4$ :** alors $81 \mid n$. Par le théorème chinois avec $n \equiv 1 \pmod 4$ (et $81 \equiv 1 \pmod 4$), on obtient **$n \equiv 81 \pmod{324}$** (et en particulier $n \equiv 9 \pmod{36}$). $\blacksquare$

---

### 3.3 Polynômes cyclotomiques $\Phi_d$ et théorème de Bang–Zsigmondy (1892)

C'est **l'outil algébrique central** de toute la théorie moderne des OPN. L'identité fondamentale
$$X^N - 1 = \prod_{d \mid N} \Phi_d(X) \qquad (\text{dans } \mathbb{Z}[X])$$
se traduit immédiatement sur $\sigma(q^a)$ :
$$\sigma(q^a) = \frac{q^{a+1} - 1}{q - 1} = \prod_{\substack{d \mid (a+1) \\ d > 1}} \Phi_d(q).$$
Ainsi, les diviseurs premiers de $\sigma(q^a)$ sont exactement les diviseurs premiers des valeurs cyclotomiques $\Phi_d(q)$.

#### Proposition 3.4 (Anatomie des diviseurs premiers de $\Phi_d(q)$)
Soient $q \ge 3$ un entier impair, $d \ge 3$ un entier, et $r$ un nombre premier divisant $\Phi_d(q)$. Alors **deux cas seulement** sont possibles :
1. (**Diviseur primitif**) l'ordre multiplicatif de $q$ modulo $r$ vaut exactement $d$, et par conséquent **$r \equiv 1 \pmod d$** ;
2. (**Diviseur intrinsèque**) $r$ est le **plus grand facteur premier de $d$**, et $r$ ne divise $\Phi_d(q)$ qu'à la puissance $1$ : **$r^2 \nmid \Phi_d(q)$**.

*Démonstration.* Comme $\Phi_d(0) = \pm 1$, on a $r \nmid q$. Notons $k = \operatorname{ord}_r(q)$ l'ordre de $q$ dans $(\mathbb{Z}/r\mathbb{Z})^\times$. Puisque $\Phi_d(X) \mid (X^d - 1)$ dans $\mathbb{Z}[X]$, on a $q^d \equiv 1 \pmod r$, donc $k \mid d$.
- **Si $k = d$ :** par le petit théorème de Fermat, $d = k \mid (r - 1)$, soit $r \equiv 1 \pmod d$.
- **Si $k < d$ :** posons $m = d/k > 1$.
  - Soit $p_1$ un diviseur premier quelconque de $m$, et posons $c = d / p_1$. Alors $k \mid c$ et $c < d$. Dans $\mathbb{Z}[X]$, comme $d \mid d$ et $d \nmid c$, le polynôme $\Phi_d(X)$ divise le quotient :
    $$\frac{X^d - 1}{X^c - 1} = \prod_{\substack{t \mid d \\ t \nmid c}} \Phi_t(X) = 1 + X^c + X^{2c} + \dots + X^{(p_1 - 1)c}.$$
    En évaluant en $q$ modulo $r$ (où $q^c \equiv 1 \pmod r$ puisque $k \mid c$), il vient :
    $$0 \equiv \Phi_d(q) \implies 0 \equiv 1 + 1 + \dots + 1 = p_1 \pmod r,$$
    donc $p_1 = r$ ! Ainsi $m$ est une puissance de $r$ (en particulier $r \mid d$).
  - Tout diviseur premier $p'$ de $d = km$ divise soit $m$ (donc $p' = r$), soit $k$ (donc $p' \le k \le r - 1 < r$ car $k \mid r - 1$). Ainsi **$r$ est le plus grand facteur premier de $d$**.
  - Enfin, montrons que $r^2 \nmid \Phi_d(q)$. En posant $c = d/r$, on vient de voir que $\Phi_d(q) \mid \sum_{j=0}^{r-1} (q^c)^j$ avec $q^c \equiv 1 \pmod r$.
    - Si **$r$ est impair**, écrivons $q^c = 1 + t r$. Par le binôme de Newton modulo $r^2$, $(1 + tr)^j \equiv 1 + j t r \pmod{r^2}$, donc :
      $$\sum_{j=0}^{r-1} (q^c)^j \equiv \sum_{j=0}^{r-1} (1 + j t r) = r + t r \cdot \frac{r(r-1)}{2} \equiv r \pmod{r^2}$$
      (car $(r-1)/2 \in \mathbb{Z}$). Donc $r^2 \nmid \sum_{j=0}^{r-1} (q^c)^j$, et a fortiori $r^2 \nmid \Phi_d(q)$.
    - Si **$r = 2$**, comme $2$ est le plus grand facteur premier de $d \ge 3$, $d$ est une puissance de $2$ avec $d \ge 4$, donc $c = d/2$ est pair. Comme $q$ est impair, $q^c$ est le carré d'un impair, donc $q^c \equiv 1 \pmod 4$, d'où $1 + q^c \equiv 2 \pmod 4$ : $4 \nmid (1 + q^c)$, donc $2^2 \nmid \Phi_d(q)$. $\blacksquare$

#### Théorème 3.5 (Bang 1886 ; Zsigmondy 1892 — cas $q \ge 3$ impair, $d \ge 3$)
Pour tout entier impair $q \ge 3$ et tout entier $d \ge 3$, il existe au moins un nombre premier $r$ tel que
$$r \mid \Phi_d(q) \qquad \text{et} \qquad r \equiv 1 \pmod d.$$

*Démonstration complète (niveau MP).* Supposons par l'absurde que $\Phi_d(q)$ ne possède aucun diviseur premier primitif. D'après la Proposition 3.4, le seul diviseur premier éventuel de $\Phi_d(q)$ est le plus grand facteur premier $r$ de $d$, et il y figure à la puissance au plus $1$. Donc $|\Phi_d(q)| \le r$.
Or, comme $r \mid d$, on a $\varphi(r) \mid \varphi(d)$, soit $r - 1 \le \varphi(d)$. Par récurrence élémentaire, $u + 1 \le 2^u$ pour tout entier $u \ge 0$, donc :
$$|\Phi_d(q)| \le r \le \varphi(d) + 1 \le 2^{\varphi(d)}.$$
Mais dans $\mathbb{C}$, pour toute racine primitive $d$-ième de l'unité $\zeta$ (il y en a $\varphi(d)$, et aucune ne vaut $1$ puisque $d \ge 3$), l'inégalité triangulaire est **stricte** : $|q - \zeta| > q - 1 \ge 2$. Par produit :
$$|\Phi_d(q)| = \prod_{\zeta} |q - \zeta| > (q - 1)^{\varphi(d)} \ge 2^{\varphi(d)} \ge r,$$
**contradiction** ! $\blacksquare$

> **Interprétation structurelle :** le graphe orienté dont les sommets sont les facteurs premiers d'un OPN $n$ et où l'on trace une arête $q \to r$ lorsque $r \mid \sigma(q^{a_q})$ est **fermé** (car tout facteur premier impair de $\sigma(q^{a_q})$ divise $2n$, donc divise $n$). Par Bang–Zsigmondy, chaque exposant $a_q$ impose l'existence dans $n$ de facteurs premiers $r \equiv 1 \pmod d$ pour tout $d \mid (a_q + 1)$ ($d \ge 3$).

---

### 3.4 Théorème de Steuerwald (1937) : $m$ n'est pas sans facteur carré

Peut-on avoir un OPN où tous les facteurs premiers de $m^2$ ont pour exposant $2$ ? C'est précisément le cas où chaque facteur vaut $\sigma(q^2) = \Phi_3(q) = 1 + q + q^2$.

#### Théorème 3.6 (Steuerwald, 1937)
Si $n = p^\alpha m^2$ est un OPN, alors **$m$ n'est pas sans facteur carré** : il existe au moins un premier $q \mid m$ tel que $q^4 \mid n$.

*Démonstration complète.* Supposons par l'absurde que $m$ soit sans facteur carré, de sorte que $\sigma(m^2) = \prod_{q \mid m} (1 + q + q^2)$. D'après la Proposition 3.4 pour $d = 3$, tout diviseur premier $r$ de $1 + q + q^2 = \Phi_3(q)$ vérifie **$r = 3$ ou $r \equiv 1 \pmod 3$**, et l'on vérifie directement mod $3$ que $3 \mid (1 + q + q^2) \iff q \equiv 1 \pmod 3$.
Posons $S_1 = \{q \mid m \text{ premier} : q \equiv 1 \pmod 3\}$.

**Étape 1 : Montrons que $3 \mid m$.**
Supposons $3 \nmid m$ (donc $3 \nmid n$, et $3 \nmid \sigma(m^2)$). Alors $S_1 = \emptyset$. Comme tout diviseur premier de $\sigma(m^2)$ vaut $3$ ou est congru à $1 \pmod 3$ et doit diviser $n$, le **seul** diviseur premier possible de $\sigma(m^2)$ est $p$. Ainsi $\sigma(m^2) = p^\alpha$ (autrement dit, l'indice vaut $d = 1$), et donc :
$$m^2 = \frac{\sigma(p^\alpha)}{2} = \frac{p^{\alpha+1} - 1}{2(p - 1)}.$$
Posons $k = \frac{\alpha + 1}{2}$, qui est un entier **impair** (car $\alpha \equiv 1 \pmod 4$). Alors :
$$m^2 = \underbrace{\frac{p^k - 1}{p - 1}}_{A} \cdot \underbrace{\frac{p^k + 1}{2}}_{B}.$$
Comme $\gcd(p^k - 1, p^k + 1) = 2$ et que $A = \sum_{j=0}^{k-1} p^j \equiv k \equiv 1 \pmod 2$ est impair, on a $\gcd(A, B) = 1$. Les entiers $A$ et $B$ sont donc tous deux des carrés : en particulier il existe $y \mid m$ tel que $p^k + 1 = 2 y^2$.
Comme $p \ge 5$ et $k \ge 1$, on a $2y^2 \ge 6$, donc $y \ge 2$. Choisissons un facteur premier $q$ de $y$ (donc $q \mid m$, $q$ impair) :
- d'une part $q \mid (p^k + 1)$, donc **$p^k \equiv -1 \pmod q$** ;
- d'autre part $\sigma(q^2) = 1 + q + q^2 \mid \sigma(m^2) = p^\alpha$, donc il existe $r \ge 1$ tel que **$1 + q + q^2 = p^r$**, d'où **$p^r \equiv 1 \pmod q$**.

Si $r$ était impair, on aurait $-1 = (-1)^r \equiv (p^k)^r = (p^r)^k \equiv 1^k = 1 \pmod q$, d'où $q \mid 2$, absurde ! Donc **$r = 2t$ est pair**, et $z = p^t$ vérifie $z^2 = q^2 + q + 1$. Or
$$q^2 < q^2 + q + 1 < (q + 1)^2,$$
ce qui est impossible pour un carré ! Par conséquent **$3 \mid m$**.

**Étape 2 : Chaîne de facteurs à partir de $3 \mid m$.**
Comme $3 \mid m$ et que $m$ est sans facteur carré, on a $v_3(2n) = v_3(m^2) = 2$. Chaque $q \in S_1$ apporte au moins un facteur $3$ dans $\sigma(q^2)$, d'où :
$$|S_1| \le v_3(\sigma(m^2)) \le v_3(2n) = 2.$$
De plus, pour tout premier $r \equiv 1 \pmod 3$ :
- si $r \mid (1 + q + q^2)$ avec $q \mid m$, alors $r \mid 2n$, donc $r = p$ ou $r \in S_1$ ;
- si $r \mid (p + 1)$, alors $r \mid \sigma(p^\alpha) \mid 2n$ et $r \ne p$, donc $r \in S_1$.

On déroule alors la chaîne depuis $3 \mid m$ :
- $\sigma(3^2) = 13$ ($13$ premier $\equiv 1 \pmod 3$) $\implies p = 13$ ou $13 \in S_1$.
  - **Cas 1 : $p = 13$.** Alors $p + 1 = 14 = 2 \cdot 7 \implies 7 \in S_1$. Puis $\sigma(7^2) = 57 = 3 \cdot 19 \implies 19 \in S_1$ (car $19 \ne p$). Comme $|S_1| \le 2$, on a $S_1 = \{7, 19\}$. Mais $\sigma(19^2) = 381 = 3 \cdot 127$ ($127$ premier $\equiv 1 \pmod 3$), donc $127 \in \{13, 7, 19\}$ : absurde !
  - **Cas 2 : $13 \in S_1$.** Alors $\sigma(13^2) = 183 = 3 \cdot 61$ ($61$ premier $\equiv 1 \pmod 3$) $\implies p = 61$ ou $61 \in S_1$.
    - *Sous-cas 2a : $p = 61$.* Alors $p + 1 = 62 = 2 \cdot 31 \implies 31 \in S_1$, d'où $S_1 = \{13, 31\}$. Mais $\sigma(31^2) = 993 = 3 \cdot 331$ ($331$ premier $\equiv 1 \pmod 3$), absurde !
    - *Sous-cas 2b : $61 \in S_1$.* Alors $S_1 = \{13, 61\}$. Mais $\sigma(61^2) = 3783 = 3 \cdot 13 \cdot 97$ ($97$ premier $\equiv 1 \pmod 3$), ce qui force $p = 97$. Alors $p + 1 = 98 = 2 \cdot 7^2 \implies 7 \in S_1 = \{13, 61\}$ : absurde ! $\blacksquare$

> **Généralisations :** Kanold (1941), Brauer (1943), McDaniel (1970) et Hagis–McDaniel (1972/1975) ont étendu ce résultat : on sait par exemple exclure tout OPN dont les exposants $e_q = v_q(m)$ sont tous égaux à $e \in \{1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17, 25, 31, 34, 49, 62\}$ ou vérifient $e_q \equiv 1 \pmod 3$ avec $3 \nmid n$. En revanche, **exclure un exposant uniforme $e$ arbitraire reste ouvert** !

---

## 4. Théorèmes majeurs : finitude, grands facteurs premiers et radical

### 4.1 Finitude à $\omega(n)$ fixé : Dickson (1913) et Nielsen (2003)

#### Théorème 4.1 (Dickson, 1913)
Pour tout entier $k \ge 1$, l'ensemble des OPN tels que $\omega(n) = k$ est **fini**.

*Démonstration complète (extraction monotone + valuation $2$-adique).*
Supposons par l'absurde qu'il existe une suite infinie $(n_r)_{r \in \mathbb{N}}$ d'OPN deux à deux distincts avec $\omega(n_r) = k$. Écrivons
$$n_r = \prod_{i=1}^k p_{i,r}^{a_{i,r}}, \qquad 3 \le p_{1,r} < p_{2,r} < \dots < p_{k,r}.$$
Montrons par récurrence sur $j \in \{0, 1, \dots, k\}$ que l'on peut extraire une sous-suite (encore notée $(n_r)$) telle que pour tout $1 \le i \le j$ :
1. le premier $p_{i,r} = p_i$ est constant ;
2. la suite d'exposants $(a_{i,r})_r$ est soit constante (égale à $a_i$), soit strictement croissante (et tend vers $+\infty$).

- *Initialisation ($j = 0$)* : rien à démontrer.
- *Hérédité ($j \to j + 1$, avec $j < k$)* : notons $F = \{i \le j : a_{i,r} \text{ constant}\}$ et $I = \{i \le j : a_{i,r} \to +\infty\}$. Pour tout $r$, comme $I(p_i^{a_{i,r}}) < \frac{p_i}{p_i - 1}$ pour $i \in I$ :
  $$\prod_{i=1}^j I(p_i^{a_{i,r}}) \le L := \prod_{i \in F} I(p_i^{a_i}) \cdot \prod_{i \in I} \frac{p_i}{p_i - 1},$$
  et le membre de gauche tend vers $L$ quand $r \to \infty$. Comme $\prod_{i=1}^j I(p_i^{a_{i,r}}) < I(n_r) = 2$, on a $L \le 2$.

  **Montrons que $L \ne 2$ (donc $L < 2$) :**
  - Si $I = \emptyset$, alors $L = I\big(\prod_{i=1}^j p_i^{a_i}\big) < I(n_r) = 2$ (diviseur strict puisque $j < k$).
  - Si $I \ne \emptyset$, étendons la valuation $2$-adique à $\mathbb{Q}_{>0}$ par $v_2(a/b) = v_2(a) - v_2(b)$.
    - Pour $i \in F$, $p_i$ est impair ($v_2(p_i) = 0$) et, par le théorème d'Euler, **au plus un** indice $i \in F$ correspond au premier spécial (pour lequel $v_2(\sigma(p_i^{a_i})) = 1$) ; tous les autres vérifient $v_2(\sigma(p_i^{a_i})) = 0$. Donc $\sum_{i \in F} v_2(I(p_i^{a_i})) \le 1$.
    - Pour $i \in I$, $p_i$ est impair donc $p_i - 1$ est pair, d'où $v_2\left(\frac{p_i}{p_i - 1}\right) = -v_2(p_i - 1) \le -1$.
    - Comme $|I| \ge 1$, on en déduit :
      $$v_2(L) \le 1 - |I| \le 0 < 1 = v_2(2),$$
      donc **$L \ne 2$** !

  Ainsi $L < 2$. Pour tout $r$ :
  $$2 = I(n_r) = \prod_{i=1}^j I(p_i^{a_{i,r}}) \cdot \prod_{i=j+1}^k I(p_{i,r}^{a_{i,r}}) < L \cdot \left(\frac{p_{j+1,r}}{p_{j+1,r} - 1}\right)^{k-j}.$$
  En posant $\eta = (2/L)^{1/(k-j)} > 1$, on obtient $p_{j+1,r} < \frac{\eta}{\eta - 1}$ : la suite d'entiers $(p_{j+1,r})_r$ est **bornée**, donc admet une sous-suite constante égale à un premier $p_{j+1}$. De la suite $(a_{j+1,r})_r$, on extrait ensuite soit une sous-suite constante, soit une sous-suite strictement croissante.

- *Conclusion ($j = k$)* : la sous-suite extraite porte sur les mêmes $k$ facteurs premiers $p_1, \dots, p_k$, avec chaque suite $(a_{i,r})_r$ croissante (au sens large). Comme $n_0 \ne n_1$, on a $a_{i,0} \le a_{i,1}$ pour tout $i$ avec inégalité stricte pour au moins un $i$, donc $n_0 \mid n_1$ et $n_0 < n_1$. Par monotonie stricte de $I$, $2 = I(n_0) < I(n_1) = 2$ : **contradiction** ! $\blacksquare$

> **Point de subtilité :** pourquoi cette preuve échoue-t-elle pour les nombres parfaits **pairs** ?  
> Parce que pour $p_1 = 2 \in I$, le facteur $\frac{p_1}{p_1 - 1} = \frac{2}{1} = 2$ a une valuation $2$-adique égale à **$+1$** (et non $\le -1$), ce qui permet à la limite $L$ d'atteindre $2$ dès $j = 1$ (laissant $p_2 = 2^r - 1$ non borné !).

La preuve de Dickson est non effective (elle repose sur des extractions). En contrôlant quantitativement l'écart $2 - L$ entre $2$ et les produits rationnels partiels, Pace Nielsen a rendu le théorème entièrement **effectif** :

#### Théorème 4.2 (Nielsen, 2003)
Tout OPN $n$ satisfait la borne supérieure explicite :
$$n < 2^{4^{\omega(n)}}.$$

---

### 4.2 Majoration des plus grands facteurs premiers : Acquaah–Konyagin (2012) et Zelinsky (2019)

#### Théorème 4.3 (Acquaah–Konyagin, 2012)
Tout diviseur premier $r$ d'un OPN $n$ (en particulier son plus grand facteur premier $P_1(n)$) vérifie :
$$r^3 < 3n, \qquad \text{soit} \qquad P_1(n) < (3n)^{1/3}.$$

*Démonstration complète.* Écrivons $n = p^\alpha m^2$.

1. **Cas $r \ne p$ (donc $r \mid m$, d'exposant pair $2e$ dans $n$) :** on montre même **$r^4 < n$**.
   - Si $e \ge 2$ : $p r^4 \mid n$ avec $p \ge 5$, donc $r^4 < 5 r^4 \le n$.
   - Si $e = 1$ : écrivons $n = r^2 A$ avec $\gcd(r, A) = 1$. Alors $\sigma(r^2)\sigma(A) = 2 r^2 A$. Comme $\sigma(r^2) = 1 + r + r^2$ est impair et premier à $r$, Gauss donne $\sigma(r^2) \mid A$, d'où $A \ge 1 + r + r^2 > r^2$ et $n = r^2 A > r^4$.

2. **Cas $r = p$ et $\alpha \ge 5$ :** $p^3 < p^5 \le n < 3n$.

3. **Cœur de la preuve : $r = p$ et $\alpha = 1$ ($n = p m^2$).** Il suffit de montrer **$p^2 < 3 m^2$**.
   Posons $h = \frac{p+1}{2}$, de sorte que $h \sigma(m^2) = p m^2$, $m^2 = h d$ et $\sigma(m^2) = p d$.
   Comme **$p$ est premier** et divise $\sigma(m^2) = \prod_{q \mid m} \sigma(q^{2 v_q(m)})$, le **lemme d'Euclide** assure l'existence d'un premier impair $q \mid m$ ($q \ge 3$) tel que $p \mid \sigma(q^{2e})$, où $e = v_q(m) \ge 1$.
   - Écrivons $m = q^e b$ ($\gcd(q, b) = 1$) et $\sigma(q^{2e}) = k p$ ($k \ge 1$). Alors $\gcd(k, q) = 1$ et $d = k \sigma(b^2)$.
   - Posons $c = v_q(h)$ et écrivons $h = q^c w$ ($\gcd(q, w) = 1$). Comme $h \mid m^2 = q^{2e} b^2$, on a $c \le 2e$ et $w \mid b^2$ ; posons $b^2 = w t$.
   - L'identité $h d = m^2$ devient $(q^c w)(k \sigma(b^2)) = q^{2e} w t$, soit $k \sigma(b^2) = q^{2e - c} t$. Comme $\gcd(k, q) = 1$, Gauss donne $k \mid t$, d'où $k w \le t w = b^2$.
   - On combine deux majorations :
     $$(q - 1) k p = q^{2e+1} - 1 < q \cdot q^{2e}, \qquad k(p + 1) = 2 q^c (k w) \le 2 q^c b^2.$$
     Leur produit, avec $p^2 < p(p+1)$, donne :
     $$(q - 1) k^2 p^2 < 2 q \cdot q^c \cdot (q^{2e} b^2) = 2 q \cdot q^c m^2.$$
   - Il suffit donc de prouver l'inégalité **$2 q \cdot q^c \le 3(q - 1) k^2$** :
     - *Si $c = 0$ :* comme $q \ge 3$, $2q \le 3(q - 1) \le 3(q - 1) k^2$.
     - *Si $c \ge 1$ :* de l'identité
       $$(q - 1)k(p + 1) = (q - 1)kp + (q - 1)k = q^{2e+1} + \big((q - 1)k - 1\big),$$
       comme $q^c \mid (p + 1)$ et $c < 2e + 1$, on déduit **$q^c \mid (q - 1)k - 1$**. Écrivons $(q - 1)k - 1 = \lambda q^c$ ($\lambda \ge 1$). Modulo $q - 1$, puisque $q^c \equiv 1 \pmod{q-1}$, on a $\lambda + 1 \equiv 0 \pmod{q - 1}$, d'où $\lambda \ge q - 2$ et
       $$(q - 1)k \ge (q - 2)q^c + 1.$$
       Vérifions que $2 q (q - 1) q^c \le 3 \big((q - 2)q^c + 1\big)^2$ pour $q \ge 3$ et $c \ge 1$ :
       - pour $q = 3$, cela équivaut à $12 \cdot 3^c \le 3(3^c + 1)^2 \iff 2 \cdot 3^c \le 3^{2c} + 1$, vrai pour $c \ge 1$ ;
       - pour $q \ge 4$, $3((q - 2)q^c + 1)^2 > 3(q - 2)^2 q^{2c} \ge 3(q - 2)^2 q \cdot q^c \ge 2(q - 1) q \cdot q^c$ car $3(q - 2)^2 - 2(q - 1) = 3q^2 - 14q + 14 > 0$ pour $q \ge 4$.
       
       On a donc $2 q (q - 1) q^c \le 3(q - 1)^2 k^2$, d'où $2 q \cdot q^c \le 3(q - 1) k^2$, et enfin $p^2 < 3 m^2$. $\blacksquare$

#### Proposition 4.4 (Majoration du $k$-ième plus grand facteur premier, Zelinsky 2019)
Pour tout OPN $n$ et tout $1 \le k \le \omega(n)$, on a l'inégalité élémentaire :
$$P_k(n)^{2k - 1} < n.$$
*(Zelinsky a obtenu des exposants nettement plus fins pour les premiers rangs : $P_2(n)^5 < n$, $P_1(n)^2 P_2(n)^2 < n$ et $P_3(n)^6 < n$ ; des résultats récents descendent même à $P_2(n)^{11} < 1000 n^2$.)*

*Démonstration de $P_k(n)^{2k-1} < n$.* Notons $P_1 > P_2 > \dots > P_k$ les $k$ plus grands facteurs premiers de $n$, d'exposants respectifs $a_1, \dots, a_k$ dans $n = p^\alpha m^2$. Au plus **un** de ces $k$ premiers est le premier spécial $p$ (d'exposant $\ge 1$) ; les $k - 1$ autres ont un exposant pair $\ge 2$. Donc $\sum_{i=1}^k a_i \ge 1 + 2(k - 1) = 2k - 1$, et
$$n \ge \prod_{i=1}^k P_i^{a_i} \ge P_k^{2k - 1},$$
l'inégalité étant stricte car soit $k \ge 2$ (auquel cas $P_1 > P_k$), soit $k = 1$ (auquel cas $\omega(n) \ge 4 > 1$, donc d'autres facteurs premiers divisent $n$). $\blacksquare$

---

### 4.3 Les bornes sur le radical $\operatorname{rad}(n)$ et le « mur du $1/2$ »

Le radical $\operatorname{rad}(n) = \prod_{p \mid n} p$ mesure la « richesse » en grands facteurs premiers distincts.

#### Proposition 4.5 (Bornes élémentaires immédiates sur le radical)
Pour tout OPN $n = p^\alpha m^2$ :
1. (**Renforcement de Steuerwald**) $3\,\operatorname{rad}(m) \le m$, d'où :
   $$9\,p^{\alpha - 1}\operatorname{rad}(n)^2 \le p\,n.$$
2. **Si $\alpha \ge 5$ :** $\operatorname{rad}(n) < n^{1/2}$ (et même $9 p^3 \operatorname{rad}(n)^2 \le n$).
3. **Pour tout OPN (y compris $\alpha = 1$) :** par Acquaah–Konyagin,
   $$\operatorname{rad}(n) < \left(\frac{3^{1/3}}{9}\right)^{1/2} n^{2/3} < \frac{1}{2}\,n^{2/3}.$$

*Démonstration.* Par Steuerwald (Théorème 3.6), il existe un premier $q_0 \mid m$ (impair, donc $q_0 \ge 3$) tel que $q_0^2 \mid m$. Alors $q_0 \operatorname{rad}(m) \mid m$, donc $3 \operatorname{rad}(m) \le m$. Comme $\operatorname{rad}(n) = p \operatorname{rad}(m)$, on obtient $9 \operatorname{rad}(n)^2 \le p^2 m^2$, soit en multipliant par $p^{\alpha - 1}$ : $9 p^{\alpha - 1} \operatorname{rad}(n)^2 \le p \cdot (p^\alpha m^2) = p n$.
- Si $\alpha \ge 5$, on divise par $p$ : $9 p^3 \operatorname{rad}(n)^2 \le n$, donc $\operatorname{rad}(n)^2 < n$.
- Si $\alpha = 1$, on injecte $p < (3n)^{1/3}$ dans $9 \operatorname{rad}(n)^2 \le p n$ : $9 \operatorname{rad}(n)^2 < 3^{1/3} n^{4/3}$, d'où $\operatorname{rad}(n) < \frac{3^{1/6}}{3} n^{2/3} < \frac{1}{2} n^{2/3}$. $\blacksquare$

**Histoire de la descente vers le mur du $1/2$ :**
- **Luca & Pomerance (2010)** : $\operatorname{rad}(n) < 2 n^{17/26}$ ($17/26 \approx 0{,}6538$) — premier exposant strictement inférieur à $2/3$ pour tous les nombres parfaits.
- **Klurman (2016)** : $\operatorname{rad}(n) \ll n^{9/14}$ ($9/14 \approx 0{,}6429$).
- **Avancées 2026 (formalisées en Lean 4)** : passage sous $3/5 = 0{,}6$ jusqu'à $\operatorname{rad}(n)^{62} < n^{37}$ ($37/62 \approx 0{,}5968$, constante $1$ pour tout OPN et tout parfait $n > 8128$).
- **Le mur critique $1/2$ :** pour un nombre parfait **pair** $n = 2^{r-1}(2^r - 1)$, on a $6n \le \operatorname{rad}(n)^2 < 8n$ (voir Exercice 5), donc $\operatorname{rad}(n) \asymp n^{1/2}$ ! L'exposant $1/2$ est donc une barrière absolue pour les parfaits pairs, et prouver $\operatorname{rad}(n) < n^{1/2}$ pour les OPN (en $\alpha = 1$) demeure un verrou central.

---

### 4.4 Panorama des bornes modernes

| Famille | Meilleur résultat établi | Auteurs | Nature |
| :--- | :--- | :--- | :--- |
| **Taille minimale** | **$n > 10^{1500}$** | Ochem & Rao (2012) | Calcul certifié (*factor chains*) |
| **Multiplicité totale** | **$\Omega(n) \ge 101$**, $\max p^a > 10^{62}$ | Ochem & Rao (2012) | Calcul certifié |
| **Facteurs distincts** | **$\omega(n) \ge 10$** ($\ge 12$ si $3 \nmid n$) | Pace Nielsen (2015) | Calcul certifié + abondance |
| **Grands facteurs premiers** | **$P_1(n) > 10^8$**, **$P_2(n) > 10^4$**, **$P_3(n) > 100$** | Goto–Ohno (2008), Iannucci (1999–2000) | Chaînes de facteurs cyclotomiques |
| **Majoration de $P_1(n)$** | $P_1(n)^3 < 3n$ (raffiné jusqu'à $< 2{,}00003\,n$) | Acquaah–Konyagin (2012), travaux 2026 | Pure arithmétique élémentaire |
| **Borne supérieure en $\omega$** | **$n < 2^{4^{\omega(n)}}$** | Pace Nielsen (2003) | Approximations rationnelles de $2$ |
| **Densité** | $\#\{\text{parfaits} \le x\} \le x^{c / \ln\ln x}$ | Hornfeck & Wirsing (1957–1959) | Théorie analytique (densité $0$) |
| **Radical** | $\operatorname{rad}(n) < 2 n^{17/26} \to n^{9/14} \to n^{37/62}$ | Luca–Pomerance, Klurman, travaux 2026 | Résultants cyclotomiques + Steuerwald |

---

## 5. Difficultés particulières : pourquoi le problème résiste-t-il encore ?

L'accumulation de contraintes ci-dessus donne l'impression qu'une contradiction est toute proche. En réalité, **quatre obstacles profonds** bloquent toute résolution rapide.

### 5.1 Obstacle 1 : l'abîme combinatoire quand $\omega(n)$ croît

D'un côté, Dickson et Nielsen montrent que chaque tranche $\omega(n) = k$ est finie et bornée par $n < 2^{4^k}$. De l'autre, la croissance de cette borne est **doublement exponentielle** :
$$\omega(n) = 10 \implies 2^{4^{10}} = 2^{1\,048\,576} \approx 10^{315\,652} \gg 10^{1500}.$$
Les méthodes d'exploration par chaînes de facteurs (*factor chains*) consistent à fixer un petit diviseur $q^{2e} \mid\mid n$, factoriser $\sigma(q^{2e})$, ajouter les facteurs premiers trouvés, et élaguer dès que $I(d) > 2$. Elles permettent d'exclure des arbres finis colossaux (poussant la borne de $10^{300}$ à $10^{1500}$), mais **ne peuvent jamais refermer le régime $\omega(n) \to \infty$**.

### 5.2 Obstacle 2 : la barrière des « spoofs » (Descartes, 1638)

C'est l'obstacle conceptuel majeur. En 1638, dans une lettre à Mersenne, **Descartes** a exhibé le nombre :
$$D = 198\,585\,576\,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1.$$
Calculons sa « pseudo-somme des diviseurs » $\tilde{\sigma}(D)$ en **faisant semblant** que $22021$ soit premier (c'est-à-dire en posant $\tilde{\sigma}(22021) = 22021 + 1$) :
- $\sigma(3^2) = 13$
- $\sigma(7^2) = 57 = 3 \cdot 19$
- $\sigma(11^2) = 133 = 7 \cdot 19$
- $\sigma(13^2) = 183 = 3 \cdot 61$
- $\tilde{\sigma}(22021) = 22022 = 2 \cdot 7 \cdot 11^2 \cdot 13$

Le produit vaut exactement :
$$\tilde{\sigma}(D) = 13 \cdot (3 \cdot 19) \cdot (7 \cdot 19) \cdot (3 \cdot 61) \cdot (2 \cdot 7 \cdot 11^2 \cdot 13) = 2 \cdot 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot \underbrace{(19^2 \cdot 61)}_{22021} = 2D !$$
Pourtant $D$ n'est pas parfait, pour la **seule** raison que $22021 = 19^2 \cdot 61$ n'est pas premier !
Plus récemment, Voight a trouvé un spoof à base négative (avec $-127$), et en 2022 Andersen, Nielsen et al. ont recensé **21 factorisations spoofs impaires primitives** à moins de $7$ bases.

**Règle d'or (le filtre anti-spoof) :**
$D$ vérifie la forme d'Euler ($22021 \equiv 1 \pmod 4$, $\alpha = 1$), $105 \nmid D$, $\omega = 5$, Touchard ($D \equiv 9 \pmod{36}$), les inégalités d'abondance, et **toute** déduction n'utilisant que la formule $\sigma(p^a) = \frac{p^{a+1}-1}{p-1}$, la multiplicativité formelle et des congruences locales !
**Toute preuve valide de l'inexistence des OPN doit donc utiliser de manière décisive la primalité authentique des facteurs de $n$.**

> **Autopsie de nos deux démonstrations fines sur le spoof de Descartes $D$ :**
> 1. **Steuerwald échoue sur $D$ :** dans $D$, $m = 3 \cdot 7 \cdot 11 \cdot 13$ est *effectivement* sans facteur carré ! Dans la preuve du Théorème 3.6 (Cas 2), $\sigma(13^2) = 3 \cdot 61$ impose pour un vrai OPN que $61 = p$ ou $61 \in S_1$ ; dans $D$, $61$ divise $p = 22021$ **strictement** parce que $22021$ est composé !
> 2. **Acquaah–Konyagin échoue sur $D$ :** on a $22021^3 \approx 1{,}07 \times 10^{13} > 5{,}96 \times 10^{11} \approx 3D$ ! La preuve du Théorème 4.3 casse exactement au **lemme d'Euclide** : au lieu de diviser un seul facteur $\sigma(q^{2e})$, le faux premier $22021 = 19 \cdot 19 \cdot 61$ se répartit entre $\sigma(7^2)$, $\sigma(11^2)$ et $\sigma(13^2)$.

### 5.3 Obstacle 3 : couplage additif / multiplicatif et heuristique de Pomerance

La difficulté fondamentale de $\sigma(n) = 2n$ est la même que celle de Goldbach ou des nombres premiers jumeaux : on mélange intimement **structure multiplicative** ($n = \prod p_i^{a_i}$) et **structure additive** ($\sigma(q^{2e}) = \frac{q^{2e+1}-1}{q-1}$, le « $-1$ »). On contrôle encore très mal la factorisation de $q^k - 1$ ou de $p + 1$.

**Pourquoi est-on pourtant convaincu que la conjecture est vraie ? (Heuristique à la Pomerance)**
- Attention au piège naïf : si l'on estimait brutalement qu'un entier $n = p m^2$ a une probabilité $\sim 1/n$ d'être parfait, la somme
  $$\sum_{p, m} \frac{1}{p m^2} = \left(\sum_p \frac{1}{p}\right)\left(\sum_m \frac{1}{m^2}\right)$$
  **divergerait** (lentement, comme $\frac{\pi^2}{6}\ln\ln x$) !
- En réalité, pour le cas dominant $\alpha = 1$, la Proposition 2.2(5) montre que $m$ **détermine uniquement** le candidat $p$ :
  $$p = \frac{\sigma(m^2)}{2m^2 - \sigma(m^2)}.$$
  Pour un entier impair $m$ typique tel que $I(m^2) \in ]\frac{8}{5}, 2[$, le dénominateur $2m^2 - \sigma(m^2)$ est de taille $\asymp m^2$. La « probabilité » heuristique que ce grand entier divise $\sigma(m^2)$ (et produise un nombre premier) est au plus de l'ordre de $m^{-2 + o(1)}$. Or la série
  $$\sum_{m > M_0} m^{-2 + o(1)} \approx M_0^{-1 + o(1)}$$
  **converge très rapidement**. Avec $n > 10^{1500}$ (qui impose $m > 10^{500}$ par Acquaah–Konyagin), l'espérance heuristique du nombre d'OPN au-delà de la borne connue est inférieure à **$10^{-490}$** !

### 5.4 Obstacle 4 : la frontière contemporaine (conjecture *abc* et régime $\omega(d) \to \infty$)

Pour dépasser la barrière des spoofs, l'outil théorique le plus puissant est la **conjecture *abc*** (Masser–Oesterlé, 1985) :

> **Conjecture *abc*.** Pour tout $\varepsilon > 0$, il existe une constante $K_\varepsilon > 0$ telle que pour tous entiers $a, b, c \ge 1$ premiers entre eux vérifiant $a + b = c$, on ait :
> $$c \le K_\varepsilon \cdot \operatorname{rad}(abc)^{1 + \varepsilon}.$$

**Pourquoi *abc* brise-t-elle la symétrie des spoofs ?**
1. Elle fait intervenir le **vrai radical** : pour le spoof de Descartes, $\operatorname{rad}(22021) = 19 \cdot 61 = 1159 \ll 22021$.
2. Appliquée aux équations cyclotomiques $(q - 1)\sigma(q^{2e}) + 1 = q^{2e+1}$, elle donne :
   $$q^{2e+1} \le K_\varepsilon \operatorname{rad}\big(q(q-1)\sigma(q^{2e})\big)^{1+\varepsilon},$$
   ce qui force $\sigma(q^{2e})$ à posséder un **grand radical** et empêche les grandes puissances de premiers de s'accumuler dans $\sigma(m^2)$.

Sous *abc* effective, on sait aujourd'hui fermer de très vastes régimes : toute la bande étroite de Dris ($m < p$), le cas $\alpha = 5$ en entier, ou encore tous les cas où l'indice $d = \sigma(m^2)/p^\alpha$ possède peu de facteurs premiers ($\omega(d) \le 3$). Mais **deux verrous irréductibles** subsistent même sous *abc* :
1. **le régime asymptotique $\omega(d) \to \infty$** (un nombre arbitrairement grand de facteurs premiers se partagent $d$, diluant la contrainte de radical) ;
2. **l'apparition d'hypersurfaces exceptionnelles** dans les généralisations de *abc* à plusieurs équations simultanées (radicaux joints).

---

## 6. Exercices d'entraînement (niveau MP / MP\*) et corrigés synthétiques

### Énoncés

- **Exercice 1 (Extension de Sylvester).** Montrer qu'aucun OPN n'est divisible par $2145 = 3 \cdot 5 \cdot 11 \cdot 13$.
- **Exercice 2 (Cas $p = 5$).** Montrer que si $n = p^\alpha m^2$ est un OPN dont le premier spécial vaut $p = 5$, alors $3 \mid m$ et $7 \nmid n$.
- **Exercice 3 (Indice $d = 1$ en $\alpha = 1$).** Sans utiliser le théorème de Steuerwald, montrer qu'aucun OPN avec $\alpha = 1$ ($n = p m^2$) ne peut vérifier $\sigma(m^2) = p$ (i.e. $d = 1$).
- **Exercice 4 (Somme des inverses des diviseurs propres).** Montrer que si $n$ est un OPN, alors il n'existe aucun diviseur propre $a \mid n$ ($a < n$) tel que $a$ soit parfait. En déduire que tout OPN $n$ est **primitif abondant-frontière** au sens où $I(n/q) < 2$ pour tout premier $q \mid n$.
- **Exercice 5 (Le mur du $1/2$ pour les parfaits pairs).** Montrer que tout nombre parfait **pair** $n$ vérifie
  $$6n \le \operatorname{rad}(n)^2 < 8n,$$
  avec égalité à gauche si et seulement si $n = 6$. En déduire que s'il existe une infinité de nombres premiers de Mersenne, aucune borne de la forme $\operatorname{rad}(n) \le C n^{\theta}$ avec $\theta < 1/2$ ne peut valoir pour tous les nombres parfaits.

---

### Corrigés synthétiques

- **Corrigé 1 :** Si $3 \cdot 5 \cdot 11 \cdot 13 \mid n$, comme $3 \equiv 11 \equiv 3 \pmod 4$, on a $3^2 \mid n$ et $11^2 \mid n$, tandis que $5 \mid n$ et $13 \mid n$. Donc $3^2 \cdot 5 \cdot 11^2 \cdot 13 \mid n$, d'où :
  $$I(n) \ge I(3^2)I(5)I(11^2)I(13) = \frac{13}{9} \cdot \frac{6}{5} \cdot \frac{133}{121} \cdot \frac{14}{13} = \frac{2 \cdot 133 \cdot 14}{3 \cdot 5 \cdot 121} = \frac{3724}{1815} > 2$$
  (car $2 \times 1815 = 3630 < 3724$). Contradiction !
- **Corrigé 2 :** Comme $\alpha$ est impair, $\frac{p+1}{2} = 3$ divise $m^2$, donc $3 \mid m$. On a donc $3 \cdot 5 = 15 \mid n$. D'après le théorème de Sylvester ($105 \nmid n$), on en déduit immédiatement $7 \nmid n$.
- **Corrigé 3 :** Supposons $\sigma(m^2) = p$. Comme $m > 1$ (Proposition 2.2), $m$ possède au moins un facteur premier $q$, et $\sigma(q^{2 v_q(m)}) > 1$ divise $\sigma(m^2) = p$. Comme $p$ est **premier**, on a forcément $\sigma(q^{2 v_q(m)}) = p = \sigma(m^2)$. Par multiplicativité (et stricte supériorité à $1$ de tout autre facteur), $m$ n'a aucun autre facteur premier : $m = q^e$, donc $n = p q^{2e}$ vérifie $\omega(n) = 2$, contradiction avec le Théorème 3.1 ($\omega(n) \ge 4$). *(Là encore, c'est la primalité de $p$ qui tue le cas !)*
- **Corrigé 4 :** Si $a \mid n$ avec $a < n$, la Proposition 1.3 donne $I(a) < I(n) = 2$, donc $a$ est strictement déficient (jamais parfait). En particulier, pour tout premier $q \mid n$, $a = n/q$ est un diviseur strict, donc $I(n/q) < 2$.
- **Corrigé 5 :** Par Euclide–Euler (Théorème 1.4), $n = 2^{r-1} M$ où $M = 2^r - 1 \ge 3$ est premier impair. Donc $\operatorname{rad}(n) = 2M$, $\operatorname{rad}(n)^2 = 4M^2$ et $n = \frac{M+1}{2} M$. Le quotient vaut :
  $$\frac{\operatorname{rad}(n)^2}{n} = \frac{8M}{M + 1} = 8 - \frac{8}{M + 1}.$$
  Puisque $M \ge 3$, on a $0 < \frac{8}{M+1} \le 2$, d'où $6 \le \frac{\operatorname{rad}(n)^2}{n} < 8$, avec égalité $6n = \operatorname{rad}(n)^2$ exactement lorsque $M = 3$, i.e. $n = 6$. Si une infinité de $M$ sont premiers, $n \to +\infty$ avec $\operatorname{rad}(n) \ge \sqrt{6}\,n^{1/2}$, ce qui contredit $\operatorname{rad}(n) \le C n^\theta$ dès que $\theta < 1/2$.

---

## 7. Correspondance avec la formalisation Lean 4 de ce dépôt

Tous les théorèmes démontrés dans ce cours sont formellement vérifiés sans `sorry` en Lean `v4.37.0` dans ce dépôt :

| Résultat du cours | Fichier Lean 4 |
| :--- | :--- |
| Théorème d'Euclide–Euler (cas pair) | [`PerfectNumber/Basic.lean`](../PerfectNumber/Basic.lean) |
| Forme d'Euler ($n = p^\alpha m^2$) | [`assumptions/Assumptions/Proofs/Euler.lean`](../assumptions/Assumptions/Proofs/Euler.lean) |
| Sylvester ($105 \nmid n$, $\omega(n) \ge 5$) | [`assumptions/Assumptions/Proofs/Sylvester.lean`](../assumptions/Assumptions/Proofs/Sylvester.lean), [`SylvesterOmega.lean`](../assumptions/Assumptions/Proofs/SylvesterOmega.lean) |
| Touchard / Holdener | [`assumptions/Assumptions/Proofs/Touchard.lean`](../assumptions/Assumptions/Proofs/Touchard.lean) |
| Dickson (finitude) et Nielsen ($n < 2^{4^{\omega(n)}}$) | [`assumptions/Assumptions/Proofs/Dickson.lean`](../assumptions/Assumptions/Proofs/Dickson.lean), [`Nielsen.lean`](../assumptions/Assumptions/Proofs/Nielsen.lean) |
| Acquaah–Konyagin ($P_1(n)^3 < 3n$) | [`assumptions/Assumptions/Proofs/AcquaahKonyagin.lean`](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean) |
| Hornfeck–Wirsing (densité nulle) | [`assumptions/Assumptions/Proofs/HornfeckWirsing.lean`](../assumptions/Assumptions/Proofs/HornfeckWirsing.lean) |
| Bang–Zsigmondy et Steuerwald (1937) | [`strategy/Strategy/Proofs/CyclotomicAndGraph.lean`](../strategy/Strategy/Proofs/CyclotomicAndGraph.lean) |
| Servais–Grün, Zelinsky et raffinement de Roberts | [`strategy/Strategy/Proofs/GrunAndMinFac.lean`](../strategy/Strategy/Proofs/GrunAndMinFac.lean), [`ZelinskyAndRoberts.lean`](../strategy/Strategy/Proofs/ZelinskyAndRoberts.lean) |
| Spoof de Descartes & inégalités sur le radical | [`strategy/Strategy/Proofs/RadicalAndSpoof.lean`](../strategy/Strategy/Proofs/RadicalAndSpoof.lean), [`RadicalRegimeCore.lean`](../strategy/Strategy/Proofs/RadicalRegimeCore.lean) |
| État de l'art, avancées et frontière ouverte du dépôt | [`docs/CURRENT_STATUS.md`](CURRENT_STATUS.md), [`docs/THEOREM_INDEX.md`](THEOREM_INDEX.md) |
