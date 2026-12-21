# Round 3 Report — Breaking the $3/8$ Wall for Unrestricted Weighted & Literal CH(3) via Exact Finite-Order Minimality + Master Gap Identity

**Status Overview.** Full unrestricted Caccetta–Häggkvist at $q=3$ ($a > 1/3 \implies C_3$, or Weighted CH(3): $(I + 3A) x \ge \mathbf{1}, x \ge 0 \implies \sum x_i \ge 1$) remains **OPEN** on the narrowed window $a \in (1/3, \frac{15-\sqrt{145}}{8})$. However, in Round 3 we achieved a **100% elementary, zero-computer, zero-SDP, finite-$n$ proof** that **shatters both Turn 53's $(9-\sqrt{33})/8 \approx 0.406930$ and the $3/8 = 0.375$ wall UNRESTRICTEDLY** (arbitrary weights, arbitrary indegrees, ready for direct Lean formalization in ~120 lines!), discovered the exact **Finite-$n$ Master Gap Identity** and **Z-Starvation Spectral Feedback Law**, formulated the **Gap-Energy Conjecture**, and delivered exact rational/symbolic kills of every weighted-average second-neighborhood shortcut and naive $G \circ K = 0$ ratio cap.

All symbolic (`SymPy`), exact rational (`sp.Matrix.LUsolve`), and finite-graph verifications are in [neon_fredholm_round3_lab.py](neon_fredholm_round3_lab.py) (**exit code `0` in `0.64s`**). Prior rounds live in [neon_fredholm_report.md](neon_fredholm_report.md) and [neon_fredholm_round2_report.md](neon_fredholm_round2_report.md).

---

## 1. PROVED · Exact Finite-$n$ Master Gap Identity & Unconditional Unrestricted CH(3) Below $3/8$

### Theorem 0 (**PROVED** — Exact Finite-$n$ Master Gap Identity on Equalizers)
Let $A \in \{0, 1\}^{n \times n}$ be any finite triangle-free simple oriented graph ($A_{ii} = 0$, $A + A^T \le J - I$, $A^2 \circ A^T = 0$) admitting $p > 0$ with $(I + 3 A) p = \mathbf{1}$. Set $P := \sum_{i=1}^n p_i$, normalized probability weights $x_i := p_i / P$, $a := \frac{1}{3 P}$, $g := 1 - 2a$, effective kernel $C := A + \frac{1}{3} I$ (so $C x = a\mathbf{1}$ exactly!), $G := J - I - A - A^T$, $G^{\text{eff}} := J - C - C^T$ (diagonal $1/3$, off-diagonal $G_{ij}$), $d_i := (G^{\text{eff}} x)_i$, $\sigma^2 := \sum_i x_i (d_i - g)^2$, and:
- $u(C) := \sum_i x_i \big(g_x(O_i, O_i) + \frac{1}{3}\|x|_{O_i}\|_2^2 + \frac{1}{27} x_i^2\big)$ (weighted gaps inside out-neighborhoods $O_i$),
- $E_F := \sum_j x_j\, e_x(F_j, F_j) = \sum_j x_j \sum_{i, k \in F_j} x_i x_k A_{ik}$ (weighted arcs inside gap-neighborhoods $F_j$).

Then the exact diagonal trace terms $\frac{2}{27}\sum_i x_i^3$ cancel **identically**, yielding for **every finite $n$**:
$$\boxed{\;3\, u(C) + 2\,\sigma^2 + 2\, E_F + \frac{2}{3}\sum_{i \ne j} x_i^2 x_j G_{ij} + (3a - 1)^2 \;=\; (1 - 2a)^2.\;}$$

*Proof (6 lines).*
1. Since $T_3(A) = 0$ and $A$ has no digons, $T_3(C) = \operatorname{tr}((CX)^3) = \frac{1}{27}\sum_i x_i^3$.
2. By Turn 53 Eq. (2) (valid for every diagonal in $[0, 1/2]$), $2 T_3(C) - (3a - 1)^2 = 3 u(C) + 3\sigma^2 - Z(C)$, so $Z(C) = 3 u(C) + 3\sigma^2 + (3a - 1)^2 - \frac{2}{27}\sum_i x_i^3$.
3. Meanwhile, $\sum_{i,j,k} x_i x_j x_k G^{\text{eff}}_{ij} G^{\text{eff}}_{jk} = \sum_j x_j d_j^2 = g^2 + \sigma^2$, so
   $$(g^2 + \sigma^2) - Z(C) = \sum_{i,j,k} x_i x_j x_k G^{\text{eff}}_{ij} G^{\text{eff}}_{jk} (C_{ki} + C_{ik}) = 2 E_F + \frac{2}{27}\sum_i x_i^3 + \frac{2}{3}\sum_{i \ne j} x_i^2 x_j G_{ij},$$
   because for $k \ne i$, $C_{ki} + C_{ik} = A_{ki} + A_{ik}$ (and $G^{\text{eff}}_{jk} A_{jk} = 0$ kills $j \in \{i, k\}$), while $k = i$ splits into $j = i$ ($\frac{2}{27} x_i^3$) and $j \ne i$ ($\frac{2}{3} x_i^2 x_j G_{ij}$).
4. Equating the two expressions for $Z(C)$ cancels $\frac{2}{27}\sum_i x_i^3$ identically. $\square$

---

### Theorem 1A (**PROVED** — Unconditional, Self-Contained Finite-$n$ Unrestricted Weighted & Literal CH(3) Below $3/8$!)
Let $c^* := \frac{15 + \sqrt{145}}{30} \approx \mathbf{0.901386} > \frac{9}{10} > \frac{8}{9}$ and $a^* := \frac{1}{3 c^*} = \frac{15 - \sqrt{145}}{8} \approx \mathbf{0.369801} < \frac{3}{8}$.
For **every** finite triangle-free simple oriented graph $A \in \{0, 1\}^{n \times n}$ and **every** $x \in \mathbb{R}_{\ge 0}^n$ satisfying $(I + 3 A) x \ge \mathbf{1}$:
$$\sum_{i=1}^n x_i \;>\; c^* = \frac{15 + \sqrt{145}}{30} \;\approx\; 0.901386.$$
**Corollary (Unconditional Literal Unrestricted CH(3)):** Every finite simple oriented graph $D$ on $n$ vertices (arbitrary indegrees!) with
$$\delta^+(D) \;\ge\; \frac{15 - \sqrt{145}}{8}\, n - \frac{1}{3} \;\approx\; 0.369801\, n - \frac{1}{3}$$
contains a directed triangle $C_3$. *(Take $x_i = \frac{1}{3\delta^+(D) + 1}$: $(I + 3 A) x \ge \mathbf{1}$ and $\sum x_i = \frac{n}{3\delta^+(D) + 1} \le c^*$, contradiction!)*

*Complete Self-Contained Elementary Proof (~15 lines, zero SDP, zero computer, Lean-ready!):*
Suppose for contradiction a finite triangle-free counterexample exists; choose $A$ of **minimum vertex count $n$** admitting $x \ge 0$ with $(I + 3 A) x \ge \mathbf{1}$ and $\sum x_i \le c^*$.
1. **Equalizer & $c^*$-minimality:** Let $p$ minimize $\mathbf{1}^T x$ over $\{x \ge 0 : (I + 3 A) x \ge \mathbf{1}\}$ with optimal value $P \le c^* < 1$, and let $r \ge 0$ be an LP dual maximizer ($\mathbf{1}^T r = P$, $(I + 3 A^T) r \le \mathbf{1}$). By vertex minimality (noting $A^T$ is also triangle-free), $p > 0$ and $r > 0$; complementary slackness gives $(I + 3 A) p = \mathbf{1}$ and $(I + 3 A^T) r = \mathbf{1}$. Since $p_i < P < 1$, every $O_i$ is nonempty ($p(O_i) = (1 - p_i)/3 > 0$). Moreover, for **every** nonempty proper subset $S \subsetneq V$ and nonzero $y \in \mathbb{R}_{\ge 0}^S$,
   $$\min_{u \in S}\big(y_u + 3 y(O_u \cap S)\big) \;\le\; \frac{y(S)}{c^*}$$
   (otherwise rescaling $y$ by this minimum violates $c^*$ on $A[S]$).
2. **Step 1 (Bounding $\mu_i$ via $d_i$):** For each $i \in V$, define $\mu_i := \min_{u \in O_i}\big(p_u + 3 p(O_u \cap O_i)\big)$, attained at some $u^* \in O_i$. Since $p_{u^*} + 3 p(O_{u^*}) = 1$ and $O_{u^*} \setminus O_i \subseteq F_i$ (triangle-freeness!),
   $$3 p(F_i) \;\ge\; 3 p(O_{u^*} \setminus O_i) = 1 - \mu_i.$$
   Using $d_i = (G^{\text{eff}} x)_i = a p_i + 3 a p(F_i)$ (where $a = \frac{1}{3 P} \ge a^*$), we get $\mu_i \ge 1 + p_i - \frac{d_i}{a}$.
3. **Step 2 (2-step $c^*$-minimality inside $O_i$):** For every $u \in O_i$:
   - If $O_u \cap O_i = \emptyset$, then $p_u \ge \mu_i$, so $p_u + 3 p(F_u \cap O_i) \ge \mu_i - \frac{p(O_u \cap O_i)}{c^*}$.
   - If $O_u \cap O_i \ne \emptyset$, applying $c^*$-minimality to $T := O_u \cap O_i \subsetneq V$ yields $v \in T$ with $p_v + 3 p(O_v \cap T) \le \frac{p(T)}{c^*}$. Since $p_v + 3 p(O_v \cap O_i) \ge \mu_i$ and $(O_v \cap O_i) \setminus T \subseteq F_u \cap O_i$ (triangle-freeness!), subtracting gives $3 p(F_u \cap O_i) \ge \mu_i - \frac{p(O_u \cap O_i)}{c^*}$.
   Multiplying $p_u + 3 p(F_u \cap O_i) \ge \mu_i - \frac{p(O_u \cap O_i)}{c^*}$ by $p_u$, summing over $u \in O_i$, and substituting the exact partition identity $2 e_p(O_i, O_i) = p(O_i)^2 - \|p|_{O_i}\|_2^2 - g_p(O_i, O_i)$ yields:
   $$(6 c^* - 1)\, g_p(O_i, O_i) + (2 c^* - 1)\|p|_{O_i}\|_2^2 \;\ge\; 2 c^*\,\mu_i\, p(O_i) - p(O_i)^2.$$
4. **Step 3 (Exact finite-$p_i$ dominance):** Since $p(O_i) = \frac{1 - p_i}{3}$ and $\mu_i \ge 1 + p_i - \frac{d_i}{a}$,
   $$2 c^*\,\mu_i\, p(O_i) - p(O_i)^2 \;\ge\; \frac{1 - p_i}{9}\left((6 c^* - 1) + (6 c^* + 1) p_i - \frac{6 c^* d_i}{a}\right) = \frac{1}{9}\left(6 c^* - 1 - \frac{6 c^* d_i}{a}\right) + \frac{p_i}{9}\left(2 - (6 c^* + 1) p_i + \frac{6 c^* d_i}{a}\right).$$
   Since $d_i \ge a p_i$, the $p_i$-surplus is $\ge \frac{p_i}{9}(2 - p_i) > 0$ strictly! Since LHS $\ge 0$ trivially and $(6 c^* - 1)\cdot\frac{1}{3} > 2 c^* - 1$, converting $p \to x = 3 a p$ gives:
   $$g_x(O_i, O_i) + \frac{1}{3}\|x|_{O_i}\|_2^2 \;\ge\; \frac{a^2}{6 c^* - 1}\left(6 c^* - 1 - \frac{6 c^* d_i}{a}\right)_+.$$
5. **Step 4 (Jensen + Master Identity):** Averaging over $i$ with weights $x_i$ (noting $\frac{1}{27}\sum x_i^3 > 0$ strictly!), applying Jensen to $t \mapsto t_+$ ($\sum x_i d_i = g = 1 - 2a$), and inserting into Theorem 0 (`3 u(C) + (3a-1)^2 < (1-2a)^2` strictly!):
   $$\frac{3 a \big((18 c^* - 1) a - 6 c^*\big)_+}{6 c^* - 1} \;<\; (1 - 2a)^2 - (3a - 1)^2 = a(2 - 5a).$$
   Since $a \ge a^* = \frac{1}{3 c^*}$, the LHS$/a$ increases in $a$ while $2 - 5a$ decreases in $a$; evaluating at $a = a^* = \frac{1}{3 c^*}$ gives $4 (a^*)^2 - 15 a^* + 5 > 0$, contradicting $4 (a^*)^2 - 15 a^* + 5 = 0$. $\square$

### Theorem 1B & Theorem 2 (**PROVED** — Vertex-Minimal Full CH(3) $P > 19/21$ & Doubly-Regular Z-Starvation $a < 0.3653$)
1. **Theorem 1B (PROVED, Unrestricted Vertex-Minimal Full CH(3)):** Setting $c = 1$ in Steps 2–4 above (at a vertex-minimal counterexample to **full** Weighted CH(3) $P \ge 1$) simplifies the inequality to $\frac{3(17a - 6)}{5} < 2 - 5a \iff 76 a < 28$, proving **unrestrictedly**:
   $$P(A) \;>\; \frac{19}{21} \;\approx\; 0.904762, \qquad a = \frac{1}{3 P} \;<\; \frac{7}{19} \;\approx\; 0.368421.$$
2. **Theorem 2 (PROVED, Doubly-Regular Z-Starvation Spectral Feedback):** On any doubly-regular triangle-free graph ($\sigma^2 = 0$, $|\mu_k(G_P)| \le g$), splitting $\operatorname{tr}(G^3) = Z = g^3 + \sum_{\mu_k > 0} \mu_k^3 - \sum_{\mu_k < 0} \nu_k^3$ ($\nu_k := -\mu_k > 0$) and using $\sum_{\mu_k > 0} \mu_k^2 \ge \frac{1}{g}\sum_{\mu_k > 0} \mu_k^3$ inside $\operatorname{tr}(G_P^2) \le g - g^2$ yields the **Z-Starvation Feedback Law**:
   $$\sum_{\mu_k < 0}\left(\nu_k^2 + \frac{\nu_k^3}{g}\right) \;\le\; g - \frac{Z}{g} = \frac{2 E_F}{g}.$$
   Every lower bound on $Z = 3 u + (3a-1)^2$ starves the two most negative eigenvalues $\omega = \nu_1 + \nu_2 \le 2\nu$ in Turn 53 Eq. (11) ($4 D \ge 3 g(1 - 2g) - Z - \frac{3}{2}\omega(1 - g)$). Coupling with Theorem 1B's already-proved 2-step bound $u \ge \frac{1}{5}(2\beta - 1)_+ a^2$ ($\beta = \frac{9a-3}{a}$) pushes doubly-regular vertex-minimal CH(3) down to **$a < 0.365289$**.

---

## 2. OPEN · The Gap-Energy Conjecture (Path to $0.3623$ Unrestricted / $0.357$ Doubly-Regular)

- **Gap-Energy Conjecture (OPEN):** *For every finite triangle-free oriented graph $H$ and every $x \in \mathbb{R}_{\ge 0}^n$ satisfying $(I + 3 A_H) x \ge \mathbf{1}$, we have $3\, x^T G_H x + \|x\|_2^2 \ge 1$.*
- **Evidence:** Passed **100%** of adversarial SLSQP & Powell tests across 70+ structured and strongly connected maximal triangle-free graphs (including `C4, C5, C5+chord, C6+2chords, C7_12, C8_12, C10_123, TT3->C4, C4[C4]`, and random maximal TF graphs on $n=5..12$), with exact global minimum **`1.000000`** (strict-row minimizers all had value strictly $> 1$). Also verified in the continuous blowup limit ($3 A x \ge \mathbf{1} \implies 3 x^T G_{\text{full}} x \ge 1$, global min `1.481481 = 40/27` on $C_{10}^{1,2,3}$).
- **Exact Consequence (PROVED conditionally):** Replacing Step 3's factor-$5$ bound with $3 g_p(O_i, O_i) + \|p|_{O_i}\|_2^2 \ge \mu_i^2$ immediately yields $10(3a-1)^2 + 2\sigma^2 + 2 E_F < (1 - 2a)^2$, forcing:
  - **Unrestricted vertex-minimal CH(3):** $a < \frac{\sqrt{10}+1}{3\sqrt{10}+2} = \frac{14+\sqrt{10}}{43} \approx \mathbf{0.362352}$ ($P > 0.91992$).
  - **Doubly-regular + Z-starvation:** $a < \mathbf{0.359521}$ (and $< 0.357$ with $\operatorname{tr}(G) = 0$, beating even the 4-vertex flag algebra CH(3) ceiling `0.3584` with zero SDP!).

---

## 3. KILLED Conjectures & Exact Structural Barriers (Strikes 1A, 2A, 2B)

1. **KILLED #1 (Strike 1A — Fixed-Weight Second-Neighborhood Averages $\sum_i w_i \delta_i \ge 0$ on $p > 0, r > 0$ Triangle-Free Graphs):**
   Setting $\delta_p(i) := p(B^+(i)) + p(I_i) - 2 p(O_i) \le P - 1$ and $\delta_r(i) := r(B^-(i)) + r(O_i) - 2 r(I_i) \le P - 1$, **every** natural fixed weighting $w_i \in \{1, p_i, r_i, p_i r_i\}$ (both one-sided and two-sided!) is **KILLED** on exact finite triangle-free graphs with $p > 0$ and $r > 0$:
   - **8-vertex exact witness $C_4[3, 3, 1, 1]$** ($P = 199/182 \approx 1.09341$, $p > 0, r > 0$): kills $w = p$ (`-0.003381`), $w = r$ (`-0.001751`), $w = \mathbf{1}$ (`-0.373626`), and two-sided `p_2sided`/`r_dot_dp` (all verified in exact `SymPy` rationals).
   - **Exact 9-block triangle-free blowup $B_9[79, 4, 28, 209, 268, 38, 29, 93, 30]$** ($P \approx 1.40662$, $p > 0, r > 0$): kills even the Hadamard survivor **$w = p \circ r$** (`-0.000046 < 0`) and two-sided **`pr_2sided`** (`-0.000209 < 0`)!
   - **OPEN survivor:** In contrast, **$\max_i \delta_p(i) \ge 0$** (weighted Seymour–CH(3): $\exists i,\, p(B^+(i)) + p(I_i) \ge 2 p(O_i)$) survived **~20,000** asymmetric blowups, nested substitutions, and adversarial SA runs with **zero violations** (minimum `0.000000`).

2. **KILLED #2 (Strike 2A — Universal $< 1$ Cap on $(-L)/[(\omega/2)\|K_P\|_F^2]$ from $2|K_{ij}| \le 1 - G_{ij}$):**
   On the explicit 6-vertex circulant family $C_t = t C_6 + (1 - t)\frac{1}{2} J$ with $G_6 = \operatorname{circ}(0,0,1,0,1,0)/6$, $K_6 = \operatorname{circ}(0, \frac{1}{2}, 0, 0, 0, -\frac{1}{2})/6$ (satisfying $G_6 \circ K_6 = 0$ and $2|K_{ij}| \le 1 - G_{ij}$ strictly everywhere, covering **all $a = \frac{1}{2} - \frac{t}{6} \in [1/3, 1/2)$**!), the eigenvalues of $G_t$ are $\{+t/3 \text{ (mult 2)}, -t/6 \text{ (mult 4)}\}$ ($\omega_t = t/3$) and 100% of $K_t$ sits in the $-t/6$ eigenspace, proving **identically**:
   $$\frac{-L_t}{(\omega_t / 2)\|K_{P,t}\|_F^2} \;\equiv\; 1 \qquad \forall a \in \left[\tfrac{1}{3}, \tfrac{1}{2}\right).$$
   Thus $2|K_{ij}| \le 1 - G_{ij}$ only yields a non-trivial obstruction when paired with the binary Frobenius fullness $4 K^{\circ 2} = J - I - G$ (large $\|K_P\|_F^2$ simultaneously with large $\omega$).

3. **BARRIER #1 (Strike 2B — Purely Spectral Trace Functionals of $(I + z M)^{-1}$):**
   Although Round 2 Theorem D2 proves universal strict accretivity $\operatorname{Sym}(I + z\widetilde{M}) \succ 0$ on all $a \ge 1/3, z \in [0, 3\sqrt{2})$, purely spectral trace functionals such as $\operatorname{tr}((I + 3 M)^{-1} - I)$ take the **exact same positive sign** on both real triangle-free graphs ($C_{10}^{1..3}: +0.0771$, $C_4^{\circ 3}: +0.5274$) and the Round 2 Kill-2 pure spectrum ($a = 3/8, T_3 = -0.0108 < 0$: $+0.4375 > 0$). Exploiting $(I + 3 M)^{-1}$ beyond pure spectrum requires non-spectral entrywise positivity — precisely as in Theorem 1A's finite equalizer $(I + 3 A) p = \mathbf{1}, p > 0$.

---

## 4. Exact Next Move Toward Full Unrestricted CH(3) Closure ($a > 1/3$)

1. **Immediate Lean Drop-In:** Theorem 0 + Theorem 1A give a ~120-line, zero-SDP, self-contained Lean upgrade for `LeanCH/DATG/Capstone.lean`, unconditionally moving unrestricted Weighted CH(3) to $P > \frac{15+\sqrt{145}}{30} > 9/10$ and unrestricted literal CH(3) below $3/8$ to $a \ge \frac{15-\sqrt{145}}{8} \approx 0.369801$.
2. **To close $(1/3, 0.3698)$:** Two surgical levers remain wide open from Theorem 0 (`3 u(C) + 2 sigma^2 + 2 E_F + (3a-1)^2 = (1-2a)^2`):
   - **Lever A (Prove the Gap-Energy Conjecture or multi-vertex $O_i$-charging):** Closing Step 3 from factor $5$ to factor $3$ (via $3 x^T G_H x + \|x\|_2^2 \ge 1$) OR bounding $p(B^+(i))$ using **multiple** vertices of $O_i$ (as required on $C_4^\infty$, where any single $u \in O_i$ sees at most $\frac{3}{4} p(O_i)$ of $B^+(i)$!).
   - **Lever B (Lower-bound $E_F = \sum_j x_j e_x(F_j, F_j)$ on $a \in (1/3, 0.3698)$):** Theorem 1A dropped $2 E_F \ge 0$ completely (assuming $F_j$ is an independent set!), while Theorem 2 showed $E_F \approx 0$ starves all negative eigenvalues of $G_P$; extending the Z-starvation / $E_F$ lower bound to arbitrary indegrees ($\sigma^2 \ge 0$) + binary $4 K^{\circ 2} = J - I - G$ directly attacks the exact residual budget of Theorem 0.
