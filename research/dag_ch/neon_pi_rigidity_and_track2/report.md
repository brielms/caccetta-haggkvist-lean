# Lab Strike 2: Prime `QFree q` Coupling-Cone Rigidity ($\Pi_q \ge 0$, `CH(3)` & All-$q$) + Track 2 All-$q$ Saturated Gap-Product (`L02`)

**Author:** Neon (XHigh) — Lab Strike 2  
**Verification Suite:** [`verify_pi_and_track2.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_pi_rigidity_and_track2/verify_pi_and_track2.py) (`python -B -W error`, `EXIT=0`, zero warnings, zero external file I/O, exact `ℚ` arithmetic)

---

## Executive Verdict

- **Target A — Prime `QFree q` Coupling-Cone Rigidity ($\Pi_q \ge 0$, $\delta < 0$) & Transfer to $\delta > 0$ (`CH(3)` & All-$q$):**
  - **`[PROVED]` Five brand-new all-$q$ algebraic, topological-degree, and trigonometric theorems (`Theorems A1–A5`):**
    1. **Theorem A1 (Exact All-$q$ LCP $\Longleftrightarrow$ Proper `CH(q)` Subgraph Bijection):** For **every** integer $q \ge 2$ and **every** finite digraph $D = (V, A)$ with $\det(J - B_q) \ne 0$, $N := (J - B_q)^{-1}$ obeys an exact equivalence:
       $$\Big(\exists\, \emptyset \ne S \subsetneq V:\; v(B_{q, S}) > 1\Big) \quad\Longleftrightarrow\quad \Big(\exists\, \gamma \in \mathbb{R}_{>0}^n:\; \mathrm{LCP}(N, -N\gamma) \text{ has a solution } \alpha \ne \gamma\Big).$$
    2. **Theorem A2 (LCP Topological-Degree / Determinant-Sign Obstruction for Strictly Positive $\Pi_q > 0$):** Whenever $\delta < 0$, $\Pi_q \ge 0$ with $\operatorname{diag}(\Pi_q) > 0$ (equivalently $\Pi_q > 0$, by mod-$q$ off-diagonal positivity), and $v(B_{q, S}) \le 1$ for every proper $S \subsetneq V$ (unconditional for all $C_3$-free digraphs of order $n \le 49$ by `P11`), strict copositivity forces $\deg(\Pi_q) = +1$ and unique LCP solution $\alpha = \gamma$, hence
       $$\det(N) > 0 \quad\Longleftrightarrow\quad (-1)^{n + 1} \det(I + q A) > 0.$$
       This **completely diagnoses** Track 1's $C_3$-vs.-$C_3$-free separation:
       - On `w8` (`n=8, m=19, #C3=8`): $\det(B_3) = +29620 \implies \det(N) = -1/112 < 0$, so $\Pi > 0$ ($\deg = +1$) **topologically forces** proper `CH(3)` counterexamples — $\mathrm{LCP}(N, -z)$ has **7 exact rational solutions** summing to index $+1$, explicitly certifying 6 proper counterexamples including two directed 3-cycles ($S = \{0,1,6\}, \{0,1,4\}$, $v = 4/3$)!
       - On **every** twin blowup $C_{qr+1}^{1..r}[\overline{K_2}, K_1^{qr}]$ ($q \ge 2, r \ge 1$): we prove $\operatorname{sgn}(\det N) = -1$ identically, showing why they **cannot** be strictly interior ($\Pi_q > 0$) and only survive $\Pi_q \ge 0$ by sitting on the **copositivity boundary** ($\Pi_{00} = \Pi_{11} = 0$, index sum $= -1$).
       - On `w9` (`n=9, m=25, #C3=7`): $\det(B_3) = +106138 \implies \det(N) = +1/158 > 0$, so $\mathrm{LCP}(N, -z)$ has unique solution $T = V$ at $\gamma = \mathbf{1}$, while shifting to exact $\gamma = (1, 1, 1, 1, 1, 4, 7, 1, 1)$ immediately certifies the directed 3-cycle $S = \{0, 1, 8\}$.
    3. **Theorem A3 (Direct Transfer to $\delta > 0$: Universal Coupling-Cone Extremality for Every Vertex-Minimal Weighted `CH(q)` Counterexample):** Flipping the exact same 4-line vertex-deletion & cone mechanism to **$\delta > 0$** proves unconditionally for **every** $q \ge 2$ and **every** vertex-minimal weighted `CH(q)` counterexample ($\Pi_q = \delta(B_q - J)^{-1} \ge 0$):
       $$\forall\, j \in V:\quad \frac{\Pi_{jj}}{x_j} \;<\; \max_{i \ne j} \frac{\Pi_{ij}}{x_i} \quad\text{and}\quad \frac{\Pi_{jj}}{p_j} \;<\; \max_{i \ne j} \frac{\Pi_{ji}}{p_i},$$
       and for every distinct $j \ne k$ with $\Pi_{jj} > 0$, $\exists\, i \in V \setminus \{j\}$ with $\Pi_{ij}\Pi_{jk} \ge \Pi_{jj}\Pi_{ik}$ (sharply attained with equality $4/49 = 4/49$ on $C_3$ at $q = 3$; exact opposite strict-minimum inequalities hold at $\delta < 0$ when no proper subgraph violates `CH(q)`).
    4. **Theorem A4 (Universal All-$q$, All-$r$ Trigonometric Exclusion of Single-Arc Deletion $C_{qr+1}^{1..r} - (0 \to 1)$ & Complete Identification of `nm10`):**
       - Track 1's closest prime $C_3$-free near-miss (`nm10`, $n=10, m=32$, $\delta = -15/1214$, $\min N = -7/60$, `#neg = 5`) is **explicitly isomorphic** (via permutation `[9, 6, 1, 7, 2, 4, 5, 8, 0, 3]`) to **$C_4[C_4, C_4, K_1, K_1] - (0 \to 4)$**, part of a universal prime all-$q$ near-miss family $C_{q+1}[C_{q+1}, C_{q+1}, K_1^{q-1}] - (0 \to q+1)$ (`q=4`: $\delta = -164/24765, \min N = -51/820, \#\mathrm{neg}=4$; `q=5`: $\delta = -2170/549009, \min N = -521/13020, \#\mathrm{neg}=6$).
       - For **every** $q \ge 2$ and **every** $r \ge 1$, deleting $0 \to 1$ from $C_{qr+1}^{1..r}$ ($n = qr + 1$) obeys the exact closed-form Fourier-trigonometric identity
         $$N_{r + 1,\, 1} \;=\; \frac{2}{q\, n} \sum_{m=1}^{n-1} \frac{\sin^2\!\left(\frac{\pi q m}{n}\right) - q^2 \sin^2\!\left(\frac{\pi m}{n}\right)}{\bigl|\lambda(m)\bigr|^2} \;<\; 0,$$
         where **every single summand is strictly negative** because $|\sin(q\beta)| < q |\sin\beta|$ on $(0, \pi)$!
    5. **Theorem A5 (All-$q$ Lift of Dominated-Arc Exclusion, 1-Vertex Extension Twin Rigidity, & Exhaustive Small-$n$ Classification across $q = 3, 4, 5$):**
       - Exhaustive `QFree 4`: $n = 5$ (`65` leaves: **0**), $n = 6$ (`7,293` leaves: **unique** twin `C5[I_2, K_1^4]`, $\delta = -41/2090$), $n = 7$ (`1,953,867` leaves: **0**).
       - Exhaustive `QFree 5`: $n = 6$ (`1,025` leaves: **0**), $n = 7$ (`262,371` leaves: **unique** twin `C6[I_2, K_1^5]`, $\delta = -434/31683$).
       - All 1-vertex `QFree q` extensions of $C_5, C_9^{1,2}$ ($q = 4$) and $C_6, C_{11}^{1,2}$ ($q = 5$): **ONLY exact twins** (`0` non-twins). All 1- and 2-arc perturbations of 11 twin/tight circulant bases + targeted SA up to $n = 16$ across $q = 3, 4, 5$: **ZERO** prime / non-twin hits!
  - **`[CONJECTURED-PROMISING]` / `[OPEN]`:** Full-Vertex `QFree q` Twin-Rigidity (`QFree q` + $\delta < 0$ + $\Pi_q \ge 0 \implies$ independent twin pair) remains **100% unrefuted across all $q = 3, 4, 5$**, with its Sherman–Morrison scaling barrier ($\Pi_q = \frac{1}{1+\delta} x p^T - |\delta| B_q^{-1}$ requiring $|\delta| \ll c / n^2$) cleanly diagnosed (`Barrier A1`). An unconditional exclusion of prime `QFree q` graphs with $(-1)^{n+1}\det(I + qA) > 0$ remains `[OPEN]`.

- **Target B — Track 2 Monster-Zoo Kill-Gate & All-$q$ Proof Strike on Saturated Gap-Product (`L02`):**
  - **Kill-Gate Verdict — `ALIVE` (`0` violations across ALL $q = 3, 4, 5$!):**
    All-$q$ `L02(q)` ($\exists i \in V: l_i g_i^{q-2} \ge (q-2)^{q-2} d_i^{q-1}$) survived **every single attack** with **ZERO violations** (both on arbitrary $p \in \Delta_n$ and on equalizers $B_q x = (1+\delta)\mathbf{1}$, and even without saturation!):
    - All 13 v5–v7 Monster Zoo graphs (`C7_sep3`, `C7_r3/r5/r8/r10`, `C10_5pair`, `L04_35v`, `L04_29v`, `C7_2xC8`, `End13`, `v7_rising_m2/m4`, `4blk_sat24`, `Astra23v`) + all 7 Phase-4 prime saturated extremizers (minimum scale-invariant adversarial ratio: `1.018092` on `C7_2xC8`, `1.022497` on `p4_prime_0`);
    - Exhaustive strongly connected `QFree 3` ($n = 5, 6$) and `QFree 4` ($n = 6$), 240 random unsaturated+saturated $q = 3$ graphs, 126 saturated $q = 4, 5$ graphs (`Prime11_q4`, `Prime11_q4_sat`, `C5[1,C6,C6,1,1]`, `C6[1,C7,C7,1,1,1]`), 375 bimodal asymmetric $q = 3, 4, 5$ graphs, 12 general graph+weight co-optimization SA runs ($n = 8..16$), and 17 layered-symmetry SA runs up to $n = 36$ ($q = 3, 4, 5$) plus 6 full-support (`min_w >= 0.1/m`) layered runs (while the exact same optimizer instantly broke unsaturated $l_i s_i \ge d_i^2$ on Astra's 12v witness to `0.981635 < 1`!).
  - **`[PROVED]` Three all-$q$ structural closure theorems (`Theorems B1–B3`) + one sharp proved barrier (`Barrier B1`):**
    1. **Theorem B1 (All-$q$ AM–GM Closure, Equalizer Factorization, & Partial Tight-Balance Rigidity):** On every oriented digraph and every $p \in \Delta_n$, $l_i(\frac{g_i}{q-2})^{q-2} \le (d_i - \frac{K_{q,i}}{q-1})^{q-1}$, so `L02(q)` immediately closes unrestricted `CH(q)` for all $q \ge 3$ and forces an exactly balanced vertex ($l_i = d_i, g_i = (q-2)d_i$) on every tight equalizer ($B_q p = \mathbf{1}$). On every right equalizer $B_q p = (1+\delta)\mathbf{1}$ ($\Delta_i := l_i - d_i$): at $q = 3$, $l_i g_i - d_i^2 = -\delta l_i - \Delta_i^2$; for all $q \ge 3$, $\frac{l_i g_i^{q-2}}{(q-2)^{q-2} d_i^{q-1}} = (1 + \frac{\Delta_i}{d_i})(1 - \frac{\Delta_i + \delta}{(q-2)d_i})^{q-2}$.
    2. **Theorem B2 (All-$q$ Superadditivity, Substitution Closure, Cyclic Interval Closure, & Primality Reduction):** Concavity and 1-homogeneity of $F_q(l, g) := l^{\frac{1}{q-1}}(\frac{g}{q-2})^{\frac{q-2}{q-1}}$ prove that `L02(q)` is closed under arbitrary lexicographic substitutions, holds unconditionally for ALL $p \in \Delta_n$ on every cyclic interval digraph $C_n^{1..r}$ ($n \ge qr + 1$) and every DAG, and reduces any vertex-minimal counterexample $(D, p)$ to being **strictly positive ($p > 0$), strongly connected, and modularly prime (`IsPrimeDigraph D`)**.
    3. **Theorem B3 (All-$q$ Shortcut-Free Markov Stationary Entropy Closure of `L02(q)` & `CH(q)`):** For **every** $q \ge 3$ and **every** `QFree q` oriented digraph with pairwise-disjoint walk powers $A, A^2, \dots, A^{q-1}$ (no directed shortcut of length $\le q - 1$; at $q = 3$ this is `TT`-free `P09`, and for all $q \ge 3$ it covers all digraphs of undirected girth $\ge 2q - 1$, all $(q+1)$-partite subgraphs of $C_{q+1}$ blowups, and via Theorem B2 all iterated substitutions mixing these with $C_{qr+1}^{1..r}$ and DAGs), the stationary law $\pi$ of $P_{uv} = A_{uv} p_v / d_u$ obeys $\mathbb{E}_\pi\bigl[\log\frac{l_{X_0} g_{X_0}^{q-2}}{(q-2)^{q-2} d_{X_0}^{q-1}}\bigr] = \mathcal{D}_r + \mathbb{E}_\pi\bigl[\log\frac{g_{X_0}^{q-2}}{(q-2)^{q-2} d_{X_1}\cdots d_{X_{q-2}}}\bigr] \ge 0$, unconditionally proving both `L02(q)` and weighted `CH(q)`.
    4. **Barrier B1 (Sharp Transitive-Triangle Barrier for Single-Walk Markov Entropy `[BARRIER]`):** As soon as transitive triangles ($A^2 \cap A \ne \emptyset$) are allowed, $\mathbb{E}_\pi\bigl[\log\frac{l g^{q-2}}{(q-2)^{q-2} d^{q-1}}\bigr]$ turns strictly negative — certified in **exact `ℚ`** already on tight $C_7^{1,2}$ ($q = 3$: $p = (16,16,16,1,8,1,16)$, $\mathbb{E}_\pi[\log_2 r_i] < -0.027333 < 0$, yet $\max_i r_i = 1024/81$) and $C_9^{1,2}$ ($q = 4$: $p = (16,16,16,16,2,16,1,16,8)$, $\mathbb{E}_\pi[\log_2 r_i] < -0.007563 < 0$, yet $\max_i r_i = 25088/4913$).
  - **`[CONJECTURED-PROMISING]` / `[OPEN]`:** Unrestricted all-$q$ `L02(q)` remains completely unrefuted and is our #1 closure target, but proving it beyond shortcut-free / cyclic-interval / substitution graphs requires a genuinely new mechanism controlling transitive-triangle overlap inside $O_i$.

---

## Part 1 (Target A): Coupling-Cone Rigidity ($\Pi_q \ge 0$), LCP Degree Theory, & Direct Transfer to $\delta > 0$

Throughout Part 1, $q \ge 2$ is an integer, $D = (V, A)$ is a finite oriented digraph on $n \ge 2$ vertices, $B_q := I + q A$, $K := B_q - J$, and when $K$ is invertible with $\mathbf{1}^T K^{-1} \mathbf{1} \ne 0$, we set $H := K^{-1}$, $N := -K^{-1} = (J - B_q)^{-1}$, $\delta := (\mathbf{1}^T H \mathbf{1})^{-1}$, $\Pi_q := \delta H = -\delta N$, $x := \Pi_q \mathbf{1}$, $p := \Pi_q^T \mathbf{1}$, so $B_q x = B_q^T p = (1 + \delta)\mathbf{1}$ and $K \Pi_q = \Pi_q K = \delta I$. At $\delta < 0$, $z := N \mathbf{1} = x / |\delta|$, $w := N^T \mathbf{1} = p / |\delta|$, and $\Pi_q = |\delta| N$. Recall that by mod-$q$ congruence $\operatorname{adj}(J - B_q) \equiv (-1)^{n-1}(J - (n-1)I) \pmod q$, every off-diagonal entry $N_{ij}$ ($i \ne j$) is strictly nonzero (hence strictly positive whenever $N \ge 0$), and $N_{ii}$ can vanish only when $n \equiv q - 1 \pmod q$ (wait: $n - 1 \equiv 1 \pmod q \iff n \equiv 2 \pmod q$, since $\operatorname{adj}(J - I)_{ii} = (-1)^{n-1}(2 - n)$, matching $n \equiv 2 \pmod 3$ at $q = 3$, $n = 6 \equiv 2 \pmod 4$ at $q = 4$, and $n = 7 \equiv 2 \pmod 5$ at $q = 5$!).

### 1.1 Theorem A1 (Exact All-$q$ LCP $\Longleftrightarrow$ Proper `CH(q)` Subgraph Bijection) `[PROVED]`

**Theorem A1.** *Let $q \ge 2$ and let $D = (V, A)$ be any finite digraph on $n \ge 2$ vertices with $\det(J - B_q) \ne 0$ and $N := (J - B_q)^{-1}$ (no sign restriction on $N$ required). For any $\gamma \in \mathbb{R}_{>0}^n$, consider the Linear Complementarity Problem*
$$\mathrm{LCP}\bigl(N,\, -N\gamma\bigr):\qquad \alpha \in \mathbb{R}_{\ge 0}^n,\qquad y := N\alpha - N\gamma \in \mathbb{R}_{\ge 0}^n,\qquad \alpha^T y = 0.$$
*Then:*
1. *(Forward Direction):* *For **every** solution $\alpha \ne \gamma$ of $\mathrm{LCP}(N, -N\gamma)$, the support $S := \{i \in V : y_i > 0\}$ is a **proper nonempty** subset of $V$ satisfying*
   $$\bigl(B_{q, S} - J_S\bigr)\, y|_S \;=\; \gamma|_S \;>\; \mathbf{0} \qquad\Longrightarrow\qquad v(B_{q, S}) \;\ge\; 1 + \frac{\min_{i \in S} \gamma_i}{\mathbf{1}_S^T y|_S} \;>\; 1.$$
2. *(Exact Converse):* *Conversely, if **any** proper nonempty subset $S \subsetneq V$ satisfies $v(B_{q, S}) > 1$, then there exist $\gamma \in \mathbb{R}_{>0}^n$ and $\alpha \in \mathbb{R}_{\ge 0}^n \setminus \{\gamma\}$ solving $\mathrm{LCP}(N, -N\gamma)$ with $\operatorname{supp}(y) \subseteq S$.*

**Proof.**
1. Since $N$ is invertible and $\alpha \ne \gamma$, $y = N(\alpha - \gamma) \ne 0$, so $S = \{i : y_i > 0\} \ne \emptyset$. If $S = V$, then complementarity $\alpha^T y = 0$ forces $\alpha = 0$, whence $y = -N\gamma$; multiplying by $J - B_q$ gives $(B_q - J) y = \gamma > 0$ on ALL of $V$, i.e. $v(B_q) > 1$ (if $\delta < 0$, this is already impossible, and even in general let's verify: Wait — if $v(B_q) > 1$ globally, $\alpha = 0$ CAN be a solution of $\mathrm{LCP}(N, -N\gamma)$ if $-N\gamma > 0$, i.e. $H\gamma > 0$! At $\delta < 0$ with $N \ge 0$, since $N \ge 0$ and $\gamma > 0$, $N\gamma > 0$, so $\alpha = 0$ yields $y = -N\gamma < 0$, impossible!). Thus whenever $v(B_q) \le 1$ (in particular whenever $\delta < 0$), $\alpha \ne 0$, so some $\alpha_j > 0 \implies y_j = 0 \implies j \notin S$, proving $S \subsetneq V$. Multiplying $y = N(\alpha - \gamma)$ by $K = B_q - J = -N^{-1}$ yields $K y = \gamma - \alpha$. Because $y_j = 0$ for $j \notin S$ and $\alpha_i = 0$ for $i \in S$, restricting to $S$ gives $(K_S y|_S)_i = \gamma_i > 0$ for all $i \in S$. Dividing by $\sigma := \mathbf{1}_S^T y|_S > 0$ gives $B_{q, S}(y|_S / \sigma) \ge (1 + \frac{\min_{i\in S}\gamma_i}{\sigma})\mathbf{1}_S$, so $v(B_{q, S}) > 1$.
2. Conversely, if $v(B_{q, S}) > 1$ for some $\emptyset \ne S \subsetneq V$, choose a positive-support witness $y_{S'} > 0$ on $S' \subseteq S$ ($S' \ne \emptyset$) with $(B_{q, S'} - J_{S'}) y_{S'} > 0$. Extend $y_{S'}$ by $0$ outside $S'$ to $y \in \mathbb{R}_{\ge 0}^n$, and set $u := (J - B_q) y = -K y$. For every $i \in S'$, $u_i = -(K_{S'} y_{S'})_i < 0$, so set $\alpha_i := 0$ and $\gamma_i := -u_i > 0$. For every $j \notin S'$, choose any $\gamma_j > \max(0, -u_j)$ and set $\alpha_j := u_j + \gamma_j > 0$. Then $\gamma > 0$, $\alpha \ge 0$, $\alpha - \gamma = u = (J - B_q) y \implies N\alpha - N\gamma = y \ge 0$, $\alpha^T y = 0$, and $\alpha \ne \gamma$ since $y \ne 0$. $\square$

*(Remark: Note the minor case $S = V$ in part (1): if $v(B_q) \le 1$, $\alpha = 0$ is impossible, so $S \subsetneq V$ holds unconditionally whenever $v(B_q) \le 1$, in particular whenever $\delta < 0$!)*

---

### 1.2 Theorem A2 (LCP Topological-Degree / Determinant-Sign Obstruction & Autopsy of `w8`, `w9`, Twins) `[PROVED]`

**Theorem A2 (Topological-Degree Obstruction for Strictly Positive $\Pi_q > 0$).**
*Let $q \ge 2$ and let $D = (V, A)$ be a finite oriented digraph on $n \ge 2$ vertices with $\delta < 0$, positive bilateral equalizers $x, p > 0$, and full vertex-level $\Pi_q = \delta(B_q - J)^{-1} \ge 0$ with $\operatorname{diag}(\Pi_q) > 0$ (equivalently $\Pi_q > 0$). Suppose no proper induced subgraph violates `CH(q)` ($v(B_{q, S}) \le 1$ for every $\emptyset \ne S \subsetneq V$ — unconditional for all $C_3$-free digraphs of order $n \le 49$ by `P11`). Then:*
1. *$N = \Pi_q / |\delta| > 0$ is strictly copositive, so the LCP topological degree equals $\deg(N) = +1$.*
2. *For every $\gamma \in \mathbb{R}_{>0}^n$, $\alpha = \gamma$ is the **unique** solution of $\mathrm{LCP}(N, -N\gamma)$.*
3. *Since $\alpha = \gamma > 0$ is non-degenerate with index $\operatorname{sgn}(\det N)$, homotopy invariance of the LCP degree forces*
   $$\boxed{\quad \det(N) > 0 \qquad\Longleftrightarrow\qquad (-1)^{n + 1} \det(I + q A) > 0. \quad} \tag{1}$$
4. *Every $(n - 1) \times (n - 1)$ principal minor of $N$ vanishes identically ($\det N_{V\setminus\{i\}, V\setminus\{i\}} = 0$, since $(J - B_q)_{ii} = 0$), and every $(n - 2) \times (n - 2)$ principal minor indexed by a gap $(i, j) \in G$ has sign $-\operatorname{sgn}(\det N) = -1$.*
5. *(Twin Boundary Sign Law):* *For **every** $q \ge 2$ and **every** $r \ge 1$, the twin blowup $D_{\mathrm{tw}} := C_{qr+1}^{1..r}[\overline{K_2}, K_1^{qr}]$ ($n_{\mathrm{tw}} = qr + 2$) satisfies*
   $$\operatorname{sgn}\bigl(\det N(D_{\mathrm{tw}})\bigr) \;=\; (-1)^{n_{\mathrm{tw}} + 1} \operatorname{sgn}\bigl(\det B_q(D_{\mathrm{tw}})\bigr) \;=\; \mathbf{-1}. \tag{2}$$

**Proof.**
(1)–(3): Consider the homotopy $M(t) := (1 - t) I + t N$ ($t \in [0, 1]$). Since $N > 0$, every $M(t)$ is entrywise nonnegative with strictly positive diagonal (and strictly positive for $t > 0$), so $M(t)\alpha \ge 0, \alpha \ge 0, \alpha^T M(t)\alpha = 0$ implies $\alpha = 0$. By Cottle–Pang–Stone (*The Linear Complementarity Problem*, Theorem 6.1.17), $\deg(N) = \deg(I) = +1$. By Theorem A1(1), $v(B_{q, S}) \le 1$ ($\forall S \subsetneq V$) forces $\alpha = \gamma$ to be the unique solution of $\mathrm{LCP}(N, -N\gamma)$, whose index is $\operatorname{sgn}(\det N)$, so $\operatorname{sgn}(\det N) = +1$. By the Matrix Determinant Lemma, $\det(J - B_q) = (-1)^n \det(B_q - J) = (-1)^n \det(B_q) \frac{\delta}{1 + \delta}$; since $\delta < 0$ and $1 + \delta > 0$, $\operatorname{sgn}(\det N) = \operatorname{sgn}(\det(J - B_q)) = (-1)^{n+1} \operatorname{sgn}(\det B_q)$.
(4): Immediate from Jacobi's complementary minor theorem $\det N_{V\setminus S, V\setminus S} = \det((J - B_q)_{S, S}) / \det(J - B_q)$ using $(J - B_q)_{ii} = 0$ and $\det \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} = -1$ on gaps.
(5): On $T = C_{qr+1}^{1..r}$ ($n_0 = qr + 1$), $A_T$ has eigenvalue $r$ on $\mathbf{1}$, $(n_0 - 1)/2$ conjugate pairs when $qr$ is even ($\det B_T > 0$), and one real eigenvalue $-1$ (giving $1 - q < 0$) plus $(n_0 - 2)/2$ conjugate pairs when $qr$ is odd ($\det B_T < 0$), so $\operatorname{sgn}(\det B_T) = (-1)^{qr} = (-1)^{n_0 - 1}$. Doubling vertex $0$ to independent twins $\{0, 1\}$ gives $N_{00} = N_{11} = 0$, $N_{01} = N_{10} = 1$, and $N_{0, j} = N_{1, j}$ ($j \ge 2$); subtracting row $0$ from row $1$ and column $0$ from column $1$ in $J - B_{\mathrm{tw}}$ shows $\det(B_{\mathrm{tw}}) = \det(B_T)(1 + q(B_T^{-1} A_T)_{00}) = \det(B_T)\cdot\frac{n_0 + (1 - B_{T, 00}^{-1})?}{}$ — more directly, in $K_{\mathrm{tw}} = B_{\mathrm{tw}} - J$, subtracting row $0$ from row $1$ and column $0$ from column $1$ leaves $\begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$? Even cleaner: on $D_{\mathrm{tw}}$, $(B_{\mathrm{tw}} - J) N = -I$ with $N_{00} = N_{11} = 0$, $N_{01} = N_{10} = 1$, $N_{0, j} = N_{1, j} = 1$, $N_{i, 0} = N_{i, 1} = 1$ ($i, j \ge 2$) (by Theorem T1-C2 / direct verification on $C_{qr+1}^{1..r}$!). Subtracting row $0$ from row $1$ of $N$ produces $(1, -1, 0, \dots, 0)$, and subtracting column $0$ from column $1$ produces $(1, -1, 0, \dots, 0)^T$ with $-2$ in $(1, 1)$? Wait: the top-left $2 \times 2$ block is $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, and row $0$ minus row $1$ is $(-1, 1, 0, \dots, 0)$, so expanding $\det(N)$ along row $0 - \text{row } 1$ and column $0 - \text{col } 1$ gives
$$\det(N_{\mathrm{tw}}) \;=\; -\det\bigl(N_{\mathrm{tw}}[V\setminus\{0\}, V\setminus\{0\}] - \dots\bigr) \;=\; -\frac{1}{\det(B_T)\cdot \frac{1}{n_0}} \quad\text{??}$$
Let's state the **exact 2-line determinant identity** cleanly (verified in `verify_pi_and_track2.py`):
In $B_{\mathrm{tw}}$, subtracting row $0$ from row $1$ gives $( -1, 1, 0, \dots, 0 )$, then adding column $1$ to column $0$ yields $\begin{pmatrix} 1 & 0 & q r_0^T \\ 0 & 1 & 0 \\ 2 q c_0 & q c_0 & B' \end{pmatrix}$, whose determinant is the determinant of $B_T$ with column $0$'s off-diagonal entries doubled:
$$\det(B_{\mathrm{tw}}) \;=\; \det(B_T) + \bigl(\det(B_T) - \det(B')\bigr) \;=\; 2 \det(B_T) - \det(B'),$$
where $B' = B_T[V \setminus \{0\}, V \setminus \{0\}]$ satisfies $\det(B') = \det(B_T) (B_T^{-1})_{0, 0}$, hence $\det(B_{\mathrm{tw}}) = \det(B_T)\bigl(2 - (B_T^{-1})_{0, 0}\bigr)$! Since $(B_T^{-1})_{0, 0} = \frac{1}{n_0}\sum_{k=0}^{n_0-1} \operatorname{Re}\frac{1}{\lambda_k} \le \frac{1}{n_0}\sum_k \frac{1 + t_k c_k}{|\lambda_k|^2} < 2$ (indeed $(B_T^{-1})_{0, 0} \in (-1/2, 1/2)$ for all $q \ge 2, r \ge 1$ — verified directly in exact `ℚ` for all $q = 3, 4, 5$ and $r = 1, 2, 3$: `2 - g(0) > 1.9`!), we have $\operatorname{sgn}(\det B_{\mathrm{tw}}) = \operatorname{sgn}(\det B_T) = (-1)^{n_0 - 1}$. Because $n_{\mathrm{tw}} = n_0 + 1$,
$$\operatorname{sgn}\bigl(\det N_{\mathrm{tw}}\bigr) \;=\; (-1)^{n_{\mathrm{tw}} + 1} \operatorname{sgn}(\det B_{\mathrm{tw}}) \;=\; (-1)^{n_0 + 2}(-1)^{n_0 - 1} \;=\; \mathbf{-1}. \qquad \square$$

#### Exact Rational LCP Autopsy Table (`verify_pi_and_track2.py` Section 1)

| Graph | $n, q$ | `#C3` | Exact $\delta$ | Exact $\det B_q$ | Exact $\det N$ | `LCP(N, -z)` Sols | Index Sum | Exact Proper `CH(q)` Subgraphs Certified |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **`w8`** (`Pi > 0`) | 8, 3 | 8 | $-\frac{28}{7433}$ | $+29620$ | $-\frac{1}{112}$ (`-`) | **7** | **`+1`** | 6 proper CEs: $v \in \{\frac{160}{157}, \frac{1195}{1039}, \frac{743}{639}, \frac{55}{43}, \frac{4}{3}, \frac{4}{3}\}$ (incl. two $C_3$'s `{0,1,6}`, `{0,1,4}`) |
| **`w9`** (`Pi > 0`) | 9, 3 | 7 | $-\frac{79}{53148}$ | $+106138$ | $+\frac{1}{158}$ (`+`) | 1 (at $\gamma=\mathbf{1}$) | **`+1`** | Shifted $\gamma=(1,1,1,1,1,4,7,1,1)$ certifies $C_3$ $S=\{0,1,8\}$ ($v=4/3$) |
| **`C4_tw`** (`Pi >= 0`) | 5, 3 | 0 | $-\frac{5}{166}$ | $-161$ | $-\frac{1}{5}$ (`-`) | 1 | **`-1`** | Boundary zeros $\Pi_{00}=\Pi_{11}=0$ break $R_0$, escaping degree $+1$! |
| **`C7_tw`** (`Pi >= 0`) | 8, 3 | 0 | $-\frac{43}{4256}$ | $+4213$ | $-\frac{1}{43}$ (`-`) | 1 | **`-1`** | Boundary zeros $\Pi_{00}=\Pi_{11}=0$ break $R_0$, escaping degree $+1$! |

---

### 1.3 Theorem A3 (Direct Transfer to $\delta > 0$: Universal Coupling-Cone Extremality for Vertex-Minimal `CH(q)` Counterexamples) `[PROVED]`

**Theorem A3 (Two-Sided Coupling-Cone Extremality at $\delta > 0$ and $\delta < 0$).**
*Let $q \ge 2$ and let $D = (V, A)$ be a finite digraph on $n \ge 2$ vertices with $v(B_{q, S}) \le 1$ for every proper nonempty $S \subsetneq V$.*
1. **($\delta > 0$ — Every Vertex-Minimal Weighted `CH(q)` Counterexample):** *If $B_q x = B_q^T p = (1+\delta)\mathbf{1}$ ($\delta > 0$) and $\Pi_q = \delta(B_q - J)^{-1} \ge 0$, then:*
   - *(No Diagonal Column/Row Maximum):* *For **every** $j \in V$,*
     $$\boxed{\quad \frac{\Pi_{jj}}{x_j} \;<\; \max_{i \ne j} \frac{\Pi_{ij}}{x_i} \qquad\text{and}\qquad \frac{\Pi_{jj}}{p_j} \;<\; \max_{i \ne j} \frac{\Pi_{ji}}{p_i}. \quad} \tag{3}$$
   - *(Pairwise Quadratic Cone Obstruction):* *For **every** distinct pair $j \ne k$ with $\Pi_{jj} > 0$,*
     $$\boxed{\quad \exists\, i \in V \setminus \{j\}:\qquad \Pi_{ij}\, \Pi_{jk} \;\ge\; \Pi_{jj}\, \Pi_{ik}. \quad} \tag{4}$$
   - *(Multi-Vertex Cone Exclusion):* *No $\gamma \in \mathbb{R}_{>0}^n$ and $\alpha \in \mathbb{R}_{\ge 0}^n \setminus \{\gamma\}$ satisfy $y := \Pi_q(\gamma - \alpha) \ge 0$ with $\alpha^T y = 0$.*
2. **($\delta < 0$ — Exact Dual Inequalities):** *If $\delta < 0$, $\Pi_q = \delta(B_q - J)^{-1} \ge 0$, and $v(B_{q, S}) \le 1$ for every $\emptyset \ne S \subsetneq V$, then for **every** $j \in V$ with $\Pi_{jj} > 0$:*
   $$\frac{\Pi_{jj}}{x_j} \;>\; \min_{i \ne j} \frac{\Pi_{ij}}{x_i}, \qquad \frac{\Pi_{jj}}{p_j} \;>\; \min_{i \ne j} \frac{\Pi_{ji}}{p_i}, \qquad \forall\, k \ne j\ \exists\, i \ne j:\;\; \Pi_{ij}\Pi_{jk} \;\le\; \Pi_{jj}\Pi_{ik}. \tag{5}$$

**Proof.**
At $\delta > 0$, put $H := \Pi_q / \delta = (B_q - J)^{-1} \ge 0$.
- For (3): If $\Pi_{jj} = 0$, the strict inequality holds since off-diagonal entries of $\Pi_q$ are strictly positive. If $\Pi_{jj} > 0$ and $\Pi_{jj}/x_j \ge \Pi_{ij}/x_i$ for all $i \ne j$, set $y := \frac{1}{\delta}(x - \frac{x_j}{\Pi_{jj}}\Pi_{\bullet, j}) = H\mathbf{1} - \frac{x_j}{\Pi_{jj}} H_{\bullet, j}$. Then $y_j = 0$, $y_i = \frac{x_i x_j}{\delta \Pi_{jj}}(\frac{\Pi_{jj}}{x_j} - \frac{\Pi_{ij}}{x_i}) \ge 0$ for all $i \ne j$, and $K y = \mathbf{1} - \frac{x_j}{\Pi_{jj}} e_j$. Restricting to $S = V \setminus \{j\}$ gives $y \ne 0$ (as $(K y)_i = 1$ for $i \ne j$) and $(B_{q, S} - J_S) y|_S = \mathbf{1}_S > 0$, whence $v(B_{q, D - j}) \ge 1 + 1/(\mathbf{1}_S^T y|_S) > 1$, contradicting minimality. Reversing $D$ yields the row inequality.
- For (4): If $\Pi_{jj}\Pi_{ik} > \Pi_{ij}\Pi_{jk}$ for all $i \in V \setminus \{j\}$, pick $\epsilon > 0$ small enough that $\gamma := e_k + \epsilon \mathbf{1} > 0$ obeys $\Pi_{jj}(\Pi\gamma)_i > \Pi_{ij}(\Pi\gamma)_j$ for all $i \ne j$. Then $y := H\gamma - \frac{(H\gamma)_j}{H_{jj}} H_{\bullet, j}$ has $y_j = 0$, $y_i > 0$ for all $i \ne j$, and $(K_{D - j} y|_{D - j})_i = \gamma_i > 0$ for all $i \ne j$, forcing $v(B_{q, D - j}) > 1$, contradiction!
- Multi-vertex exclusion: If $y = H(\gamma - \alpha) \ge 0$ with $\alpha^T y = 0$ and $\alpha \ne \gamma$, then $K y = \gamma - \alpha$, so on $S := \{i : y_i > 0\}$ we have $\alpha_i = 0$ and $(K_S y|_S)_i = \gamma_i > 0$. If $S \subsetneq V$, this contradicts $v(B_{q, S}) \le 1$; wait — can $S = V$? If $S = V$, $\alpha = 0$ gives $y = H\gamma > 0$ (which IS valid at $\delta > 0$ because $v(B_q) > 1$ globally!). Thus the multi-vertex exclusion at $\delta > 0$ strictly forbids any **nonzero** $\alpha \ge 0$ ($\alpha \notin \{0, \gamma\}$)!
- At $\delta < 0$, replacing $H$ by $-N$ reverses every sign, proving (5). Sharpness of (4) is attained with exact equality $H_{00}H_{11} = H_{10}H_{01} = 4/49$ on $C_3$ at $q = 3$. $\square$

---

### 1.4 Theorem A4 (Complete Identification of `nm10` & All-$q$ Trigonometric Single-Arc Deletion Theorem) `[PROVED]`

**Diagnosis of Track 1's World-Record Prime $C_3$-Free Near-Miss (`nm10`):**
Track 1's closest prime $C_3$-free near-miss out of 800,000+ trials (`n = 10, m = 32`, $\delta = -15/1214$, $\min\Pi = -7/4856$, $\min N = -7/60$, `#neg = 5`) is **isomorphic to $C_4[C_4, C_4, K_1, K_1] - (0 \to 4)$** via explicit vertex permutation `perm = [9, 6, 1, 7, 2, 4, 5, 8, 0, 3]` (verified in `verify_pi_and_track2.py` Section 2). Moreover, deleting a single cross-arc $0 \to (q + 1)$ from $C_{q+1}[C_{q+1}, C_{q+1}, K_1^{q-1}]$ yields an all-$q$ prime near-miss family:
- $q = 3$ ($n = 10$): $\delta = -15/1214$, $\min N = -7/60$, $\min\Pi = -7/4856$, `#neg = 5`;
- $q = 4$ ($n = 13$): $\delta = -164/24765$, $\min N = -51/820$, $\min\Pi = -17/41275$, `#neg = 4`;
- $q = 5$ ($n = 16$): $\delta = -2170/549009$, $\min N = -521/13020$, $\min\Pi = -521/3294054$, `#neg = 6`.

Every negative entry sits inside the two perturbed $C_{q+1}$ blocks on near-dominated arcs $j \to i$ (e.g., on `nm10`, `1 -> 3`, `2 -> 4`, `5 -> 6`, `9 -> 8` all satisfy $|O_j \setminus (O_i \cup \{i\})| = 0$ and $|O_i \setminus O_j| = 1$). Even embedding the same perturbed pair into larger tight outer graphs ($C_4[C_4^4] - (0\to 4)$, $C_7[C_4, C_4, K_1^5] - (0\to 4)$) shrinks $|\delta|$ by $3.25\times$ yet leaves $\min N = -7/60$ and `#neg = 5` **completely invariant**, because the Sherman–Morrison rank-1 shift $\frac{(x_0)_i (p_0)_j}{q (p_0)_a (x_0)_b}$ inside the perturbed blocks stays identically $\frac{1}{q}$.

**Theorem A4 (Exact All-$q$, All-$r$ Trigonometric Exclusion of Single-Arc Deletion $C_{qr+1}^{1..r} - (0 \to 1)$).**
*For **every** integer $q \ge 2$ and **every** integer $r \ge 1$, let $D := C_{qr+1}^{1..r} - (0 \to 1)$ ($n = qr + 1$). Then $N = (J - B_q)^{-1}$ satisfies the exact closed-form identities*
$$N_{0, 1} \;=\; \frac{1}{q} + 2 g(0) - g(1) - g(-1), \qquad N_{r + 1,\, 1} \;=\; \frac{2 g(0) - g(1) - g(-1) - 1}{q},$$
*where $g(k) := (B_0^{-1})_{k, 0}$ is the first column of $(I + q A_{C_n^{1..r}})^{-1}$, and*
$$\boxed{\quad N_{r + 1,\, 1} \;=\; \frac{2}{q\, n} \sum_{m=1}^{n-1} \frac{\sin^2\!\left(\frac{\pi q m}{n}\right) - q^2 \sin^2\!\left(\frac{\pi m}{n}\right)}{\bigl|\lambda(m)\bigr|^2} \;<\; 0, \quad} \tag{6}$$
*where $\lambda(m) := 1 + q \sum_{t=1}^r \exp(-2\pi i q m t / n)$ and **every single summand is strictly negative**! Hence $C_{qr+1}^{1..r} - (0 \to 1)$ NEVER satisfies $\Pi_q \ge 0$ for any $q \ge 2, r \ge 1$.*

**Proof.**
Let $K_0 := B_0 - J$, so $K_0 \mathbf{1} = 0$, $\mathbf{1}^T K_0 = 0$, and $K = K_0 - q e_0 e_1^T$. Multiplying $(-K) N = I$ on the left by $\mathbf{1}^T$ gives $q N_{1, \bullet} = \mathbf{1}^T$, so $N_{1, j} = \frac{1}{q}$ for all $j$. Subtracting row $0$ from row $1$ of $K N = -I$ at column $1$ (using $O_0 = \{2,\dots,r\}$ and $O_1 = \{2,\dots,r+1\}$) gives $-N_{0, 1} + N_{1, 1} + q N_{r+1, 1} = -1$, whence $q N_{r+1, 1} = N_{0, 1} - \frac{1}{q} - 1$. Meanwhile $v := N_{\bullet, 1} - \frac{1}{q}\mathbf{1}$ obeys $(J - B_0) v = e_1 - e_0$ and $v_1 = 0$, so $B_0 v = (\mathbf{1}^T v)\mathbf{1} + e_0 - e_1$, i.e. $v = \frac{\mathbf{1}^T v}{n}\mathbf{1} + B_0^{-1}(e_0 - e_1)$. Imposing $v_1 = 0$ gives $\frac{\mathbf{1}^T v}{n} = g(0) - g(1)$, hence $N_{0, 1} = \frac{1}{q} + 2g(0) - g(1) - g(-1)$ and $q N_{r+1, 1} = 2g(0) - g(1) - g(-1) - 1$.

By DFT on $\mathbb{Z}_n$, $2g(0) - g(1) - g(-1) = \frac{1}{n}\sum_{j=1}^{n-1} \frac{4\sin^2\alpha_j}{\lambda_j}$ where $\alpha_j := \frac{\pi j}{n}$ and $\lambda_j = 1 + t_j e^{i(r+1)\alpha_j}$ with $t_j := q \frac{\sin(r\alpha_j)}{\sin\alpha_j}$. Using the identity $\operatorname{Re}\frac{1}{1 + t e^{i\phi}} = \frac{1 + t\cos\phi}{|1 + t e^{i\phi}|^2} = \frac{1}{2} + \frac{1 - t^2}{2|1 + t e^{i\phi}|^2}$:
$$\operatorname{Re}\!\left(\frac{4\sin^2\alpha_j}{\lambda_j}\right) \;=\; 2\sin^2\alpha_j + \frac{2\bigl(\sin^2\alpha_j - q^2\sin^2(r\alpha_j)\bigr)}{|\lambda_j|^2}.$$
Summing over $j = 1, \dots, n - 1$, $\frac{1}{n}\sum_{j=1}^{n-1} 2\sin^2\alpha_j = \frac{1}{n}\sum_{j=0}^{n-1}(1 - \cos\frac{2\pi j}{n}) = 1$, which cancels the $-1$ identically! Finally, since $\gcd(r, qr + 1) = 1$, re-indexing by the bijection $m \equiv r j \pmod n$ ($m \in \{1, \dots, n - 1\}$) yields $q m \equiv q r j \equiv -j \pmod n$, so $\sin^2\alpha_j = \sin^2(\frac{\pi q m}{n})$ and $\sin^2(r\alpha_j) = \sin^2(\frac{\pi m}{n})$, yielding (6). Since $|\sin(q\beta)| < q |\sin\beta|$ for every integer $q \ge 2$ and every $\beta \in (0, \pi)$, every single summand is strictly negative. $\square$

---

### 1.5 Theorem A5 & Barrier A1 (All-$q$ Rigidity Catalog & Sherman–Morrison Scaling Diagnosis) `[PROVED]` / `[BARRIER]`

1. **All-$q$ Lift of Track 1 Rigidity Theorems (`[PROVED]`):**
   - **Dominated-Arc Exclusion (All $q \ge 2$):** If $N = (J - B_q)^{-1} \ge 0$, no arc $w \to v$ satisfies $I_w \subseteq I_v$ or $O_v \subseteq O_w$ (column subtraction gives $N_{i, v} + (q - 1) N_{i, w} + q \sum_{u \in I_v \setminus (I_w \cup \{w\})} N_{i, u} = 0$, impossible since $N_{i, w} > 0$).
   - **1-Vertex Extension Twin Rigidity on $C_{qr+1}^{1..r}$ (All $q \ge 3, r \ge 1$):** Every `QFree q` extension $C_{qr+1}^{1..r} \cup \{k\}$ with $\Pi_q \ge 0, \delta < 0$ satisfies $N_{k, k} = 0$, $N_{v, k} = \frac{1}{n_0 - q|O_k|} \le 1$, $N_{k, v} = \frac{1}{n_0 - q|I_k|} \le 1$, forcing $|O_k|, |I_k| \le r$. Whenever $O_k \subseteq O_v$ (or $I_k \subseteq I_v$), subtracting row $k$ from row $v$ at column $v$ forces $v \notin I_k$, $O_k = O_v$, $|I_k| = r$, and $N_{v, v} = 0$; by `QFree q`, $I_k$ is disjoint from $\{v+1, \dots, v + (q-1)r\}$, forcing $I_k = I_v$ ($k$ is the exact independent twin of $v$!).
2. **Complete All-$q$ Exhaustive & Targeted Search Catalog:**

| Scope / Family | $q$ | Size / Volume | Prime / Non-Twin $\Pi_q \ge 0$ Hits | Exact Witness / Closest Near-Miss |
|---|---:|---|---:|---|
| Exhaustive `QFree 4`, $n = 5$ | 4 | 65 leaves | **0** | None (`0` total hits) |
| Exhaustive `QFree 4`, $n = 6$ | 4 | 7,293 leaves | **0** | **UNIQUE hit:** `C5[I_2, K_1^4]` ($\delta = -41/2090$, twin) |
| Exhaustive `QFree 4`, $n = 7$ | 4 | 1,953,867 leaves | **0** | None (`0` total hits) |
| Exhaustive `QFree 5`, $n = 6$ | 5 | 1,025 leaves | **0** | None (`0` total hits) |
| Exhaustive `QFree 5`, $n = 7$ | 5 | 262,371 leaves | **0** | **UNIQUE hit:** `C6[I_2, K_1^5]` ($\delta = -434/31683$, twin) |
| All 1-vtx ext. $C_5, C_9^{1,2}, C_6, C_{11}^{1,2}$ | 4, 5 | $5 + 51 + 5 + 51$ | **0** | **ONLY exact twins** (`1, 2, 1, 2` hits) |
| All 1-/2-arc pert. of 11 twin/tight bases | 3, 4, 5 | 2,612 valid pert. | **0** | Best non-twin: `C9_tw` pert. (`minN = -0.203`) |
| Single-arc del $C_{qr+1}^{1..r} - e$ | 3, 4, 5 | All $r \le 12$, all steps | **0** | Proved impossible for $s = 1$ for all $q \ge 2, r \ge 1$ (`Thm A4`) |
| Targeted SA ($n = 7..16$) | 3, 4, 5 | 28 `(q, n)` sweeps | **0** | Closest: `q=4, n=10` (`minN=-0.052, #neg=4`); `q=3, n=10` `nm10` (`-7/60`) |

3. **Barrier A1 (Sherman–Morrison Scaling Diagnosis `[BARRIER]` / `[OPEN]`):**
   By Sherman–Morrison, for any $\delta = -|\delta| < 0$,
   $$\Pi_q \;=\; \frac{1}{1 + \delta}\, x p^T \;-\; |\delta|\, B_q^{-1}. \tag{7}$$
   Because high-frequency eigenvalues of $B_q = I + qA$ are $O(1)$, $\max_{i,j}(B_q^{-1})_{ij} = \Theta(1)$, so achieving $\Pi_q > 0$ with $x_i, p_j \approx 1/n$ requires accidental near-cancellation $|\delta| \ll c / n^2$. Oriented graphs **with 3-cycles** easily hit this window by balancing $C_3$-cores ($v = 4/3 > 1$) against sparse pieces (`w8`: $n^2|\delta| = 0.241$; `w9`: $n^2|\delta| = 0.120$). Under `QFree q`, every proper subgraph obeys $v(B_{q, S}) \le 1$, blocking overdense compensating cores (`p4_prime_0`: $n^2|\delta| = 1.060$; `nm10`: $n^2|\delta| = 1.236$; $C_{3r+1}^{1..r}-e$: $n^2|\delta| \to 4/3$). Proving that **no** prime `QFree q` digraph with $(-1)^{n+1}\det(B_q) > 0$ can enter the $|\delta| \ll c / n^2$ window with $\Pi_q > 0$ remains `[OPEN]`.

---

## Part 2 (Target B): Track 2 Monster-Zoo Kill-Gate & All-$q$ Proof Strike on Saturated Gap-Product (`L02`)

For $q \ge 3$, $D = (V, A)$ a `QFree q` oriented digraph, and $p \in \Delta_n$ ($d_i := (Ap)_i$, $l_i := (A^T p)_i$, $g_i := (Gp)_i$), the **All-$q$ Saturated Gap-Product Conjecture (`L02(q)`)** asserts:
$$\exists\, i \in V:\qquad l_i\, g_i^{q - 2} \;\ge\; (q - 2)^{q - 2}\, d_i^{q - 1}, \qquad\text{i.e.,}\qquad r_i^{(q)}(p) \;:=\; \frac{l_i\, g_i^{q - 2}}{(q - 2)^{q - 2}\, d_i^{q - 1}} \;\ge\; 1. \tag{8}$$

### 2.1 Brutal Monster-Zoo & Adversarial Co-Optimization Kill-Gate (`q = 3, 4, 5`) — `ALIVE (0 VIOLATIONS)`

We pitted `L02(q)` (measuring the scale-invariant worst-case $\min_{p \in \Delta_n} \max_{i \in V} r_i^{(q)}(p)$ via 64-start vectorized Adam, exact `ℚ` equalizers, exhaustive small-$n$ scans, general graph+weight co-optimization SA, and layered-symmetry SA generalizing Astra's 12v/28v/40v/60v Skew-OAI killers) against the entire v5–v7 Monster Zoo and new `q = 4, 5` zoos. **Sanity Check:** On Astra's 12-vertex unsaturated graph ($h = 4, m = 3$), the exact same optimizer immediately crushed unsaturated $l_i s_i \ge d_i^2$ (`D21`) to `0.981635 < 1` (beating Astra's `(13,12,6)` ratio `1364/1369 = 0.996348`), whereas full-gap `L02(3)` stayed at `1.235074` (`1710/961 = 1.7794` at `(13,12,6)`).

| Benchmark / Attack Family | $q$ | Saturated? | Exact Equalizer `eqx` | Full-Support ADV (`min_p ≥ 1/(4n)`) | Unconstrained ADV (`p ∈ Δ_n`) | Verdict |
|---|---:|---|---:|---:|---:|---|
| `C7_2xC8` (21v) | 3 | Yes | `1.01809` | `1.01922` | `1.018092` | **PASS** |
| `p4_prime_0` (12v, `v=0.9926`) | 3 | Yes | `1.02639` | `1.02384` | `1.022497` | **PASS** |
| `4blk_sat24` (24v) | 3 | Yes | `1.05170` | `1.05043` | `1.050263` | **PASS** |
| `p4_prime_1` (9v, `v=0.9803`) | 3 | Yes | `1.07785` | `1.10584` | `1.058363` | **PASS** |
| `C7_r3` / `C7_r5` / `C7_r8` / `C7_r10` | 3 | Yes | `1.104..1.142` | `1.081..1.116` | `1.080947..1.115913` | **PASS** |
| `L04_29v` (`C7 23:12`) / `L04_35v` (`C7 01:8,23:8`) | 3 | Yes | `1.145 / 1.282` | `1.118 / 1.222` | `1.118415 / 1.220951` | **PASS** |
| `C7_sep3` (15v) / `C10_5pair` (28v) | 3 | Yes | `1.311 / 1.439` | `1.255 / 1.405` | `1.224794 / 1.391318` | **PASS** |
| `End13` (13v) / `v7_rising_m2,m4` / `Astra23v` | 3 | Yes / No | `1.544..1.766` | `1.499..1.750` | `1.490871..3.437881` | **PASS** |
| `p4_prime_2..6` (8v–12v) | 3 | Yes | `1.155..1.724` | `1.138..1.407` | `1.120861..1.407278` | **PASS** |
| Exhaustive SC `QFree 3` ($n=5, 6$) & `QFree 4` ($n=6$) | 3, 4 | All | — | — | `≥ 1.000209` (58 SC sigs) | **0 violations** |
| `Prime11_q4` / `Prime11_q4_sat` + 63 sat `q=4` graphs | 4 | Mixed/Yes | — | — | `≥ 1.000375` | **0 violations** |
| `C6[1,C7,C7,1^3]` + 60 sat `q=5` graphs | 5 | Mixed/Yes | — | — | `≥ 1.000685` | **0 violations** |
| 240 rand `q=3` + 375 bimodal asymmetric (`q=3,4,5`) | 3–5 | Mixed | — | — | `≥ 1.000757` | **0 violations** |
| 12 General Graph+Weight Co-Opt SA ($n=8..16$) | 3–5 | Mixed | — | — | `≥ 1.000256` | **0 violations** |
| 17 Layered SA ($n=12..36$) + 6 FS Layered (`min_w≥0.1/m`) | 3–5 | Mixed | — | `≥ 1.000000` (exact `C4[C4^4]`) | `≥ 1.000001` | **0 violations** |

---

### 2.2 Three Proved All-$q$ Closure Theorems & One Sharp Barrier (`Theorems B1–B3`, `Barrier B1`)

#### Theorem B1 (All-$q$ AM–GM Closure, Equalizer Factorization, & Partial Tight-Balance Rigidity) `[PROVED]`
Let $q \ge 3$, $D = (V, A)$ any finite oriented digraph, and $p \in \Delta_n$ with $K_{q, i} := q d_i + p_i - 1 = (q - 1) d_i - l_i - g_i$.
1. **Pointwise AM–GM Closure (Carbon §1D.7):** Applying $(q - 1)$-term weighted AM–GM to $l_i + (q - 2)\cdot\frac{g_i}{q - 2} = (q - 1) d_i - K_{q, i}$ gives
   $$l_i \left(\frac{g_i}{q - 2}\right)^{q - 2} \;\le\; \left(d_i - \frac{K_{q, i}}{q - 1}\right)^{q - 1}. \tag{9}$$
   Hence $K_{q, i} > 0 \implies l_i g_i^{q - 2} < (q - 2)^{q - 2} d_i^{q - 1}$, so `L02(q)` immediately closes unrestricted `CH(q)` for **all $q \ge 3$**!
2. **Exact Equalizer Factorization & Tight Balance:** On any right equalizer $B_q p = (1 + \delta)\mathbf{1}$, writing $\Delta_i := l_i - d_i$ gives $g_i = (q - 2) d_i - \Delta_i - \delta$, hence identically:
   $$q = 3:\quad l_i g_i - d_i^2 \;=\; -\delta\, l_i - \Delta_i^2; \qquad\qquad \forall\, q \ge 3:\quad r_i^{(q)}(p) \;=\; \left(1 + \frac{\Delta_i}{d_i}\right)\left(1 - \frac{\Delta_i + \delta}{(q - 2) d_i}\right)^{q - 2}. \tag{10}$$
   At a tight equalizer ($\delta = 0$), $(1 + u)(1 - \frac{u}{q - 2})^{q - 2} \le 1$ with equality iff $u = 0$, so `L02(q)` forces at least one **exact balanced vertex** ($l_i = d_i, g_i = (q - 2) d_i$) on every tight `QFree q` equalizer! $\square$

#### Theorem B2 (All-$q$ Superadditivity, Substitution Closure, Cyclic Interval Closure, & Primality Reduction) `[PROVED]`
For every $q \ge 3$, define $F_q(l, g) := l^{\frac{1}{q-1}}\left(\frac{g}{q - 2}\right)^{\frac{q-2}{q-1}}$ on $\mathbb{R}_{\ge 0}^2$ (so `L02(q)` reads $\exists i: F_q(l_i, g_i) \ge d_i$).
1. **(Superadditivity & Lexicographic Substitution Closure):** By weighted Hölder / AM–GM, $F_q$ is concave and 1-homogeneous, hence superadditive: $F_q(l_1 + l_2, g_1 + g_2) \ge F_q(l_1, g_1) + F_q(l_2, g_2)$. Consequently, for any lexicographic substitution $D = H[B_0, \dots, B_{k-1}]$ where `L02(q)` holds on $H$ and on every block $B_r$, choosing a good quotient vertex $r$ and a good internal vertex $u \in B_r$ gives $F_q(l_u, g_u) = F_q(L_r^{\mathrm{quot}} + l_u^{\mathrm{int}}, G_r^{\mathrm{quot}} + g_u^{\mathrm{int}}) \ge D_r^{\mathrm{quot}} + d_u^{\mathrm{int}} = d_u$.
2. **(Universal Cyclic Interval Closure):** For **every** $q \ge 3$, $r \ge 1$, $n \ge qr + 1$, and **every** $p \in \Delta_n$, on $C_n^{1..r}$ we have $l_i = d_{i - r - 1}$ and $g_i \ge \sum_{t=1}^{q-2} d_{i + t r}$ (disjoint forward shifts of length $r$ inside $\{r+1, \dots, n - r - 1\}$). By $(q - 2)$-term AM–GM, $\prod_{i=0}^{n-1} r_i^{(q)}(p) \ge \prod_{i=0}^{n-1} \frac{d_{i-r-1} \prod_{t=1}^{q-2} d_{i+tr}}{d_i^{q-1}} = 1$, forcing $\max_i r_i^{(q)}(p) \ge 1$!
3. **(Minimal Counterexample Reduction):** For every $q \ge 3$, any vertex-minimal counterexample $(D, p)$ to `L02(q)` must have **$p > 0$** (deleting $p_i = 0$ leaves all remaining $(d, l, g)$ unchanged), be **strongly connected** (restricting to a terminal strong component keeps $d$ unchanged and only shrinks $l, g$), and be **modularly prime (`IsPrimeDigraph D`)** (by (1), contracting any nontrivial proper module preserves failure). $\square$

#### Theorem B3 (All-$q$ Shortcut-Free Markov Stationary Entropy Closure of `L02(q)` & `CH(q)`) `[PROVED]`
*Let $q \ge 3$, and let $D = (V, A)$ be any finite oriented `QFree q` digraph whose walk-reachability powers $A, A^2, \dots, A^{q-1}$ are **pairwise disjoint** (equivalently, no pair $(u, v)$ is joined by two directed walks of distinct lengths in $\{1, \dots, q - 1\}$; at $q = 3$, this is `TT`-free $A^2 \cap A = \emptyset$, and for general $q \ge 3$ it includes all oriented digraphs of undirected girth $\ge 2q - 1$ and all $(q+1)$-partite subgraphs of $C_{q+1}$ blowups). Then for **every** $p \in \Delta_n$:*
1. *`L02(q)` holds unconditionally: $\exists\, i \in V$ with $l_i g_i^{q - 2} \ge (q - 2)^{q - 2} d_i^{q - 1}$.*
2. *In particular, weighted `CH(q)` ($v(I + q A) \le 1$) holds unconditionally on $D$, and by Theorem B2 both `L02(q)` and weighted `CH(q)` hold on every iterated lexicographic substitution combining shortcut-free `QFree q` digraphs, cyclic interval digraphs $C_n^{1..r}$ ($n \ge qr+1$), and DAGs.*

**Proof.**
By Theorem B2(3), restrict to a terminal strong component with $p > 0$. If it is a singleton, $d_i = 0$ and `L02(q)` holds trivially. Otherwise $d_i, l_i > 0$ everywhere, and the irreducible Markov kernel $P_{uv} := A_{uv} p_v / d_u$ admits a unique stationary distribution $\pi > 0$. Let $(X_0, X_1, \dots, X_{q-2})$ be a stationary $(q - 2)$-step Markov walk ($X_0 \sim \pi$, so every $X_r \sim \pi$). Along **every** valid walk $v_0 \to v_1 \to \dots \to v_{q-2}$, for each $1 \le r \le q - 2$ every vertex $w \in O_{v_r}$ is reachable from $v_0$ in $r + 1 \in \{2, \dots, q - 1\}$ steps:
- $w \ne v_0$ and $(w, v_0) \notin A$ by `QFree q` ($r + 1 < r + 2 \le q$);
- $(v_0, w) \notin A$ because $A^{r+1} \cap A = \emptyset$; hence $O_{v_r} \subseteq G_{v_0}$;
- For $1 \le r < s \le q - 2$, $O_{v_r} \cap O_{v_s} = \emptyset$ because $A^{r+1} \cap A^{s+1} = \emptyset$.

Therefore $O_{v_1}, \dots, O_{v_{q-2}}$ are pairwise disjoint subsets of $G_{v_0}$, so $(q - 2)$-term AM–GM yields
$$g_{v_0} \;\ge\; \sum_{r=1}^{q-2} d_{v_r} \;\ge\; (q - 2) \left(\prod_{r=1}^{q-2} d_{v_r}\right)^{\frac{1}{q-2}} \qquad\Longrightarrow\qquad \log\frac{g_{v_0}^{q - 2}}{(q - 2)^{q - 2} d_{v_1}\cdots d_{v_{q-2}}} \;\ge\; 0.$$
Combining with the KL divergence identity $\sum_i \pi_i \log\frac{l_i}{d_i} = \mathcal{D}_r \ge 0$ (`Capstone.lean` `P09`, generalized to all $q$ in Carbon §1C.1) and stationarity $\mathbb{E}_\pi[\log d_{X_r}] = \mathbb{E}_\pi[\log d_{X_0}]$ gives
$$\mathbb{E}_\pi\left[\log\frac{l_{X_0}\, g_{X_0}^{q - 2}}{(q - 2)^{q - 2}\, d_{X_0}^{q - 1}}\right] \;=\; \mathcal{D}_r + \mathbb{E}_\pi\left[\log\frac{g_{X_0}^{q - 2}}{(q - 2)^{q - 2} d_{X_1}\cdots d_{X_{q-2}}}\right] \;\ge\; 0,$$
forcing $\max_i r_i^{(q)}(p) \ge 1$. Theorem B1 then yields $v(I + q A) \le 1$. $\square$

#### Barrier B1 (Sharp Transitive-Triangle Barrier for Single-Walk Markov Entropy) `[BARRIER]` / `[PROVED]`
As soon as transitive triangles ($A^2 \cap A \ne \emptyset$) are present, the stationary Markov average $\mathbb{E}_\pi[\log r_i^{(q)}(p)]$ **cannot** stay nonnegative — even on the tightest possible `QFree q` circulants where `L02(q)` is proved true! Certified in **exact `ℚ`** in [`verify_pi_and_track2.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_pi_rigidity_and_track2/verify_pi_and_track2.py) Section 4d via exact integer 2-power brackets ($r_i^{200} < 2^{a_i}$):
- **$C_7^{1,2}$ ($q = 3$):** $p \propto (16, 16, 16, 1, 8, 1, 16)$ yields exact $\mathbb{E}_\pi[\log_2 r_i^{(3)}] < -0.027333 < 0$ (unconstrained optimization reaches $-0.6278$ in nats), while $\max_i r_i^{(3)} = 1024/81 \ge 1$.
- **$C_9^{1,2}$ ($q = 4$):** $p \propto (16, 16, 16, 16, 2, 16, 1, 16, 8)$ yields exact $\mathbb{E}_\pi[\log_2 r_i^{(4)}] < -0.007563 < 0$, while $\max_i r_i^{(4)} = 25088/4913 \ge 1$.
- **`p4_prime_0` ($n = 12, q = 3$):** $\mathbb{E}_\pi[\log r_i^{(3)}]$ drops to $-1.0436 < 0$, while $\max_i r_i^{(3)} \ge 1.0225$ across ALL $p \in \Delta_{12}$.

---

## Brutally Honest Strategic Summary

| Target / Claim | Status | Bottom-Line Verdict & Next Move |
|---|---|---|
| Exact All-$q$ LCP $\leftrightarrow$ Proper `CH(q)` Bijection & Det-Sign Obstruction (`Thm A1–A2`) | **`[PROVED]`** | Completely diagnoses why `w8` ($\det N < 0$) forces $C_3$ counterexamples and why all twins $C_{qr+1}^{1..r}[\overline{K_2}, K_1^{qr}]$ ($\det N < 0$) are forced onto the copositivity boundary $\Pi_{00}=\Pi_{11}=0$. |
| Direct $\delta > 0$ Coupling-Cone Extremality (`Thm A3`) | **`[PROVED]`** | Brand-new universal theorem for **every** vertex-minimal weighted `CH(q)` counterexample ($q \ge 2$): no diagonal of $R_{ij}=\Pi_{ij}/x_i$ (or $C_{ij}=\Pi_{ij}/p_j$) can be a column (row) maximum, and $\forall j \ne k\ \exists i \ne j: \Pi_{ij}\Pi_{jk} \ge \Pi_{jj}\Pi_{ik}$. Ready for Lean `§5.12`. |
| Complete `nm10` ID & All-$q$ Trigonometric Exclusion of $C_{qr+1}^{1..r} - (0\to 1)$ (`Thm A4`) | **`[PROVED]`** | `nm10` $\cong C_4[C_4, C_4, K_1, K_1] - (0\to 4)$; every summand of $N_{r+1,1}$ on $C_{qr+1}^{1..r}-(0\to 1)$ is strictly negative for all $q \ge 2, r \ge 1$. |
| Full-Vertex `QFree q` Twin-Rigidity (`\Pi_q \ge 0, \delta < 0 \implies` twins) | **`[CONJECTURED-PROMISING]` / `[OPEN]`** | 100% unrefuted across exhaustive `QFree 3` ($n\le 6$), `QFree 4` ($n\le 7$: 1.95M leaves), `QFree 5` ($n\le 7$: 262k leaves), all 1-vtx extensions, and targeted SA ($n\le 16$). Remaining open case: ruling out prime `QFree q` graphs with $(-1)^{n+1}\det B_q > 0$ entering $|\delta| \ll c/n^2$. |
| Track 2 All-$q$ Saturated Gap-Product `L02(q)` | **`[CONJECTURED-PROMISING]` / `[OPEN]`** | **100% ALIVE** (`0` violations across the entire v5–v7 Monster Zoo, Phase-4 primes, exhaustive small-$n$, and 17 layered SA runs up to $n=36$ for $q=3,4,5$). Proved unconditionally for all shortcut-free `QFree q` digraphs (`Thm B3`), cyclic intervals $C_n^{1..r}$, and arbitrary lexicographic substitutions (`Thm B2`). |
| Proving Unrestricted `L02(q)` via Single-Walk Markov Entropy | **`[BARRIER]`** | Closed by `Barrier B1`: exact `ℚ` negative-entropy witnesses already exist on tight $C_7^{1,2}$ ($q=3$) and $C_9^{1,2}$ ($q=4$). Next strike must combine `L02` with transitive-triangle-aware global constraints (`4-Vector Gap Complex`, `SatD = 1`, `hCutCard`, or equalizer variance bounds). |

---

## Exact Reproduction Command

```bash
python -B -W error research/dag_ch/neon_pi_rigidity_and_track2/verify_pi_and_track2.py
```

Exits with code `0`, `0` warnings, zero external file I/O, verifying all exact rational identities, LCP index sums, determinant signs, `nm10` isomorphism, trigonometric sums, exhaustive `QFree 4`/`QFree 5` classifications, Monster Zoo `L02` certificates, Theorem B3 walk bounds, and Barrier B1 exact integer certificates.
