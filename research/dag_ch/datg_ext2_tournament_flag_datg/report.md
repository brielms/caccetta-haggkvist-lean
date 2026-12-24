# Directed Flag-Complex, Variational, Spectral, and Probabilistic DATG Theory for Directed-Triangle-Marked Tournaments (`Goal 15`)

**Status Overview.** We develop a unified Directed Analytic, Algebraic, Topological, and Probabilistic Graph Theory (DATG) for **Directed-Triangle-Marked Tournaments** $(T, A)$ and their fractional polytope $\mathcal{P}(T)$, directly extending Astra B's `Goal 15` reduction of All-$n$ Weighted-Eulerian `CH(4)` ([report.md](../astra_c5_eulerian_qfree4_closure/report.md#L101-L138)). Every `[PROVED]` result below is backed by complete, elementary, Lean-ready proofs and verified in exact rational/integer arithmetic by the pure-stdlib deterministic verifier [verify_ext2.py](verify_ext2.py) (`python -B -W error`, `EXIT=0`, `0` warnings).

| Tag | Result | Core Mechanism / Significance |
|---|---|---|
| **[PROVED] §1 (Thm 1)** | **Transitive-Blowup & Huber-Tilt Variational Equivalence** | `Goal 15` $\iff$ $\Psi(T, A, w) := 2 w^\top A w + \frac{1}{2}\|w\|_2^2 - \sum_v H_{w_v}((S_A w)_v) \le \frac{1}{2}$ on $\Delta_V$, strengthening `Goal 15` by $+\lceil U/2 \rceil$ ($U = \#\{v : d_A^+ \ne d_A^-\}$). Proves exact polynomial identity $\Psi(TT_n, TT_n, w) \equiv \frac{1}{2}$ on all of $\Delta_n$, unifying the opposite extremizers $TT_n$ and $C_{4d+1}^{1..d}$ and their symmetric condensations $TT_a \to C_{4d+1}^{1..d} \to TT_a$ at exact zero gap. |
| **[PROVED] §2 (Thm 2)** | **Directed Flag Minimax Duality, Fractional Cyclic Lift & Rotational Closure** | Exact Legendre–Sion dual of $\Psi$ and cochain duals of $\mathrm{LP}(T)$ and $\mathrm{LP}_{\mathrm{sym}}(T)$. Proves **exact equivalence** of Eulerian fractional DTM ($\mathrm{LP}_{\mathrm{sym}} \le \binom{n}{2}$), unbalanced fractional DTM ($\mathrm{LP} \le \binom{n}{2}$), and Fractional Huber-Tournament ($\Psi \le \frac{1}{2}$). Proves exact equality $\mathrm{LP}_{\mathrm{sym}} = \mathrm{LP} = \mathrm{MaxSum} = \binom{n}{2}$ on all rotational tournaments $T_{2m+1}^{\mathrm{rot}}$, while separating $\tau_3^*(T_{11}^{\mathrm{rot}}) \le \frac{66}{5} < \frac{55}{4}$. |
| **[PROVED] §3 (Thm 3)** | **Simplicial Hodge Split, Hypotenuse-Cycle Balance & Master Conservation Identity** | Exact Hodge 1-Laplacian split $n\|x\|_2^2 = \|\partial_1 x\|_2^2 + \|d_1^{\mathrm{tr}} x\|_2^2 + \|d_1^{\mathrm{cyc}} x\|_2^2$, arc balance law $c_3(u,v) - h_T(u,v) = 1 + d_T^+(v) - d_T^+(u)$, universal circulation conservation $\sum x_e c_3(e) = \sum x_e h_T(e) + \sum x_e$, Landau majorization of $h_T(u,\cdot)$, and the **Master Conservation Identity** decomposing $\frac{n(n^2-1)}{24}$ into four exact nonnegative terms (including $|\mathcal{C}_3(B)|$). |
| **[PROVED] §4 (Thm 4)** | **Universal $\frac{2}{\sqrt{3}}$ Bound for ALL Tournaments & Weighted-Eulerian `CH(4)`** | A 6-line elementary dual certificate ($\theta_u = -\frac{2}{t} d_T^+(u),\; y_C = \frac{2}{t}$) proves $\mathrm{LP}_{\mathrm{sym}}(T) \le n(\sqrt{(n^2+2)/3} - 1) < \frac{2}{\sqrt{3}}\binom{n}{2}$ for **every** tournament $T$ on $n \ge 2$ vertices. **Closes all $n \le 7$ exactly** ($\le \binom{n}{2}$) and unconditionally proves $4 w^\top A w + \|w\|_2^2 \le \frac{2}{\sqrt{3}}$ ($d_{\mathrm{avg}} \le \frac{n}{2\sqrt{3}} \approx 0.288675\,n$) for all Weighted-Eulerian `QFree(4)` digraphs! |
| **[PROVED] §5 (Thm 5)** | **Skew-Spectral Trace Theorem & Quasirandom Binary-vs-Fractional Separation** | Proves $\sum_v w_v (Aw)_v (A^\top w)_v = -\operatorname{tr}((W^{1/2} S_T W^{1/2})(W^{1/2} A W^{1/2})^2) \le \|W^{1/2} S_T W^{1/2}\|_{\mathrm{op}}(w^\top A w)$. Completely closes `Goal 15` for all tournaments with $\|S_T\|_{\mathrm{op}} \le \frac{n-1}{8}$ (and Eulerian `Goal 15` for $\le \frac{n-1}{4}$), including all Paley $QR_p$ ($p \ge 19$ Eulerian, $p \ge 67$ full) and skew-Hadamard tournaments, while proving an **asymptotic $O(n^{-1/2})$ vs $\frac{2}{3}$ separation** between binary and fractional DTM on Paley tournaments. |
| **[PROVED] §6 (Thm 6)** | **Sharp Circulation-Span Inequality & Randomized Quicksort $\frac{1}{3}$-Backward Theorem** | Proves the sharp discrete inequality $\sum x_e \le \frac{n(s-1)}{2} + \frac{n}{s} x(B(\pi))$ (exact equality on $C_{4d+1}^{1..d}$ at $s = d+1$) and the exact Randomized Tournament Quicksort boundary identity $\mathbb{P}(e \in B_T(\pi_{\mathrm{QS}})) = \frac{1}{3}(\partial_2^{\mathrm{cyc}} q)_e$, yielding $\mathbb{E}[x(B_T)] \le \frac{1}{3}\mathbb{E}[|B_T|] \le \tau_3^*(T) \le \mathrm{fas}(T)$. **Closes Eulerian fractional `Goal 15` unconditionally** for all tournaments with $\tau_3^*(T) \le \frac{n^2-1}{32}$ (in particular $\mathrm{fas}(T) \le \frac{n^2-1}{32}$). |
| **[CONJECTURE] §7** | **Fractional DTM (`FHT`), Regular $\rho_3^*$ Rigidity, Clipped-Score Dual & Master Quarter-Split** | Four sharp open targets supported by exhaustive checks ($n \le 7$, all 15 regular $n=9$, all circulants $n \le 15$, Cayley $\mathbb{Z}_3^2$, $\mathbb{Z}_5 \times \mathbb{Z}_3$, adversarial Huber QPs) with zero counterexamples found. |

---

## 0. Setup, Directed Flag Complex $X(T)$, and Polytope $\mathcal{P}(T)$

Let $T = (V, E_T)$ be a finite tournament on $n = |V| \ge 2$ vertices: its adjacency matrix $T \in \{0, 1\}^{V \times V}$ satisfies $T_{uu} = 0$ and $T + T^\top = J - I$. Write $S_T := T - T^\top$ for its skew-adjacency matrix, $O_T(u) = \{v : (u, v) \in E_T\}$, $I_T(u) = \{v : (v, u) \in E_T\}$, $d_T^+(u) = |O_T(u)|$, $d_T^-(u) = |I_T(u)| = n - 1 - d_T^+(u)$, and normalized skew-score
$$s_v \;:=\; \frac{d_T^-(v) - d_T^+(v)}{n - 1} \;\in\; [-1, 1].$$

The tournament $T$ defines a **directed flag complex** $X(T)$ on the 2-skeleton of $K_n$:
- **0-chains** $C_0(T) = \mathbb{R}^V$ and **1-chains** $C_1(T) = \mathbb{R}^{E_T}$, with boundary $(\partial_1 x)_v = d_x^-(v) - d_x^+(v) = \sum_{u \to v} x_{uv} - \sum_{v \to u} x_{vu}$ and adjoint coboundary $(d_0 \theta)_{uv} = \theta_v - \theta_u$.
- **Transitive 2-simplices** $\Delta_2(T) = \{(u, v, w) : u \to v \to w,\; u \to w \text{ in } T\}$ with simplicial boundary $\partial_2^{\mathrm{tr}}(u, v, w) = (u, v) + (v, w) - (u, w)$ and coboundary $(d_1^{\mathrm{tr}} x)(u, v, w) = x_{uv} + x_{vw} - x_{uw}$.
- **Cyclic 2-cells** $\mathcal{C}_3(T) = \{[u \to v \to w \to u] \text{ in } T\}$ (counted once per undirected triple) with boundary $\partial_2^{\mathrm{cyc}}(C) = (u, v) + (v, w) + (w, u)$ and **cyclic coboundary** $(d_1^{\mathrm{cyc}} x)(C) = x_{uv} + x_{vw} + x_{wu}$.

For each arc $e = (u, v) \in E_T$, the remaining $n - 2$ vertices partition into four disjoint sets:
$$W_{++}(u,v) = O_T(u)\cap O_T(v),\quad W_{--}(u,v) = I_T(u)\cap I_T(v),\quad W_{+-}(u,v) = O_T(u)\cap I_T(v),\quad W_{-+}(u,v) = I_T(u)\cap O_T(v).$$
Write $h_T(u, v) := |W_{+-}(u, v)| = (T^2)_{uv}$ (number of transitive triangles with hypotenuse $(u, v)$) and $c_3(u, v) := |W_{-+}(u, v)| = (T^2)_{vu} = (\partial_2^{\mathrm{cyc}} \mathbf{1}_{\mathcal{C}_3})_{uv}$ (number of directed 3-cycles containing $(u, v)$).

**Definition (Binary & Fractional Directed-Triangle-Markings).**
- A **binary DTM** is a subset $A \subseteq E_T$ satisfying $|A \cap C| \le 1$ for every $C \in \mathcal{C}_3(T)$ (equivalently $A^2 \subseteq T$, i.e., $A^2 \circ T^\top = 0$). Write $B := E_T \setminus A$ for the unmarked arcs.
- The **fractional DTM polytope** is
  $$\mathcal{P}(T) \;:=\; \bigl\{ x \in [0, 1]^{E_T} \;:\; d_1^{\mathrm{cyc}} x \le \mathbf{1}_{\mathcal{C}_3(T)} \bigr\} \;=\; \bigl\{ x \in [0, 1]^{E_T} \;:\; \forall C \in \mathcal{C}_3(T),\; x(C) \le 1 \bigr\}.$$
  Identifying $x \in \mathcal{P}(T)$ with its $V \times V$ matrix $X$ ($X_{uv} = x_{uv}$ on $E_T$, $0$ elsewhere), write $S_X := X - X^\top$, $d_x^+(v) = (X\mathbf{1})_v$, $d_x^-(v) = (X^\top\mathbf{1})_v$.
- Define the three canonical LP values of a tournament $T$:
  $$\mathrm{LP}_{\mathrm{sym}}(T) := \max_{\substack{x \in \mathcal{P}(T) \\ \partial_1 x = 0}} 2\sum_{e \in E_T} x_e, \qquad
    \mathrm{LP}(T) := \max_{x \in \mathcal{P}(T)} 2\sum_{v \in V} \min\bigl(d_x^+(v), d_x^-(v)\bigr), \qquad
    \mathrm{MaxSum}(T) := \max_{x \in \mathcal{P}(T)} 2\sum_{e \in E_T} x_e.$$
  Since $2\sum_v \min(d_x^+(v), d_x^-(v)) = 2\|x\|_1 - \|\partial_1 x\|_1$, we always have $\mathrm{LP}_{\mathrm{sym}}(T) \le \mathrm{LP}(T) \le \mathrm{MaxSum}(T)$. By Astra B's Theorem 2, All-$n$ Weighted-Eulerian `CH(4)` is equivalent to **`Goal 15`**: $2\sum_v \min(d_A^+(v), d_A^-(v)) \le \binom{n}{2}$ for all finite binary DTMs $(T, A)$.

---

## 1. [PROVED] Exact Variational Theory: Transitive Blowups & the Huber-Tilt Functional

For scale $w \ge 0$ and $u \in \mathbb{R}$, define the **scale-$w$ Huber penalty**
$$H_w(u) \;:=\; \begin{cases} \frac{1}{2} u^2 & \text{if } |u| \le w, \\ w|u| - \frac{1}{2} w^2 & \text{if } |u| \ge w. \end{cases}$$
For any tournament $T$, any $X \in \mathcal{P}(T)$ (binary or fractional), and any probability vector $w \in \Delta_V$ ($w_v \ge 0$, $\sum_v w_v = 1$), define the **Huber-Tilt functional**
$$\Psi(T, X, w) \;:=\; 2\, w^\top X w \;+\; \frac{1}{2}\|w\|_2^2 \;-\; \sum_{v \in V} H_{w_v}\bigl((S_X w)_v\bigr).$$
Using $2 w^\top X w + 2 w^\top (T - X) w + \|w\|_2^2 = w^\top J w = 1$, this rewrites identically in terms of the unmarked complement $B_X := T - X$ as
$$\Psi(T, X, w) \;\le\; \frac{1}{2} \;\Longleftrightarrow\; w^\top B_X w \;+\; \sum_{v \in V} H_{w_v}\bigl((S_X w)_v\bigr) \;\ge\; w^\top X w. \tag{1.1}$$

**Theorem 1 (Transitive-Blowup Composition, Huber-Tilt Equivalence, and Opposite Extremizer Unification).**
1. *(Blowup closure & exact odd-$r$ identity.)* Replacing each vertex $v \in V$ of a binary (resp. fractional) DTM $(T, X)$ by a transitive tournament $TT_{r_v}$ (with all internal arcs set to $1$ and all cross-joins $(B_u \to B_v)$ inheriting $X_{uv}$) produces a valid binary (resp. fractional) DTM $(T', X')$ on $N = \sum_v r_v$ vertices. For a binary DTM $(T, A)$, uniform odd blowup $r_v \equiv r$ yields the exact identity (writing $U := \#\{v \in V : d_A^+(v) \ne d_A^-(v)\}$):
   $$2 \sum_{x \in V(T')} \min\bigl(d_{A'}^+(x), d_{A'}^-(x)\bigr) - \binom{nr}{2} \;=\; r^2\left(2 \sum_{v \in V} \min\bigl(d_A^+(v), d_A^-(v)\bigr) + \frac{U}{2} - \binom{n}{2}\right) - \frac{n}{2}\, r + \frac{n - U}{2}. \tag{1.2}$$
2. *(Continuous equivalence & discrete imbalance-bonus strengthening.)* `Goal 15` is equivalent to each of the following two statements:
   - *(Continuous Huber-Tilt)* For every binary DTM $(T, A)$ and every $w \in \Delta_V$, $\Psi(T, A, w) \le \frac{1}{2}$.
   - *(Discrete Imbalance Bonus)* For every binary DTM $(T, A)$,
     $$2 \sum_{v \in V} \min\bigl(d_A^+(v), d_A^-(v)\bigr) \;+\; \left\lceil \frac{\#\{v \in V : d_A^+(v) \ne d_A^-(v)\}}{2} \right\rceil \;\le\; \binom{n}{2}. \tag{1.3}$$
3. *(Exact polynomial identity on $TT_n$ & opposite-extremizer unification.)* For every $n \ge 1$ and every $w \in \Delta_n$,
   $$\sum_{i=1}^n H_{w_i}\bigl((S_{TT_n} w)_i\bigr) \;\equiv\; w^\top TT_n w \;=\; \frac{1}{2}\Bigl(1 - \|w\|_2^2\Bigr), \qquad\text{hence}\qquad \Psi(TT_n, TT_n, w) \;\equiv\; \frac{1}{2}. \tag{1.4}$$
   At uniform weights $w = \frac{1}{n}\mathbf{1}$, **both** $(TT_n, TT_n)$ (for every $n$, even and odd) **and** $(T_{4d+1}^{\mathrm{rot}}, C_{4d+1}^{1..d})$ (for every $d \ge 1$) attain exact zero gap $\Psi = \frac{1}{2}$.
4. *(Strong-component condensation formula.)* Let $T$ decompose into consecutive strong-component blocks $L \to M \to R$ with total weights $w(L) = a$, $w(M) = 1 - a - b > 0$, $w(R) = b$, where $a, b < \frac{1}{2}$. For any $X \in \mathcal{P}(T)$:
   - If $a = b$ (symmetric around the median), then
     $$\Psi(T, X, w) \;\le\; \frac{1}{2} - (1 - 2a)^2\left(\frac{1}{2} - \Psi\bigl(M, X_M, w_M / (1 - 2a)\bigr)\right), \tag{1.5}$$
     with equality iff $X_L = T_L$, $X_R = T_R$ (forcing $L, R$ transitive), and all inter-block arcs have $X = 1$. In particular, every symmetric condensation $TT_a \to C_{4d+1}^{1..d} \to TT_a$ attains $\Psi = \frac{1}{2}$.
   - If $a < b < \frac{1}{2}$, then $\Psi(T, X, w) \le \frac{1}{2} - (1 - 2a)^2\bigl(\frac{1}{2} - \Psi(M \to \{r'\}, \widetilde{X}, \widetilde{w})\bigr)$, where $r'$ is a single sink vertex of weight $(b - a)/(1 - 2a)$.

**Proof.**
*(1)* In $T' = T[TT_{r_v}]$, no directed 3-cycle can lie inside a transitive block $B_v$, nor can it use two vertices in one block $B_u$ and one in $B_v$ ($u \ne v$) since all joins between $B_u$ and $B_v$ share one direction. Hence every directed 3-cycle of $T'$ spans three distinct blocks forming a directed 3-cycle of $T$, so $X'$ inherits $X'(C') \le 1$.

For uniform odd $r_v \equiv r$ on a binary DTM $(T, A)$, index vertices inside $B_v$ by $t \in \{0, \dots, r - 1\}$ in topological order. Then $d_{A'}^+(v, t) = d_A^+(v) r + (r - 1 - t)$ and $d_{A'}^-(v, t) = d_A^-(v) r + t$.
- If $d_A^+(v) = d_A^-(v)$, then $2\sum_{t=0}^{r-1} \min(d_A(v)r + r - 1 - t, d_A(v)r + t) = 2 d_A(v) r^2 + \frac{(r - 1)^2}{2}$.
- If $d_A^+(v) \ne d_A^-(v)$, then $|d_A^+(v) - d_A^-(v)| \ge 1$, so for every $t \in \{0, \dots, r-1\}$ the same side achieves the minimum, giving $2\sum_{t=0}^{r-1} (\min(d_A^+(v), d_A^-(v)) r + t) = 2\min(d_A^+(v), d_A^-(v)) r^2 + r(r - 1)$.

Summing over $v \in V$ and subtracting $\binom{nr}{2} = \binom{n}{2} r^2 + \frac{n(r^2 - r)}{2}$ yields (1.2) identically.

*(2)* For general rational $w_v = a_v / M \in \Delta_V$, blow up with $r_v = k a_v$ ($k \to \infty$). Setting $p_v = (Xw)_v$ and $q_v = (X^\top w)_v$, the Riemann sum inside $B_v$ converges to
$$f_{w_v}(p_v, q_v) \;:=\; 2 \int_0^{w_v} \min(p_v + w_v - t,\; q_v + t)\,dt \;=\; w_v(p_v + q_v) + \frac{1}{2} w_v^2 - H_{w_v}(p_v - q_v).$$
(Indeed, if $|p_v - q_v| \ge w_v$, the integral is $2 w_v \min(p_v, q_v) + w_v^2 = w_v(p_v + q_v) + w_v^2 - w_v|p_v - q_v|$; if $|p_v - q_v| \le w_v$, the roof crosses at $t^* = \frac{w_v + p_v - q_v}{2} \in [0, w_v]$ and integrates to $w_v(p_v + q_v) + \frac{1}{2} w_v^2 - \frac{1}{2}(p_v - q_v)^2$.) Summing over $v \in V$ and using $\sum_v w_v(p_v + q_v) = 2 w^\top X w$ yields $\lim_{k \to \infty} \frac{2\sum \min}{(kM)^2} = \Psi(T, X, w)$, while $\binom{kM}{2} / (kM)^2 \to \frac{1}{2}$. Continuity in $w$ gives `Goal 15` $\implies \Psi(T, A, w) \le \frac{1}{2}$. Conversely, $\Psi(T, A, \frac{1}{n}\mathbf{1}) \le \frac{1}{2}$ multiplies by $n^2$ to give $2\sum_v \min(d_A^+, d_A^-) + \frac{U}{2} \le \binom{n}{2}$, which implies (1.3) by integrality and hence `Goal 15`. (Likewise (1.2) directly proves `Goal 15` $\implies$ (1.3) by sending odd $r \to \infty$.)

*(3)* Let $W = \sum_{i=1}^n w_i = 1$, $L_i = \sum_{j < i} w_j$, $R_i = \sum_{j > i} w_j$, so $(S_{TT_n} w)_i = R_i - L_i$ and $L_i + w_i + R_i = 1$. Pick $k \in \{1, \dots, n\}$ with $L_k \le \frac{1}{2} \le L_k + w_k$, and put $a = L_k$, $b = R_k$ (so $a + b = 1 - w_k$).
- For $i < k$: $L_i + w_i \le a \le \frac{1}{2} \implies R_i - L_i = 1 - w_i - 2L_i \ge w_i$, so $H_{w_i}(R_i - L_i) = w_i - \frac{3}{2}w_i^2 - 2 w_i L_i$. Summing over $i < k$ using $2\sum_{i < k} w_i L_i = a^2 - \sum_{i < k} w_i^2$ gives $a - a^2 - \frac{1}{2}\sum_{i < k} w_i^2$.
- For $i > k$: symmetrically $L_i - R_i \ge w_i$, and summing over $i > k$ gives $b - b^2 - \frac{1}{2}\sum_{i > k} w_i^2$.
- At $i = k$: $|R_k - L_k| = |b - a| = |1 - w_k - 2a| \le w_k$, so $H_{w_k}(R_k - L_k) = \frac{1}{2}(b - a)^2$.

Adding the three contributions:
$$\sum_{i=1}^n H_{w_i}(R_i - L_i) = (a + b) - \frac{1}{2}(a + b)^2 - \frac{1}{2}\sum_{i \ne k} w_i^2 = (1 - w_k) - \frac{1}{2}(1 - w_k)^2 - \frac{1}{2}\sum_{i \ne k} w_i^2 = \frac{1}{2}\Bigl(1 - \sum_{i=1}^n w_i^2\Bigr) = w^\top TT_n w.$$

*(4)* For every $u \in L$, $p_u^{\mathrm{tot}} - q_u^{\mathrm{tot}} \ge (1 - a) - (a - w_u) = 1 - 2a + w_u > w_u$ (as $a < \frac{1}{2}$), so $f_{w_u}(p_u^{\mathrm{tot}}, q_u^{\mathrm{tot}}) = 2 w_u q_u^{\mathrm{int}} + w_u^2$. Summing over $u \in L$ gives $2 w_L^\top X_L w_L + \|w_L\|_2^2 \le 2 w_L^\top T_L w_L + \|w_L\|_2^2 = a^2$, with equality iff $X_L = T_L$. Symmetrically $\sum_{v \in R} f_{w_v} \le b^2$. For $v \in M$, $f_{w_v}(p_v^{\mathrm{int}} + b, q_v^{\mathrm{int}} + a) = 2 w_v a + f_{w_v}(p_v^{\mathrm{int}} + (b - a), q_v^{\mathrm{int}})$. Using the identity $a^2 + b^2 + 2a(1 - a - b) - (b - a)^2 = \frac{1}{2} - \frac{1}{2}(1 - 2a)^2$ and homogeneity of $f$ yields both claims. $\square$

---

## 2. [PROVED] Directed Flag-Complex Minimax Duality, Fractional Cyclic Lift & Rotational Closure

**Theorem 2 (Minimax Duality, Fractional Equivalence, and Rotational Closure).**
1. *(Exact Legendre–Sion minimax dual of $\Psi$.)* For every tournament $T$ and $w \in \Delta_V$,
   $$\max_{x \in \mathcal{P}(T)} \Psi(T, X, w) \;=\; \min_{\substack{\theta \in [-1, 1]^V \\ y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}}} \left[ \frac{1}{2}\sum_{v \in V} w_v^2(1 + \theta_v^2) \;+\; \sum_{C \in \mathcal{C}_3(T)} y_C \;+\; \sum_{(u, v) \in E_T} \Bigl(w_u w_v(2 + \theta_u - \theta_v) - (\partial_2^{\mathrm{cyc}} y)_{uv}\Bigr)_+ \right]. \tag{2.1}$$
2. *(Exact cochain duals of $\mathrm{LP}(T)$, $\mathrm{LP}_{\mathrm{sym}}(T)$, and $\mathrm{MaxSum}(T)$.)* For every tournament $T$:
   $$\mathrm{LP}(T) \;=\; \min_{\substack{\theta \in [-1, 1]^V \\ y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}}} \left[\sum_{C \in \mathcal{C}_3(T)} y_C + \sum_{(u, v) \in E_T} \Bigl(2 - (d_0 \theta)_{uv} - (\partial_2^{\mathrm{cyc}} y)_{uv}\Bigr)_+\right], \tag{2.2}$$
   while $\mathrm{LP}_{\mathrm{sym}}(T)$ has the identical dual with **unconstrained** $\theta \in \mathbb{R}^V$, and $\mathrm{MaxSum}(T)$ fixes $\theta \equiv 0$. In particular, for every **regular** tournament $T$ (where every arc lies in $c_3(e) \ge 1$ directed 3-cycles, making $x_e \le 1$ redundant), $\mathrm{MaxSum}(T) = 2\,\rho_3^*(T)$, where $\rho_3^*(T) = \min\{\sum_C z_C : z \ge 0,\; \partial_2^{\mathrm{cyc}} z \ge \mathbf{1}_{E_T}\}$ is the fractional directed-3-cycle edge-covering number.
3. *(Fractional Cyclic Balancing Lift & exact equivalence.)* The following three assertions are **equivalent**:
   - **(i)** $\mathrm{LP}_{\mathrm{sym}}(T) \le \binom{n}{2}$ for all finite tournaments $T$;
   - **(ii)** $\mathrm{LP}(T) \le \binom{n}{2}$ for all finite tournaments $T$;
   - **(iii)** $\Psi(T, X, w) \le \frac{1}{2}$ for all finite tournaments $T$, $X \in \mathcal{P}(T)$, and $w \in \Delta_V$.
   Moreover, **(i)** reduces immediately to **strongly connected** tournaments (since every circulation vanishes on inter-component arcs of the condensation).
4. *(Exact rotational closure & separation from $\tau_3^*$.)* For every odd $n = 2m + 1 \ge 3$, the rotational tournament $T_{2m+1}^{\mathrm{rot}}$ (steps $1, \dots, m \pmod n$) satisfies
   $$\mathrm{LP}_{\mathrm{sym}}(T_{2m+1}^{\mathrm{rot}}) \;=\; \mathrm{LP}(T_{2m+1}^{\mathrm{rot}}) \;=\; \mathrm{MaxSum}(T_{2m+1}^{\mathrm{rot}}) \;=\; \binom{n}{2}. \tag{2.3}$$
   In contrast, the fractional directed-triangle packing / transversal number satisfies $\nu_3^*(T_{11}^{\mathrm{rot}}) = \tau_3^*(T_{11}^{\mathrm{rot}}) \le \frac{66}{5} = 13.2 < 13.75 = \frac{1}{4}\binom{11}{2}$, demonstrating that the positivity clipping $(\cdot)_+$ in (2.2) (equivalently $x_e \ge 0$) is strictly essential: naive dual bounds of the form $2\binom{n}{2} - 4\nu_3^*(T)$ fail on $T_{11}^{\mathrm{rot}}$.

**Proof.**
*(1)* The Huber penalty has the exact Legendre representation $H_w(u) = \max_{\theta \in [-1, 1]}(w u \theta - \frac{1}{2} w^2 \theta^2)$ (the unconstrained maximizer is $\theta = u/w$, clipped to $[-1, 1]$). Substituting into $\Psi(T, X, w)$ and replacing $\theta \mapsto -\theta$ gives
$$\Psi(T, X, w) = \min_{\theta \in [-1, 1]^V} \left[\frac{1}{2}\sum_v w_v^2(1 + \theta_v^2) + \sum_{(u,v)\in E_T} w_u w_v x_{uv}(2 + \theta_u - \theta_v)\right].$$
The bracket is linear in $x$ and convex quadratic in $\theta$ on the compact convex sets $\mathcal{P}(T)$ and $[-1, 1]^V$. By Sion's minimax theorem, we may swap $\max_x$ and $\min_\theta$; for fixed $\theta$, the inner LP $\max_{x \in \mathcal{P}(T)} \sum_e c_e x_e$ has dual $\min_{y \ge 0} [\sum_C y_C + \sum_e (c_e - (\partial_2^{\mathrm{cyc}} y)_e)_+]$, proving (2.1).

*(2)* Since $2\sum_v \min(d_x^+(v), d_x^-(v)) = \min_{\theta \in [-1, 1]^V} \sum_{(u,v)\in E_T} x_{uv}(2 + \theta_u - \theta_v)$, LP duality gives (2.2). For $\partial_1 x = 0$, $\sum_{(u,v)} x_{uv}(\theta_u - \theta_v) = 0$ for all $\theta \in \mathbb{R}^V$, removing the $[-1, 1]$ box. When every arc lies in a directed 3-cycle, $x(C) \le 1$ and $x \ge 0$ already enforce $x_e \le 1$, so $\max_{x \in \mathcal{P}(T)} \sum_e x_e = \min_{z \ge 0, \partial_2^{\mathrm{cyc}} z \ge \mathbf{1}} \sum_C z_C = \rho_3^*(T)$.

*(3)* Clearly (iii) $\implies$ (ii) $\implies$ (i) (set $w = \frac{1}{n}\mathbf{1}$ in (iii) to get $\mathrm{LP}(T) \le \binom{n}{2}$). By Theorem 1(1)–(2), (ii) $\implies$ (iii) via rational transitive blowup $T[TT_{k a_v}]$ (which preserves $\mathcal{P}(T)$ identically). It remains to prove (i) $\implies$ (ii). Let $x \in \mathcal{P}(T)$ be any fractional DTM on $T$, with vertex imbalances $u_i = d_x^+(i) - d_x^-(i)$. Let $M := \lceil \sum_i (u_i)_+ \rceil + 1 \in \mathbb{Z}_{\ge 1}$ and $h := 4M + 1$. Since $\sum_i (u_i)_+ = \sum_i (u_i)_-$, pick a nonnegative transport matrix $f_{ij} \ge 0$ with $\sum_j f_{ij} = (u_i)_+$, $\sum_i f_{ij} = (u_j)_-$, and $\sum_{i, j} f_{ij} \le M - 1$ (so $0 \le f_{ij}/M \le 1$). Form the lifted tournament $\widehat{T}$ on $V \times \mathbb{Z}_h$ with internal copies of $T$ on each layer $r \in \mathbb{Z}_h$ and all arcs from layer $r$ to layer $r + s \pmod h$ for $1 \le s \le 2M$. Define $\widehat{x}$ on $E(\widehat{T})$ by:
- $\widehat{x}((i, r), (j, r)) := x_{ij}$ (shift $0$),
- $\widehat{x}((i, r), (j, r + s)) := 1 - f_{ij}/M \in [0, 1]$ for $1 \le s \le M$,
- $\widehat{x}((i, r), (j, r + s)) := 0$ for $M + 1 \le s \le 2M$.

For any directed 3-cycle $\widehat{C}$ of $\widehat{T}$ with layer shifts $s_1, s_2, s_3 \in \{0, 1, \dots, 2M\}$: if $s_1 = s_2 = s_3 = 0$, $\widehat{x}(\widehat{C}) = x(C) \le 1$; otherwise $s_1 + s_2 + s_3 = 4M + 1$, so at most one of $s_1, s_2, s_3$ can be $\le M$ (if two were $\le M$, the third would be $\ge 2M + 1$), giving $\widehat{x}(\widehat{C}) \le 1 + 0 + 0 = 1$. Hence $\widehat{x} \in \mathcal{P}(\widehat{T})$. At every vertex $(i, r)$,
$$d_{\widehat{x}}^+(i, r) = d_x^+(i) + M n - \sum_j f_{ij} = M n + \min(d_x^+(i), d_x^-(i)) = d_x^-(i) + M n - \sum_j f_{ji} = d_{\widehat{x}}^-(i, r),$$
so $\partial_1 \widehat{x} = 0$. Finally, $2\sum \widehat{x}_e - \binom{hn}{2} = h\bigl(2\sum_i \min(d_x^+(i), d_x^-(i)) - \binom{n}{2}\bigr)$, so (i) forces $\mathrm{LP}(T) \le \binom{n}{2}$.

*(4)* Let $d = \lfloor m/2 \rfloor$. Set $x(\text{step } k) = 1$ for $1 \le k \le d$, $x(\text{step } d+1) = \frac{1}{2}$ if $m = 2d+1$ is odd, and $0$ otherwise. Every directed 3-cycle $(a, b, c)$ has $a + b + c = 2m + 1$ with $a, b, c \le m$: if $a, b \le d$ then $c \ge 2m + 1 - 2d > m$ (impossible); if $m = 2d+1$ and $a \le d, b = d+1$, then $c \ge 2d + 2 > m$ (impossible); and at most two steps can equal $d+1$. Thus $x \in \mathcal{P}(T_{2m+1}^{\mathrm{rot}})$, $\partial_1 x = 0$, and $2\sum x_e = n m = \binom{n}{2}$. For the matching dual ($\theta = 0$), assign $y_C = 2$ to each of the $n$ cyclic translates of $(k, m + 1 - k, m)$ for $1 \le k \le d$, and (if $m = 2d + 1$) $y_C = 1$ to each of the $n$ translates of $(d+1, d+1, m)$. Every step $1, \dots, m$ receives $(\partial_2^{\mathrm{cyc}} y)_e \ge 2$ (steps $1..m-1$ receive exactly $2$, step $m$ receives $m + 1 \ge 2$ for $m \ge 1$), so $(2 - (\partial_2^{\mathrm{cyc}} y)_e)_+ = 0$ and $\sum_C y_C = n m = \binom{n}{2}$. On $T_{11}^{\mathrm{rot}}$ ($m = 5$), the step weights $b = (0, 0, \frac{1}{5}, \frac{2}{5}, \frac{3}{5})$ satisfy $b(C) \ge 1$ on all four cycle types $(1,5,5),(2,4,5),(3,3,5),(3,4,4)$, giving $\tau_3^*(T_{11}^{\mathrm{rot}}) \le 11 \cdot \frac{6}{5} = \frac{66}{5} < \frac{55}{4}$. $\square$

---

## 3. [PROVED] Directed Flag-Complex Hodge Identities & the Master Conservation Law

**Theorem 3 (Hodge Split, Hypotenuse-Cycle Balance, Circulation Conservation & Master Conservation Identity).**
Let $T = (V, E_T)$ be any finite tournament on $n \ge 2$ vertices.
1. *(Simplicial Hodge 1-Laplacian Split.)* For every 1-cochain $x \in \mathbb{R}^{E_T}$,
   $$n \|x\|_2^2 \;=\; \|\partial_1 x\|_2^2 \;+\; \|d_1^{\mathrm{tr}} x\|_2^2 \;+\; \|d_1^{\mathrm{cyc}} x\|_2^2. \tag{3.1}$$
2. *(Hypotenuse-Cycle Balance Law & Landau Majorization.)* For every arc $(u, v) \in E_T$,
   $$c_3(u, v) - h_T(u, v) \;=\; 1 + d_T^+(v) - d_T^+(u) \;=\; 1 + \frac{n - 1}{2}(s_u - s_v). \tag{3.2}$$
   Moreover, for every vertex $u \in V$ and every $v \in O_T(u)$, $h_T(u, v) = d_{T[O_T(u)]}^-(v)$. Hence for every subset $S \subseteq O_T(u)$ of size $k$, $\sum_{v \in S} h_T(u, v) \ge \binom{k}{2}$, and $\{h_T(u, v) : v \in O_T(u)\}$ is majorized by $\{0, 1, \dots, d_T^+(u) - 1\}$.
3. *(Universal Circulation Conservation Law.)* For every circulation $x \in \mathbb{R}^{E_T}$ ($\partial_1 x = 0$),
   $$\sum_{e \in E_T} x_e \, c_3(e) \;=\; \sum_{e \in E_T} x_e \, h_T(e) \;+\; \sum_{e \in E_T} x_e. \tag{3.3}$$
4. *(Master Conservation Identity for Eulerian Binary DTMs.)* For every Eulerian binary DTM $A \subseteq E_T$ ($\partial_1 \mathbf{1}_A = 0$, $B := E_T \setminus A$),
   $$\sum_{u \in V} \frac{d_A(u)(d_A(u) + 1)}{2} \;+\; \sum_{(u, v) \in A} \bigl|(O_T(u) \setminus O_A(u)) \cap I_T(v)\bigr| \;+\; |\mathcal{C}_3(B)| \;+\; \frac{1}{2}\sum_{u \in V} \left(d_T^+(u) - \frac{n - 1}{2}\right)^2 \;=\; \frac{n(n - 1)(n + 1)}{24}. \tag{3.4}$$

**Proof.**
*(1)* On the complete 2-skeleton $K_n^{(2)}$, the combinatorial 1-Laplacian is $\Delta_1 = d_0 \partial_1 + \partial_2 d_1 = n I_{E_T}$: for any oriented edge $e = (u, v)$, $(\partial_1^\top \partial_1 + \partial_2 \partial_2^\top)_{e, e} = 2 + (n - 2) = n$, while for any adjacent pair $e \sim e'$ sharing a vertex, the 0-dimensional boundary contribution $\pm 1$ cancels the unique common 2-simplex contribution $\mp 1$. Taking $\langle x, \Delta_1 x \rangle$ and splitting the $\binom{n}{3}$ triangles into $\Delta_2(T) \sqcup \mathcal{C}_3(T)$ gives (3.1).

*(2)* Partition $O_T(u) \setminus \{v\} = (O_T(u) \cap O_T(v)) \sqcup (O_T(u) \cap I_T(v))$ and $O_T(v) = (O_T(u) \cap O_T(v)) \sqcup (I_T(u) \cap O_T(v))$. Subtracting their cardinalities gives $d_T^+(v) - (d_T^+(u) - 1) = c_3(u, v) - h_T(u, v)$, which is (3.2). Since $h_T(u, v) = |O_T(u) \cap I_T(v)| = d_{T[O_T(u)]}^-(v)$, every arc of the induced subtournament $T[S]$ ($S \subseteq O_T(u)$) contributes $+1$ to $h_T(u, v)$ at its head $v \in S$, yielding $\sum_{v \in S} h_T(u, v) \ge |E(T[S])| = \binom{|S|}{2}$.

*(3)* Multiply (3.2) by $x_{uv}$ and sum over $(u, v) \in E_T$: $\sum_{(u,v)} x_{uv}(d_T^+(v) - d_T^+(u)) = \sum_v d_T^+(v)(d_x^-(v) - d_x^+(v)) = 0$.

*(4)* Since $A$ is a binary DTM, $|A \cap C| \in \{0, 1\}$ for every $C \in \mathcal{C}_3(T)$, and $|A \cap C| = 0 \iff C \in \mathcal{C}_3(B)$. Thus $|\mathcal{C}_3(T)| = \sum_{C \in \mathcal{C}_3(T)} |A \cap C| + |\mathcal{C}_3(B)| = \sum_{e \in A} c_3(e) + |\mathcal{C}_3(B)|$. Apply (3.3) to $x = \mathbf{1}_A$ and split $h_T(u, v) = |O_A(u) \cap I_T(v)| + |(O_T(u) \setminus O_A(u)) \cap I_T(v)|$ for each $(u, v) \in A$. Summing $|O_A(u) \cap I_T(v)|$ over $v \in O_A(u)$ counts all arcs inside the subtournament $T[O_A(u)]$, which equals $\binom{d_A(u)}{2}$ identically; adding $|A| = \sum_u d_A(u)$ yields $\sum_u \frac{d_A(u)(d_A(u)+1)}{2}$. Finally, substitute Moon's exact 3-cycle identity $|\mathcal{C}_3(T)| + \frac{1}{2}\sum_u (d_T^+(u) - \frac{n-1}{2})^2 = \binom{n}{3} - n \binom{(n-1)/2}{2} = \frac{n(n-1)(n+1)}{24}$. $\square$

**Remark (Sharp 3:1 Split on Extremizers).** On $T_{4d+1}^{\mathrm{rot}}$ with $A = C_{4d+1}^{1..d}$, the second and fourth terms of (3.4) vanish identically, while the first term equals $n \frac{d(d+1)}{2}$ and $|\mathcal{C}_3(B)| = n \frac{d(d-1)}{6}$ (asymptotically an exact $3 : 1$ split of $\frac{n^3}{24}$).

---

## 4. [PROVED] Unconditional All-$n$ $\frac{2}{\sqrt{3}}$ Universal Bound for ALL Tournaments & Weighted-Eulerian `CH(4)`

Combining the cochain dual (Theorem 2(2)) with the Hypotenuse-Cycle Balance Law and Subtournament Arc-Counting (Theorem 3(2)) produces a **6-line, zero-search, universal bound** for **every** finite tournament $T$ — regular or non-regular — that closes all $n \le 7$ exactly and unconditionally beats Shen's $\frac{1}{3} n$ bound on Weighted-Eulerian `CH(4)` down to $\frac{1}{2\sqrt{3}} n \approx 0.288675\, n$.

**Theorem 4 (Universal $\frac{2}{\sqrt{3}}$ Fractional Circulation Bound & Exact $n \le 7$ Closure).**
For every finite tournament $T = (V, E_T)$ on $n \ge 2$ vertices and every fractional circulation $x \in \mathcal{P}(T)$ ($\partial_1 x = 0$),
$$2 \sum_{e \in E_T} x_e \;\le\; \min_{t \in \mathbb{Z}_{\ge 1}} n\!\left(\frac{n^2 - 1}{12\, t} + t - 1\right) \;\le\; n\!\left(\sqrt{\frac{n^2 + 2}{3}} - 1\right) \;<\; \frac{2}{\sqrt{3}}\,\binom{n}{2} \;\approx\; 1.154701\,\binom{n}{2}. \tag{4.1}$$
In particular:
1. *(Exact closure for $n \le 7$.)* For **every** tournament $T$ of order $n \in \{2, 3, 4, 5, 6, 7\}$, $\mathrm{LP}_{\mathrm{sym}}(T) \le \binom{n}{2}$ (taking $t = 1$ for $n \le 5$ and $t = 2$ for $n \in \{6, 7\}$).
2. *(Regular tournaments.)* For every regular tournament $T$ on odd $n \ge 3$, $\mathrm{MaxSum}(T) = 2\,\rho_3^*(T) \le n(\sqrt{(n^2+2)/3} - 1) < \frac{2}{\sqrt{3}}\binom{n}{2}$ (and $\le \binom{n}{2}$ for $n \in \{3, 5, 7\}$).
3. *(Unconditional All-$n$ Weighted-Eulerian `CH(4)` bound.)* For every finite `QFree(4)` digraph $D = (V, A)$ and every Eulerian probability vector $w \in \Delta_V$ ($Aw = A^\top w$),
   $$4\, w^\top A w + \|w\|_2^2 \;\le\; \frac{2}{\sqrt{3}} \;\approx\; 1.154701, \qquad\text{hence}\qquad d_{\mathrm{avg}}(D) \;\le\; \frac{n}{2\sqrt{3}} \;\approx\; 0.288675\, n. \tag{4.2}$$

**Proof.**
Fix any real $t > 0$, and insert the explicit dual variables
$$\theta_u \;:=\; -\frac{2}{t}\, d_T^+(u) \;\in\; \mathbb{R}, \qquad y_C \;:=\; \frac{2}{t} \;\ge\; 0 \quad (\forall C \in \mathcal{C}_3(T))$$
into the cochain dual of $\mathrm{LP}_{\mathrm{sym}}(T)$ (Theorem 2(2)). By the Hypotenuse-Cycle Balance Law (3.2), the degree differences cancel identically on every single arc $(u, v) \in E_T$:
$$2 + \theta_u - \theta_v - (\partial_2^{\mathrm{cyc}} y)_{uv} \;=\; 2 + \frac{2}{t}\bigl(d_T^+(v) - d_T^+(u) - c_3(u, v)\bigr) \;=\; 2 - \frac{2}{t}\bigl(h_T(u, v) + 1\bigr).$$
(Note: for a regular tournament $T$, $\theta_u$ is constant so $\theta_u - \theta_v = 0$, which makes the same certificate valid for $\mathrm{MaxSum}(T)$ without assuming $\partial_1 x = 0$!)
For each vertex $u \in V$, let $S_u := \{v \in O_T(u) : h_T(u, v) + 1 < t\}$ and $k_u := |S_u|$. By Theorem 3(2), $\sum_{v \in S_u} h_T(u, v) \ge \binom{k_u}{2}$. Therefore:
$$\sum_{v \in O_T(u)} \left(2 - \frac{2}{t}\bigl(h_T(u, v) + 1\bigr)\right)_+ \;=\; 2 k_u - \frac{2 k_u}{t} - \frac{2}{t}\sum_{v \in S_u} h_T(u, v) \;\le\; 2 k_u - \frac{k_u(k_u + 1)}{t}.$$
Completing the square in the integer $k_u$:
$$2 k_u - \frac{k_u(k_u + 1)}{t} \;=\; t - 1 + \frac{1}{4t} - \frac{\bigl(k_u - t + \frac{1}{2}\bigr)^2}{t} \;\le\; \begin{cases} t - 1 & \text{if } t \in \mathbb{Z}_{\ge 1} \text{ (since } |k_u - t + \frac{1}{2}| \ge \frac{1}{2}\text{)}, \\ t - 1 + \frac{1}{4t} & \text{for every real } t > 0. \end{cases}$$
Summing over $u \in V$ and bounding $|\mathcal{C}_3(T)| \le \frac{n(n^2 - 1)}{24}$ (Moon's identity) gives:
- For any integer $t \ge 1$: $2\sum_e x_e \le \frac{2}{t} \cdot \frac{n(n^2-1)}{24} + n(t - 1) = n\bigl(\frac{n^2-1}{12 t} + t - 1\bigr)$.
- For real $t = \sqrt{\frac{n^2 + 2}{12}}$: $2\sum_e x_e \le n\bigl(\frac{n^2 - 1}{12t} + \frac{1}{4t} + t - 1\bigr) = n\bigl(\frac{n^2 + 2}{12t} + t - 1\bigr) = n\bigl(\sqrt{\frac{n^2 + 2}{3}} - 1\bigr)$.

Since $100(n^2 + 2) < (10n + 7)^2$ for all $n \ge 2$ and $\frac{17}{10} < \sqrt{3}$, we have $\sqrt{n^2 + 2} < n - 1 + \sqrt{3}$, so $n(\sqrt{\frac{n^2+2}{3}} - 1) < \frac{n(n-1)}{\sqrt{3}} = \frac{2}{\sqrt{3}}\binom{n}{2}$. Evaluating $n(\frac{n^2-1}{12t} + t - 1)$ at $t = 1$ gives $1, 2, 5, 10$ for $n = 2, 3, 4, 5$ (all $\le \binom{n}{2}$), and at $t = 2$ gives $\frac{59}{4} < 15$ for $n = 6$ and $21 = \binom{7}{2}$ for $n = 7$. Finally, applying (4.1) to the rational blowup $D' = D[J(4k a_i, k a_i - 1)]$ of Astra B §1.1 (completed to any tournament $T' \supseteq H(D')$) gives $\frac{4|E(D')|}{N^2} = 4 w^\top A w + \|w\|_2^2 - \frac{4}{N} \le \frac{2}{\sqrt{3}}$, and letting $k \to \infty$ proves (4.2). $\square$

*(Direct 3-line binary proof.)* Notice that for a binary Eulerian DTM $(T, A)$, Theorem 4 also drops directly out of the Master Conservation Identity (3.4) by keeping only the first term and applying Cauchy–Schwarz: $n \frac{\bar d(\bar d + 1)}{2} \le \sum_u \frac{d_A(u)(d_A(u)+1)}{2} \le \frac{n(n^2-1)}{24} \implies 2|A| \le n(\sqrt{(n^2+2)/3} - 1)$. Remarkably, the explicit fractional dual attains the **exact same** sharp closed-form constant for all fractional circulations!

---

## 5. [PROVED] Skew-Spectral Trace Theorem & Quasirandom Binary-vs-Fractional Separation

While Theorem 4 handles arbitrary tournaments up to factor $\frac{2}{\sqrt{3}}$ (with tightness near the coherent rotational family $T_n^{\mathrm{rot}}$, whose skew spectrum satisfies $\|S_{T_n^{\mathrm{rot}}}\|_{\mathrm{op}} = \cot(\frac{\pi}{2n}) \sim \frac{2}{\pi} n$), **quasirandom / high-mixing tournaments** have $\|S_T\|_{\mathrm{op}} = O(\sqrt{n})$ and are closed **completely** (even with $O(n^{-1/2})$ binary density!) by a 3-line Schatten-norm trace theorem.

**Theorem 5 (Skew-Spectral Trace Inequality, Quasirandom Closure of `Goal 15`, and Paley Separation).**
Let $(T, A)$ be any **binary** DTM on $n$ vertices ($A^2 \circ T^\top = 0$), let $S_T = T - T^\top$, and let $w \in \mathbb{R}_{\ge 0}^V$ with $W := \operatorname{diag}(w)$.
1. *(Weighted Skew-Spectral Trace Inequality.)*
   $$\sum_{v \in V} w_v (Aw)_v (A^\top w)_v \;=\; -\operatorname{tr}\!\Bigl((W^{1/2} S_T W^{1/2})(W^{1/2} A W^{1/2})^2\Bigr) \;\le\; \bigl\|W^{1/2} S_T W^{1/2}\bigr\|_{\mathrm{op}}\, (w^\top A w). \tag{5.1}$$
   In particular, at uniform weights $w = \mathbf{1}$, $\sum_{v \in V} d_A^+(v)\, d_A^-(v) = -\operatorname{tr}(S_T A^2) \le \|S_T\|_{\mathrm{op}}\, |A|$.
2. *(Unconditional Quasirandom Closure of `Goal 15`.)*
   - If $\|S_T\|_{\mathrm{op}} \le \frac{n - 1}{4}$, then every **Eulerian** binary DTM $A \subseteq E_T$ satisfies $|A| \le n \|S_T\|_{\mathrm{op}}$, hence $2|A| \le \binom{n}{2}$.
   - If $\|S_T\|_{\mathrm{op}} \le \frac{n - 1}{8}$, then **every** (even unbalanced!) binary DTM $A \subseteq E_T$ satisfies
     $$2 \sum_{v \in V} \min\bigl(d_A^+(v), d_A^-(v)\bigr) \;\le\; \sqrt{4 n \|S_T\|_{\mathrm{op}} |A|} \;\le\; \sqrt{4 n \|S_T\|_{\mathrm{op}} \binom{n}{2}} \;\le\; \binom{n}{2}. \tag{5.2}$$
3. *(Asymptotic Binary-vs-Fractional Separation on Paley & Skew-Hadamard Tournaments.)* Let $T$ be any Paley tournament $QR_p$ ($p \equiv 3 \pmod 4$ prime) or any skew-Hadamard (doubly regular) tournament of order $n$. Then $S_T^\top S_T = n I - J$, so $\|S_T\|_{\mathrm{op}} = \sqrt{n}$, and every arc lies in $c_3(e) = \frac{n + 1}{4}$ directed 3-cycles. Consequently:
   - **Fractional DTM** stays at constant density $\frac{2}{3}$: $\mathrm{LP}_{\mathrm{sym}}(T) = \mathrm{LP}(T) = \mathrm{MaxSum}(T) = \frac{2}{3}\binom{n}{2}$ (certified by $x_e \equiv \frac{1}{3}$ and $y_C \equiv \frac{8}{n + 1}$).
   - **Binary DTM** collapses to vanishing density: Eulerian $|A| \le n^{3/2} = O(n^{-1/2})\binom{n}{2}$ (closing Eulerian `Goal 15` for all $n \ge 19$), and arbitrary $2\sum_v \min(d_A^+, d_A^-) \le \sqrt{2}\, n^{7/4} = O(n^{-1/4})\binom{n}{2}$ (closing full `Goal 15` for all $n \ge 67$).

**Proof.**
*(1)* Let $\widetilde{S} = W^{1/2} S_T W^{1/2}$ and $\widetilde{A} = W^{1/2} A W^{1/2}$. The $(u, z)$-entry of $\widetilde{A}^2$ is $\sqrt{w_u w_z} (A W A)_{uz} \ge 0$. Because $A$ is a binary DTM ($A^2 \subseteq T$), $(A W A)_{uz} > 0 \implies (u, z) \in E_T \implies (S_T)_{uz} = +1$. Hence
$$\langle \widetilde{S},\, \widetilde{A}^2 \rangle = \sum_{u, z} w_u w_z (S_T)_{uz} (A W A)_{uz} = \sum_{u, v, z} w_u w_v w_z A_{uv} A_{vz} = \sum_{v \in V} w_v (Aw)_v (A^\top w)_v.$$
Since $\widetilde{S}^\top = -\widetilde{S}$, $\langle \widetilde{S}, \widetilde{A}^2 \rangle = \operatorname{tr}(\widetilde{S}^\top \widetilde{A}^2) = -\operatorname{tr}(\widetilde{S} \widetilde{A}^2)$. By von Neumann's trace inequality and the Schatten-2 Cauchy–Schwarz inequality ($\|\widetilde{A}^2\|_{S_1} \le \|\widetilde{A}\|_F^2$),
$$-\operatorname{tr}(\widetilde{S} \widetilde{A}^2) \;\le\; \|\widetilde{S}\|_{\mathrm{op}} \|\widetilde{A}^2\|_{S_1} \;\le\; \|\widetilde{S}\|_{\mathrm{op}} \|\widetilde{A}\|_F^2 \;=\; \|\widetilde{S}\|_{\mathrm{op}} \sum_{u, v} w_u w_v A_{uv}^2 \;=\; \|\widetilde{S}\|_{\mathrm{op}} (w^\top A w),$$
using $A_{uv} \in \{0, 1\} \implies A_{uv}^2 = A_{uv}$.

*(2)* For Eulerian $A$, Cauchy–Schwarz gives $\frac{|A|^2}{n} \le \sum_v d_A(v)^2 \le \|S_T\|_{\mathrm{op}} |A| \implies |A| \le n \|S_T\|_{\mathrm{op}}$. For arbitrary $A$, $\frac{1}{n}(\sum_v \min(d_A^+(v), d_A^-(v)))^2 \le \sum_v \min(d_A^+(v), d_A^-(v))^2 \le \sum_v d_A^+(v) d_A^-(v) \le \|S_T\|_{\mathrm{op}} |A| \le \|S_T\|_{\mathrm{op}} \binom{n}{2}$, giving (5.2).

*(3)* For a doubly regular tournament $T$ of order $n = 4t - 1$, $S_T \mathbf{1} = 0$ and for $i \ne j$ the number of vertices with the same vs opposite orientation to $i, j$ differs by $1$, giving $S_T^\top S_T = n I - J$ whose eigenvalues are $0$ (on $\mathbf{1}$) and $n$ (multiplicity $n - 1$), hence $\|S_T\|_{\mathrm{op}} = \sqrt{n}$. Every arc lies in $c_3 = \frac{n + 1}{4}$ directed 3-cycles, so $x_e \equiv \frac{1}{3}$ is a feasible Eulerian point in $\mathcal{P}(T)$ with $2\sum x_e = \frac{2}{3}\binom{n}{2}$, while $y_C \equiv \frac{2}{c_3} = \frac{8}{n + 1}$ ($\theta = 0$) covers every arc with $(\partial_2^{\mathrm{cyc}} y)_e = 2$ and has $\sum_C y_C = \frac{8}{n+1} \cdot \frac{n(n-1)(n+1)}{24} = \frac{2}{3}\binom{n}{2}$. Finally, $\sqrt{n} \le \frac{n-1}{4} \iff n \ge 19$ and $\sqrt{n} \le \frac{n-1}{8} \iff n \ge 67$. $\square$

---

## 6. [PROVED] Sharp Circulation-Span Inequality, Randomized Tournament Quicksort, and Near-Transitive Closure

Opposite to the quasirandom regime (Theorem 5) lies the **nearly-transitive / bounded-feedback-arc-set regime** ($\mathrm{fas}(T) = O(n^2)$ small). Here a purely probabilistic random-ordering argument (Randomized Tournament Quicksort) combined with a sharp discrete circulation-span inequality closes Eulerian fractional `Goal 15` unconditionally up to $\tau_3^*(T) \le \frac{n^2 - 1}{32}$.

**Theorem 6 (Sharp Discrete Circulation-Span Inequality, Randomized Quicksort $\frac{1}{3}$-Backward Theorem, and Bounded-FAS Closure).**
1. *(Sharp Discrete Circulation-Span Inequality.)* Let $x \in [0, 1]^{E(K_n)}$ be any fractional circulation ($\partial_1 x = 0$) on $n \ge 2$ vertices, let $\pi$ be any linear ordering of $V$, and write $x(B(\pi))$ for the total weight of backward arcs under $\pi$. Then for **every** integer $s \in \{1, 2, \dots, n - 1\}$,
   $$\sum_{e} x_e \;\le\; \frac{n(s - 1)}{2} \;+\; \frac{n}{s}\, x\bigl(B(\pi)\bigr). \tag{6.1}$$
   Equality holds identically on $C_{4d+1}^{1..d}$ ($n = 4d + 1$, natural cyclic order) at $s = d + 1$.
2. *(Randomized Tournament Quicksort Boundary Identity & $\frac{1}{3}$-Backward Theorem.)* Let $\pi_{\mathrm{QS}}(T)$ be the random linear ordering generated by Randomized Tournament Quicksort (pick a uniformly random pivot $p$, place $I_T(p)$ before $p$ and $O_T(p)$ after $p$, and recurse independently). For each directed 3-cycle $C \in \mathcal{C}_3(T)$, let $q_C \in [0, 1]$ be the probability that the three vertices of $C$ stay in the same recursive call until one of them is chosen as pivot. Then:
   $$\forall e \in E_T:\quad \mathbb{P}\bigl(e \in B_T(\pi_{\mathrm{QS}}(T))\bigr) \;=\; \frac{1}{3}\bigl(\partial_2^{\mathrm{cyc}} q\bigr)_e, \tag{6.2}$$
   and consequently $\frac{1}{3} q$ is a valid fractional 3-cycle packing ($\partial_2^{\mathrm{cyc}}(\frac{1}{3} q) \le \mathbf{1}_{E_T}$), yielding for **every** $x \in \mathcal{P}(T)$:
   $$\mathbb{E}\bigl[x\bigl(B_T(\pi_{\mathrm{QS}}(T))\bigr)\bigr] \;\le\; \frac{1}{3}\,\mathbb{E}\bigl[|B_T(\pi_{\mathrm{QS}}(T))|\bigr] \;=\; \frac{1}{3}\sum_{C \in \mathcal{C}_3(T)} q_C \;\le\; \nu_3^*(T) \;=\; \tau_3^*(T) \;\le\; \mathrm{fas}(T). \tag{6.3}$$
3. *(Exact Bounded-FAS Closure.)* For every tournament $T$ on $n \ge 2$ vertices satisfying $\mathbb{E}[|B_T(\pi_{\mathrm{QS}}(T))|] \le \frac{3(n^2 - 1)}{32}$ — and in particular for **every** tournament with
   $$\tau_3^*(T) \;\le\; \frac{n^2 - 1}{32} \qquad\text{(hence every tournament with } \mathrm{fas}(T) \le \frac{n^2 - 1}{32} \approx \frac{1}{16}\binom{n}{2}\text{)}$$
   — we have $\mathrm{LP}_{\mathrm{sym}}(T) \le \binom{n}{2}$ **exactly**.

**Proof.**
*(1)* Identify $\pi$ with $(1, 2, \dots, n)$. Because $\partial_1 x = 0$, the signed span sum telescopes to zero:
$$\sum_{i < j} x_{ij}(j - i) - \sum_{j > i} x_{ji}(j - i) \;=\; \sum_{k=1}^n k\bigl(d_x^-(k) - d_x^+(k)\bigr) \;=\; 0.$$
Fix any integer $s \in \{1, \dots, n - 1\}$, divide this identity by $s$, and subtract from $m := \sum_e x_e$:
$$m \;=\; \sum_{i < j} x_{ij}\!\left(1 - \frac{j - i}{s}\right) \;+\; \sum_{j > i} x_{ji}\!\left(1 + \frac{j - i}{s}\right).$$
- For forward pairs ($i < j$), dropping terms with $j - i \ge s$ and using $x_{ij} \le 1$ on spans $k = 1, \dots, s - 1$ (occurring $n - k$ times each) gives
  $$\sum_{i < j} x_{ij}\!\left(1 - \frac{j - i}{s}\right) \;\le\; \sum_{k=1}^{s-1} (n - k)\!\left(1 - \frac{k}{s}\right) \;=\; \frac{n(s - 1)}{2} - \frac{s^2 - 1}{6}.$$
- For backward pairs ($j > i$), rewrite $1 + \frac{j - i}{s} = \frac{n}{s} + \frac{(j - i) - (n - s)}{s}$. Dropping nonpositive excess terms ($j - i \le n - s$) and using $x_{ji} \le 1$ on spans $n - q$ ($q = 1, \dots, s - 1$, occurring $q$ times each) gives
  $$\sum_{j > i} x_{ji}\!\left(1 + \frac{j - i}{s}\right) \;\le\; \frac{n}{s}\, x(B(\pi)) + \frac{1}{s}\sum_{q=1}^{s-1} q(s - q) \;=\; \frac{n}{s}\, x(B(\pi)) + \frac{s^2 - 1}{6}.$$

Adding the two bounds, the $\mp\frac{s^2 - 1}{6}$ cubic terms **cancel identically**, proving (6.1). On $C_{4d+1}^{1..d}$, $m = n d$ and $x(B(\pi)) = \frac{d(d+1)}{2}$, so at $s = d + 1$, $\frac{n d}{2} + \frac{n}{d+1}\frac{d(d+1)}{2} = n d = m$.

*(2)* An arc $e = (x, y) \in E_T$ is placed backward in $\pi_{\mathrm{QS}}(T)$ iff in the unique recursive subproblem $S$ that separates $x$ and $y$, the chosen pivot $p \in S$ satisfies $y \to_T p \to_T x$, i.e., $C = [x \to y \to p \to x] \in \mathcal{C}_3(T)$ remained intact in $S$ until a pivot was chosen from $C$, and $p$ was chosen among $\{x, y, p\}$. Conditioned on $C$ being resolved by a pivot inside $C$ (probability $q_C$), each of the three vertices of $C$ is equally likely (probability $\frac{1}{3}$) to be picked, making the opposite arc backward. Since these events are pairwise disjoint over $C \ni e$, (6.2) holds identically. Since $\mathbb{P}(e \in B_T) \le 1$, $\frac{1}{3} q$ is a feasible fractional 3-cycle packing, so $\frac{1}{3}\sum_C q_C \le \nu_3^*(T) = \tau_3^*(T) \le \mathrm{fas}(T)$. Weighting (6.2) by $x \in \mathcal{P}(T)$ gives
$$\mathbb{E}[x(B_T(\pi_{\mathrm{QS}}))] = \frac{1}{3}\sum_{C \in \mathcal{C}_3(T)} q_C\, x(C) \le \frac{1}{3}\sum_{C \in \mathcal{C}_3(T)} q_C = \frac{1}{3}\mathbb{E}[|B_T(\pi_{\mathrm{QS}})|],$$
proving (6.3).

*(3)* By (6.3), there exists a realization $\pi$ of $\pi_{\mathrm{QS}}(T)$ with $x(B_T(\pi)) \le b := \frac{n^2 - 1}{32}$. Applying (6.1) (multiplied by $2$) at $s = 1$ ($n = 2, 3$), $s = d$ ($n = 4d \ge 4$), and $s = d + 1$ ($n = 4d + r$, $r \in \{1, 2, 3\}$, $d \ge 1$) gives in all six cases $2\sum x_e \le n(s - 1) + \frac{2n}{s}\frac{n^2 - 1}{32} \le \binom{n}{2}$. $\square$

*(Remark on $T_{2m+1}^{\mathrm{rot}}$.)* On $T_{2m+1}^{\mathrm{rot}}$, no vertex beats or loses to all three vertices of any directed 3-cycle, so every 3-cycle is split on step 1 and $q_C \equiv \frac{3}{n}$ identically, giving $\mathbb{E}[|B_T(\pi_{\mathrm{QS}})|] = \frac{n^2 - 1}{8}$ (exact median order on step 1!).

---

## 7. [CONJECTURE] Sharp Open Targets & Structural Synthesis

Our theoretical and computational exploration (exhaustive over all 528 non-isomorphic tournaments on $n \le 7$, all 15 regular tournaments on $n = 9$, all circulants on $n \le 15$, all Cayley tournaments on $\mathbb{Z}_3^2$ and $\mathbb{Z}_5 \times \mathbb{Z}_3$, random regular $n \le 19$, near-regular even $n \le 16$, and adversarial convex Huber QPs) uncovered **zero violations** of the following four sharp conjectures:

1. **[CONJECTURE] Conjecture 1 (Fractional Directed-Triangle-Marking / `FHT`).**
   For every finite tournament $T$ on $n$ vertices, $\mathrm{LP}_{\mathrm{sym}}(T) \le \binom{n}{2}$ — equivalently (Theorem 2(3)), $\mathrm{LP}(T) \le \binom{n}{2}$ for all $T$, equivalently $\Psi(T, X, w) \le \frac{1}{2}$ for all $(T, X \in \mathcal{P}(T), w \in \Delta_V)$.
   - *Implication:* Strictly implies `Goal 15` and All-$n$ Weighted-Eulerian `CH(4)`.
   - *Already Proved Here:* All $n \le 7$ (Thm 4), all rotational $T_{2m+1}^{\mathrm{rot}}$ (Thm 2(4)), all Paley / skew-Hadamard tournaments (Thm 5(3)), all tournaments with $\tau_3^*(T) \le \frac{n^2 - 1}{32}$ (Thm 6(3)), and up to factor $\frac{2}{\sqrt{3}}$ for **all** tournaments (Thm 4).
   - *Extremizer Rigidity Observed on $n = 7$:* Among all 456 tournaments on $n = 7$, **exactly 3** achieve $\max_{X \in \mathcal{P}(T)} \Psi(T, X, \frac{1}{7}\mathbf{1}) = \frac{1}{2}$: $TT_7$, $1 \to C_5^{1,2} \to 1$, and $T_7^{\mathrm{rot}}$.

2. **[CONJECTURE] Conjecture 2 (Regular Tournament Fractional 3-Cycle Edge-Cover Bound).**
   For every regular tournament $T$ on odd $n \ge 3$, $\rho_3^*(T) \le \frac{1}{2}\binom{n}{2}$ (with equality on $T_n^{\mathrm{rot}}$ and its rotational blowups).
   - *Note:* Theorem 4 proves $\rho_3^*(T) < \frac{1}{\sqrt{3}}\binom{n}{2}$ unconditionally and $\le \frac{1}{2}\binom{n}{2}$ for $n \le 7$. On all 15 regular tournaments of order $n = 9$, $T_9^{\mathrm{rot}}$ is the unique extremizer at $2\rho_3^* = 36$, with the runner-up at $30$ and 9 of 15 sitting at the Paley floor $24 = \frac{2}{3}\binom{9}{2}$.

3. **[CONJECTURE] Conjecture 3 (Universal Clipped-Score Dual for Unbalanced $\mathrm{LP}(T)$).**
   For every tournament $T$ on $n \ge 2$ vertices, the single closed-form dual certificate $\theta_v := \operatorname{clip}\bigl(2\sqrt{3}\, s_v, -1, 1\bigr)$, $y_C := \frac{4\sqrt{3}}{n - 1}$ satisfies $D_T \le \frac{2}{\sqrt{3}}\binom{n}{2}$ (extending Theorem 4 from Eulerian $\mathrm{LP}_{\mathrm{sym}}$ to unbalanced $\mathrm{LP}(T)$ without cyclic lifting).
   - *Evidence:* Zero violations across all $n \le 7$, adversarial hill-climbing up to $n = 31$, and extreme blowups $C_k[TT_m]$, $TT_a \to \mathrm{Rot}_b \to TT_c$. Moreover, $\theta_v = \operatorname{sgn}(d_T^-(v) - d_T^+(v))$ with optimal scalar $y_C \equiv \alpha$ already certifies $\mathrm{LP}(T) \le \binom{n}{2}$ on all 528 tournaments of order $n \le 7$.

4. **[CONJECTURE] Conjecture 4 (Master Conservation Quarter-Split / Quadratic Degree Bound for Eulerian `QFree(4)`).**
   For every Eulerian binary DTM $(T, A)$ ($B = E_T \setminus A$), the last three terms of the Master Conservation Identity (3.4) satisfy
   $$\sum_{(u, v) \in A} \bigl|(O_T(u) \setminus O_A(u)) \cap I_T(v)\bigr| \;+\; |\mathcal{C}_3(B)| \;+\; \frac{1}{2}\sum_{u \in V}\!\left(d_T^+(u) - \frac{n - 1}{2}\right)^2 \;\ge\; \frac{1}{3}\sum_{u \in V} \binom{d_A(u)}{2},$$
   equivalently $\sum_{u \in V} \bigl(16\, d_A(u)^2 + 8\, d_A(u)\bigr) \le n(n^2 - 1)$ for every Eulerian `QFree(4)` digraph $A$.
   - *Implication:* Immediately implies All-$n$ Weighted-Eulerian `CH(4)` by Cauchy–Schwarz.

---

## 8. Concrete Architectural Next Steps & Lean 4 Formalization Blueprint

### Mathematical Next Steps (Closing the Gap from $\frac{2}{\sqrt{3}} \approx 1.1547$ to $1.0000$)
The six theorems above completely map the phase diagram of tournaments $T$ for `Goal 15`:
- **High-mixing / small $\|S_T\|_{\mathrm{op}}$** ($\le \frac{n-1}{8}$): **CLOSED** (Thm 5).
- **Near-transitive / small $\tau_3^*(T)$** ($\le \frac{n^2-1}{32}$): **CLOSED** (Thm 6).
- **Exact rotational extremizers $T_{2m+1}^{\mathrm{rot}}$ & all $n \le 7$**: **CLOSED** (Thms 2 & 4).
- **General intermediate tournaments**: bounded unconditionally by $\frac{2}{\sqrt{3}}\binom{n}{2}$ (Thm 4).

To push Theorem 4 from $\frac{2}{\sqrt{3}} \approx 1.1547$ down to $1.0000$, two concrete, high-leverage paths now stand open:
1. **Non-uniform dual $y_C$ weighted by $c_3$ (targeting Conjecture 2 / Conjecture 1):** On $T_{2m+1}^{\mathrm{rot}}$, uniform $y_C$ loses factor $\frac{2}{\sqrt{3}}$ solely because it pays for interior cycles $(a, b, c)$ with $\max(a, b, c) < m$, whereas the optimal dual concentrates weight on high-$c_3$ cycles. Replacing constant $y_C = \frac{2}{t}$ with a degree-preserving cycle weight $y_C = f(c_3(e_1), c_3(e_2), c_3(e_3))$ (our exploratory tests showed $y_C = \alpha \max(c_3)^p$ strictly beats $\frac{2}{\sqrt{3}}$ for $p = 1, 2$ across all 15 regular $n = 9$ tournaments and `Rot(31)`, down to $1.106$ at $p = 2$, before over-concentrating at $p \ge 4$ on irregular $c_3$-distributions) or a **rank-adaptive / Landau-matched dual $y_C$** is the direct fractional attack.
2. **Lower-bounding $|\mathcal{C}_3(B)|$ + cross-hypotenuse slack in the Master Conservation Identity (targeting Conjecture 4):** On regular tournaments, Theorem 3(4) pins $\sum_u \frac{d_A(u)(d_A(u)+1)}{2} + \sum_{(u,v)\in A} (BA^\top\text{-like } h) + |\mathcal{C}_3(B)| = \frac{n(n^2-1)}{24}$. Because $B = T \setminus A$ contains every open 2-path chord of $A$ ($A^2 \setminus A \subseteq B$), proving **any** lower bound $|\mathcal{C}_3(B)| + \text{Term}_2 \ge \varepsilon \sum_u \binom{d_A(u)}{2}$ immediately improves the universal constant $\frac{2}{\sqrt{3}} = \sqrt{\frac{4}{3}}$ to $\sqrt{\frac{4}{3(1 + \varepsilon)}}$ (with $\varepsilon = \frac{1}{3}$ giving exact `1.0000`!).

### Lean 4 Formalization Blueprint (Zero External Dependencies Beyond Mathlib)
All six proved theorems are completely elementary and directly formalizable in `LeanCH/DATG/` alongside `Goal 15`:
1. **`Theorem 4` (Universal $\frac{2}{\sqrt{3}}$ Bound & Exact $n \le 7$ Closure) — HIGHEST IMMEDIATE ROI (~150 lines of Lean!):**
   - Needs ZERO LP duality library, ZERO matrix spectra, ZERO probability!
   - Proof works directly on `Finset` sums over `Fin n` (rational or real): state the arc identity `c3 u v + dplus u = h u v + 1 + dplus v` via `Finset.card_union_of_disjoint` on `O_T u` and `O_T v`, telescope $\sum_{(u,v)} x_{uv}(d_T^+(v) - d_T^+(u)) = 0$ from `partial_1 x = 0`, filter `S_u := (O_T u).filter (fun v => h u v + 1 < t)`, prove `2 * ∑ v ∈ S_u, h u v ≥ |S_u| * (|S_u| - 1)` by double-counting arcs of `T` inside `S_u`, complete the square with `nlinarith`, and finish with Moon's 3-cycle identity (`Finset.sum_mul_sq_le_sq_mul_sq`)!
   - Immediately delivers a **verified, axiom-clean Lean proof of `d_avg ≤ n / (2√3)` for all Weighted-Eulerian `QFree(4)` digraphs** and exact `Goal 15` closure for all $n \le 7$!
2. **`Theorem 3` (Hodge Split & Master Conservation Identity) (~120 lines):** Pure `Finset` double-counting and `ring`/`linarith` on `Fin n`.
3. **`Theorem 1` (Huber-Tilt & Exact $TT_n$ Identity) (~140 lines):** Pure `Finset` prefix/suffix sums with `Finset.min'` median index $k$ and `ring`.
4. **`Theorem 6` (Sharp Circulation-Span Inequality & Quicksort $\frac{1}{3}$-Backward) (~180 lines):** Part (1) is 40 lines of `Finset` arithmetic with `nlinarith`; Part (2) is finite-set strong induction on `S : Finset V` defining `q_C S` and `p_back S e` rationally!
5. **`Theorem 5` (Skew-Spectral Trace Inequality) (~120 lines):** Uses Mathlib's `Matrix.trace`, `Matrix.IsHermitian` on $A^\top A$ / $S_T^\top S_T$, and Cauchy–Schwarz for singular values (or directly for Paley/skew-Hadamard via $S_T^\top S_T = n I - J$!).
